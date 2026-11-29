"""Viiden suomalaisen radiokanavan soitin. Python 3.11/3.12, ffmpeg ja ffplay tarvitaan.
python -m pip install numpy scipy ai-edge-litert faster-whisper
python kasari-v2.py

Kasarin ja Nostalgian loki näyttää yhteysyrityksen, äänisekunnit sekä mallin
musiikki- (M) ja puhepisteet (P). Alun viiden sekunnin toistuma tarkistetaan
saman yhteyden sisällä. Yhteysnumeron kasvu kertoo uudesta avauksesta.
Musiikki vahvistetaan viiden peräkkäisen musiikkisekunnin jälkeen.
Puhe kirjataan puheloki.txt-tiedostoon. Mainosepäilyjen kanavat, lähetysajat ja
kestoarviot löytyvät sarkainerotellusta mainokset.txt-tiedostosta. Kahdeksan tai useamman sanan
toistuva tekstiosuus voi merkitä mainosta. Uutisikkunasta ei opetella mainoksia.
Soitin tarkkailee viittä lähetystä rinnakkain ja näyttää kanava-arviot sekunnin välein.
Kasarin ja Nostalgian kappaleet soivat tunnistettuun loppuun asti. Toisen kanavan
uutislähetys voidaan puskuroida kappaleen ajaksi. --puskuri 60 asettaa viiveeksi
vähintään 60 sekuntia (oletus 30).
Tasatunnin alussa se etsii suomenkielisestä puheesta uutisavausta.
Jos soitettavaa ei tunnisteta, se säveltää rauhallista instrumentaalikantria.
Valinnainen sähköpostihyväksyntä otetaan käyttöön komennolla python kasari-v2.py --rights.
Ylläpitäjän koneella: python -m pip install flask waitress
python kasari-v2.py --lupapalvelin  (Gmail-sovellussalasana kysytään peitetysti)
Saman koneen soitin lupakäsittelyllä: python kasari-v2.py --rights
Etäkäyttö: julkaise portti 8765 HTTPS-käänteispalvelimella ja aseta soittimessa
KASARI_LUPA_URL palvelun HTTPS-osoitteeksi. Gmail-salasana kuuluu vain palvelimelle.
Ensikäynnistys hakee YAMNet- ja Whisper-mallit. Ctrl+C lopettaa.
"""
import argparse
from dataclasses import dataclass
import random
import re
import threading
import time
import hashlib
import math
import os
from pathlib import Path
import shutil
import json
import csv
from collections import defaultdict, deque
from contextlib import contextmanager
from datetime import datetime
import sys
import subprocess
import tempfile
from urllib.request import urlopen
import zipfile

APPROVER = "jjuslin@gmail.com"
APPROVAL_TTL = 300
EMAIL_RE = re.compile(r"[a-z0-9]+(?:[.][a-z0-9]+)*(?:[+][a-z0-9._-]+)?@gmail[.]com", re.I | re.ASCII)


def read_decision(message, parent):
    from email.utils import getaddresses, parseaddr
    if (str(message.get("In-Reply-To", "")).strip() != parent
            or parseaddr(str(message.get("From", "")))[1].lower() != APPROVER
            or APPROVER not in {a.lower() for _, a in getaddresses(message.get_all("To", []))}
            or message.get("Auto-Submitted", "no").lower() != "no"):
        return None
    body = message.get_body(preferencelist=("plain",))
    lines = body.get_content().strip().splitlines() if body else []
    return {"kyllä": "approved", "ei": "denied"}.get(lines[0].strip().casefold()) if lines else None


def start_approval_server():
    """Run only on the owner's machine. Publish via an HTTPS reverse proxy for remote players."""
    import imaplib
    import smtplib
    import secrets
    import ssl
    from email import policy
    from email.message import EmailMessage
    from email.parser import BytesParser
    from email.utils import make_msgid
    from getpass import getpass
    from flask import Flask, request, jsonify, abort
    from waitress import serve

    password = (os.environ.get("KASARI_GMAIL_APP_PASSWORD") or
                getpass(f"{APPROVER} – Gmail-sovellussalasana: ")).replace(" ", "")
    if not password:
        raise ValueError("Gmail-sovellussalasana puuttuu.")
    tls = ssl.create_default_context()
    app = Flask(__name__)
    app.config["MAX_CONTENT_LENGTH"] = 2048
    pending = {}
    lock = threading.Lock()

    @app.post("/requests")
    def create_request():
        data = request.get_json(silent=True)
        email = data.get("email") if isinstance(data, dict) else None
        if not isinstance(email, str) or len(email) > 254 or not EMAIL_RE.fullmatch(email):
            abort(400)
        now = time.monotonic()
        token = secrets.token_urlsafe(32)
        parent = make_msgid(domain="gmail.com")
        with lock:
            for key in list(pending):
                if pending[key]["expires"] <= now:
                    del pending[key]
            if len(pending) >= 20 or any(r["email"] == email.lower() and r["state"] == "pending"
                                         for r in pending.values()):
                abort(429)
            pending[token] = dict(email=email.lower(), parent=parent, state="pending",
                                  expires=now + APPROVAL_TTL)
        msg = EmailMessage()
        msg["From"] = msg["To"] = msg["Reply-To"] = APPROVER
        msg["Message-ID"] = parent
        msg["Subject"] = f"Kasarin kuuntelupyyntö – {email}"
        msg.set_content("Hyväksy tämän käynnistyskerran kuuntelu vastaamalla tähän viestiin. "
                        "Kirjoita vastauksen ensimmäiselle riville KYLLÄ tai EI. Aikaa on 5 minuuttia.")
        try:
            with smtplib.SMTP_SSL("smtp.gmail.com", 465, context=tls, timeout=15) as smtp:
                smtp.login(APPROVER, password)
                smtp.send_message(msg)
        except (smtplib.SMTPException, OSError):
            with lock:
                pending.pop(token, None)
            abort(503)
        return jsonify(token=token), 201

    @app.post("/status")
    def check_status():
        token = request.headers.get("Authorization", "").removeprefix("Bearer ")
        with lock:
            record = pending.get(token)
            if not record or record["expires"] <= time.monotonic():
                abort(410)
            return jsonify(state=record["state"])

    def inspect_replies():
        with lock:
            waiting = {r["parent"]: key for key, r in pending.items()
                       if r["state"] == "pending" and r["expires"] > time.monotonic()}
        if not waiting:
            return
        with imaplib.IMAP4_SSL("imap.gmail.com", ssl_context=tls, timeout=15) as mailbox:
            mailbox.login(APPROVER, password)
            typ, folders = mailbox.list()
            # Gmail advertises the real Sent folder independently of its UI language.
            folder = next((row.split(b'"/" ', 1)[1] for row in folders
                           if isinstance(row, bytes) and b'\\Sent' in row.split(b')', 1)[0]
                           and b'"/" ' in row), None)
            if typ != "OK" or not folder or mailbox.select(folder, readonly=True)[0] != "OK":
                raise ValueError("Gmailin Lähetetyt-kansiota ei voitu avata.")
            for parent, token in waiting.items():
                typ, result = mailbox.uid("search", None, "HEADER", "In-Reply-To", f'"{parent}"')
                if typ != "OK":
                    continue
                for uid in result[0].split():
                    typ, parts = mailbox.uid("fetch", uid, "(BODY.PEEK[])")
                    if typ != "OK":
                        continue
                    raw = next((part[1] for part in parts if isinstance(part, tuple)), None)
                    if not raw:
                        continue
                    decision = read_decision(BytesParser(policy=policy.default).parsebytes(raw), parent)
                    if decision:
                        with lock:
                            if token in pending and pending[token]["state"] == "pending":
                                pending[token]["state"] = decision
                        break

    def poll():
        while True:
            try:
                inspect_replies()
            except (imaplib.IMAP4.error, OSError, ValueError) as exc:
                print(f"Gmail-vastauksen tarkistus epäonnistui: {type(exc).__name__}", flush=True)
            time.sleep(4)

    threading.Thread(target=poll, daemon=True).start()
    print("Hyväksyntäpalvelin kuuntelee osoitteessa http://127.0.0.1:8765", flush=True)
    serve(app, host="127.0.0.1", port=8765)


def obtain_approval(email=None, cancelled=None):
    import json
    from urllib.request import Request
    from urllib.error import HTTPError
    from urllib.parse import urlsplit
    base = os.environ.get("KASARI_LUPA_URL", "http://127.0.0.1:8765").rstrip("/")
    url = urlsplit(base)
    if url.scheme != "https" and not (url.scheme == "http" and url.hostname in ("localhost", "127.0.0.1", "::1")):
        raise ValueError("Etähyväksyntäpalvelimen osoitteen on alettava https://.")
    if email is None:
        email = input(f"Gmail-osoitteesi (lähetetään osoitteeseen {APPROVER} hyväksyttäväksi): ")
    email = email.strip().lower()
    if len(email) > 254 or not EMAIL_RE.fullmatch(email):
        raise ValueError("Anna kelvollinen Gmail-osoite.")

    def call(path, data, token=None):
        headers = {"Content-Type": "application/json"}
        if token:
            headers["Authorization"] = "Bearer " + token
        req = Request(base + path, data=json.dumps(data).encode(), headers=headers)
        try:
            with urlopen(req, timeout=25) as response:
                return json.load(response)
        except HTTPError as exc:
            msg = {429: "Hyväksyntäpyyntö on jo vireillä tai palvelu on ruuhkainen.",
                   410: "Hyväksyntäpyyntö on vanhentunut.",
                   503: "Palvelin ei pystynyt lähettämään hyväksyntäsähköpostia."}
            raise ValueError(msg.get(exc.code, f"Hyväksyntäpalvelimen virhe {exc.code}.")) from exc
        except OSError as exc:
            raise ValueError(f"Hyväksyntäpalvelimeen {base} ei saatu yhteyttä.") from exc

    token = call("/requests", {"email": email})["token"]
    print("Pyyntö lähetetty. Odotetaan hyväksyntää (enintään 5 min).", flush=True)
    deadline = time.monotonic() + APPROVAL_TTL
    while time.monotonic() < deadline:
        state = call("/status", {}, token)["state"]
        if state == "approved":
            return
        if state != "pending":
            raise ValueError("Kuuntelupyyntö hylättiin.")
        if cancelled is None:
            time.sleep(2)
        elif cancelled.wait(2):
            raise ValueError("Pyyntö keskeytettiin.")
    raise ValueError("Hyväksyntää ei saatu määräajassa.")


if __name__ == "__main__" and sys.argv[1:] == ["--lupapalvelin"]:
    try:
        start_approval_server()
    except (ImportError, OSError, ValueError) as exc:
        sys.exit(str(exc))
    sys.exit(0)


import numpy as np
from scipy.signal import correlate, resample_poly
from ai_edge_litert.interpreter import Interpreter

NOSTALGIA = "https://stream-redirect.bauermedia.fi/nostalgia/nostalgia_64.aac?aw_0_1st.bauer_loggedin=false&aw_0_1st.playerid=BMUK_tunein"
STATION = "https://stream-redirect.bauermedia.fi/kasari/kasari_64.aac?aw_0_1st.bauer_loggedin=false&aw_0_1st.playerid=BMUK_tunein"
STATIONS = (
    ("Kasari", "lahde", STATION),
    ("Nostalgia", "nostalgia", NOSTALGIA),
    ("HitMix", "hitmix", "https://aud-stream-hitmix.nm-elemental.nelonenmedia.fi/playlist-256000.m3u8"),
    ("Iskelmä", "iskelma", "https://stream-redirect.bauermedia.fi/iskelma/iskelma_64.aac?aw_0_1st.bauer_loggedin=false&aw_0_1st.playerid=BMUK_tunein"),
    ("POPfm", "popfm", "https://stream.rcs.revma.com/hr92cvyzz2nwv"),
)
PREFERRED_MUSIC = {i for i, (name, _, _) in enumerate(STATIONS) if name in ("Kasari", "Nostalgia")}
MODEL_URL = "https://storage.googleapis.com/mediapipe-models/audio_classifier/yamnet/float32/1/yamnet.tflite"
DIGEST = "4d8b4a53282dc83ef04e3e7dbc4fbc98082e34e44ed798e16c3a0cdd4c584faf"
RATE = 48000
FRAMES = RATE  # One second for playback and transcription; YAMNet takes 15600 samples.


PACKAGE = Path(__file__).resolve().parent
NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0)

def audio_tool(name):
    bundled = PACKAGE / "bin" / (name + ".exe")
    return str(bundled) if bundled.is_file() and os.name == "nt" else shutil.which(name)

UI_OPEN = threading.Event()


def notice(text):
    if UI_OPEN.is_set():
        print(text, flush=True)


def get_model():
    bundled = PACKAGE / "models" / "yamnet.tflite"
    if bundled.is_file():
        if hashlib.sha256(bundled.read_bytes()).hexdigest() != DIGEST:
            raise ValueError("Paketin YAMNet-mallin tarkistussumma ei täsmää.")
        return bundled
    path = Path.home() / ".kasari" / "yamnet.tflite"
    if path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == DIGEST:
        return path
    notice("Ladataan äänentunnistusmalli ensimmäistä käyttöä varten.")
    with urlopen(MODEL_URL, timeout=45) as response:
        data = response.read()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError("Mallin tarkistussumma ei täsmää.")
    path.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        tmp.write(data)
    os.replace(tmp.name, path)
    return path


class Detector:
    def __init__(self, path):
        with zipfile.ZipFile(path) as archive:
            self.labels = archive.read("yamnet_label_list.txt").decode().splitlines()
        self.model = Interpreter(model_path=str(path), num_threads=2)
        self.model.allocate_tensors()
        self.input = self.model.get_input_details()[0]["index"]
        self.output = self.model.get_output_details()[0]["index"]

    def classify(self, stereo, threshold, jingles):
        mono = stereo.mean(axis=1, dtype=np.float32) / 32768
        waveform = resample_poly(mono, 1, 3)
        window = waveform[:15600]
        self.model.set_tensor(self.input, np.pad(window, (0, 15600 - len(window))))
        self.model.invoke()
        scores = dict(zip(self.labels, self.model.get_tensor(self.output)[0]))
        speech = max(scores[name] for name in (
            "Speech", "Conversation", "Narration, monologue", "Speech synthesizer"))
        voice = max(scores["Singing"], scores["Rapping"])
        self.last_scores = (scores["Music"], speech)
        talking = speech >= threshold and speech > voice
        jingle = jingles and scores["Jingle (music)"] >= threshold
        if jingle:
            return "mainos/tunnari", waveform
        if talking:
            return ("puhe musiikin päällä" if scores["Music"] >= threshold else "puhe"), waveform
        if max(scores["Music"], voice) >= threshold and scores["Music"] > speech:
            return "musiikki", waveform
        return "muu", waveform


STEP = FRAMES / RATE
GROUP = 7
# Outside the news window, look ahead only long enough to confirm a song.
def news_hour(at):
    # Assign an early bulletin to the upcoming hour, including at midnight.
    return int((at + 90) // 3600)


def news_window(at):
    return at - news_hour(at) * 3600 <= 600


class OpeningMonitor:
    """Compare a five-second opening with later audio, including unaligned repeats."""
    def __init__(self):
        self.reference = None
        self.history = np.empty(0, dtype=np.float32)
        self.frames = 0
        self.last_match = None

    def feed(self, waveform):
        sample = resample_poly(waveform, 1, 16).astype(np.float32)
        self.frames += len(sample)
        self.history = np.concatenate((self.history, sample))[-6000:]
        if self.reference is None:
            if len(self.history) >= 5000:
                ref = self.history[-5000:] - self.history[-5000:].mean()
                norm = np.linalg.norm(ref)
                if norm > 0.25:
                    self.reference = ref / norm
            return False
        if self.frames < 11000 or len(self.history) < 5000:
            return False
        x = self.history.astype(np.float64)
        n = len(self.reference)
        sums = np.r_[0., np.cumsum(x)]
        sums2 = np.r_[0., np.cumsum(x*x)]
        energy = sums2[n:] - sums2[:-n] - (sums[n:] - sums[:-n])**2 / n
        similarity = correlate(x, self.reference, mode="valid", method="fft")
        if np.max(similarity / np.sqrt(np.maximum(energy, 1e-6))) >= .91:
            self.last_match = self.frames // 1000
            return True
        return False


class Status(threading.Thread):
    def __init__(self):
        super().__init__(daemon=True)
        self.closed = threading.Event()
        self.lock = threading.Lock()
        self.observed = {}
        self.connections = {}
        self.output = "valmistellaan malleja"

    def observe(self, channel, label, fresh=False):
        with self.lock:
            self.observed[channel] = (label, time.monotonic() if fresh else None)

    def connection(self, channel, attempt, seconds, match):
        with self.lock:
            self.connections[channel] = (attempt, seconds, match)

    def playing(self, output):
        with self.lock:
            self.output = output

    def line(self):
        with self.lock:
            fields = []
            for channel, _, _ in STATIONS:
                label, at = self.observed.get(channel, ("odotetaan yhteyttä", None))
                if at is not None and time.monotonic() - at > 4:
                    label = "odotetaan uutta ääntä"
                if channel in self.connections:
                    attempt, seconds, match = self.connections[channel]
                    label += f" [yhteys {attempt}, ääntä {seconds:.0f} s"
                    if match is not None:
                        label += f", alku toistui kohdassa {match} s"
                    label += "]"
                fields.append(f"{channel}={label}")
            return f"{time.strftime('%H:%M:%S')}  {' | '.join(fields)} | Toisto={self.output}"

    def run(self):
        deadline = time.monotonic()
        while not self.closed.is_set():
            print(self.line(), flush=True)
            deadline += 1
            self.closed.wait(max(0, deadline - time.monotonic()))


LABELS = {"puhe": "puhetta", "musiikki": "musiikkia", "mainos/tunnari": "mainos tai tunnari?",
          "puhe musiikin päällä": "puhetta musiikin päällä (mahdollinen mainos)", "muu": "epäselvä"}

NEWS_INTRO = re.compile(
    r"\b(uu[td]iset|radiouutiset|uutisotsikot|pääuutiset|pääuutisaiheet|uutisaiheet)\b|"
    r"\b(STT:n uutisia|uutisissa tänään|uutiset toimitt\w*|uutistoimituksesta)\b", re.I)
PROMO = re.compile(r"\b(?:uutis(?:et|ia)\s+(?:kohta|myöhemmin|seuraavaksi)|uutisten\s+jälkeen|(?:kohta|seuraavaksi)\s+(?:kuulet\s+)?(?:STT:n\s+)?uutiset|uutiset\s+(?:tarjoaa|sponsoroi))\b", re.I)


NEWS_CUE = re.compile(
    r"\b(STT|äs tee tee|suomen tietotoimisto|uutistoimisto\w*|uutistoimittaja\w*|uutislähety\w*|uutisankkuri\w*|"
    r"uutistenlukija\w*|uutisaihei\w*|uutisstudio\w*)\b", re.I)
# A mid-bulletin report can still be recognised if its opening jingle was missed.
NEWS_REPORT = re.compile(
    r"\b(?:poliisin|pelastuslaitoksen|hätäkeskuksen|ulkoministeriön|tilastokeskuksen) mukaan\b|"
    r"\b(?:poliisi (?:tutkii|tiedottaa)|eduskunta (?:äänesti|hyväksyi))\b", re.I)
BULLETINS = ("uutiset", "todennäköiset uutiset")


def log_paths(path):
    path = Path(path)
    legacy = path if path.suffix.lower() in {".db", ".sqlite", ".sqlite3"} else path.with_suffix(".sqlite3")
    if path == legacy:
        path = path.with_suffix(".txt")
    report = "mainokset.txt" if path.name == "puheloki.txt" else path.stem + "-mainokset.txt"
    return path, legacy, path.with_name(report)


def timestamp(at):
    return datetime.fromtimestamp(at).astimezone().isoformat(timespec="milliseconds")


@contextmanager
def locked_log(path):
    # Serialize migration, appends and report replacement across player instances.
    with path.with_name(path.name + ".lock").open("a+b") as lock:
        if os.name == "nt":
            import msvcrt
            if lock.seek(0, os.SEEK_END) == 0:
                lock.write(b"0")
                lock.flush()
            lock.seek(0)
            msvcrt.locking(lock.fileno(), msvcrt.LK_LOCK, 1)
        else:
            import fcntl
            fcntl.flock(lock, fcntl.LOCK_EX)
        try:
            yield
        finally:
            if os.name == "nt":
                lock.seek(0)
                msvcrt.locking(lock.fileno(), msvcrt.LK_UNLCK, 1)
            else:
                fcntl.flock(lock, fcntl.LOCK_UN)


def import_old_log(path, legacy):
    if path.exists() or not legacy.is_file():
        return
    import sqlite3  # Only the one-time importer reads the former database.
    from contextlib import closing
    tmp = None
    try:
        with closing(sqlite3.connect(legacy.resolve().as_uri() + "?mode=ro", uri=True)) as db:
            rows = db.execute("""SELECT epoch,kanava,teksti,luokka,
                               p.id IN (SELECT havainto FROM fraasit)
                               FROM puheloki AS p ORDER BY id""")
            with tempfile.NamedTemporaryFile(dir=path.parent, delete=False, mode="w",
                                             encoding="utf-8") as out:
                tmp = Path(out.name)
                for at, station, text, label, learn in rows:
                    row = dict(aika=timestamp(at), kanava=station, teksti=text, luokka=label,
                               opi=bool(learn), osumat=[])
                    if label == "toistuva mainosepäily":
                        row["vanha_osuma"] = True
                    out.write(json.dumps(row, ensure_ascii=False) + "\n")
        os.replace(tmp, path)
    finally:
        if tmp:
            tmp.unlink(missing_ok=True)


def phrases(words):
    return [" ".join(words[i:i+4]) for i in range(len(words)-3)]


NEWS_END = re.compile(r"\b(tässä olivat (?:STT:n )?(?:tämän (?:tunnin|hetken) )?uutiset|"
                      r"tässä kaikki (?:tämän tunnin )?uutisista|uutislähetys päättyy)\b", re.I)


class SpeechLog:
    def __init__(self, path):
        self.path, legacy, self.report = log_paths(path)
        self.lock = threading.Lock()
        self.offset = 0
        self.index = defaultdict(list)
        self.matches = defaultdict(list)
        with locked_log(self.path):
            import_old_log(self.path, legacy)
            self.path.touch(exist_ok=True)
            with self.path.open("rb+") as stream:
                self.refresh(stream)
            self.write_report()

    def remember(self, row, key):
        at = datetime.fromisoformat(row["aika"]).timestamp()
        station = row["kanava"]
        if row["opi"]:
            words = re.findall(r"[^\W_]+", row["teksti"].casefold())
            for phrase in set(phrases(words)):
                self.index[phrase].append((key, station, at))
        for start, end, text in row["osumat"]:
            self.matches[station].append((at+start, at+end, text))
        if row.get("vanha_osuma"):
            self.matches[station].append((at, None, row["teksti"]))

    def refresh(self, stream):
        stream.seek(self.offset)
        for raw in stream:
            if not raw.endswith(b"\n"):
                # A previous process could have stopped halfway through an append.
                stream.seek(self.offset)
                stream.truncate()
                break
            self.remember(json.loads(raw), self.offset)
            self.offset += len(raw)

    def write_report(self):
        # Adjacent matched speech fragments from one channel form one estimated airing.
        airings = []
        for station, fragments in self.matches.items():
            current = None
            for start, end, text in sorted(fragments, key=lambda item: item[0]):
                if end is not None and current and current[1] is not None and start <= current[1] + 1.0:
                    current[1] = max(current[1], end)
                    current[3].append(text)
                else:
                    current = [start, end, station, [text]]
                    airings.append(current)
        tmp = None
        try:
            with tempfile.NamedTemporaryFile(dir=self.report.parent, mode="w", encoding="utf-8",
                                             newline="", delete=False) as out:
                tmp = Path(out.name)
                writer = csv.writer(out, delimiter="\t", lineterminator="\n")
                writer.writerow(["Alku", "Loppu (arvio)", "Kesto (s, arvio)", "Kanava", "Litterointi"])
                for start, end, station, texts in sorted(airings, key=lambda row: row[0]):
                    writer.writerow([timestamp(start), timestamp(end) if end is not None else "tuntematon",
                                     f"{end-start:.1f}" if end is not None else "tuntematon",
                                     station, " ".join(" ".join(texts).split())])
            os.replace(tmp, self.report)
        finally:
            if tmp:
                tmp.unlink(missing_ok=True)

    def record(self, station, group, parts, protected):
        words, positions = [], []
        for i, part in enumerate(parts):
            tokens = re.findall(r"[^\W_]+", part.text.casefold())
            words.extend(tokens)
            positions.extend([i] * len(tokens))
        if not words:
            return set()
        at = group[0].at
        grams = phrases(words)
        matched = set()
        with self.lock, locked_log(self.path), self.path.open("rb+") as stream:
            self.refresh(stream)
            previous = defaultdict(set)
            for phrase in set(grams):
                for key, other, when in self.index.get(phrase, ()):
                    if other != station or when <= at - 15:
                        previous[key].add(phrase)
            for shared in previous.values():
                hits = [i for i, gram in enumerate(grams) if gram in shared]
                if len(shared) >= 2 and hits[-1] - hits[0] >= 4:
                    for i in hits:
                        matched.update(positions[i:i+4])
            duration = sum(len(b.pcm) / RATE for b in group)
            spans = [(max(0., parts[j].start), min(duration, parts[j].end), parts[j].text.strip())
                     for j in sorted(matched) if max(0., parts[j].start) < min(duration, parts[j].end)]
            label = "toistuva mainosepäily" if spans else ("uutisikkuna" if protected else "puhe")
            text = " ".join(part.text.strip() for part in parts)
            row = dict(aika=timestamp(at), kanava=station, teksti=text, luokka=label,
                       opi=not protected, osumat=spans)
            raw = (json.dumps(row, ensure_ascii=False) + "\n").encode("utf-8")
            stream.seek(self.offset)
            stream.write(raw)
            stream.flush()
            self.remember(row, self.offset)
            self.offset += len(raw)
            if spans:
                self.write_report()
        return {i for i, block in enumerate(group) if any(start < i*STEP + len(block.pcm)/RATE
                and end > i*STEP for start, end, _ in spans)}


class Speech:
    def __init__(self, path):
        from faster_whisper import WhisperModel
        workers = 2 if (os.cpu_count() or 1) >= 4 else 1
        bundled = PACKAGE / "models" / "whisper-base"
        self.model = WhisperModel(os.environ.get("KASARI_WHISPER_MODEL", str(bundled) if bundled.is_dir() else "base"),
                                  device="cpu", compute_type="int8", num_workers=workers,
                                  cpu_threads=min(3, max(1, (os.cpu_count() or 1) // workers)))
        self.lock = threading.Semaphore(workers)
        self.log = SpeechLog(path)

    def analyse(self, station, group, protected):
        with self.lock:
            segments, _ = self.model.transcribe(np.concatenate([b.wave for b in group]),
                                                language="fi", beam_size=1,
                                                condition_on_previous_text=False)
            parts = [p for p in segments if p.text.strip() and p.no_speech_prob < .7]
        ads = self.log.record(station, group, parts, protected)
        intro = next((int(p.start / STEP) for p in parts
                      if NEWS_INTRO.search(p.text) and not NEWS_END.search(p.text) and not PROMO.search(p.text)), None)
        if intro is not None:
            opening = (intro, "uutiset")
        else:
            opening = next(((int(p.start / STEP), "todennäköiset uutiset") for p in parts
                            if (NEWS_CUE.search(p.text) or NEWS_REPORT.search(p.text)) and not PROMO.search(p.text)), None)
        closing = next((min(len(group)-1, max(0, math.ceil(p.end / STEP)-1))
                        for p in parts if NEWS_END.search(p.text)), None)
        return opening, ads, closing


@dataclass
class Block:
    at: float
    pcm: np.ndarray
    kind: str
    wave: np.ndarray


class Programme:
    def __init__(self, news, minimum, station):
        self.station = station
        self.news = news
        self.minimum = minimum
        self.hour = None
        self.bulletin = "uutiset"
        self.ended_hour = None
        self.music_in_news = 0
        self.gaps = 0
        self.music_run = 0
        self.in_song = False

    def label(self, group, ahead):
        intro, ads, closing = None, set(), None
        protected = any(news_window(b.at) or self.hour == news_hour(b.at) for b in group)
        if any(b.kind == "puhe" or (protected and b.kind != "musiikki") for b in group):
            try:
                intro, ads, closing = self.news.analyse(self.station, group, protected)
            except (OSError, ValueError, RuntimeError) as exc:
                # A transcription or text log failure must not restart the stream.
                notice(f"{self.station}: puheanalyysi epäonnistui ({exc}), äänivirta jatkuu.")
            for index in ads:
                group[index].kind = "mainos"
        for i, b in enumerate(group):
            hour = news_hour(b.at)
            opening = intro[1] if intro and i == intro[0] else None
            if (opening and self.ended_hour != hour and i not in ads and news_window(b.at)
                    and self.hour != hour):
                self.bulletin = opening
                self.hour = hour
                self.gaps = self.music_in_news = 0
            if self.hour == hour:
                self.gaps = 0 if b.kind == "puhe" else self.gaps + 1
                self.music_in_news = self.music_in_news + 1 if b.kind == "musiikki" else 0
                if self.music_in_news >= 12 or self.gaps >= 45 or i in ads:
                    self.ended_hour, self.hour = hour, None
            self.music_run = self.music_run + len(b.pcm) / RATE if b.kind == "musiikki" and i not in ads else 0
            future = (group[i:] + ahead)[:self.minimum]
            song = b.kind == "musiikki" and (
                self.music_run >= self.minimum or
                self.music_run + leading_music(future[1:]) >= self.minimum)
            following = group[i+1:] + ahead
            if self.in_song and b.kind in ("muu", "puhe"):
                # Keep brief spoken lyrics or uncertain sounds inside an established song.
                for later in following[:4]:
                    if later.kind not in ("muu", "puhe"):
                        song = later.kind == "musiikki"
                        break
            elif self.in_song and b.kind == "musiikki":
                song = True
            self.in_song = song
            # Carry the original audio, including pauses, stings and short music beds.
            kind = self.bulletin if self.hour == hour else ("musiikki" if song else "muu")
            if i == closing and self.hour == hour:
                self.ended_hour, self.hour = hour, None
            yield b.at, b.pcm, "mainos" if i in ads else kind


def leading_music(items):
    duration = 0
    for item in items:
        if item.kind != "musiikki":
            break
        duration += len(item.pcm) / RATE
    return duration


def playback_delay(args):
    return max(args.puskuri, GROUP + 2 + max(4, args.count - 1) * STEP)


def live_blocks(pipe, closed, capacity=8):
    """Continuously drain one decoder even when local speech analysis is slow."""
    pending = deque(maxlen=capacity)
    changed = threading.Condition()
    finished = False
    errors = []

    def receive():
        nonlocal finished
        sequence = 0
        try:
            while not closed.is_set():
                raw = pipe.read(FRAMES * 4)
                if not raw:
                    break
                with changed:
                    pending.append((sequence, time.monotonic(), raw))
                    changed.notify()
                sequence += 1
        except OSError as exc:
            errors.append(exc)
        finally:
            with changed:
                finished = True
                changed.notify_all()

    threading.Thread(target=receive, daemon=True).start()
    while not closed.is_set():
        with changed:
            changed.wait_for(lambda: pending or finished or closed.is_set(), timeout=1)
            if not pending:
                if finished:
                    if errors:
                        raise errors[0]
                    return
                continue
            item = pending.popleft()
        yield item


class Channel(threading.Thread):
    def __init__(self, name, url, model, news, args, epoch, status):
        super().__init__(daemon=True, name=name)
        self.url, self.model, self.news, self.args = url, model, news, args
        self.epoch = epoch
        self.status = status
        self.ready = {}
        self.recent_audio = {}
        self.delay = playback_delay(args)
        self.buffer_slots = math.ceil(self.delay / STEP) + 20
        self.lock = threading.Lock()
        self.closed = threading.Event()
        self.proc = None
        self.done = False

    def run(self):
        detector = Detector(self.model)
        live = self.url.startswith(("http://", "https://"))
        attempt = 0
        while not self.closed.is_set():
            attempt += 1
            opening = OpeningMonitor() if self.name in ("Kasari", "Nostalgia") else None
            if opening:
                self.status.connection(self.name, attempt, 0, None)
            tracker = Programme(self.news, self.args.count, self.name)
            self.status.observe(self.name, "yhdistetään")
            waiting = []
            try:
                options = ["-rw_timeout", "30000000"] if live else []
                cmd = [audio_tool("ffmpeg"), "-nostdin", "-loglevel", "error", "-re", *options,
                       "-i", self.url, "-vn", "-ac", "2", "-ar", str(RATE), "-f", "s16le", "-"]
                with subprocess.Popen(cmd, stdout=subprocess.PIPE, creationflags=NO_WINDOW) as proc:
                    with self.lock:
                        self.proc = proc
                        if self.closed.is_set():
                            proc.terminate()
                    try:
                        slot = None
                        previous = -1
                        for sequence, captured, raw in live_blocks(proc.stdout, self.closed, self.buffer_slots):
                            now = round((captured - self.epoch) / STEP)
                            skipped = sequence - previous - 1
                            if skipped:
                                notice(f"{self.name}: analyysi jäi jälkeen, ohitettiin {skipped} s ääntä.")
                                if opening:
                                    opening.history = np.empty(0, dtype=np.float32)
                                    opening.frames += skipped * FRAMES * 1000 // RATE
                            previous = sequence
                            # Preserve the audio timeline across stalls the playout buffer can cover.
                            if slot is None or skipped or (now - slot) * STEP >= self.delay:
                                waiting.clear()
                                tracker = Programme(self.news, self.args.count, self.name)
                                slot = now
                                run = 0
                            pcm = np.frombuffer(raw, "<i2").reshape(-1, 2)
                            kind, wave = detector.classify(pcm, self.args.kynnys,
                                                           not self.args.ei_tunnareita)
                            if opening:
                                opening.feed(wave)
                                self.status.connection(self.name, attempt, opening.frames / 1000, opening.last_match)
                            run = run + len(pcm) / RATE if kind == "musiikki" else 0
                            label = LABELS[kind]
                            if kind == "musiikki" and run < self.args.count:
                                label = f"musiikkiehdokas ({run:g}/{self.args.count} s)"
                            if opening:
                                music_score, speech_score = detector.last_scores
                                label += f" (M {music_score:.2f}, P {speech_score:.2f})"
                            self.status.observe(self.name, label, fresh=True)
                            if kind == "puhe musiikin päällä":
                                kind = "puhe"
                            at = time.time() - (time.monotonic() - self.epoch - slot * STEP)
                            if news_window(at) or tracker.hour == news_hour(at) or self.name in ("Kasari", "Nostalgia"):
                                with self.lock:
                                    self.recent_audio[slot] = (at, pcm, kind, run)
                                    if len(self.recent_audio) > self.buffer_slots:
                                        del self.recent_audio[min(self.recent_audio)]
                            waiting.append((slot, Block(at, pcm, kind, wave)))
                            slot += 1
                            while waiting:
                                first = waiting[0][1]
                                batch_size = GROUP if news_window(first.at) or first.kind == "puhe" else 1
                                if len(waiting) < batch_size + max(4, self.args.count - 1):
                                    break
                                self.publish(waiting, tracker, batch_size)
                        while waiting and not self.closed.is_set():
                            self.publish(waiting, tracker, GROUP)
                    finally:
                        if proc.poll() is None:
                            proc.terminate()
                        with self.lock:
                            self.proc = None
            except (OSError, RuntimeError, ValueError) as exc:
                notice(f"{self.name}: {exc}")
            self.status.observe(self.name, "yhteys katkesi" if live else "lähetys päättyi")
            if not live or self.closed.wait(2):
                break
        self.done = True

    def publish(self, waiting, tracker, size):
        batch = waiting[:size]
        ahead = [b for _, b in waiting[size:]]
        labels = list(tracker.label([b for _, b in batch], ahead))
        with self.lock:
            for (slot, _), result in zip(batch, labels):
                self.ready[slot] = result
            while len(self.ready) > self.buffer_slots:
                del self.ready[min(self.ready)]
        del waiting[:len(batch)]

    def has_buffered_audio(self):
        with self.lock:
            return bool(self.ready)

    def take(self, slot, locked=False):
        with self.lock:
            for old in [s for s in self.ready if s < slot]:
                del self.ready[old]
            block = self.ready.pop(slot, None)
            raw = self.recent_audio.pop(slot, None)
            if block is None and raw is not None:
                if locked:
                    return raw[0], raw[1], "uutisten ääni"
                if raw[2] == "musiikki" and raw[3] >= self.args.puhe:
                    return raw[0], raw[1], "musiikki"
            return block

    def stop(self):
        self.closed.set()
        with self.lock:
            if self.proc and self.proc.poll() is None:
                self.proc.terminate()


class Selector:
    def __init__(self):
        self.news_hour = None
        self.station = None
        self.song_station = None
        self.gap = 0

    def may_interrupt(self, index, blocks):
        current = blocks[self.song_station] if self.song_station is not None else None
        if not current or current[2] != "musiikki":
            return True
        return self.song_station not in PREFERRED_MUSIC and index in PREFERRED_MUSIC

    def choose(self, blocks):
        if self.station is not None:
            current = blocks[self.station]
            if current and current[2] in (*BULLETINS, "uutisten ääni") and news_hour(current[0]) == self.news_hour:
                self.gap = 0
                return self.station
            if current is None:
                self.gap += 1
                if self.gap >= 4:
                    # Lost audio before the end. Allow another recognised feed.
                    self.station = self.news_hour = None
            else:
                self.station = None

        # Look at every station before choosing music, even Kasari's.
        for kind in BULLETINS:
            for index, block in enumerate(blocks):
                if (block and block[2] == kind and news_hour(block[0]) != self.news_hour
                        and self.may_interrupt(index, blocks)):
                    self.song_station = None
                    self.station, self.news_hour = index, news_hour(block[0])
                    self.gap = 0
                    return index
        if self.song_station is not None:
            current = blocks[self.song_station]
            if current and current[2] == "musiikki":
                if self.song_station not in PREFERRED_MUSIC:
                    for i, block in enumerate(blocks):
                        if i in PREFERRED_MUSIC and block and block[2] == "musiikki":
                            self.song_station = i
                            break
                return self.song_station
            self.song_station = None

        for i, block in enumerate(blocks):
            if block and block[2] == "musiikki":
                self.song_station = i
                return i
        return None


class BufferedBulletin:
    """Hold one recognised bulletin when another channel's song has priority."""
    def __init__(self):
        self.station = None
        self.audio = deque()
        self.recording = False
        self.playing = False

    def route(self, blocks, selector):
        if self.station is None and selector.station is None:
            for kind in BULLETINS:
                for i, b in enumerate(blocks):
                    if (b and b[2] == kind and news_hour(b[0]) != selector.news_hour
                            and not selector.may_interrupt(i, blocks)):
                        self.station, self.recording = i, True
                        break
                if self.recording:
                    break
        if self.recording:
            b = blocks[self.station]
            if (b and b[2] in (*BULLETINS, "uutisten ääni") and
                    (not self.audio or news_hour(b[0]) == news_hour(self.audio[0][0]))):
                self.audio.append(b)
            else:
                self.recording = False
        if self.audio and (self.playing or selector.may_interrupt(self.station, blocks)):
            self.playing = True
            station = self.station
            b = self.audio.popleft()
            selector.song_station = None
            selector.news_hour = news_hour(b[0])
            if not self.audio and not self.recording:
                self.station, self.playing = None, False
            return station, b
        if not self.audio and not self.recording:
            self.station, self.playing = None, False
        station = selector.choose(blocks)
        if selector.station is not None and self.station is not None:
            self.audio.clear()
            self.station, self.recording = None, False
        return station, blocks[station] if station is not None else None


class Country:
    """Random instrumental in 4/4: alternating bass, acoustic picking and slide."""
    def __init__(self):
        self.tail = np.empty((0, 2), dtype="<i2")
        self.bar = 0

    def measure(self):
        if self.bar % 16 == 0:
            self.key = random.choice([48, 50, 53, 55])
            self.beat = 60 / random.uniform(68, 80)
            self.progression = random.choice([(0, 5, 7, 0), (0, 0, 5, 7), (0, 7, 5, 0)])
        root = self.key + self.progression[(self.bar // 2) % 4]
        beat = round(RATE * self.beat)
        mix = np.zeros((beat * 4, 2))
        def note(start, midi, strength, decay, pan, slide=False):
            start = int(start * beat)
            t = np.arange(len(mix) - start) / RATE
            freq = 440 * 2 ** ((midi - 69) / 12)
            phase = 2 * np.pi * freq * (t - (0.0018 * (1 - np.exp(-t * 18)) if slide else 0))
            amp = np.exp(-decay*t) * np.minimum(t*110, 1)
            sound = strength * amp * (np.sin(phase) + .32*np.sin(2*phase) + .14*np.sin(3*phase))
            mix[start:, 0] += sound * (1-pan)
            mix[start:, 1] += sound * pan
        for beat_no in range(4):
            if beat_no % 2 == 0:
                note(beat_no, root - 12 + (7 if beat_no else 0), .32, 3, .5)
            for j, interval in enumerate([0, 4, 7]):
                note(beat_no + .5 + j*.025, root + interval, .095, 4, .35)
        for pos in random.choice([(0, 1.5, 3), (.5, 2, 3.5), (0, 2.5)]):
            note(pos, root + random.choice([7, 12, 16, 19]), .15, 2.8, .65, True)
        mix[-480:] *= np.linspace(1, 0, 480)[:, None]
        self.bar += 1
        return (mix * 32767).astype("<i2")

    def next(self):
        if len(self.tail) < FRAMES:
            self.tail = np.concatenate((self.tail, self.measure()))
        block, self.tail = self.tail[:FRAMES], self.tail[FRAMES:]
        return block


class RadioWarmup(threading.Thread):
    def __init__(self, args, status):
        super().__init__(daemon=True)
        self.args = args
        self.status = status
        self.channels = []
        self.error = None
        self.cancelled = False
        self.lock = threading.Lock()

    def run(self):
        try:
            if any(audio_tool(x) is None for x in ("ffmpeg", "ffplay")):
                raise RuntimeError("Asenna ffmpeg ja ffplay hakupolkuun.")
            model = get_model()
            news = Speech(self.args.loki)
            with self.lock:
                if self.cancelled:
                    return
                self.epoch = time.monotonic()
                for name, option, _ in STATIONS:
                    ch = Channel(name, getattr(self.args, option), model, news,
                                 self.args, self.epoch, self.status)
                    self.channels.append(ch)
                    ch.start()
        except Exception as exc:
            self.error = exc

    def stop(self):
        with self.lock:
            self.cancelled = True
            for channel in self.channels:
                channel.stop()


def wait_for_permission(warmup):
    errors = []
    def ask():
        try:
            obtain_approval()
        except Exception as exc:
            errors.append(exc)

    approval = threading.Thread(target=ask, daemon=True)
    approval.start()
    if warmup:
        warmup.start()
    while approval.is_alive():
        approval.join(.2)
        if warmup and warmup.error:
            raise RuntimeError(str(warmup.error))
    if errors:
        raise ValueError(str(errors[0]) or "Hyväksyntä keskeytyi.")


def play(args, status, warmup):
    epoch, channels = warmup.epoch, warmup.channels
    player = subprocess.Popen([audio_tool("ffplay"), "-nodisp", "-autoexit", "-loglevel", "error",
                               "-probesize", "32", "-analyzeduration", "1",
                               "-f", "s16le", "-sample_rate", str(RATE),
                               "-ch_layout", "stereo", "-i", "-"], stdin=subprocess.PIPE, creationflags=NO_WINDOW)
    country, select, bulletin = Country(), Selector(), BufferedBulletin()
    status.playing("puskuroidaan")
    delay = playback_delay(args)
    slot = max(0, int((time.monotonic() - epoch - delay) / STEP))
    started = False
    try:
        print(f"Puskuroidaan kanavat ({delay:g} s). Lopeta painamalla Ctrl+C.", flush=True)
        while True:
            # Keep two seconds queued at the device to absorb scheduling jitter.
            target = epoch + delay + slot * STEP + (0 if started else 2 * STEP)
            if status.closed.wait(max(0, target - time.monotonic())):
                break
            blocks = [ch.take(slot, i == select.station or (bulletin.recording and i == bulletin.station)) for i, ch in enumerate(channels)]
            if all(ch.done and not ch.ready for ch in channels) and not any(blocks) and not bulletin.audio:
                break
            if not started and not any(blocks) and any(ch.has_buffered_audio() for ch in channels):
                slot += 1
                continue
            started = True
            station, selected = bulletin.route(blocks, select)
            if station is None:
                pcm, name = country.next(), "Kantri"
            else:
                _, pcm, kind = selected
                name = f"{channels[station].name} – {kind}"
            player.stdin.write(pcm.tobytes())
            at = next((b[0] for b in blocks if b), time.time() - delay)
            if news_window(at) and select.news_hour != news_hour(at):
                name += " | Uutiset=etsitään"
            status.playing(name)
            slot += 1
    finally:
        for ch in channels:
            ch.stop()
        if status.closed.is_set() and player.poll() is None:
            player.terminate()
        try:
            player.stdin.close()
        except BrokenPipeError:
            pass
        try:
            player.wait(timeout=5)
        except subprocess.TimeoutExpired:
            player.kill()
            player.wait()


if __name__ == "__main__":
    p = argparse.ArgumentParser(allow_abbrev=False, description="Viiden kanavan musiikki ja yhdet ensisijaiset tasatuntiuutiset.")
    for name, option, url in STATIONS:
        p.add_argument("--" + option, default=url, help=f"{name}: äänivirta tai tiedosto")
    p.add_argument("--puskuri", type=int, default=30, metavar="SEKUNTIA",
                   help="Toistoviive 15–120 s (oletus 30 s)")
    p.add_argument("--kynnys", type=float, default=.35, help="Ääniluokan vähimmäispistemäärä")
    p.add_argument("--musiikki", "--puhe", dest="puhe", type=float, default=5,
                   help="Musiikin vahvistusaika sekunteina (oletus 5)")
    p.add_argument("--loki", type=Path, default=Path(__file__).with_name("puheloki.txt"),
                   help="Paikallisen litterointilokin tiedosto")
    p.add_argument("--ei-tunnareita", action="store_true", help="Ohita erillinen tunnarisuodatin")
    p.add_argument("--nayta-loki", action="store_true", help="Tulosta litterointiloki ja lopeta")
    p.add_argument("--rights", action="store_true", help="Pyydä Gmail-hyväksyntä ennen käyttöä")
    args = p.parse_args()
    if not (0 < args.puhe <= 60 and 0 < args.kynnys <= 1):
        p.error("Vahvistusaika on 0–60 sekuntia ja kynnys 0–1, molemmat yli nollan.")
    if not 15 <= args.puskuri <= 120:
        p.error("--puskuri on 15–120 sekuntia.")
    args.count = max(1, math.ceil(args.puhe / STEP))
    status = Status()
    warmup = None if args.nayta_loki else RadioWarmup(args, status)
    try:
        if args.rights:
            wait_for_permission(warmup)
        UI_OPEN.set()
        if warmup:
            if not args.rights:
                warmup.start()
            warmup.join()
            if warmup.error:
                raise RuntimeError(str(warmup.error))
        if args.nayta_loki:
            path, legacy, _ = log_paths(args.loki)
            with locked_log(path):
                import_old_log(path, legacy)
            if not path.is_file():
                p.exit(0, "Puheloki on vielä tyhjä.\n")
            with path.open(encoding="utf-8") as stream:
                for line in stream:
                    if line.endswith("\n"):
                        row = json.loads(line)
                        print(" | ".join(row[k] for k in ("aika", "kanava", "luokka", "teksti")))
            p.exit()
        status.start()
        play(args, status, warmup)
    except KeyboardInterrupt:
        pass
    except (OSError, ImportError, ValueError, RuntimeError) as exc:
        p.exit(1, f"Toisto keskeytyi: {exc}\n")
    finally:
        status.closed.set()
        if status.is_alive():
            status.join()
        if warmup:
            warmup.stop()
