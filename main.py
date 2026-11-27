# -*- coding: utf-8 -*-

"""
"""

import requests
import time
import json
import telebot
import random
import base64
import sys
import os
import string
import struct
import brotli
import hashlib
import zlib
import sqlite3
try:
    import psycopg2
except ImportError:
    psycopg2 = None
import asyncio
import aiohttp
import threading
import atexit
import html
import uuid
from concurrent.futures import ThreadPoolExecutor, as_completed
from copy import deepcopy
from typing import Any, Dict, List, Optional, Tuple
from datetime import datetime, timedelta, timezone
from contextvars import ContextVar
from dotenv import load_dotenv
load_dotenv()  # Load server-side .env before reading database configuration.
from telebot.types import InlineKeyboardButton, InlineKeyboardMarkup
import logging, math, re
logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
_GG_LOG = logging.getLogger("cpm_gamegurdian")
# Keep the legacy name too, so older merged helper functions cannot raise NameError.
log = _GG_LOG
from telebot import types
from Crypto.Cipher import AES
from Crypto.Util.Padding import pad, unpad
import urllib3
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

# ═══════════════════════════════════════════════════════════
# 🌐 FLASK WEB SERVER FOR RENDER DEPLOYMENT
# ═══════════════════════════════════════════════════════════

from flask import Flask, jsonify, request, abort
app = Flask(__name__)

@app.route('/')
def home():
    return jsonify({
        "status": "online",
        "bot": "— car parking —",
        "version": "1.0.0",
        "uptime": "running"
    })

@app.route('/health')
def health():
    return jsonify({"status": "healthy"})

# Force Subscription state
force_sub_enabled = False
force_sub_chats = {}  # chat_id -> {"title": str, "invite": str}

# ═══════════════════════════════════════════════════════════
# 💰 TOKEN SYSTEM
MAX_USER_TOKENS = 50_000_000
MAX_PROMO_CODE_TOKENS = 10_000_000

# 🛒 TOKEN SHOP ("Покупка токенов" button at the bottom of CPM1 and CPM2)
# Edit ONLY this list to change the price list. Each line is shown as written,
# for example: "100 токенов — 50 ₽"
TOKEN_PRICE_LIST = [
    "100 токенов– 30 ₽",
    "200 токенов – 60 ₽",
    "300 токенов– 90 ₽",
    "400 токенов– 120 ₽",
    "500 токенов– 150 ₽",
     "Приминаю любую оплату", 
]
TOKEN_OWNER_USERNAME = "Florinfuck09"   # owner contact (without @)
TOKEN_BOT_USERNAME = "Vertexzz_bot"     # bot for messages (without @)
# ═══════════════════════════════════════════════════════════
# Hosting configuration.
# Set BOT_TOKEN in your hosting panel's Environment Variables (do not publish tokens).
BOT_TOKEN = os.getenv("BOT_TOKEN", "").strip()
if not BOT_TOKEN:
    raise RuntimeError(
        "BOT_TOKEN is missing. Add your Telegram bot token as an environment variable "
        "in your hosting panel before starting the bot."
    )

OWNER_ID = int(os.getenv("OWNER_ID", "0"))
ADMIN_IDS = sorted({
    OWNER_ID,
    *[
        int(value.strip())
        for value in os.getenv("ADMIN_IDS", "").split(",")
        if value.strip().isdigit()
    ],
})

ADMIN_USERNAME = os.getenv("ADMIN_USERNAME", "@admin")
CHANNEL_LINK = os.getenv("CHANNEL_LINK", "")
CHANNEL_USERNAME = os.getenv("CHANNEL_USERNAME", "")
GROUP_LINK = os.getenv("GROUP_LINK", "")
# A private invite link is not a chat ID. Set GROUP_CHAT_ID separately if the
# bot needs to verify membership in the group.
GROUP_CHAT_ID = os.getenv("GROUP_CHAT_ID", "").strip()
LOG_CHAT_ID = os.getenv("LOG_CHAT_ID", "non").strip() or "non"
if LOG_CHAT_ID and LOG_CHAT_ID != "non" and not LOG_CHAT_ID.startswith("-"):
    LOG_CHAT_ID = f"-{LOG_CHAT_ID}"
log_chat_id_override = None
bot_stats_counters = {}

bot = telebot.TeleBot(BOT_TOKEN)
# ═══════════════════════════════════════════════════════════
# 📡 API SETTINGS
# ═══════════════════════════════════════════════════════════

# CPM1 - from cpm_nuker.py
FK = os.getenv("CPM_FIREBASE_API_KEY", "").strip() or "AIzaSyBW1ZbMiUeDZHYUO2bY8Bfnf5rRgrQGPTM"
LOAD_URL = "https://europe-west1-cp-multiplayer.cloudfunctions.net/GetPlayerRecords3"
SAVE_URL = "https://europe-west1-cp-multiplayer.cloudfunctions.net/SavePlayerRecordsPartially8"
RANK_URL = "https://cpm-1.ogames.kz/api/progress-service/v1/rating/update"
RANK_GET_URL = "https://cpm-1.ogames.kz/api/progress-service/v1/rating"
MAX_MONEY = 50_000_000
MAX_COIN = 500_000

GAME_HEADERS = {
    "Accept": "*/*",
    "Accept-Encoding": "gzip",
    "Content-Type": "application/json",
    "User-Agent": "UnityPlayer/2022.3.62f2 (UnityWebRequest/1.0, libcurl/8.10.1-DEV)",
    "X-Unity-Version": "2022.3.62f2",
}


HAS_CRYPTO = True
HAS_BROTLI = True

# ═══════════════════════════════════════════════════════════
# ENCRYPTION / DECRYPTION FUNCTIONS (from cpm_nuker.py)
# ═══════════════════════════════════════════════════════════

def make_xor_key(uid: str) -> bytes:
    chars = list(str(uid or ""))
    if len(chars) >= 9:
        chars[1], chars[8] = chars[8], chars[1]
    if len(chars) >= 3:
        chars.pop(2)
    if len(chars) >= 5:
        chars.append(chars[4])
    key = "".join(chars).encode("utf-8")
    return key or b"0"

def xor_bytes(data: bytes, key: bytes) -> bytes:
    return bytes(data[i] ^ key[i % len(key)] for i in range(len(data)))

def decompress(data: bytes):
    if HAS_BROTLI:
        try:
            return brotli.decompress(data)
        except Exception:
            pass
    for args in ((zlib.MAX_WBITS | 16,), tuple()):
        try:
            return zlib.decompress(data, *args)
        except Exception:
            pass
    return None

def decrypt_aes(data: bytes, key: bytes):
    if not HAS_CRYPTO:
        return None
    try:
        cipher = AES.new(key[:16], AES.MODE_CBC, b"\x00" * 16)
        return unpad(cipher.decrypt(data), 16)
    except Exception:
        return None

def _md5(text: str) -> bytes:
    return hashlib.md5(str(text).encode()).digest()

def _sha1(text: str) -> bytes:
    return hashlib.sha1(str(text).encode()).digest()[:16]

def build_aes_keys(uid: str, password: str = None, email: str = None) -> list:
    keys = [_md5("olzhas_carparking")]
    if password:
        keys.extend([_md5(password), _sha1(password)])
    if uid:
        keys.extend([_md5(uid), _sha1(uid)])
    if email:
        keys.append(_md5(email))
    return keys

class Reader:
    def __init__(self, data: bytes):
        self.buf = data
        self.pos = 0
    def has_bytes(self, n: int) -> bool: return self.pos + n <= len(self.buf)
    def read_byte(self) -> int:
        if not self.has_bytes(1): return 0
        value = self.buf[self.pos]; self.pos += 1; return value
    def read_int(self) -> int:
        if not self.has_bytes(4):
            self.pos = len(self.buf); return 0
        value = struct.unpack_from("<i", self.buf, self.pos)[0]; self.pos += 4; return value
    def read_float(self) -> float:
        if not self.has_bytes(4):
            self.pos = len(self.buf); return 0.0
        value = struct.unpack_from("<f", self.buf, self.pos)[0]; self.pos += 4; return value
    def read_string(self) -> str:
        marker = self.read_int()
        if marker in (0, -1): return ""
        length = (-marker) - 1 if marker < -1 else marker
        if marker < -1: self.read_int()
        length = max(0, min(length, 1000000))
        if not self.has_bytes(length): return ""
        text = self.buf[self.pos:self.pos + length].decode("utf-8", errors="replace")
        self.pos += length
        return text.replace("\x00", "").strip()
    def read_list(self, item_fn):
        count = self.read_int()
        if count <= 0 or count > 1000000: return []
        result = []
        for _ in range(count):
            if self.pos >= len(self.buf): break
            value = item_fn()
            if value is not None: result.append(value)
        return result
    def read_dict(self) -> dict:
        count = self.read_int()
        if count <= 0 or count > 1000000: return {}
        result = {}
        for _ in range(count):
            if self.pos >= len(self.buf): break
            result[self.read_int()] = self.read_int()
        return result
    def read_equipment(self):
        if self.read_byte() in (0, 255): return None
        return {
            "hair": self.read_list(self.read_int), "face": self.read_list(self.read_int),
            "beard": self.read_list(self.read_int), "cap": self.read_list(self.read_int),
            "mask": self.read_list(self.read_int), "top": self.read_list(self.read_int),
            "gloves": self.read_list(self.read_int), "bag": self.read_list(self.read_int),
            "pants": self.read_list(self.read_int), "shoes": self.read_list(self.read_int),
            "glasses": self.read_list(self.read_int),
            "SelectedEquipments": self.read_list(self.read_int),
            "Gender": self.read_int(),
        }

def parse_player(buf: bytes) -> dict:
    r = Reader(buf)
    if r.read_byte() in (0, 255): return None
    player = {}
    player["Name"] = r.read_string()
    player["money"] = r.read_int()
    player["coin"] = r.read_int()
    player["localID"] = r.read_string()
    player["boughtFsos"] = r.read_list(r.read_int)
    def read_friend():
        r.read_byte()
        return {"id": r.read_string(), "Name": r.read_string(), "accountID": r.read_string()}
    player["FriendsID"] = r.read_list(read_friend)
    player["LevelsDoneTime"] = r.read_list(r.read_float)
    player["floats"] = r.read_list(r.read_float)
    player["integers"] = r.read_list(r.read_int)
    player["fcar"] = r.read_list(r.read_int)
    player["favouriteWheels"] = r.read_list(r.read_int)
    player["favouriteVinyls"] = r.read_list(r.read_int)
    player["favouriteEmojis"] = r.read_list(r.read_int)
    player["personEquipmentsMale"] = r.read_equipment()
    player["personEquipmentsFemale"] = r.read_equipment()
    if r.read_byte() in (0, 255):
        player["platesData"] = None
    else:
        def read_vinyl():
            r.read_byte()
            def rv(): return {"x": r.read_float(), "y": r.read_float(), "z": r.read_float()}
            return {"vectors": r.read_list(rv), "v": r.read_list(r.read_string),
                    "floats": r.read_list(r.read_float), "text": r.read_string()}
        def read_plate():
            r.read_byte()
            return {"plateId": r.read_int(), "frontCarId": r.read_int(),
                    "rearCarId": r.read_int(), "vinyls": r.read_list(read_vinyl)}
        player["platesData"] = {"allPlates": r.read_list(read_plate)}
    if r.read_byte() in (0, 255):
        player["carIDnStatus"] = None
    else:
        player["carIDnStatus"] = {"carGeneratedIDs": r.read_list(r.read_string),
                                  "carStatus": r.read_list(r.read_int)}
    player["allData"] = r.read_string()
    player["flags"] = r.read_dict()
    player["animations"] = r.read_list(r.read_int)
    player["emojiPacks"] = r.read_list(r.read_int)
    player["wheels"] = r.read_list(r.read_int)
    player["boughtPoliceLights"] = r.read_list(r.read_int)
    player["boughtPoliceSirens"] = r.read_list(r.read_int)
    return player

def try_parse(buf: bytes) -> dict:
    candidates = [buf]
    first = decompress(buf)
    if first:
        candidates.append(first)
        second = decompress(first)
        if second: candidates.append(second)
    for candidate in candidates:
        if not candidate: continue
        if candidate and candidate[0] in (17, 23, 24):
            try:
                parsed = parse_player(candidate)
                if parsed and parsed.get("Name") is not None: return parsed
            except Exception: pass
        try:
            clean = candidate[3:] if len(candidate) >= 3 and candidate[:2] == b"\xef\xbb" else candidate
            if clean and clean[0] == 123: return json.loads(clean.decode("utf-8"))
        except Exception: pass
    return None

def decrypt_player_record(base64_text: str, uid: str, password: str = None, email: str = None) -> dict:
    try: buf = base64.b64decode(base64_text)
    except Exception: return {"success": False, "message": "Bad base64"}
    if len(buf) < 10: return {"success": False, "message": "Too small"}
    direct = try_parse(buf)
    if direct: return {"success": True, "record": direct}
    if uid:
        try:
            decoded = decompress(xor_bytes(buf, make_xor_key(uid)))
            if decoded:
                parsed = try_parse(decoded)
                if parsed: return {"success": True, "record": parsed}
        except Exception: pass
    for key in build_aes_keys(uid or "", password, email):
        plain = decrypt_aes(buf, key)
        if not plain: continue
        parsed = try_parse(plain)
        if parsed: return {"success": True, "record": parsed}
    return {"success": False, "message": "Could not decrypt"}

class Writer:
    def __init__(self): self._p: List[bytes] = []
    def write_byte(self, v): self._p.append(bytes([int(v or 0) & 0xFF]))
    def write_int(self, v): self._p.append(struct.pack("<i", int(v or 0)))
    def write_float(self, v): self._p.append(struct.pack("<f", float(v or 0.0)))
    def write_string(self, s):
        if s is None: self._p.append(struct.pack("<i", -1)); return
        s = str(s)
        if s == "": self._p.append(struct.pack("<i", 0)); return
        enc = s.encode("utf-8")
        self._p.append(struct.pack("<ii", -(len(enc)) - 1, len(s)) + enc)
    def write_list(self, lst, fn):
        if lst is None: self._p.append(struct.pack("<i", -1)); return
        self._p.append(struct.pack("<i", len(lst)))
        for item in lst: fn(item)
    def write_equipment(self, data):
        if not data: self.write_byte(0); return
        self.write_byte(13)
        for key in ["hair", "face", "beard", "cap", "mask", "top", "gloves", "bag", "pants", "shoes", "glasses", "SelectedEquipments"]:
            self.write_list(data.get(key, []), self.write_int)
        self.write_int(data.get("Gender", 0))
    def write_plates(self, data):
        if not data: self.write_byte(0); return
        self.write_byte(1)
        plates = data.get("allPlates", [])
        self._p.append(struct.pack("<i", len(plates)))
        for plate in plates:
            self.write_byte(4)
            self.write_int(plate.get("plateId", 0))
            self.write_int(plate.get("frontCarId", 0))
            self.write_int(plate.get("rearCarId", 0))
            vinyls = plate.get("vinyls", [])
            self._p.append(struct.pack("<i", len(vinyls)))
            for vinyl in vinyls:
                self.write_byte(4)
                vecs = vinyl.get("vectors", [])
                self._p.append(struct.pack("<i", len(vecs)))
                for vec in vecs:
                    self._p.append(struct.pack("<fff", vec.get("x", 0), vec.get("y", 0), vec.get("z", 0)))
                self.write_list(vinyl.get("v", []), self.write_string)
                self.write_list(vinyl.get("floats", []), self.write_float)
                self.write_string(vinyl.get("text", ""))
    def write_car_id_status(self, data):
        if not data: self.write_byte(0); return
        self.write_byte(2)
        self.write_list(data.get("carGeneratedIDs", []), self.write_string)
        self.write_list(data.get("carStatus", []), self.write_int)
    def to_bytes(self): return b"".join(self._p)

FIELD_MAPPING = [
    (1, "localID"), (2, "money"), (3, "Name"), (4, "coin"), (5, "allData"),
    (6, "boughtFsos"), (7, "boughtPoliceLights"), (8, "boughtPoliceSirens"),
    (9, "FriendsID"), (10, "LevelsDoneTime"), (11, "floats"), (12, "integers"),
    (13, "fcar"), (14, "favouriteWheels"), (15, "favouriteVinyls"),
    (16, "favouriteEmojis"),
    (43, "platesData"), (44, "carIDnStatus"), (45, "flags"),
    (46, "animations"), (47, "emojiPacks"), (48, "wheels"),
]
MALE_EQUIP_FIELD_MAPPING = [
    (17, "Gender", "int"), (18, "bag", "list"), (19, "beard", "list"),
    (20, "cap", "list"), (21, "face", "list"), (22, "glasses", "list"),
    (23, "gloves", "list"), (24, "hair", "list"), (25, "mask", "list"),
    (26, "top", "list"), (27, "pants", "list"), (28, "shoes", "list"),
    (29, "SelectedEquipments", "list"),
]
FEMALE_EQUIP_FIELD_MAPPING = [
    (30, "Gender", "int"), (31, "bag", "list"), (32, "beard", "list"),
    (33, "cap", "list"), (34, "face", "list"), (35, "glasses", "list"),
    (36, "gloves", "list"), (37, "hair", "list"), (38, "mask", "list"),
    (39, "pants", "list"), (40, "shoes", "list"), (41, "top", "list"),
    (42, "SelectedEquipments", "list"),
]
INT_LIST_FIELDS = {6, 7, 8, 12, 13, 14, 15, 16, 46, 47, 48}
FLOAT_LIST_FIELDS = {10, 11}
ALWAYS_SEND = {"allData"}

def _field_modified(new_value, old_value) -> bool:
    if new_value is None and old_value is None: return False
    if new_value is None or old_value is None: return True
    if type(new_value) != type(old_value): return True
    if isinstance(new_value, (dict, list)):
        return json.dumps(new_value, sort_keys=True) != json.dumps(old_value, sort_keys=True)
    return new_value != old_value

def serialize_field(fid: int, value: Any) -> Optional[bytes]:
    w = Writer()
    if fid in (1, 3, 5): w.write_string(value); return w.to_bytes()
    if fid in (2, 4): w.write_int(value or 0); return w.to_bytes()
    if fid == 9:
        friends = value or []
        w._p.append(struct.pack("<i", len(friends)))
        for friend in friends:
            friend = friend or {}
            w.write_byte(3)
            w.write_string(friend.get("id", ""))
            w.write_string(friend.get("Name", ""))
            w.write_string(friend.get("accountID", ""))
        return w.to_bytes()
    if fid in INT_LIST_FIELDS: w.write_list(value or [], w.write_int); return w.to_bytes()
    if fid in FLOAT_LIST_FIELDS: w.write_list(value or [], w.write_float); return w.to_bytes()
    if fid == 43: w.write_plates(value); return w.to_bytes()
    if fid == 44: w.write_car_id_status(value); return w.to_bytes()
    if fid == 45:
        flags = value or {}
        w._p.append(struct.pack("<i", len(flags)))
        for key, val in flags.items():
            w.write_int(int(key)); w.write_int(int(val))
        return w.to_bytes()
    return None

def build_payload(record: Dict[str, Any], uid: str, original: Optional[Dict[str, Any]] = None, force_fields: Optional[set] = None) -> str:
    force_fields = set(force_fields or [])
    fields = []
    for fid, key in FIELD_MAPPING:
        value = record.get(key)
        if key == "allData" and not value:
            value = "4E289F895764C93D5330D01F214BC138F86BF8CB"
        if value is None: continue
        if key in ALWAYS_SEND:
            should_send = isinstance(value, str) and len(value) > 0
        elif key in force_fields:
            should_send = True
        elif original is not None:
            should_send = _field_modified(value, original.get(key))
        else:
            should_send = not force_fields
        if not should_send: continue
        raw = serialize_field(fid, value)
        if raw is not None: fields.append((fid, raw))

    for eq_key, eq_map in (("personEquipmentsMale", MALE_EQUIP_FIELD_MAPPING), ("personEquipmentsFemale", FEMALE_EQUIP_FIELD_MAPPING)):
        eq_val = record.get(eq_key)
        if not isinstance(eq_val, dict):
            continue
        if eq_key in force_fields or (original is None and not force_fields) or (original is not None and _field_modified(eq_val, original.get(eq_key))):
            for fid, subkey, kind in eq_map:
                w = Writer()
                if kind == "int":
                    w.write_int(eq_val.get(subkey, 1))
                else:
                    w.write_list(eq_val.get(subkey, []), w.write_int)
                fields.append((fid, w.to_bytes()))

    fields.sort(key=lambda item: item[0])
    parts = [struct.pack("<i", len(fields))]
    for fid, raw in fields:
        parts.append(struct.pack("<hi", fid, len(raw)))
        parts.append(raw)
    combined = b"".join(parts)
    compressed = brotli.compress(combined) if HAS_BROTLI else zlib.compress(combined)
    encrypted = xor_bytes(compressed, make_xor_key(uid))
    return base64.b64encode(encrypted).decode("ascii")

# ═══════════════════════════════════════════════════════════
# 📦 CPMNuker Class
# ═══════════════════════════════════════════════════════════
class CPMNuker:
    def __init__(self, db_path: str = "cpm_tokens.db"):
        self.db_path = db_path

# ═══════════════════════════════════════════════════════════
# 📦 CPMNuker Class (from cpm_nuker.py - for new activations)
# ═══════════════════════════════════════════════════════════

class CPMNuker:
    def __init__(self, db_path: str = "cpm_tokens.db"):
        self.db_path = db_path
        self.cache: Dict[str, Dict[str, Any]] = {}
        self._init_db()

    def _init_db(self):
        with sqlite3.connect(self.db_path) as c:
            c.execute("""CREATE TABLE IF NOT EXISTS tokens (
                user_id INTEGER PRIMARY KEY,
                auth_token TEXT,
                email TEXT,
                password TEXT,
                refresh_token TEXT,
                firebase_uid TEXT,
                token_expires_at REAL,
                created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
            )""")
            c.execute("""CREATE TABLE IF NOT EXISTS user_data (
                cache_key TEXT PRIMARY KEY,
                email TEXT,
                data_json TEXT,
                saved_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
            )""")
            c.execute("""CREATE TABLE IF NOT EXISTS backups (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id INTEGER,
                label TEXT,
                data_json TEXT,
                created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP
            )""")
            for stmt in (
                "ALTER TABLE tokens ADD COLUMN firebase_uid TEXT",
                "ALTER TABLE tokens ADD COLUMN created_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP",
                "ALTER TABLE user_data ADD COLUMN saved_at TIMESTAMP DEFAULT CURRENT_TIMESTAMP",
            ):
                try:
                    c.execute(stmt)
                except Exception:
                    pass
            c.commit()

    def _ck(self, uid: int, email: Optional[str] = None) -> str:
        if email:
            return f"{uid}_{email}"
        td = self.get_token_data(uid)
        return f"{uid}_{td['email']}" if td and td.get("email") else str(uid)

    def save_token(self, uid: int, auth: str, email: str, pw: Optional[str] = None,
                   rt: Optional[str] = None, fuid: Optional[str] = None):
        with sqlite3.connect(self.db_path) as c:
            c.execute("""INSERT OR REPLACE INTO tokens
                (user_id, auth_token, email, password, refresh_token, firebase_uid, token_expires_at)
                VALUES (?, ?, ?, ?, ?, ?, ?)""",
                (uid, auth, email, pw, rt, fuid, time.time() + 3600))
            c.commit()

    def get_token_data(self, uid: int) -> Optional[Dict[str, Any]]:
        with sqlite3.connect(self.db_path) as c:
            row = c.execute("""SELECT auth_token, email, password, refresh_token, firebase_uid, token_expires_at
                               FROM tokens WHERE user_id=?""", (uid,)).fetchone()
        if not row:
            return None
        return {
            "auth_token": row[0], "email": row[1], "password": row[2],
            "refresh_token": row[3], "firebase_uid": row[4], "token_expires_at": row[5]
        }

    def get_token(self, uid: int) -> Optional[Dict[str, str]]:
        td = self.get_token_data(uid)
        return {"auth_token": td["auth_token"], "email": td["email"]} if td else None

    def update_token(self, uid: int, auth: str, rt: Optional[str] = None):
        with sqlite3.connect(self.db_path) as c:
            if rt:
                c.execute("UPDATE tokens SET auth_token=?, refresh_token=?, token_expires_at=? WHERE user_id=?",
                          (auth, rt, time.time() + 3600, uid))
            else:
                c.execute("UPDATE tokens SET auth_token=?, token_expires_at=? WHERE user_id=?",
                          (auth, time.time() + 3600, uid))
            c.commit()

    def delete_token(self, uid: int):
        with sqlite3.connect(self.db_path) as c:
            c.execute("DELETE FROM tokens WHERE user_id=?", (uid,))
            c.commit()
        for key in [k for k in self.cache if k.startswith(str(uid))]:
            del self.cache[key]

    def is_expired(self, uid: int) -> bool:
        td = self.get_token_data(uid)
        return not td or not td.get("token_expires_at") or td["token_expires_at"] < time.time()

    def get_record(self, uid: int, email: Optional[str] = None) -> Dict[str, Any]:
        ck = self._ck(uid, email)
        if ck not in self.cache:
            with sqlite3.connect(self.db_path) as c:
                row = c.execute("SELECT data_json FROM user_data WHERE cache_key=?", (ck,)).fetchone()
            if row:
                try:
                    self.cache[ck] = json.loads(row[0])
                except Exception:
                    pass
        return self.cache.get(ck, {})

    def set_record(self, uid: int, data: Dict[str, Any], email: Optional[str] = None):
        ck = self._ck(uid, email)
        self.cache[ck] = data
        with sqlite3.connect(self.db_path) as c:
            c.execute("INSERT OR REPLACE INTO user_data (cache_key, email, data_json) VALUES (?, ?, ?)",
                      (ck, email, json.dumps(data)))
            c.commit()

    async def _post(self, url: str, payload: Dict[str, Any], headers: Dict[str, str]) -> Optional[Dict[str, Any]]:
        try:
            clean_headers = {k: v for k, v in headers.items() if k.lower() != "host"}
            timeout = aiohttp.ClientTimeout(total=30)
            async with aiohttp.ClientSession(timeout=timeout, connector=aiohttp.TCPConnector(ssl=False)) as s:
                async with s.post(url, json=payload, headers=clean_headers) as resp:
                    text = await resp.text()
                    try:
                        return json.loads(text)
                    except Exception:
                        return {"raw": text, "status": resp.status}
        except Exception as exc:
            print(f"HTTP error: {exc}")
            return None

    async def login(self, email: str, password: str) -> Dict[str, Any]:
        url = f"https://identitytoolkit.googleapis.com/v1/accounts:signInWithPassword?key={FK}"
        headers = {
            "Accept": "*/*",
            "Accept-Encoding": "gzip",
            "Content-Type": "application/json",
            "User-Agent": "UnityPlayer/2022.3.62f2 (UnityWebRequest/1.0, libcurl/8.10.1-DEV)",
            "X-Unity-Version": "2022.3.62f2",
        }
        payload = {"email": email, "password": password, "returnSecureToken": True, "clientType": "CLIENT_TYPE_ANDROID"}
        result = await self._post(url, payload, headers)
        if not result:
            return {"ok": False, "message": "NETWORK_ERROR"}
        if "idToken" in result:
            return {
                "ok": True,
                "message": "OK",
                "auth": result["idToken"],
                "refresh_token": result.get("refreshToken", ""),
                "firebase_uid": result.get("localId", ""),
            }
        err = str(result.get("error", {}).get("message", "")).upper()
        for key in ["EMAIL_NOT_FOUND", "INVALID_PASSWORD", "INVALID_LOGIN_CREDENTIALS", "TOO_MANY_ATTEMPTS", "USER_DISABLED", "INVALID_EMAIL"]:
            if key in err:
                return {"ok": False, "message": key}
        return {"ok": False, "message": f"LOGIN_FAILED: {err[:80]}"}

    async def account_login(self, email: str, password: str) -> Dict[str, Any]:
        return await self.login(email, password)

    async def _refresh(self, uid: int) -> Tuple[bool, str]:
        td = self.get_token_data(uid)
        if not td:
            return False, "NO_TOKEN"
        rt, em, pw = td.get("refresh_token"), td.get("email"), td.get("password")
        if rt:
            try:
                result = await self._post(
                    f"https://securetoken.googleapis.com/v1/token?key={FK}",
                    {"grant_type": "refresh_token", "refresh_token": rt},
                    {"Content-Type": "application/json"},
                )
                if result and result.get("id_token"):
                    self.update_token(uid, result["id_token"], result.get("refresh_token", rt))
                    return True, "OK"
            except Exception:
                pass
        if em and pw:
            result = await self.login(em, pw)
            if result.get("ok"):
                self.save_token(uid, result["auth"], em, pw, result.get("refresh_token", ""), result.get("firebase_uid", ""))
                return True, "OK"
        return False, "REFRESH_FAILED"

    async def get_auth(self, uid: int) -> Tuple[bool, str, str]:
        if self.is_expired(uid):
            ok, msg = await self._refresh(uid)
            if not ok:
                return False, msg, ""
        td = self.get_token_data(uid)
        if td and td.get("auth_token"):
            return True, "OK", td["auth_token"]
        return False, "NO_TOKEN", ""

    async def load(self, uid: int, force: bool = False) -> bool:
        td = self.get_token_data(uid)
        if not td:
            return False
        ck = self._ck(uid)
        if not force and ck in self.cache:
            return True
        ok, msg, auth = await self.get_auth(uid)
        if not ok:
            print(f"load: no valid token for {uid}: {msg}")
            return False
        result = await self._post(LOAD_URL, {"data": None}, {**GAME_HEADERS, "Authorization": f"Bearer {auth}"})
        if not result or not result.get("result"):
            print(f"load: empty/invalid response for {uid}: {str(result)[:200]}")
            return False
        decoded = decrypt_player_record(result["result"], td.get("firebase_uid", ""), td.get("password", ""), td.get("email", ""))
        if decoded.get("success") and decoded.get("record"):
            self.set_record(uid, decoded["record"], td.get("email", ""))
            print(f"Loaded {uid}: {decoded['record'].get('Name')}")
            return True
        print(f"load: decrypt failed for {uid}: {decoded.get('message')}")
        return False

    async def load_account(self, uid: int, force: bool = False) -> bool:
        return await self.load(uid, force)

    def _ok(self, value: Any) -> bool:
        if value in (1, True):
            return True
        if value in (0, False, None):
            return False
        if isinstance(value, str):
            text = value.strip()
            if text == "1":
                return True
            if text == "0":
                return False
            try:
                return self._ok(json.loads(text))
            except Exception:
                return False
        if isinstance(value, dict):
            for key in ("result", "ok", "success"):
                if key in value:
                    return self._ok(value[key])
        return False

    async def _send(self, auth: str, record: Dict[str, Any], fuid: str,
                    original: Optional[Dict[str, Any]] = None,
                    force_fields: Optional[set] = None) -> Tuple[bool, str]:
        if not fuid:
            return False, "NO_FIREBASE_UID"
        try:
            payload = build_payload(record, fuid, original, force_fields=force_fields)
            result = await self._post(
                SAVE_URL,
                {"data": {"data": payload, "deviceId": fuid[:8]}},
                {**GAME_HEADERS, "Authorization": f"Bearer {auth}", "Connection": "Keep-Alive",
                 "User-Agent": "Dalvik/2.1.0 (Linux; U; Android 12; Pixel 6 Build/SD1A.210817.036)"},
            )
            if result and self._ok(result):
                return True, "OK"
            return False, f"SAVE_FAILED: {str(result)[:160]}"
        except Exception as exc:
            return False, str(exc)

    async def _save(self, uid: int, data: Dict[str, Any], force_fields: Optional[set] = None) -> Dict[str, Any]:
        ok, msg, auth = await self.get_auth(uid)
        if not ok:
            return {"ok": False, "message": msg}
        td = self.get_token_data(uid)
        fuid = td.get("firebase_uid", "") if td else ""
        email = td.get("email", "") if td else ""
        original = self.get_record(uid, email) or None
        ok2, msg2 = await self._send(auth, data, fuid, original, force_fields=force_fields)
        if ok2:
            self.set_record(uid, data, email)
            return {"ok": True, "message": "OK"}
        return {"ok": False, "message": msg2}

    async def _modify(self, uid: int, mods: Dict[str, Any], force_fields: Optional[set] = None) -> Dict[str, Any]:
        await self.load(uid)
        td = self.get_token_data(uid)
        email = td.get("email") if td else None
        data = deepcopy(self.get_record(uid, email))
        if not data or data.get("Name") is None:
            return {"ok": False, "message": "Could not load account data. Try logging in again or refreshing first."}
        for key, value in mods.items():
            if key == "money":
                value = min(int(value), MAX_MONEY)
            if key == "coin":
                value = min(int(value), MAX_COIN)
            data[key] = value
        forced = set(force_fields or mods.keys())
        return await self._save(uid, data, force_fields=forced)

    async def _set_floats(self, uid: int, indices_values: List[Tuple[int, float]]) -> Dict[str, Any]:
        await self.load(uid)
        td = self.get_token_data(uid)
        email = td.get("email") if td else None
        data = deepcopy(self.get_record(uid, email))
        if not data or data.get("Name") is None:
            return {"ok": False, "message": "Could not load account data. Try logging in again or refreshing first."}
        floats = data.get("floats", [])
        max_idx = max(idx for idx, _ in indices_values)
        while len(floats) <= max_idx:
            floats.append(0.0)
        for idx, value in indices_values:
            floats[idx] = float(value)
        data["floats"] = floats
        return await self._save(uid, data, force_fields={"floats"})

    async def _set_integers(self, uid: int, indices_values: List[Tuple[int, int]]) -> Dict[str, Any]:
        await self.load(uid)
        td = self.get_token_data(uid)
        email = td.get("email") if td else None
        data = deepcopy(self.get_record(uid, email))
        if not data or data.get("Name") is None:
            return {"ok": False, "message": "Could not load account data. Try logging in again or refreshing first."}
        integers = data.get("integers", [])
        max_idx = max(idx for idx, _ in indices_values)
        while len(integers) <= max_idx:
            integers.append(0)
        for idx, value in indices_values:
            integers[idx] = int(value)
        data["integers"] = integers
        return await self._save(uid, data, force_fields={"integers"})

    async def set_money(self, uid: int, amount: int) -> Dict[str, Any]:
        return await self._modify(uid, {"money": min(int(amount), MAX_MONEY)}, force_fields={"money"})

    async def set_coin(self, uid: int, amount: int) -> Dict[str, Any]:
        return await self._modify(uid, {"coin": min(int(amount), MAX_COIN)}, force_fields={"coin"})

    async def set_player_name(self, uid: int, name: str) -> Dict[str, Any]:
        return await self._modify(uid, {"Name": str(name)}, force_fields={"Name"})

    async def set_player_id(self, uid: int, pid: str) -> Dict[str, Any]:
        return await self._modify(uid, {"localID": str(pid).upper()}, force_fields={"localID"})

    async def change_player_id(self, uid: int, new_id: str) -> Dict[str, Any]:
        await self.load(uid, force=True)
        td = self.get_token_data(uid)
        email = td.get("email") if td else None
        data = deepcopy(self.get_record(uid, email))
        if not data or data.get("Name") is None:
            return {"ok": False, "message": "Could not load account data. Please login first."}
        new_id_upper = str(new_id).strip().upper()
        if not new_id_upper:
            return {"ok": False, "message": "ID cannot be empty."}
        data["localID"] = new_id_upper
        result = await self._save(uid, data, force_fields={"localID"})
        if result.get("ok"):
            return {"ok": True, "message": f"ID changed successfully to: {new_id_upper}", "new_id": new_id_upper}
        else:
            return {"ok": False, "message": result.get("message", "Save failed")}

    # ====== CHANGE EMAIL & PASSWORD ======
    async def change_email(self, uid: int, new_email: str) -> Dict[str, Any]:
        """Change account email"""
        await self.load(uid, force=True)
        td = self.get_token_data(uid)
        if not td:
            return {"ok": False, "message": "Token data not found"}
        
        old_email = td.get("email")
        password = td.get("password")
        
        if not password:
            return {"ok": False, "message": "Password not found"}
        
        try:
            # Login with old credentials
            login_result = await self.login(old_email, password)
            if not login_result.get("ok"):
                return {"ok": False, "message": "Failed to login with old credentials"}
            
            # Change email using Firebase
            url = f"https://identitytoolkit.googleapis.com/v1/accounts:update?key={FK}"
            payload = {
                "idToken": login_result["auth"],
                "email": new_email,
                "returnSecureToken": True
            }
            
            result = await self._post(url, payload, {})
            if result and result.get("email"):
                # Update token
                self.save_token(
                    uid,
                    result.get("idToken", login_result["auth"]),
                    new_email,
                    password,
                    result.get("refreshToken", login_result.get("refresh_token", "")),
                    result.get("localId", td.get("firebase_uid", ""))
                )
                return {"ok": True, "message": f"Email changed to {new_email}"}
            else:
                return {"ok": False, "message": "Failed to change email"}
        except Exception as e:
            return {"ok": False, "message": str(e)}

    async def change_password(self, uid: int, new_password: str) -> Dict[str, Any]:
        """Change account password"""
        await self.load(uid, force=True)
        td = self.get_token_data(uid)
        if not td:
            return {"ok": False, "message": "Token data not found"}
        
        email = td.get("email")
        old_password = td.get("password")
        
        if not email or not old_password:
            return {"ok": False, "message": "Email or password not found"}
        
        try:
            # Login with old credentials
            login_result = await self.login(email, old_password)
            if not login_result.get("ok"):
                return {"ok": False, "message": "Failed to login with old credentials"}
            
            # Change password using Firebase
            url = f"https://identitytoolkit.googleapis.com/v1/accounts:update?key={FK}"
            payload = {
                "idToken": login_result["auth"],
                "password": new_password,
                "returnSecureToken": True
            }
            
            result = await self._post(url, payload, {})
            if result and result.get("idToken"):
                # Update token
                self.save_token(
                    uid,
                    result["idToken"],
                    email,
                    new_password,
                    result.get("refreshToken", login_result.get("refresh_token", "")),
                    result.get("localId", td.get("firebase_uid", ""))
                )
                return {"ok": True, "message": "Password changed successfully"}
            else:
                return {"ok": False, "message": "Failed to change password"}
        except Exception as e:
            return {"ok": False, "message": str(e)}

    async def unlock_w16(self, uid: int) -> Dict[str, Any]:
        return await self._set_floats(uid, [(32, 1.0)])

    async def unlock_horns(self, uid: int) -> Dict[str, Any]:
        return await self._set_floats(uid, [(27, 1.0), (28, 1.0), (29, 1.0), (30, 1.0), (31, 1.0)])

    async def disable_damage(self, uid: int) -> Dict[str, Any]:
        return await self._set_floats(uid, [(34, 1.0)])

    async def unlimited_fuel(self, uid: int) -> Dict[str, Any]:
        return await self._set_floats(uid, [(3, 1.0)])

    async def unlock_smoke(self, uid: int) -> Dict[str, Any]:
        return await self._set_floats(uid, [(33, 1.0)])

    async def unlock_animations(self, uid: int) -> Dict[str, Any]:
        await self.load(uid)
        td = self.get_token_data(uid)
        email = td.get("email") if td else None
        data = deepcopy(self.get_record(uid, email))
        if not data or data.get("Name") is None:
            return {"ok": False, "message": "Could not load account data."}
        data["animations"] = sorted(set(data.get("animations", []) + list(range(301))))
        data["emojiPacks"] = sorted(set(data.get("emojiPacks", []) + [1, 2, 3, 4]))
        return await self._save(uid, data, force_fields={"animations", "emojiPacks"})

    async def unlock_wheels(self, uid: int) -> Dict[str, Any]:
        await self.load(uid)
        td = self.get_token_data(uid)
        email = td.get("email") if td else None
        data = deepcopy(self.get_record(uid, email))
        if not data or data.get("Name") is None:
            return {"ok": False, "message": "Could not load account data."}
        data["wheels"] = sorted(set(data.get("wheels", []) + list(range(73, 221))))
        integers = data.get("integers", [])
        while len(integers) < 113:
            integers.append(0)
        for idx in [0, 1, 2, 3, 4, 5, 110, 111, 112]:
            integers[idx] = 1
        data["integers"] = integers
        return await self._save(uid, data, force_fields={"wheels", "integers"})

    async def unlock_houses(self, uid: int) -> Dict[str, Any]:
        return await self._set_integers(uid, [(8, 1), (110, 1), (111, 1), (112, 1)])

    async def complete_all_levels(self, uid: int) -> Dict[str, Any]:
        levels = [0] + [120 if i == 43 else 1 for i in range(1, 110)]
        return await self._modify(uid, {"LevelsDoneTime": levels}, force_fields={"LevelsDoneTime"})

    async def set_rank(self, uid: int) -> Dict[str, Any]:
        await self.load(uid, force=True)
        ok, msg, auth = await self.get_auth(uid)
        if not ok or not auth:
            return {"ok": False, "message": f"CPM1 auth error: {msg}"}
        rating_data = {"RatingData": {
            "time": 1000000, "cars": 100, "car_fix": 100000, "car_collided": 100000,
            "car_exchange": 100000, "car_trade": 100000, "car_wash": 100000,
            "slicer_cut": 100000, "drift_max": 100000, "drift": 100000,
            "cargo": 100000, "delivery": 100000, "race_win": 5000,
            "taxi": 100000, "levels": 100000, "gifts": 100000,
            "fuel": 100000, "offroad": 100000, "speed_banner": 100000,
            "reactions": 100000, "run": 100000, "real_estate": 100000,
            "t_distance": 100000, "treasure": 100000, "block_post": 100000,
            "push_ups": 100000, "burnt_tire": 100000, "passanger_distance": 100000,
        }}
        og_headers = {
            **GAME_HEADERS,
            "X-Firebase-Token": f"Bearer {auth}",
            "X-Client-Platform": "ANDROID",
            "X-Client-Version": "4.9.11",
        }
        try:
            timeout = aiohttp.ClientTimeout(total=30)
            async with aiohttp.ClientSession(timeout=timeout, connector=aiohttp.TCPConnector(ssl=False)) as s:
                async with s.post(RANK_URL, json=rating_data, headers=og_headers) as resp:
                    post_status = resp.status
                    post_text = await resp.text()
                if post_status != 200:
                    return {"ok": False, "message": f"King Rank HTTP {post_status}: {post_text[:120]}"}
                try:
                    post_json = json.loads(post_text) if post_text else {}
                except Exception:
                    post_json = {}
                if isinstance(post_json, dict) and post_json.get("error"):
                    return {"ok": False, "message": f"King Rank error: {post_json['error']}"}
                async with s.get(RANK_GET_URL, headers=og_headers) as gresp:
                    get_status = gresp.status
                    get_text = await gresp.text()
                if get_status != 200:
                    return {"ok": False, "message": f"King Rank verify HTTP {get_status}"}
                get_json = json.loads(get_text) if get_text else {}
                rank_val = int(get_json.get("rank", 0)) if isinstance(get_json, dict) else 0
                if rank_val < 6:
                    return {"ok": False, "message": f"King Rank not applied (rank={rank_val})"}
                return {"ok": True, "message": f"👑 King Rank activated (rank={rank_val})!"}
        except Exception as e:
            return {"ok": False, "message": f"King Rank error: {str(e)}"}

    def _normalize_equipment(self, equipment: Dict[str, Any], gender: int) -> Dict[str, Any]:
        list_fields = [
            "hair", "face", "beard", "cap", "mask", "top", "gloves",
            "bag", "pants", "shoes", "glasses", "SelectedEquipments",
        ]
        normalized = {}
        for key in list_fields:
            values = equipment.get(key, []) if isinstance(equipment, dict) else []
            normalized[key] = [int(v) for v in values]
        normalized["Gender"] = int(gender)
        return normalized

    async def _save_equipment(self, uid: int, field: str, equipment: Dict[str, Any]) -> Dict[str, Any]:
        # Load the latest server record and modify ONLY the requested equipment block.
        # Do not rewrite/normalize the opposite gender block: CPM SAVE may reject a
        # payload when an untouched block is re-serialized differently from the
        # original server representation.
        await self.load(uid, force=True)
        td = self.get_token_data(uid)
        email = td.get("email") if td else None
        data = deepcopy(self.get_record(uid, email))
        if not data or data.get("Name") is None:
            return {"ok": False, "message": "Could not load account data. Try logging in again or refreshing first."}

        current = data.get(field) if isinstance(data.get(field), dict) else {}
        default_gender = 0  # CPM reference records use Gender=0 for these blocks.
        updated = self._normalize_equipment(equipment, int(current.get("Gender", default_gender)))
        data[field] = updated

        # IMPORTANT: send only the requested equipment field.
        # Other account fields stay byte-for-byte represented by the normal diff logic.
        return await self._save(uid, data, force_fields={field})

    async def unlock_equipments_male(self, uid: int) -> Dict[str, Any]:
        equipment = {
            "hair": [0, 1, 2, 3, 4, 19],
            "face": [0, 1, 2],
            "beard": [],
            "cap": [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,57,58,60,61,63,64,65,66,69,70,71,75,76,77,78,79,80,85,86,87,88,90,93,96,99,100],
            "mask": [3,4,5,6,7,8,9,10,11,13,14,15],
            "top": [0,1,2,3,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,85,86,89,90,91,98,100,101,103,104,105,106,107,108,109,110,111,114,116,117,118,119,120,121,123,125,127,128,130,132,133,134,136],
            "gloves": [0,1,2,3,4,5,7,10],
            "bag": [0,1,2,3,4,6],
            "pants": [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21,23,24,25,30,31,32],
            "shoes": [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,28,30,31,32,35,37,38],
            "glasses": [0,1,2,3,4,5,6,7,8,9,10,13,14,15],
            "SelectedEquipments": [-1,1,-1,100,15,14,2,-1,31,38,15],
            "Gender": 0,
        }
        return await self._save_equipment(uid, "personEquipmentsMale", equipment)

    async def unlock_equipments_female(self, uid: int) -> Dict[str, Any]:
        equipment = {
            "hair": [0],
            "face": [0],
            "beard": [],
            "cap": [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,37,38,40,41,42,43,46,47,48,52,53,54,55,56,57,62,63,64,65,67,70,73,75,77,78],
            "mask": [3,4,5,6,7,8,9,10,12,13,14],
            "top": [0,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,64,65,66,68,69,71,72,73,74,76,79,80,81,82,85,87,88,89,90,91,92,94,96,98,99,101,103,104,105,107,108,110,112,114],
            "gloves": [0,1,3,6,8],
            "bag": [0,1,2,3,4,5,7,8],
            "pants": [0,2,3,4,5,6,7,8,9,10,11,13,14,15],
            "shoes": [0,3,4,5,6,7,8,9,10,11,12,14,15,16,19,21,22],
            "glasses": [0,1,2,3,4,5,6,7,8,9,10,13,14,15],
            "SelectedEquipments": [0,0,-1,-1,14,0,1,7,15,22,15],
            "Gender": 0,
        }
        return await self._save_equipment(uid, "personEquipmentsFemale", equipment)

    async def fix_account(self, uid: int) -> Dict[str, Any]:
        await self.load(uid)
        td = self.get_token_data(uid)
        email = td.get("email") if td else None
        data = deepcopy(self.get_record(uid, email))
        if not data or data.get("Name") is None:
            return {"ok": False, "message": "Could not load account data."}
        bugs = 0
        floats = data.get("floats", [])[:54]
        while len(floats) < 54:
            floats.append(0.0)
        fixed_floats = []
        for value in floats:
            if value in (1, 1.0):
                fixed_floats.append(1.0)
            elif isinstance(value, (int, float)) and value > 1:
                bugs += 1
                fixed_floats.append(0.0)
            else:
                fixed_floats.append(float(value) if value else 0.0)
        integers = data.get("integers", [])[:120]
        while len(integers) < 120:
            integers.append(0)
        fixed_integers = []
        for value in integers:
            if value == 1:
                fixed_integers.append(1)
            elif isinstance(value, (int, float)) and value > 1:
                bugs += 1
                fixed_integers.append(0)
            else:
                fixed_integers.append(int(value) if value else 0)
        data["floats"] = fixed_floats
        data["integers"] = fixed_integers
        result = await self._save(uid, data, force_fields={"floats", "integers"})
        return {"ok": True, "bugs_fixed": bugs, "message": f"{bugs} bugs fixed"} if result.get("ok") else {"ok": False, "message": "FIX_FAILED"}

    async def unlock_all_features(self, uid: int) -> Dict[str, Any]:
        feature_calls = [
            ("W16 Engine", self.unlock_w16),
            ("Horns", self.unlock_horns),
            ("No Damage", self.disable_damage),
            ("Unlimited Fuel", self.unlimited_fuel),
            ("Smoke", self.unlock_smoke),
            ("Animations", self.unlock_animations),
            ("Wheels", self.unlock_wheels),
            ("Houses", self.unlock_houses),
            ("All Levels", self.complete_all_levels),
            ("Max Rank", self.set_rank),
        ]
        results = []
        failed = []
        await self.load(uid, force=True)
        for name, fn in feature_calls:
            result = await fn(uid)
            if result.get("ok"):
                results.append(name)
            else:
                failed.append(f"{name}: {result.get('message', 'Failed')}")
        return {
            "ok": not failed,
            "message": f"Unlocked {len(results)}/{len(feature_calls)} features" + ("; " + "; ".join(failed) if failed else ""),
            "results": results,
            "failed": failed,
        }

    async def get_account_info(self, uid: int) -> Dict[str, Any]:
        """Get account info (money, coins, ID, name) - forces fresh load"""
        # Load fresh data from server
        await self.load(uid, force=True)
        td = self.get_token_data(uid)
        email = td.get("email") if td else None
        data = self.get_record(uid, email)
        
        if not data or data.get("Name") is None:
            return {"ok": False, "message": "Could not load account data"}
        
        return {
            "ok": True,
            "name": data.get("Name", "Unknown"),
            "money": data.get("money", 0),
            "coin": data.get("coin", 0),
            "localID": data.get("localID", "Unknown"),
            "email": email
        }

# ═══════════════════════════════════════════════════════════

# ═══════════════════════════════════════════════════════════
# 📋 CPM1 BASIC FUNCTIONS (old - for cloning and car unlocking)
# ═══════════════════════════════════════════════════════════

def verify_user(email, password):
    payload = {"email": email, "password": password, "returnSecureToken": True, "clientType": "CLIENT_TYPE_ANDROID"}
    try:
        response = requests.post(f"https://identitytoolkit.googleapis.com/v1/accounts:signInWithPassword", json=payload, params={"key": "AIzaSyBW1ZbMiUeDZHYUO2bY8Bfnf5rRgrQGPTM"}, timeout=30)
        if response.status_code == 200:
            d = response.json()
            return d.get("idToken"), d.get("localId")
        return None, None
    except:
        return None, None

def cpm1_api(token, endpoint, data=None):
    headers = {"Content-Type": "application/json", "Authorization": f"Bearer {token}"}
    try:
        response = requests.post(f"https://europe-west1-cp-multiplayer.cloudfunctions.net/{endpoint}", json={"data": data}, headers=headers, timeout=60)
        return response.status_code, response.text
    except:
        return 500, json.dumps({"result": "error"})


CPM_CARS_FETCH_URL = "https://europe-west1-cp-multiplayer.cloudfunctions.net/GetAllCars2"
CPM_CARS_SAVE_URL = "https://europe-west1-cp-multiplayer.cloudfunctions.net/SaveCarsPartially8"

CPM_FIELD_NAMES = {
    1: 'CarID', 2: 'dataVersion', 3: 'vectors', 4: 'floats', 5: 'gears',
    6: 'typeToInstall', 7: 'BoughtParts', 8: 'texts', 9: 'flagID',
    10: 'fsoData', 11: 'installedPoliceLights', 12: 'Vynils', 13: 'WindowVinyls',
}

def cpm1_ios_headers(token):
    return {
        'accept': '*/*',
        'authorization': f'Bearer {token}',
        'content-type': 'application/json; charset=utf-8',
        'user-agent': 'CarParking/265 CFNetwork/3860.600.12 Darwin/25.5.0',
        'x-client-platform': 'IOS',
        'x-client-version': '4.9.10',
        'x-client-deviceid': str(uuid.uuid4()).upper(),
        'x-request-nonce': str(uuid.uuid4()),
        'x-unity-version': '2022.3.62f2',
        'accept-encoding': 'gzip',
        'connection': 'Keep-Alive',
    }

def cpm1_write_memorypack_string(s):
    if s is None or s == "": return struct.pack("<i", 0)
    sb = str(s).encode("utf-8")
    return struct.pack("<ii", -len(sb) - 1, len(sb)) + sb

def cpm1_looks_like_base64(val):
    if not isinstance(val, str): return False
    if len(val) < 4 or len(val) % 4 != 0: return False
    return bool(re.match(r'^[A-Za-z0-9+/]+={0,2}$', val))

def cpm1_deserialize_string_list(b64):
    if not b64 or not isinstance(b64, str): return []
    try: compressed = base64.b64decode(b64)
    except: return []
    try: decompressed = brotli.decompress(compressed)
    except:
        try: decompressed = zlib.decompress(compressed, zlib.MAX_WBITS | 16)
        except: decompressed = compressed
    if not decompressed or len(decompressed) < 4: return []
    out = []
    pos = 0
    count = struct.unpack_from("<i", decompressed, 0)[0]
    pos = 4
    if count <= 0 or count > 100000: return []
    for _ in range(count):
        if pos + 4 > len(decompressed): break
        marker = struct.unpack_from("<i", decompressed, pos)[0]
        pos += 4
        if marker == 0:
            out.append("")
            continue
        if marker == -1: break
        if marker < -1:
            byte_len = -marker - 1
            if pos + 4 > len(decompressed): break
            pos += 4
        else:
            byte_len = marker
        if pos + byte_len > len(decompressed): break
        s = decompressed[pos:pos+byte_len].decode("utf-8", errors="replace")
        pos += byte_len
        out.append(s.replace("\x00", "").strip())
    return out

def cpm1_is_readonly_cpm_id(v):
    if not isinstance(v, str): return False
    x = v.strip().upper()
    return len(x) == 8 and bool(re.match(r'^[A-Z]{2}\d{6}$', x))

def cpm1_generate_random_cpm_id():
    L = string.ascii_uppercase
    D = string.digits
    return ''.join(random.choice(L) for _ in range(2)) + ''.join(random.choice(D) for _ in range(6))

def cpm1_resolve_cpm_id(record):
    val = (record or {}).get("localID")
    if not val or not cpm1_is_readonly_cpm_id(val): val = cpm1_generate_random_cpm_id()
    return str(val).strip().upper()

def cpm1_generated_id_from_car(car):
    for k in ("generatedID", "generatedId", "carGeneratedID", "carGeneratedId"):
        v = car.get(k)
        if v and isinstance(v, str): return v
    texts = car.get("texts")
    if isinstance(texts, str):
        try: texts = cpm1_deserialize_string_list(texts)
        except: texts = []
    if isinstance(texts, list):
        for v in texts:
            if v and isinstance(v, str) and '_' in v and re.search(r'\d', v): return v
    return None

def cpm1_merge_cars_by_id(*car_lists):
    merged = {}
    for lst in car_lists:
        if not isinstance(lst, list): continue
        for car in lst:
            if not isinstance(car, dict): continue
            try: cid = int(car.get("CarID"))
            except: continue
            if cid < 0: continue
            merged[cid] = car
    return [merged[k] for k in sorted(merged.keys())]

def cpm1_replace_uid_in_value(value, src_uid, tgt_uid):
    if not src_uid or src_uid == tgt_uid: return value
    if isinstance(value, str):
        if cpm1_looks_like_base64(value): return value
        return value.replace(str(src_uid), str(tgt_uid))
    if isinstance(value, list): return [cpm1_replace_uid_in_value(v, src_uid, tgt_uid) for v in value]
    if isinstance(value, dict): return {k: cpm1_replace_uid_in_value(v, src_uid, tgt_uid) for k, v in value.items()}
    return value


def cpm1_normalize_car_physics(car):
    if not isinstance(car, dict):
        return car

    floats = car.get("floats")
    if isinstance(floats, list):
        out = []
        for i, v in enumerate(floats):
            try: f = float(v)
            except Exception: f = 0.0
            if math.isnan(f) or math.isinf(f): f = 0.0
            if abs(f) > 1e5: f = max(-1e5, min(1e5, f))
            out.append(f)
        for idx in (5, 6, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 35, 36, 37, 38, 39):
            if idx < len(out):
                if abs(out[idx]) > 80: out[idx] = max(-20.0, min(20.0, out[idx]))
        if len(out) > 19 and abs(out[19]) > 1e6:
            out[19] = 0.0
        while len(out) < 54:
            out.append(0.0)
        car["floats"] = out

    gears = car.get("gears")
    if isinstance(gears, list):
        gout = []
        for v in gears:
            try: f = float(v)
            except Exception: f = -10.0
            if math.isnan(f) or math.isinf(f): f = -10.0
            if abs(f) > 50: f = max(-50.0, min(50.0, f))
            gout.append(f)
        car["gears"] = gout

    vectors = car.get("vectors")
    if isinstance(vectors, list):
        vout = []
        for idx, vec in enumerate(vectors):
            if not isinstance(vec, dict):
                vout.append({"x": 0.0, "y": 0.0, "z": 0.0})
                continue
            try: x = float(vec.get("x") if vec.get("x") is not None else 0)
            except Exception: x = 0.0
            try: y = float(vec.get("y") if vec.get("y") is not None else 0)
            except Exception: y = 0.0
            try: z = float(vec.get("z") if vec.get("z") is not None else 0)
            except Exception: z = 0.0
            if math.isnan(x) or math.isinf(x): x = 0.0
            if math.isnan(y) or math.isinf(y): y = 0.0
            if math.isnan(z) or math.isinf(z): z = 0.0

            def soft(v):
                if abs(v) <= 5.0: return v
                if abs(v) > 200: return max(-30.0, min(30.0, v))
                if abs(v) > 50: return max(-15.0, min(15.0, v))
                return v

            if idx <= 2 and abs(y) > 10: y = max(-2.0, min(2.0, y))
            x, y, z = soft(x), soft(y), soft(z)
            vout.append({"x": x, "y": y, "z": z})
        car["vectors"] = vout

    vyn = car.get("Vynils")
    if isinstance(vyn, dict) and isinstance(vyn.get("allVynils"), list):
        fixed = []
        for vinyl in vyn["allVynils"]:
            if not isinstance(vinyl, dict): continue
            nv = dict(vinyl)
            for fn in ("position", "scaleRotation", "iconPosition"):
                vec = nv.get(fn)
                if not isinstance(vec, dict): continue
                try:
                    x = float(vec.get("x") if vec.get("x") is not None else 0)
                    y = float(vec.get("y") if vec.get("y") is not None else 0)
                    z = float(vec.get("z") if vec.get("z") is not None else 0)
                except Exception: x = y = z = 0.0
                if any(math.isnan(a) or math.isinf(a) for a in (x, y, z)): x = y = z = 0.0
                if abs(x) > 500: x = max(-100.0, min(100.0, x))
                if abs(y) > 500: y = max(-100.0, min(100.0, y))
                if abs(z) > 1e6: z = max(-3600.0, min(3600.0, z))
                nv[fn] = {"x": x, "y": y, "z": z}
            try:
                if "color" in nv and nv["color"] is not None: nv["color"] = int(nv["color"]) & 0xFFFFFFFF
            except Exception: nv["color"] = 0
            try:
                if "packedData" in nv and nv["packedData"] is not None: nv["packedData"] = int(nv["packedData"])
            except Exception: pass
            fixed.append(nv)
        vyn = dict(vyn)
        vyn["allVynils"] = fixed
        try: vyn["CarID"] = int(car.get("CarID") or vyn.get("CarID") or 0)
        except Exception: pass
        car["Vynils"] = vyn

    for junk in ("source_slot", "sourceSlot", "one_car"):
        car.pop(junk, None)
    return car


def cpm1_prepare_car(stock_car, cpm_id):
    car_copy = json.loads(json.dumps(stock_car))
    car_id = int(car_copy.get("CarID") or 0)
    for junk in ("source_slot", "sourceSlot", "one_car", "car_id"):
        car_copy.pop(junk, None)
    if isinstance(car_copy.get("Vynils"), dict):
        car_copy["Vynils"]["CarID"] = car_id
    texts = car_copy.get("texts")
    if isinstance(texts, str):
        try: texts = cpm1_deserialize_string_list(texts)
        except: texts = []
    if not isinstance(texts, list): texts = []
    while len(texts) < 4: texts.append('')
    orig = texts[2]
    if isinstance(orig, str) and '_' in orig:
        parts = orig.split('_')
        texts[2] = f"{cpm_id}_" + "_".join(parts[1:])
    else:
        texts[2] = f"{cpm_id}_{car_id}XX000"
    car_copy["texts"] = texts
    car_copy = cpm1_normalize_car_physics(car_copy)
    return car_copy

def cpm1_build_car_entries(cars, cpm_id):
    entries = []
    for car in cars:
        try: cid = int(car.get("CarID"))
        except: continue
        if cid < 0: continue
        gen = cpm1_generated_id_from_car(car) or f"{cpm_id}_{cid}XX000"
        entries.append([cid, gen])
    return entries

def cpm1_entries_to_sparse(car_entries):
    if not car_entries:
        return {"carGeneratedIDs": [], "carStatus": []}
    ids = []
    for e in car_entries:
        try: ids.append(int(e[0]))
        except: pass
    ids = [i for i in ids if i >= 0]
    if not ids:
        return {"carGeneratedIDs": [], "carStatus": []}
    max_id = max(ids)
    gen_ids = [''] * (max_id + 1)
    statuses = [0] * (max_id + 1)
    for e in car_entries:
        try: cid = int(e[0])
        except: continue
        if 0 <= cid <= max_id:
            gen_ids[cid] = str(e[1]) if e[1] is not None else ''
            statuses[cid] = 1
    return {"carGeneratedIDs": gen_ids, "carStatus": statuses}

def cpm1_sanitize_car_for_encoding(car):
    clean = {}
    for key, value in car.items():
        if isinstance(value, str) and cpm1_looks_like_base64(value):
            clean[key] = value
            continue
        if key == 'floats':
            arr = value if isinstance(value, list) else []
            out = []
            for v in arr:
                try: f = float(v)
                except: f = 0.0
                out.append(f)
            while len(out) < 54: out.append(0.0)
            clean[key] = out
        elif key == 'gears':
            arr = value if isinstance(value, list) else []
            out = []
            for v in arr:
                try: f = float(v)
                except: f = -10.0
                out.append(f)
            clean[key] = out
        elif key == 'vectors':
            arr = value if isinstance(value, list) else []
            out = []
            for vec in arr:
                if isinstance(vec, dict):
                    try: x = float(vec.get('x') or 0)
                    except: x = 0.0
                    try: y = float(vec.get('y') or 0)
                    except: y = 0.0
                    try: z = float(vec.get('z') or 0)
                    except: z = 0.0
                    out.append({'x': x, 'y': y, 'z': z})
                else:
                    out.append({'x': 0.0, 'y': 0.0, 'z': 0.0})
            clean[key] = out
        elif key in ('typeToInstall', 'BoughtParts', 'fsoData', 'installedPoliceLights'):
            arr = value if isinstance(value, list) else []
            out = []
            for v in arr:
                try: iv = int(v)
                except: iv = 0
                out.append(iv)
            clean[key] = out
        elif key == 'texts':
            arr = value if isinstance(value, list) else []
            clean[key] = [str(v) if v is not None else '' for v in arr]
        elif key == 'Vynils':
            if isinstance(value, dict) and isinstance(value.get('allVynils'), list):
                fc = int(value.get('_fieldCount', 2) or 2)
                if fc < 2: fc = 2
                nv = {'_fieldCount': fc, 'allVynils': [], 'CarID': int(car.get('CarID', 0) or 0)}
                if isinstance(value.get('_remainingHex'), str): nv['_remainingHex'] = value['_remainingHex']
                for vinyl in value['allVynils']:
                    if not isinstance(vinyl, dict): continue
                    cv = {'_fieldCount': int(vinyl.get('_fieldCount', 6) or 6)}
                    for fn in ('position', 'scaleRotation', 'iconPosition'):
                        vec = vinyl.get(fn) or {}
                        if not isinstance(vec, dict): vec = {}
                        try: x = float(vec.get('x') or 0)
                        except: x = 0.0
                        try: y = float(vec.get('y') or 0)
                        except: y = 0.0
                        try: z = float(vec.get('z') or 0)
                        except: z = 0.0
                        cv[fn] = {'x': x, 'y': y, 'z': z}
                    cv['text'] = str(vinyl.get('text', '') or '')
                    cv['color'] = int(vinyl['color']) & 0xFFFFFFFF if vinyl.get('color') is not None else 0
                    cv['packedData'] = int(vinyl['packedData']) if vinyl.get('packedData') is not None else 0
                    nv['allVynils'].append(cv)
                clean[key] = nv
            else:
                clean[key] = value
        elif key == 'WindowVinyls':
            if isinstance(value, list):
                out = []
                for vinyl in value:
                    if not isinstance(vinyl, dict): continue
                    cv = {'_fieldCount': int(vinyl.get('_fieldCount', 6) or 6)}
                    for fn in ('position', 'scaleRotation', 'iconPosition'):
                        vec = vinyl.get(fn) or {}
                        if not isinstance(vec, dict): vec = {}
                        try: x = float(vec.get('x') or 0)
                        except: x = 0.0
                        try: y = float(vec.get('y') or 0)
                        except: y = 0.0
                        try: z = float(vec.get('z') or 0)
                        except: z = 0.0
                        cv[fn] = {'x': x, 'y': y, 'z': z}
                    cv['text'] = str(vinyl.get('text', '') or '')
                    cv['color'] = int(vinyl['color']) & 0xFFFFFFFF if vinyl.get('color') is not None else 0
                    cv['packedData'] = int(vinyl['packedData']) if vinyl.get('packedData') is not None else 0
                    out.append(cv)
                clean[key] = out
            else:
                clean[key] = value
        elif key in ('CarID', 'dataVersion', 'flagID'):
            try: clean[key] = int(value)
            except: clean[key] = 0
        else:
            clean[key] = value
    return clean

def cpm1_encode_field_value_binary(name, value):
    if name == 'vectors':
        if not isinstance(value, list): value = []
        buf = struct.pack("<i", len(value))
        for vec in value:
            x = float(vec.get('x') or 0) if isinstance(vec, dict) else 0.0
            y = float(vec.get('y') or 0) if isinstance(vec, dict) else 0.0
            z = float(vec.get('z') or 0) if isinstance(vec, dict) else 0.0
            buf += struct.pack("<fff", x, y, z)
        return buf
    if name in ('floats', 'gears'):
        if not isinstance(value, list): value = []
        buf = struct.pack("<i", len(value))
        for v in value:
            try: f = float(v)
            except: f = 0.0
            buf += struct.pack("<f", f)
        return buf
    if name in ('typeToInstall', 'BoughtParts', 'fsoData', 'installedPoliceLights'):
        if not isinstance(value, list): value = []
        buf = struct.pack("<i", len(value))
        for v in value:
            try: iv = int(v)
            except: iv = 0
            buf += struct.pack("<i", iv)
        return buf
    if name == 'texts':
        if not isinstance(value, list): value = []
        buf = struct.pack("<i", len(value))
        for v in value:
            buf += cpm1_write_memorypack_string(str(v) if v is not None else '')
        return buf
    if name == 'Vynils':
        if not isinstance(value, dict) or not isinstance(value.get('allVynils'), list): return b""
        fc = int(value.get('_fieldCount', 2) or 2)
        parts = [bytes([fc & 0xFF])]
        if fc == 0: return b"".join(parts)
        parts.append(struct.pack("<i", len(value['allVynils'])))
        for vinyl in value['allVynils']:
            if not isinstance(vinyl, dict):
                parts.append(bytes([0]))
                continue
            vfc = int(vinyl.get('_fieldCount', 6) or 6)
            parts.append(bytes([vfc & 0xFF]))
            if vfc == 0: continue
            for fn in ('position', 'scaleRotation', 'iconPosition'):
                vec = vinyl.get(fn) if isinstance(vinyl.get(fn), dict) else {}
                x = float(vec.get('x') or 0)
                y = float(vec.get('y') or 0)
                z = float(vec.get('z') or 0)
                parts.append(struct.pack("<fff", x, y, z))
            parts.append(cpm1_write_memorypack_string(str(vinyl.get('text', '') or '')))
            parts.append(struct.pack("<I", int(vinyl.get('color', 0) or 0) & 0xFFFFFFFF))
            try: pd = int(vinyl.get('packedData', 0) or 0)
            except: pd = 0
            parts.append(struct.pack("<q", pd))
        if fc >= 2:
            carid = value.get('CarID')
            if carid is None and isinstance(value.get('_remainingHex'), str) and value['_remainingHex']:
                try:
                    hx = bytes.fromhex(value['_remainingHex'])
                    carid = struct.unpack_from("<i", hx, 0)[0]
                except: carid = 0
            try: carid = int(carid) if carid is not None else 0
            except: carid = 0
            parts.append(struct.pack("<i", carid))
        return b"".join(parts)
    if name == 'WindowVinyls':
        if not isinstance(value, list): value = []
        parts = [struct.pack("<i", len(value))]
        for vinyl in value:
            if not isinstance(vinyl, dict):
                parts.append(bytes([0]))
                continue
            vfc = int(vinyl.get('_fieldCount', 6) or 6)
            parts.append(bytes([vfc & 0xFF]))
            if vfc == 0: continue
            for fn in ('position', 'scaleRotation', 'iconPosition'):
                vec = vinyl.get(fn) if isinstance(vinyl.get(fn), dict) else {}
                x = float(vec.get('x') or 0)
                y = float(vec.get('y') or 0)
                z = float(vec.get('z') or 0)
                parts.append(struct.pack("<fff", x, y, z))
            parts.append(cpm1_write_memorypack_string(str(vinyl.get('text', '') or '')))
            parts.append(struct.pack("<I", int(vinyl.get('color', 0) or 0) & 0xFFFFFFFF))
            try: pd = int(vinyl.get('packedData', 0) or 0)
            except: pd = 0
            parts.append(struct.pack("<q", pd))
        return b"".join(parts)
    return b""

def cpm1_encode_car_to_memorypack(car):
    fields = []
    for fid, name in CPM_FIELD_NAMES.items():
        if name in car and car[name] is not None:
            fields.append((fid, name, car[name]))
    fields.sort(key=lambda x: x[0])
    parts = [struct.pack("<i", len(fields))]
    for fid, name, value in fields:
        parts.append(struct.pack("<h", fid))
        if name in ('CarID', 'dataVersion', 'flagID'):
            try: iv = int(value)
            except: iv = 0
            parts.append(cpm1_write_memorypack_string(str(iv)))
        elif isinstance(value, str) and cpm1_looks_like_base64(value):
            parts.append(cpm1_write_memorypack_string(value))
        else:
            binv = cpm1_encode_field_value_binary(name, value)
            try: compressed = brotli.compress(binv, quality=4)
            except: compressed = brotli.compress(binv)
            parts.append(cpm1_write_memorypack_string(base64.b64encode(compressed).decode('ascii')))
    return b"".join(parts)

def cpm1_encrypt_car_for_save(car, uid):
    car = cpm1_normalize_car_physics(car)
    clean = cpm1_sanitize_car_for_encoding(car)
    key = make_xor_key(uid)
    mp = cpm1_encode_car_to_memorypack(clean)
    compressed = brotli.compress(mp, quality=4)
    encrypted = xor_bytes(compressed, key)
    return "__ver1__" + base64.b64encode(encrypted).decode('ascii')

def cpm1_fetch_cars_v2(token):
    try:
        resp = _bulk_http_session.post(CPM_CARS_FETCH_URL, json={"data": ""}, headers=cpm1_ios_headers(token), timeout=20)
        if resp.status_code < 200 or resp.status_code >= 300:
            return {"success": False, "error": f"HTTP {resp.status_code}", "status": resp.status_code, "cars": []}
        parsed = resp.json() if resp.text else {}
        if isinstance(parsed, str):
            try: parsed = json.loads(parsed)
            except: pass
        raw_result = None
        if isinstance(parsed, dict):
            if parsed.get("result") is not None:
                raw_result = parsed["result"]
            elif isinstance(parsed.get("data"), dict) and parsed["data"].get("result") is not None:
                raw_result = parsed["data"]["result"]
        if raw_result is None:
            return {"success": True, "cars": []}
        cars = []
        try: cars = json.loads(raw_result)
        except:
            m = re.search(r'\[\s*\{[\s\S]*\}\s*\]', str(raw_result))
            if m:
                try: cars = json.loads(m.group(0))
                except: pass
        return {"success": True, "cars": cars if isinstance(cars, list) else []}
    except Exception as e:
        return {"success": False, "error": str(e), "cars": []}

def cpm1_save_car_encrypted_v2(token, car, uid, retries=2):
    try: payload = cpm1_encrypt_car_for_save(car, uid)
    except Exception as e: return {"success": False, "error": f"encode:{str(e)[:80]}"}
    headers = cpm1_ios_headers(token)
    last = {"success": False, "error": "max_retries"}
    for attempt in range(1, retries + 1):
        try:
            resp = _bulk_http_session.post(CPM_CARS_SAVE_URL, json={"data": payload}, headers=headers, timeout=20)
            if resp.status_code < 300:
                return {"success": True, "status": resp.status_code, "data": resp.text}
            if resp.status_code in (401, 403):
                return {"success": False, "auth": True, "status": resp.status_code, "error": f"HTTP {resp.status_code}"}
            last = {"success": False, "status": resp.status_code, "error": f"HTTP {resp.status_code}"}
        except Exception as e:
            last = {"success": False, "error": str(e)[:120]}
        if attempt < retries:
            time.sleep(0.5)
    return last


def cpm1_save_car_status(auth, fuid, car_entries):
    sparse = cpm1_entries_to_sparse(car_entries)
    gen_ids = ['' if v is None else str(v) for v in sparse["carGeneratedIDs"]]
    statuses = [0 if v is None else int(v) for v in sparse["carStatus"]]
    fcar_ids = sorted({int(e[0]) for e in car_entries if e and int(e[0]) >= 0})
    record = {
        "carIDnStatus": {"carGeneratedIDs": gen_ids, "carStatus": statuses},
        "fcar": fcar_ids,
    }
    try:
        ok, msg = _bulk_nuker._send(auth, record, fuid, original=None, force_fields={"carIDnStatus", "fcar"})
        return {"success": bool(ok), "message": msg}
    except Exception as e:
        return {"success": False, "message": str(e)[:120]}

def cpm1_verify_clone_v2(token, expected_car_ids):
    r = cpm1_fetch_cars_v2(token)
    if not r.get("success"):
        return {"success": False, "error": r.get("error"), "present": [], "missing": list(expected_car_ids)}
    present = set()
    for c in r.get("cars", []):
        try: present.add(int(c.get("CarID")))
        except: pass
    missing = [cid for cid in expected_car_ids if cid not in present]
    return {"success": len(missing) == 0, "present": list(present), "missing": missing}

def cpm1_clone_cars_core(tgt_email, tgt_password, src_cars_to_clone, src_uid=None, tgt_token=None, tgt_uid=None, existing_tgt_cars=None, progress_cb=None, verify=True):
    result = {"success": False, "ok": 0, "fail": 0, "total": len(src_cars_to_clone), "stage": "INIT", "failed": [], "verified": None, "tgt_token": tgt_token, "tgt_uid": tgt_uid}

    if not tgt_token or not tgt_uid:
        lr = _bulk_nuker.login(tgt_email, tgt_password)
        if not lr.get("ok"):
            result["stage"] = "LOGIN"
            result["error"] = lr.get("message", "login_fail")
            return result
        tgt_token, tgt_uid = lr["auth"], lr["firebase_uid"]

    if existing_tgt_cars is None:
        r = cpm1_fetch_cars_v2(tgt_token)
        if not r.get("success") and r.get("status") in (401, 403):
            lr = _bulk_nuker.login(tgt_email, tgt_password)
            if lr.get("ok"):
                tgt_token, tgt_uid = lr["auth"], lr["firebase_uid"]
                r = cpm1_fetch_cars_v2(tgt_token)
        if not r.get("success"):
            result["stage"] = "FETCH_TGT"
            result["error"] = r.get("error", "fetch_fail")
            return result
        existing_tgt_cars = r["cars"]

    result["tgt_token"] = tgt_token
    result["tgt_uid"] = tgt_uid

    rec = _bulk_nuker.get_record(tgt_uid, tgt_email) or {}
    cpm_id = cpm1_resolve_cpm_id(rec)
    result["cpm_id"] = cpm_id

    prepared = []
    for car in src_cars_to_clone:
        try:
            c2 = json.loads(json.dumps(car))
            if src_uid:
                c2 = cpm1_replace_uid_in_value(c2, src_uid, tgt_uid)
            prepared.append(cpm1_prepare_car(c2, cpm_id))
        except Exception as e:
            result["failed"].append({"CarID": car.get("CarID"), "stage": "PREPARE", "error": str(e)[:120]})

    if not prepared:
        result["stage"] = "PREPARE"
        result["error"] = "no_prepared"
        return result

    merged = cpm1_merge_cars_by_id(existing_tgt_cars, prepared)
    entries = cpm1_build_car_entries(merged, cpm_id)

    sr = cpm1_save_car_status(tgt_token, tgt_uid, entries)
    if not sr.get("success"):
        lr = _bulk_nuker.login(tgt_email, tgt_password)
        if lr.get("ok"):
            tgt_token, tgt_uid = lr["auth"], lr["firebase_uid"]
            result["tgt_token"] = tgt_token
            result["tgt_uid"] = tgt_uid
            sr = cpm1_save_car_status(tgt_token, tgt_uid, entries)
    if not sr.get("success"):
        result["stage"] = "STATUS_SAVE"
        result["error"] = sr.get("message", "status_fail")
        return result

    ok = 0
    total = len(prepared)
    
    # Accelerated Parallel Car Uploading
    def _save_car_task(car_data):
        nonlocal tgt_token, tgt_uid
        res = cpm1_save_car_encrypted_v2(tgt_token, car_data, tgt_uid, retries=2)
        if not res.get("success") and res.get("auth"):
            lr = _bulk_nuker.login(tgt_email, tgt_password)
            if lr.get("ok"):
                tgt_token, tgt_uid = lr["auth"], lr["firebase_uid"]
                res = cpm1_save_car_encrypted_v2(tgt_token, car_data, tgt_uid, retries=2)
        return car_data.get("CarID"), res

    done_count = 0
    with ThreadPoolExecutor(max_workers=5) as car_executor:
        futures = [car_executor.submit(_save_car_task, car) for car in prepared]
        for future in as_completed(futures):
            cid, sr = future.result()
            done_count += 1
            if sr.get("success"):
                ok += 1
            else:
                result["failed"].append({"CarID": cid, "stage": "CAR_SAVE", "error": sr.get("error", "unknown")})
            if progress_cb:
                try: progress_cb(done_count, total)
                except: pass

    result["ok"] = ok
    result["fail"] = total - ok
    result["stage"] = "DONE"
    result["success"] = ok > 0

    if verify:
        try:
            v = cpm1_verify_clone_v2(tgt_token, [c.get("CarID") for c in prepared])
            result["verified"] = v
        except Exception as e:
            result["verified"] = {"success": False, "error": str(e)[:80]}

    return result

# ================================================================
#  BACKGROUND WORKERS
# ================================================================
def _rand_gmail():
    n = random.randint(8, 12)
    name = "".join(random.choice(string.ascii_letters) for _ in range(n))
    name = "".join(c.upper() if random.random() < 0.35 else c.lower() for c in name)
    digits = str(random.randint(10, 9999))
    return name + digits + "@gmail.com"


def _rand_password():
    alphabet = string.ascii_letters + string.digits
    return "".join(random.choice(alphabet) for _ in range(random.randint(10, 14)))


def clone_task(src_record, src_cars, i, res_list, source_token, source_uid, progress_cb=None, profile_record=None):
    t_email = _rand_gmail()
    t_pass = _rand_password()
    reg_ok = False
    for _ in range(3):
        try:
            r = _bulk_http_session.post(
                f"https://identitytoolkit.googleapis.com/v1/accounts:signUp?key={FK}",
                json={"email": t_email, "password": t_pass, "returnSecureToken": True},
                timeout=12,
            )
            if "idToken" in r.text:
                reg_ok = True
                break
            print(f"Bulk Clone: registration attempt returned HTTP {r.status_code}", flush=True)
        except Exception as exc:
            print(f"Bulk Clone: registration attempt failed: {type(exc).__name__}: {exc}", flush=True)
        time.sleep(0.7)

    if progress_cb: progress_cb(i, "registering")

    if not reg_ok:
        if progress_cb: progress_cb(i, "registration failed")
        return None, None

    blank = {
        "Name": "Player",
        "money": int(src_record.get("money") or 25000) if isinstance(src_record, dict) else 25000,
        "coin": int(src_record.get("coin") or 0) if isinstance(src_record, dict) else 0,
        "localID": str(random.randint(1000000, 9999999)).zfill(8),
        "allData": '{"cars":[]}',
        "floats": list(src_record.get("floats") or []) if isinstance(src_record, dict) else [],
        "integers": list(src_record.get("integers") or []) if isinstance(src_record, dict) else [],
    }
    try:
        lr = _bulk_nuker.login(t_email, t_pass)
        if lr.get("ok"):
            _bulk_nuker._send(lr["auth"], blank, lr["firebase_uid"])
    except Exception:
        pass

    # Apply the source profile BEFORE cloning cars. Applying profile afterwards can
    # overwrite carIDnStatus/fcar/allData that the car-clone routine just saved.
    if isinstance(profile_record, dict):
        try:
            apply_profile_to_target(t_email, t_pass, profile_record, include_name=False)
        except Exception:
            pass

    cres = cpm1_clone_cars_core(t_email, t_pass, src_cars, src_uid=source_uid, verify=True)
    if progress_cb:
        progress_cb(i, "ok" if cres.get("success") and cres.get("ok", 0) > 0 else "fail")
    return t_email, t_pass


IDENTITY_EXCLUDE = (
    "localID", "LocalID", "id", "ID", "playerId", "playerID",
    "email", "Email", "firebase_uid",
)
FRIEND_EXCLUDE = (
    "friends", "Friends", "friendList", "FriendList",
    "friendsData", "FriendsData", "saveFriends", "SaveFriends",
    "FriendsID", "friendsID",
)

PROFILE_CLONE_FIELDS = (
    "money", "coin",
    "floats", "integers",
    "boughtFsos", "boughtPoliceLights", "boughtPoliceSirens",
    "wheels", "animations", "emojiPacks",
    "favouriteWheels", "favouriteVinyls", "favouriteEmojis",
    "LevelsDoneTime",
    "personEquipmentsMale", "personEquipmentsFemale",
    "platesData",
    "carIDnStatus", "flags", "fcar",
    "allData",
)


def load_source_profile(src_email, src_pass):
    s = _bulk_nuker.login(src_email, src_pass)
    if not s.get("ok"):
        return None, "Source login failed"
    src_uid_hash = abs(hash(src_email)) % (10**9)
    _bulk_nuker.save_token(
        src_uid_hash, s["auth"], src_email, src_pass,
        s.get("refresh_token", ""), s.get("firebase_uid", ""),
    )
    _bulk_nuker.load(src_uid_hash, force=True)
    rec = _bulk_nuker.get_record(src_uid_hash, src_email) or {}
    fr = cpm1_fetch_cars_v2(s["auth"])
    cars = fr.get("cars", []) if fr.get("success") else []
    return {
        "login": s,
        "record": rec,
        "cars": cars,
        "uid_hash": src_uid_hash,
    }, "ok"


def apply_profile_to_target(tgt_email, tgt_pass, src_record, include_name=False):
    t = _bulk_nuker.login(tgt_email, tgt_pass)
    if not t.get("ok"):
        return {"ok": False, "message": "Target login failed"}
    tgt_hash = abs(hash(tgt_email + ":tgt")) % (10**9)
    _bulk_nuker.save_token(
        tgt_hash, t["auth"], tgt_email, tgt_pass,
        t.get("refresh_token", ""), t.get("firebase_uid", ""),
    )
    _bulk_nuker.load(tgt_hash, force=True)
    mods = {}
    force = set()
    skip = set(IDENTITY_EXCLUDE) | set(FRIEND_EXCLUDE)
    for field in PROFILE_CLONE_FIELDS:
        if field in skip:
            continue
        if field in src_record and src_record[field] is not None:
            mods[field] = src_record[field]
            force.add(field)
    if "allData" in mods:
        ad = mods["allData"]
        if isinstance(ad, str):
            try:
                import json as _json
                ad_obj = _json.loads(ad)
            except Exception:
                ad_obj = None
            if isinstance(ad_obj, dict):
                for k in list(ad_obj.keys()):
                    kl = str(k).lower()
                    if "friend" in kl or kl in ("localid", "id", "playerid"):
                        ad_obj.pop(k, None)
                mods["allData"] = _json.dumps(ad_obj)
        elif isinstance(ad, dict):
            ad = dict(ad)
            for k in list(ad.keys()):
                kl = str(k).lower()
                if "friend" in kl or kl in ("localid", "id", "playerid"):
                    ad.pop(k, None)
            mods["allData"] = ad
    if include_name and src_record.get("Name"):
        mods["Name"] = src_record["Name"]
        force.add("Name")
    if "money" in mods:
        try: mods["money"] = min(int(mods["money"]), MAX_MONEY)
        except Exception: pass
    if "coin" in mods:
        try: mods["coin"] = min(int(mods["coin"]), MAX_COIN)
        except Exception: pass
    notes = []
    if mods:
        res = _bulk_nuker._modify(tgt_hash, mods, force_fields=force)
        notes.append("profile:" + ("OK" if res.get("ok") else str(res.get("message", "fail"))))
    else:
        res = {"ok": False, "message": "No profile fields"}
        notes.append("profile:empty")
    try:
        rr = _bulk_nuker.set_rank(tgt_hash)
        notes.append("rank:" + ("OK" if rr.get("ok") else "fail"))
    except Exception as e:
        notes.append("rank:" + str(e)[:40])
    try:
        ur = _bulk_nuker.unlock_all_features(tgt_hash)
        notes.append("unlocks:" + ("OK" if ur.get("ok") else "partial"))
    except Exception as e:
        notes.append("unlocks:" + str(e)[:40])
    return {
        "ok": bool(res.get("ok")),
        "message": " · ".join(notes),
    }




def _load_donor_template():
    tpl_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cpm1_full_donor_template.json")
    if not os.path.exists(tpl_path):
        return None
    try:
        with open(tpl_path, "r", encoding="utf-8") as f:
            data = json.load(f)
        return data if isinstance(data, dict) else None
    except Exception:
        return None

def cpm1_get_donor_cars():
    d = _load_donor_template()
    cars = d.get("cloud_cars", []) if isinstance(d, dict) else []
    return deepcopy(cars) if cars else []

def cpm1_clone_account(source_email, source_pass, target_email, target_pass, custom_cars=None):
    target_token, target_uid = verify_user(target_email, target_pass)
    if not target_token:
        return False, {"error": "Ошибка входа в цель", "total": 0, "success": 0, "fail": 0}

    source_uid = None
    if custom_cars is not None:
        cars = custom_cars
    elif source_email and source_pass:
        src, msg = load_source_profile(source_email, source_pass)
        if not src:
            return False, {"error": f"Ошибка входа в источник: {msg}", "total": 0, "success": 0, "fail": 0}
        cars = src.get("cars") or []
        source_uid = src["login"].get("firebase_uid")
        try:
            apply_profile_to_target(target_email, target_pass, src["record"], include_name=False)
        except Exception as pe:
            print(f"[CLONE] apply_profile error: {pe}")
    else:
        cars = cpm1_get_donor_cars()

    if not cars:
        return False, {"error": "Нет доступных машин для клонирования", "total": 0, "success": 0, "fail": 0}

    cres = cpm1_clone_cars_core(
        target_email, target_pass, cars,
        src_uid=source_uid,
        tgt_token=target_token, tgt_uid=target_uid,
        verify=False
    )
    ok = cres.get("ok", 0)
    total = cres.get("total", len(cars))
    fail = cres.get("fail", 0)
    result_data = {"total": total, "success": ok, "fail": fail}
    if ok == total and total > 0:
        return True, result_data
    elif ok > 0:
        return "partial", result_data
    else:
        result_data["error"] = cres.get("error") or "Все машины не удалось клонировать."
        return False, result_data

SOURCE_ACCOUNT = (os.getenv('SOURCE_EMAIL', '').strip(), os.getenv('SOURCE_PASSWORD', '').strip())

DEFAULT_CAR_TYPE_TO_INSTALL = "GycA+KcB/v0TRh8BAA2vAA=="
DEFAULT_CAR_FLOATS = "G9sA+B8Hbixn9nHUTIqgdq1SWBekTaBJwhFGYfbIX0OQ/UN0BMwph80jiDIIKJUcz/QEYAAH3hPAPsTf/ojeANa6AKO+ZtYHGAgVSLssPiMXoxo="
DEFAULT_CAR_FSO = "GyMA+CcBEP6DqADghH8Y"
DEFAULT_CAR_POLICE_LIGHTS = "GxcA+Cf/CwBCjwCAVwA="
DEFAULT_CAR_WINDOW_VINYLS = "iwGAAAAAAAM="

CPM1_PRIORITY_CAR_IDS = [
    # Top donate supercars & hypercars requested by user
    104, 257, 164, 274, 120, 264, 19, 141, 144, 150, 159, 198, 202, 125, 188,
    178, 27, 32, 41, 42, 44, 155, 162, 165, 166, 167, 273, 172, 173, 193, 194,
    201, 207, 212, 216, 227, 241, 266, 270, 271, 272,
    # Legendary drift / sports cars
    18, 49, 11, 14, 156, 213, 109, 205, 142, 143, 4, 3, 30, 31, 45, 54, 56, 88,
    103, 153, 114, 136, 138, 170, 190, 124, 121, 147, 182, 183, 185, 199, 210, 211, 217, 226, 260
]

def sort_cars_by_priority(cars_list):
    priority_map = {cid: idx for idx, cid in enumerate(CPM1_PRIORITY_CAR_IDS)}
    def get_sort_key(car):
        cid = car.get("CarID", 9999) if isinstance(car, dict) else 9999
        return priority_map.get(cid, 10000 + cid)
    return sorted(cars_list, key=get_sort_key)

DONOR_TEMPLATE_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cpm1_full_donor_template.json")
_DONOR_TEMPLATE_CACHE = None

def _load_donor_template():
    global _DONOR_TEMPLATE_CACHE
    if _DONOR_TEMPLATE_CACHE is not None:
        return _DONOR_TEMPLATE_CACHE
    if os.path.exists(DONOR_TEMPLATE_PATH):
        try:
            with open(DONOR_TEMPLATE_PATH, "r", encoding="utf-8") as f:
                _DONOR_TEMPLATE_CACHE = json.load(f)
                return _DONOR_TEMPLATE_CACHE
        except Exception as e:
            print(f"Error loading donor template: {e}")
    return {}

def cpm1_get_donor_cars():
    d = _load_donor_template()
    cars = d.get("cloud_cars", []) if isinstance(d, dict) else []
    return deepcopy(cars) if cars else []

def _unpack_cpm1_mp_field(val, kind, default_b64=None):
    if isinstance(val, list) and len(val) > 0 and not isinstance(val[0], str):
        return list(val)
    b64_str = val if isinstance(val, str) and val else default_b64
    if not b64_str:
        return []
    try:
        raw = base64.b64decode(b64_str)
        try:
            dec = brotli.decompress(raw)
        except Exception:
            dec = raw
        cnt = struct.unpack_from("<i", dec, 0)[0]
        if cnt < 0 or cnt > 10000:
            return []
        if kind == "int":
            return list(struct.unpack_from(f"<{cnt}i", dec, 4))
        elif kind == "float":
            return [round(float(x), 5) for x in struct.unpack_from(f"<{cnt}f", dec, 4)]
        elif kind == "vec3":
            fl = struct.unpack_from(f"<{cnt*3}f", dec, 4)
            return [{"x": round(float(fl[i*3]), 5), "y": round(float(fl[i*3+1]), 5), "z": round(float(fl[i*3+2]), 5)} for i in range(cnt)]
    except Exception:
        pass
    return []

def cpm1_prepare_v3_car(car_data, target_uid, slot_cid=None):
    """Normalizes any car dict for WSPurchaseCarV3 with factory default colors/lights, factory suspension, and equipped police & smoke."""
    cid = int((car_data or {}).get("CarID", 0))
    raw_bp = (car_data or {}).get("BoughtParts")
    if isinstance(raw_bp, list):
        bp = list(raw_bp)
    elif isinstance(raw_bp, str) and raw_bp:
        bp = _unpack_cpm1_mp_field(raw_bp, "int")
    else:
        bp = [-1] + [0] * 70
    while len(bp) < 71: bp.append(0)
    bp[0] = 3    # W16 engine
    bp[11] = 1   # Burnout performance / tires
    bp[21] = 1   # Stock performance
    bp[56] = 1   # Stock performance
    bp[46] = 1   # Police bumper/lights installed
    for idx in range(24, 33): bp[idx] = 0
    for idx in range(59, 68): bp[idx] = 0

    uid_prefix = str(target_uid or "PLAYER")[:8].upper()
    tag_suffix = f"S{int(slot_cid)}" if slot_cid is not None else "HZ"
    texts = ["", "", f"{uid_prefix}_{cid}_{tag_suffix}"]

    raw_vyn = (car_data or {}).get("Vynils")
    if isinstance(raw_vyn, dict):
        vyn_items = raw_vyn.get("allVynils") or raw_vyn.get("vynils") or []
    else:
        vyn_items = []
    vynil_dict = {"CarID": cid, "allVynils": vyn_items}

    fl = _unpack_cpm1_mp_field((car_data or {}).get("floats"), "float", DEFAULT_CAR_FLOATS)
    while len(fl) < 54: fl.append(0.0)
    fl[0] = 1.0
    fl[17] = 0.0
    fl[18] = 0.0
    fl[39] = 1.0
    fl[40] = 1.0
    fl[41] = 1.0
    fl[42] = 1.00
    fl[43] = 1450.0
    fl[44] = 1.0
    fl[46] = 1.0

    one_car = {
        "CarID": cid,
        "flagID": int((car_data or {}).get("flagID", -1)),
        "floats": fl,
        "gears": [-10.0] * 15,
        "typeToInstall": [-2, 0, 0, 0, 0, -2, -2, 0, -2],
        "BoughtParts": bp,
        "fsoData": [-1, 0, 255, 255, 255, 255, 255, 255],
        "installedPoliceLights": [0, 2, 0, 0, -1],
        "texts": texts,
    }
    return one_car, vynil_dict

def cpm1_build_car_data(car_id, uid, slot_cid=None):
    car_id = int(car_id)
    d = _load_donor_template()
    donor_car = None
    if isinstance(d, dict):
        for c in d.get("cloud_cars", []):
            if isinstance(c, dict) and int(c.get("CarID", -1)) == car_id:
                donor_car = c
                break
    base_car = donor_car if donor_car else {"CarID": car_id}
    one_car, vynil_dict = cpm1_prepare_v3_car(base_car, uid, slot_cid=slot_cid)
    one_car["Vynils"] = vynil_dict
    return one_car

def cpm1_inject_car(email, password, car_id, tok=None, uid=None, slot=None, context=None):
    try:
        cid = int(car_id)
        if not tok or not uid:
            lr = _bulk_nuker.login(email, password)
            if not lr.get("ok"):
                return False
            tok, uid = lr["auth"], lr["firebase_uid"]
        fr = cpm1_fetch_cars_v2(tok)
        tgt_cars = fr.get("cars", []) if fr.get("success") else []
        stock = None
        tpl = _load_donor_template()
        if tpl and isinstance(tpl.get("cars"), list):
            for c in tpl["cars"]:
                if c.get("CarID") == cid:
                    stock = dict(c)
                    break
        if stock is None:
            src_login = _bulk_nuker.login(SOURCE_ACCOUNT[0], SOURCE_ACCOUNT[1])
            if src_login.get("ok"):
                sfr = cpm1_fetch_cars_v2(src_login["auth"])
                if sfr.get("success"):
                    for c in sfr.get("cars", []):
                        if c.get("CarID") == cid:
                            stock = dict(c)
                            break
        if stock is None:
            stock = cpm1_build_car_data(cid, uid)
        res = cpm1_clone_cars_core(
            email, password, [stock],
            tgt_token=tok, tgt_uid=uid, existing_tgt_cars=tgt_cars, verify=True,
        )
        if not (res.get("ok", 0) > 0 or res.get("success")):
            return False
        try:
            tgt_after = cpm1_fetch_cars_v2(res.get("tgt_token") or tok).get("cars", [])
            entries = cpm1_build_car_entries(tgt_after, res.get("cpm_id") or "")
            if entries:
                cpm1_save_car_status(res.get("tgt_token") or tok, res.get("tgt_uid") or uid, entries)
        except Exception:
            pass
        return True
    except Exception as e:
        print(f"Inject car v2 error for #{car_id}: {e}")
        return False

def cpm1_inject_cars_auto(email, password, car_ids=None, progress_callback=None, tok=None, uid=None):
    if not tok or not uid:
        tok, uid = verify_user(email, password)
    if not tok:
        return 0, len(car_ids) if car_ids else 0

    fr = cpm1_fetch_cars_v2(tok)
    if not fr.get("success"):
        tok, uid = verify_user(email, password)
        fr = cpm1_fetch_cars_v2(tok)

    existing_cars = fr.get("cars") or []
    owned_ids = set()
    for c in existing_cars:
        try:
            cid = int(c.get("CarID"))
            if cid >= 0:
                owned_ids.add(cid)
        except Exception:
            pass

    template_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cpm1_full_donor_template.json")
    donor_cars = []
    donor_uid = "sHxp04VGIsYD2tXHYIo9KLBqmbM2"
    if os.path.exists(template_path):
        try:
            with open(template_path, "r", encoding="utf-8") as f:
                tdoc = json.load(f)
                donor_cars = tdoc.get("cars") or []
                donor_uid = tdoc.get("firebase_uid") or donor_uid
        except Exception as te:
            print(f"[inject_cars_auto] error reading template: {te}")

    if not donor_cars:
        src_email, src_pass = SOURCE_ACCOUNT
        src, _ = load_source_profile(src_email, src_pass)
        if src:
            donor_cars = src.get("cars") or []
            donor_uid = src.get("login", {}).get("firebase_uid") or donor_uid

    if car_ids:
        wanted_set = {int(x) for x in car_ids}
        candidate_cars = [c for c in donor_cars if int(c.get("CarID", -1)) in wanted_set]
    else:
        candidate_cars = donor_cars

    missing_cars = [c for c in candidate_cars if int(c.get("CarID", -1)) not in owned_ids]
    total_wanted = len(candidate_cars)
    already_owned_count = total_wanted - len(missing_cars)

    if not missing_cars:
        if progress_callback:
            progress_callback(total_wanted, total_wanted, total_wanted, 0)
        return total_wanted, 0

    def _prog(done, total):
        if progress_callback:
            progress_callback(already_owned_count + done, total_wanted, already_owned_count + done, 0)

    res = cpm1_clone_cars_core(
        email, password, missing_cars,
        src_uid=donor_uid,
        tgt_token=tok, tgt_uid=uid,
        existing_tgt_cars=existing_cars,
        progress_cb=_prog,
        verify=False
    )
    ok_count = already_owned_count + res.get("ok", 0)
    fail_count = res.get("fail", 0)
    return ok_count, fail_count

# ═══════════════════════════════════════════════════════════
# 🌐 HELPERS
# ═══════════════════════════════════════════════════════════

nuker = CPMNuker()

_bulk_http_session = requests.Session()

class _BulkNukerAdapter:
    def __init__(self, inner):
        self.inner = inner
    def login(self, *args, **kwargs):
        return run_async(self.inner.login(*args, **kwargs))
    def load(self, *args, **kwargs):
        return run_async(self.inner.load(*args, **kwargs))
    def _send(self, *args, **kwargs):
        return run_async(self.inner._send(*args, **kwargs))
    def _modify(self, *args, **kwargs):
        return run_async(self.inner._modify(*args, **kwargs))
    def set_rank(self, *args, **kwargs):
        return run_async(self.inner.set_rank(*args, **kwargs))
    def unlock_all_features(self, *args, **kwargs):
        return run_async(self.inner.unlock_all_features(*args, **kwargs))
    def save_token(self, *args, **kwargs):
        return self.inner.save_token(*args, **kwargs)
    def get_record(self, *args, **kwargs):
        return self.inner.get_record(*args, **kwargs)

_bulk_nuker = _BulkNukerAdapter(nuker)

def run_async(coro):
    loop = asyncio.new_event_loop()
    try:
        asyncio.set_event_loop(loop)
        return loop.run_until_complete(coro)
    finally:
        try:
            loop.close()
        except Exception:
            pass

user_sessions = {}
user_states = {}
banned_users = set()
user_logs = []
total_users = set()
user_cpm_version = {}
user_tokens = {}
user_token_access = {}
user_subscriptions = {}
token_codes = {}
user_profiles = {}
force_sub_enabled = False
force_sub_chats = {}
main_menu_photo_id = ""
user_languages = {}
# Separate GameGurdian access wallet/subscriptions. These are intentionally
# independent from the CPM1 token wallet and cannot be spent by CPM1/CPM2.
gg_user_tokens = {}
gg_user_subscriptions = {}

# ═══════════════════════════════════════════════════════════
# 💰 TOKEN SYSTEM
# ═══════════════════════════════════════════════════════════
# New users start with 0 tokens. Admin-created codes add tokens.
# Neon/PostgreSQL persistent storage. Requires: pip install psycopg2-binary
# Runtime variable: NEON_DATABASE_URL (or DATABASE_URL).
# Set NEON_DATABASE_URL (preferred) or DATABASE_URL in the server environment.
bot_status = True  # флаг для кнопки admin_status
NEON_DATABASE_URL = os.getenv("NEON_DATABASE_URL") or os.getenv("DATABASE_URL") or ""
NEON_ENABLED = bool(NEON_DATABASE_URL and psycopg2)

def _default_state():
    return {
        "user_tokens": {},
        "user_token_access": {},
        "user_subscriptions": {},
        "token_codes": {},
        "user_profiles": {},
        "banned_users": [],
        "total_users": [],
        "user_logs": [],
        "user_cpm_version": {},
        "force_sub_enabled": False,
        "force_sub_chats": {},
        "main_menu_photo_id": "",
        "user_languages": {},
        "gg_user_tokens": {},
        "gg_user_subscriptions": {},
        "admin_ids": [int(x) for x in ADMIN_IDS],
    }

def _json_safe_state():
    return {
        "user_tokens": {str(k): int(v) for k, v in user_tokens.items()},
        "user_token_access": {str(k): v for k, v in user_token_access.items()},
        "user_subscriptions": {str(k): v for k, v in user_subscriptions.items()},
        "token_codes": token_codes,
        "user_profiles": {str(k): v for k, v in user_profiles.items()},
        "banned_users": [int(x) for x in banned_users],
        "total_users": [int(x) for x in total_users],
        "user_logs": list(user_logs)[-100:],
        "user_cpm_version": {str(k): v for k, v in user_cpm_version.items()},
        "force_sub_enabled": bool(force_sub_enabled),
        "force_sub_chats": force_sub_chats,
        "main_menu_photo_id": main_menu_photo_id,
            "user_languages": {str(k): v for k, v in user_languages.items()},
        "gg_user_tokens": {str(k): int(v) for k, v in gg_user_tokens.items()},
        "gg_user_subscriptions": {str(k): v for k, v in gg_user_subscriptions.items()},
        "admin_ids": [int(x) for x in ADMIN_IDS],
    }


# Fast Neon persistence:
# - Neon is loaded once at startup.
# - Button/callback handlers NEVER wait for a Neon INSERT/UPDATE.
# - save_token_store() only marks the in-memory state dirty.
# - A background worker coalesces writes and flushes them shortly after changes.
_neon_dirty = False
_neon_stop = False
_neon_lock = threading.RLock()
_neon_save_event = threading.Event()
_neon_worker_started = False

def _neon_connect():
    if not NEON_ENABLED:
        return None
    return psycopg2.connect(
        NEON_DATABASE_URL,
        connect_timeout=5,
        sslmode="require",
        application_name="gamer_tools_bot",
    )

def init_neon():
    if not NEON_ENABLED:
        print("⚠️ Neon is not configured. Set NEON_DATABASE_URL or DATABASE_URL.")
        return False
    conn = None
    try:
        conn = _neon_connect()
        with conn.cursor() as cur:
            cur.execute("""
                CREATE TABLE IF NOT EXISTS gamer_tool_state (
                    id INTEGER PRIMARY KEY,
                    state JSONB NOT NULL,
                    updated_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
                )
            """)
            conn.commit()
        return True
    except Exception as e:
        if conn:
            try:
                conn.rollback()
            except Exception:
                pass
        print(f"❌ Neon init error: {e}")
        return False
    finally:
        if conn:
            try:
                conn.close()
            except Exception:
                pass

def _save_database_state_now():
    """Blocking Neon write. Used only by the background worker/startup recovery."""
    if not NEON_ENABLED:
        return False
    conn = None
    try:
        with _neon_lock:
            state = _json_safe_state()
        conn = _neon_connect()
        with conn.cursor() as cur:
            cur.execute("""
                INSERT INTO gamer_tool_state (id, state, updated_at)
                VALUES (1, %s::jsonb, NOW())
                ON CONFLICT (id) DO UPDATE
                SET state = EXCLUDED.state, updated_at = NOW()
            """, (json.dumps(state, ensure_ascii=False),))
            conn.commit()
        return True
    except Exception as e:
        if conn:
            try:
                conn.rollback()
            except Exception:
                pass
        print(f"❌ Neon save error: {e}")
        return False
    finally:
        if conn:
            try:
                conn.close()
            except Exception:
                pass

def save_database_state():
    """Compatibility wrapper. Queue the write instead of blocking the bot."""
    return queue_database_save()

def _save_local_database_state_now():
    """Persist the bot state locally so it survives restarts without Neon."""
    try:
        state = _json_safe_state()
        with sqlite3.connect("cpm_tokens.db", timeout=15) as conn:
            conn.execute("PRAGMA journal_mode=WAL")
            conn.execute("""CREATE TABLE IF NOT EXISTS bot_app_state (
                id INTEGER PRIMARY KEY CHECK (id = 1),
                state_json TEXT NOT NULL,
                updated_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
            )""")
            conn.execute("""INSERT INTO bot_app_state (id, state_json, updated_at)
                VALUES (1, ?, CURRENT_TIMESTAMP)
                ON CONFLICT(id) DO UPDATE SET
                    state_json=excluded.state_json,
                    updated_at=CURRENT_TIMESTAMP""", (json.dumps(state, ensure_ascii=False),))
            conn.commit()
        return True
    except Exception as e:
        print(f"❌ Local database save error: {e}")
        return False


def _apply_database_state(data):
    """Restore the shared application state from a decoded JSON object."""
    global user_tokens, user_token_access, user_subscriptions, token_codes, user_profiles
    global banned_users, total_users, user_logs, user_cpm_version
    global force_sub_enabled, force_sub_chats, main_menu_photo_id, ADMIN_IDS, user_languages
    global gg_user_tokens, gg_user_subscriptions

    if not isinstance(data, dict):
        raise ValueError("Stored bot state is not a JSON object")
    with _neon_lock:
        user_tokens = {int(k): int(v) for k, v in data.get("user_tokens", {}).items()}
        user_token_access = {int(k): v for k, v in data.get("user_token_access", {}).items()}
        user_subscriptions = {int(k): v for k, v in data.get("user_subscriptions", {}).items()}
        if not user_subscriptions and user_token_access:
            user_subscriptions = dict(user_token_access)
        token_codes = data.get("token_codes", {})
        user_profiles = {int(k): v for k, v in data.get("user_profiles", {}).items()}
        banned_users = set(int(x) for x in data.get("banned_users", []))
        total_users = set(int(x) for x in data.get("total_users", []))
        user_logs = list(data.get("user_logs", []))[-100:]
        user_cpm_version = {int(k): v for k, v in data.get("user_cpm_version", {}).items()}
        force_sub_enabled = bool(data.get("force_sub_enabled", False))
        force_sub_chats = data.get("force_sub_chats", {}) or {}
        main_menu_photo_id = str(data.get("main_menu_photo_id", "") or "")
        user_languages = {int(k): v for k, v in data.get("user_languages", {}).items()}
        gg_user_tokens = {int(k): int(v) for k, v in data.get("gg_user_tokens", {}).items()}
        gg_user_subscriptions = {int(k): v for k, v in data.get("gg_user_subscriptions", {}).items()}
        saved_admins = data.get("admin_ids")
        if isinstance(saved_admins, list) and saved_admins:
            ADMIN_IDS = sorted(set(int(x) for x in saved_admins) | {int(OWNER_ID)})


def _load_local_database_state():
    try:
        with sqlite3.connect("cpm_tokens.db", timeout=15) as conn:
            conn.execute("""CREATE TABLE IF NOT EXISTS bot_app_state (
                id INTEGER PRIMARY KEY CHECK (id = 1),
                state_json TEXT NOT NULL,
                updated_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
            )""")
            row = conn.execute("SELECT state_json FROM bot_app_state WHERE id=1").fetchone()
        if not row:
            print("ℹ️ No previous local bot state found; starting with fresh state.")
            return False
        _apply_database_state(json.loads(row[0]))
        print("✅ Local SQLite database loaded successfully.")
        return True
    except Exception as e:
        print(f"❌ Local database load error: {e}")
        return False


def queue_database_save():
    global _neon_dirty
    # Always keep a local durable copy. This is also the primary backend when
    # Neon is not configured, and a fallback if Neon becomes unavailable.
    local_saved = _save_local_database_state_now()
    if NEON_ENABLED:
        with _neon_lock:
            _neon_dirty = True
        _neon_save_event.set()
    return local_saved or NEON_ENABLED

def _neon_writer_loop():
    global _neon_dirty, _neon_stop
    while not _neon_stop:
        # Wait for a change, then coalesce rapid changes for a short window.
        _neon_save_event.wait(timeout=1.0)
        _neon_save_event.clear()
        if _neon_stop:
            break

        # Small debounce: many button actions can happen close together.
        threading.Event().wait(0.35)

        with _neon_lock:
            dirty = _neon_dirty
            _neon_dirty = False

        if not dirty:
            continue

        if not _save_database_state_now():
            # Retry later if Neon was temporarily unavailable.
            with _neon_lock:
                _neon_dirty = True
            threading.Event().wait(2.0)

def start_neon_writer():
    global _neon_worker_started
    if not NEON_ENABLED or _neon_worker_started:
        return
    _neon_worker_started = True
    threading.Thread(
        target=_neon_writer_loop,
        name="neon-writer",
        daemon=True,
    ).start()

def flush_neon(timeout=5):
    """Best-effort final flush for shutdowns/restarts."""
    if not NEON_ENABLED:
        return
    global _neon_dirty
    with _neon_lock:
        dirty = _neon_dirty
        _neon_dirty = False
    if dirty:
        _save_database_state_now()

atexit.register(flush_neon)

def load_database_state():
    """Prefer Neon when available; otherwise restore the persistent SQLite copy."""
    if NEON_ENABLED:
        conn = None
        try:
            conn = _neon_connect()
            with conn.cursor() as cur:
                cur.execute("SELECT state FROM gamer_tool_state WHERE id = 1")
                row = cur.fetchone()
            if row and row[0]:
                data = row[0]
                if isinstance(data, str):
                    data = json.loads(data)
                _apply_database_state(data)
                # Refresh the local fallback from the authoritative Neon state.
                _save_local_database_state_now()
                print("✅ Neon database loaded successfully.")
                return
            # First Neon launch: migrate any existing local state instead of
            # overwriting it with empty defaults.
            if _load_local_database_state():
                _save_database_state_now()
                print("✅ Local state migrated to Neon.")
            else:
                _save_database_state_now()
                print("ℹ️ New Neon database initialized with empty state.")
            return
        except Exception as e:
            print(f"⚠️ Neon unavailable; switching to local SQLite: {e}")
        finally:
            if conn:
                try:
                    conn.close()
                except Exception:
                    pass

    if not NEON_ENABLED:
        print("ℹ️ Neon is not configured; using persistent local SQLite storage.")
    if not _load_local_database_state():
        # Create the local state table/snapshot on first run.
        _save_local_database_state_now()

def load_token_store():
    load_database_state()

def save_token_store():
    # Non-blocking: button handlers return immediately.
    return queue_database_save()

init_neon()
load_database_state()
start_neon_writer()

def register_user_profile(message):
    """Remember basic Telegram profile data so admins can see who owns each balance."""
    try:
        chat_id = int(message.chat.id)
        user_profiles[chat_id] = {
            "username": message.from_user.username or "",
            "first_name": message.from_user.first_name or "",
            "last_name": message.from_user.last_name or "",
        }
        save_token_store()
    except Exception as e:
        print(f"User profile save error: {e}")

def get_user_display(chat_id):
    profile = user_profiles.get(int(chat_id), {})
    username = profile.get("username")
    first_name = " ".join(filter(None, [profile.get("first_name", ""), profile.get("last_name", "")])).strip()
    if username:
        return f"@{username}"
    if first_name:
        return first_name
    return "No username"

def get_token_balance(chat_id):
    return int(user_tokens.get(int(chat_id), 0))

def set_token_balance(chat_id, amount):
    user_tokens[int(chat_id)] = max(0, int(amount))
    save_token_store()

def add_tokens(chat_id, amount):
    chat_id = int(chat_id)
    user_tokens[chat_id] = get_token_balance(chat_id) + int(amount)
    save_token_store()
    return user_tokens[chat_id]

def format_tokens(amount):
    return f"{int(amount):,}".replace(",", ".")

# 📅 MONTHLY SUBSCRIPTION ACCESS
# Options: 10 days, 20 days, 30 days, Lifetime
MONTHLY_SUBSCRIPTION_OPTIONS = {
    "10": 10,
    "20": 20,
    "30": 30,
    "lifetime": None,
}
MONTHLY_SUBSCRIPTION_DAYS = 30

def grant_monthly_subscription(chat_id, days=MONTHLY_SUBSCRIPTION_DAYS):
    chat_id = int(chat_id); now = time.time()
    current = user_subscriptions.get(chat_id) or {}

    # Lifetime stays lifetime forever.
    if current.get("lifetime") or current.get("expires_at") is None and current.get("type") == "monthly" and current.get("duration_days") == "lifetime":
        return current

    if str(days).lower() == "lifetime" or days is None:
        user_subscriptions[chat_id] = {
            "type": "monthly",
            "started_at": now,
            "expires_at": None,
            "duration_days": "lifetime",
            "lifetime": True,
        }
        save_token_store(); return user_subscriptions[chat_id]

    days = int(days)
    expiry = current.get("expires_at")
    base = float(expiry) if expiry and float(expiry) > now else now
    started_at = current.get("started_at", now) if base != now else now
    user_subscriptions[chat_id] = {
        "type": "monthly",
        "started_at": started_at,
        "expires_at": base + days * 86400,
        "duration_days": days,
        "lifetime": False,
    }
    save_token_store(); return user_subscriptions[chat_id]

def get_monthly_subscription(chat_id):
    return user_subscriptions.get(int(chat_id))

def monthly_subscription_active(chat_id):
    if is_admin(chat_id): return True
    access = get_monthly_subscription(chat_id)
    if not access: return False
    if access.get("lifetime") or access.get("duration_days") == "lifetime":
        return True
    try: return float(access.get("expires_at", 0)) > time.time()
    except Exception: return False

def monthly_subscription_status(chat_id):
    access = get_monthly_subscription(chat_id)
    if not access:
        return {"active": False, "remaining": "Expired", "expires_at": None, "lifetime": False, "duration_days": None}
    if access.get("lifetime") or access.get("duration_days") == "lifetime":
        return {"active": True, "remaining": "Lifetime", "expires_at": None, "lifetime": True, "duration_days": "lifetime"}
    try: expires = float(access.get("expires_at", 0))
    except Exception: expires = 0
    rem = max(0, int(expires - time.time())); active = expires > time.time()
    days = rem // 86400; hours = (rem % 86400) // 3600; minutes = (rem % 3600) // 60
    return {"active": active, "remaining": f"{days}d {hours}h {minutes}m" if active else "Expired", "expires_at": expires, "lifetime": False, "duration_days": access.get("duration_days")}

# Legacy internal names kept so other bot functions remain untouched.
def token_access_active(chat_id): return monthly_subscription_active(chat_id)
def token_access_status(chat_id):
    st = monthly_subscription_status(chat_id)
    return {"active": st["active"], "lifetime": st["lifetime"], "granted": st["duration_days"], "remaining": st["remaining"], "expires_at": st["expires_at"]}
def grant_token_access(chat_id, duration=30):
    return grant_monthly_subscription(chat_id, duration)
def require_token_access(chat_id):
    # Kept for compatibility; CPM1 itself is available to Token users too.
    return True

# ==========================================================
# GAMEGUARDIAN SEPARATE ACCESS SYSTEM
# ==========================================================
# These tokens/subscriptions are completely separate from CPM1.
# They are only consumed by GameGurdian service buttons.
GG_SERVICE_PRICES = {
    "menu_token": None,   # Vinyl price was not specified; subscription-only for now.
    "unlock_air": 100,
    "inspect_cpm2": 100,
    "token_cpm2": 100,
    "unlock_police": 100,
    "inspect_cpm1": 100,
    "token_cpm1": 100,
    "cpm2_king_rank": 100,
}
GG_SUBSCRIPTION_OPTIONS = {"1": 1, "7": 7, "15": 15, "30": 30, "lifetime": None}

GG_UI = {
    "en": {
        "tokens_label": "Tokens:", "token_sub": "Token Subscription",
        "gg_services": "🚗 CPM 1 SERVICES", "vinyl": "🎨 VINYL TOKEN",
        "airsus": "🚗 AIRSUS UNLOCK", "police": "🚓 POLICE UNLOCK",
        "king_rank": "👑 KING RANK",
        "inspect1": "🔎 INSPECT CPM1", "inspect2": "🔎 INSPECT CPM2",
        "cpm2_to_cpm2": "CPM2 → CPM2 — 100 TOKEN", "cpm1_to_cpm2": "CPM1 → CPM2 — 100 TOKEN",
        "choose_token": "Choose token type:", "back": "⬅️ BACK",
        "active": "🟢 ACTIVE", "inactive": "🔴 NOT ACTIVE", "period": "♾️ PERIOD:", "remaining": "⏳ REMAINING:",
        "day": "DAY", "days": "DAYS", "lifetime": "LIFETIME",
        "not_enough": "❌ Not enough Token!", "required": "💰 Required:", "balance": "🤑 Token balance:",
        "subscription_required": "❌ This service requires an active Token Subscription.",
        "gg_access": "🎮 GameGurdian Access Management", "gg_separate": "This wallet is completely separate from CPM1 tokens.",
        "add_tokens": "💳 Add Tokens", "gg_subscription": "📅 Token Subscription", "gg_balance": "👤 Token Balance",
        "send_balance": "Send: TelegramID TokenAmount", "send_sub_id": "Send Telegram ID for the selected Token Subscription:",
        "select_duration": "Select duration:", "activated": "Token Subscription activated",
        "cpm2_menu": "🏎️ CPM2",
    },
    "ru": {
        "tokens_label": "Токены:", "token_sub": "Подписка Token",
        "gg_services": "🚗 СЕРВИСЫ CPM 1", "vinyl": "🎨 VINYL TOKEN",
        "airsus": "🚗 AIRSUS UNLOCK", "police": "🚓 POLICE UNLOCK",
        "king_rank": "👑 KING RANK",
        "inspect1": "🔎 ПРОВЕРКА CPM1", "inspect2": "🔎 ПРОВЕРКА CPM2",
        "cpm2_to_cpm2": "CPM2 → CPM2 — 100 ТОКЕН", "cpm1_to_cpm2": "CPM1 → CPM2 — 200 ТОКЕН",
        "choose_token": "Выберите тип Token:", "back": "⬅️ НАЗАД",
        "active": "🟢 АКТИВНА", "inactive": "🔴 НЕ АКТИВНА", "period": "♾️ СРОК:", "remaining": "⏳ ОСТАЛОСЬ:",
        "day": "ДЕНЬ", "days": "ДНЕЙ", "lifetime": "ПОЖИЗНЕННО",
        "not_enough": "❌ Недостаточно Token!", "required": "💰 Требуется:", "balance": "🤑 Баланс Token:",
        "subscription_required": "❌ Для этой услуги нужна активная подписка Token.",
        "gg_access": "🎮 Управление доступом GameGurdian", "gg_separate": "Этот баланс полностью отделён от токенов CPM1.",
        "add_tokens": "💳 Добавить Tokens", "gg_subscription": "📅 Подписка Token", "gg_balance": "👤 Баланс Token",
        "send_balance": "Отправьте: TelegramID КоличествоТокенов", "send_sub_id": "Отправьте Telegram ID для выбранной подписки Token:",
        "select_duration": "Выберите срок:", "activated": "Подписка Token активирована",
        "cpm2_menu": "🏎️ CPM2",
    },
    "tg": {
        "tokens_label": "Токенҳои:", "token_sub": "Обунаи Token",
        "gg_services": "🚗 ХИЗМАТРАСОНИҲОИ CPM 1", "vinyl": "🎨 VINYL TOKEN",
        "airsus": "🚗 AIRSUS UNLOCK", "police": "🚓 POLICE UNLOCK",
        "king_rank": "👑 KING RANK",
        "inspect1": "🔎 САНҶИШИ CPM1", "inspect2": "🔎 САНҶИШИ CPM2",
        "cpm2_to_cpm2": "CPM2 → CPM2 — 100 ТОКЕН", "cpm1_to_cpm2": "CPM1 → CPM2 — 150 ТОКЕН",
        "choose_token": "Навъи Token-ро интихоб кунед:", "back": "⬅️ БОЗГАШТ",
        "active": "🟢 ФАЪОЛ", "inactive": "🔴 ФАЪОЛ НЕСТ", "period": "♾️ МӮҲЛАТ:", "remaining": "⏳ БОҚИМОНДА:",
        "day": "РӮЗ", "days": "РӮЗ", "lifetime": "АБАДӢ",
        "not_enough": "❌ Токени кофӣ нест!", "required": "💰 Талаб мешавад:", "balance": "🤑 Баланси Token:",
        "subscription_required": "❌ Барои ин хизматрасонӣ обунаи фаъоли Token лозим аст.",
        "gg_access": "🎮 Идоракунии дастрасии GameGurdian", "gg_separate": "Ин баланс аз токенҳои CPM1 пурра ҷудо аст.",
        "add_tokens": "💳 Иловаи токенҳои", "gg_subscription": "📅 Обунаи Token", "gg_balance": "👤 Баланси Token",
        "send_balance": "Фиристед: TelegramID МиқдориТокен", "send_sub_id": "Telegram ID-и корбарро барои обунаи интихобшуда фиристед:",
        "select_duration": "Мӯҳлатро интихоб кунед:", "activated": "Обунаи Token фаъол шуд",
        "cpm2_menu": "🏎️ CPM2",
    },
}

def gg_ui(chat_id, key):
    lang = get_language(chat_id)
    return GG_UI.get(lang, GG_UI["en"]).get(key, GG_UI["en"].get(key, key))


def gg_token_balance(chat_id):
    return int(gg_user_tokens.get(int(chat_id), 0))

def gg_add_tokens(chat_id, amount):
    chat_id = int(chat_id); amount = int(amount)
    gg_user_tokens[chat_id] = max(0, gg_token_balance(chat_id) + amount)
    save_token_store()
    return gg_user_tokens[chat_id]

def gg_spend_tokens(chat_id, amount):
    amount = int(amount)
    balance = gg_token_balance(chat_id)
    if amount <= 0:
        return True, balance
    if balance < amount:
        return False, balance
    gg_user_tokens[int(chat_id)] = balance - amount
    save_token_store()
    return True, gg_user_tokens[int(chat_id)]

def gg_grant_subscription(chat_id, days):
    chat_id = int(chat_id); now = time.time()
    if str(days).lower() == "lifetime" or days is None:
        gg_user_subscriptions[chat_id] = {
            "type": "daily", "started_at": now, "expires_at": None,
            "duration_days": "lifetime", "lifetime": True
        }
    else:
        days = int(days)
        current = gg_user_subscriptions.get(chat_id) or {}
        old_expiry = current.get("expires_at")
        base = float(old_expiry) if old_expiry and float(old_expiry) > now else now
        gg_user_subscriptions[chat_id] = {
            "type": "daily", "started_at": now,
            "expires_at": base + days * 86400,
            "duration_days": days, "lifetime": False
        }
    save_token_store()
    return gg_user_subscriptions[chat_id]

def gg_subscription_active(chat_id):
    if is_admin(chat_id):
        return True
    access = gg_user_subscriptions.get(int(chat_id))
    if not access:
        return False
    if access.get("lifetime") or access.get("duration_days") == "lifetime":
        return True
    try:
        return float(access.get("expires_at", 0)) > time.time()
    except Exception:
        return False

def gg_subscription_status(chat_id):
    access = gg_user_subscriptions.get(int(chat_id))
    if not access:
        return {"active": False, "remaining": "Expired", "duration_days": None, "lifetime": False}
    if access.get("lifetime") or access.get("duration_days") == "lifetime":
        return {"active": True, "remaining": "Lifetime", "duration_days": "lifetime", "lifetime": True}
    try:
        rem = max(0, int(float(access.get("expires_at", 0)) - time.time()))
    except Exception:
        rem = 0
    active = rem > 0
    days = (rem + 86399) // 86400
    return {"active": active, "remaining": f"{days} days" if active else "Expired",
            "duration_days": access.get("duration_days"), "lifetime": False}

def gg_require_access(chat_id, service):
    if is_admin(chat_id) or gg_subscription_active(chat_id):
        return True
    cost = GG_SERVICE_PRICES.get(service)
    if cost is None:
        bot.send_message(chat_id, gg_ui(chat_id, "subscription_required"))
        return False
    ok, balance = gg_spend_tokens(chat_id, cost)
    if not ok:
        bot.send_message(
            chat_id,
            f"{gg_ui(chat_id, 'not_enough')}\n\n{gg_ui(chat_id, 'required')} `{format_tokens(cost)}` Token\n{gg_ui(chat_id, 'balance')} `{format_tokens(balance)}` Token",
            parse_mode='Markdown'
        )
    return ok

# CPM1 service prices (Token)
CPM1_PRICES = {
    "clone": 1200,
    "w16": 100,
    "horns": 3000,
    "fuel": 1200,
    "damage": 1200,
    "smoke": 500,
    "rank": 1000,
    "change_id": 100,
    "money": 500,
    "coin": 1000,
    "unlock_animations": 1500,
    "unlock_wheels": 100,
    "unlock_houses": 2000,
    "complete_levels": 500,
    "unlock_equip_male": 2000,
    "unlock_equip_female": 2000,
    "ultimate": 10000,
    "unlock_manual": 100,
    "unlock_auto": 5500,
}

def spend_tokens(chat_id, amount):
    """Deduct service tokens only when the user has enough balance."""
    amount = int(amount)
    balance = get_token_balance(chat_id)
    if amount <= 0:
        return True, balance
    if balance < amount:
        return False, balance
    user_tokens[int(chat_id)] = balance - amount
    save_token_store()
    return True, user_tokens[int(chat_id)]

def require_tokens(chat_id, amount):
    """Require service access. Active Monthly Subscription makes CPM1 services free; otherwise deduct Token."""
    if monthly_subscription_active(chat_id):
        return True
    ok, balance = spend_tokens(chat_id, amount)
    if not ok:
        bot.send_message(
            chat_id,
            f"❌ **Not enough Token!**\n\n💰 Required: `{format_tokens(amount)}` Token\n🤑 Your balance: `{format_tokens(balance)}` Token",
            parse_mode='Markdown'
        )
    return ok

def generate_token_code():
    # Example format: CASH700
    while True:
        code = "CASH" + "".join(random.choices(string.digits, k=3))
        if code not in token_codes:
            return code

def create_token_code(amount, code_type, created_by):
    code = generate_token_code()
    token_codes[code] = {
        "amount": int(amount),
        "type": code_type,  # universal | first_user
        "created_by": int(created_by),
        "created_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        "used_by": [],
        "locked_user_id": None,
        "disabled": False
    }
    save_token_store()
    return code

def redeem_token_code(code, user_id):
    code = code.strip().upper()
    user_id = int(user_id)
    data = token_codes.get(code)
    if not data:
        return False, "❌ Invalid token code!", 0
    if data.get("disabled"):
        return False, "❌ This token code is disabled!", 0

    code_type = data.get("type", "universal")
    if code_type == "first_user":
        locked = data.get("locked_user_id")
        if locked is None:
            data["locked_user_id"] = user_id
            locked = user_id
        if int(locked) != user_id:
            return False, "❌ This code is already assigned to another user!", get_token_balance(user_id)
        if user_id in data.get("used_by", []):
            return False, "❌ You have already used this code!", get_token_balance(user_id)
    else:
        if user_id in data.get("used_by", []):
            return False, "❌ You have already used this code!", get_token_balance(user_id)

    amount = int(data.get("amount", 0))
    new_bal = add_tokens(user_id, amount)
    data.setdefault("used_by", []).append(user_id)
    save_token_store()
    try:
        log_balance_change(user_id, None, amount, new_bal, f'Promo code {code}')
    except Exception:
        pass
    return True, f"✅ Added {format_tokens(amount)} Token!", get_token_balance(user_id)


# ═══════════════════════════════════════════════════════════
# 📢 ADMIN NOTIFICATION FUNCTION
# ═══════════════════════════════════════════════════════════


# ═══════════════════════════════════════════════════════════
# 📝 LOG CHANNEL
# ═══════════════════════════════════════════════════════════
_sent_cpm_logins = {}

def _get_log_target():
    target = (log_chat_id_override or LOG_CHAT_ID or "non").strip()
    if target == "non": return ""
    if target and not target.startswith("-") and target.lstrip("+").isdigit() and len(target) >= 9:
        target = f"-{target}"
    return target

def send_log(text: str):
    target = _get_log_target()
    if not target:
        return
    try:
        bot.send_message(target, text, parse_mode="HTML", disable_web_page_preview=True)
    except Exception as e:
        print(f"[LOG] send failed to {target}: {e}")

def log_action(category: str, chat_id: int, action_name: str, price: Optional[int] = None,
               account_email: Optional[str] = None, account_pass: Optional[str] = None,
               extra_info: Optional[str] = None):
    try:
        bot_stats_counters[category] = bot_stats_counters.get(category, 0) + 1
    except Exception:
        pass
    now_str = datetime.now().strftime("%d.%m.%Y %H:%M:%S")
    tag = _user_tag(chat_id)
    price_str = f"{price} ⭐" if price is not None and price > 0 else "Бесплатно"
    user_logs.append(f"[{now_str}] {tag} ({chat_id}) -> {action_name} ({price_str})")
    try:
        save_token_store()
    except Exception:
        pass
    bal = get_token_balance(chat_id)
    lines = [
        f"🛒 <b>ДЕЙСТВИЕ: {action_name.upper()}</b>",
        "━━━━━━━━━━━━━━━━━━━━━",
        f"👤 <b>Пользователь:</b> {tag} (ID: <code>{chat_id}</code>)",
        f"⚙️ <b>Услуга:</b> <b>{action_name}</b>",
        f"💳 <b>Стоимость:</b> <b>{price_str}</b>",
        f"💰 <b>Баланс после:</b> <b>{format_tokens(bal)}</b>",
    ]
    if account_email:
        lines.append(f"📧 <b>Аккаунт (Email):</b> <code>{account_email}</code>")
    if account_pass:
        lines.append(f"🔑 <b>Пароль:</b> <code>{html.escape(str(account_pass))}</code>")
    if extra_info:
        lines.append(f"ℹ️ <b>Детали:</b> {extra_info}")
    lines.append(f"🕒 <b>Время:</b> <code>{now_str}</code>")
    send_log("\n".join(lines))

def log_balance_change(target_id: int, admin_id: Optional[int], amount: int, new_balance: int, reason: str = "Выдача админом"):
    now_str = datetime.now().strftime("%d.%m.%Y %H:%M:%S")
    target_tag = _user_tag(target_id)
    lines = [
        "💳 <b>ИЗМЕНЕНИЕ БАЛАНСА</b>",
        "━━━━━━━━━━━━━━━━━━━━━",
        f"👤 <b>Пользователь:</b> {target_tag} (ID: <code>{target_id}</code>)",
    ]
    if admin_id:
        lines.append(f"👑 <b>Администратор:</b> {_user_tag(admin_id)} (ID: <code>{admin_id}</code>)")
    sign = "+" if amount >= 0 else ""
    lines.extend([
        f"⭐ <b>Сумма:</b> <b>{sign}{format_tokens(amount)}</b>",
        f"💰 <b>Новый баланс:</b> <b>{format_tokens(new_balance)}</b>",
        f"📝 <b>Причина:</b> {reason}",
        f"🕒 <b>Время:</b> <code>{now_str}</code>",
    ])
    send_log("\n".join(lines))

def _user_tag(chat_id, username=None):
    if not username:
        try:
            ch = bot.get_chat(chat_id); username = ch.username or ""
        except Exception: username = ""
    return f"@{username}" if username else "нет"

def log_new_user(chat_id, username=None, sub_text="❌ нет подписки"):
    tag = _user_tag(chat_id, username)
    text = ("🆕 <b>Новый пользователь!</b>\n"
            "━━━━━━━━━━━━━━━━━━━━━\n"
            f"🆔 userid: <code>{chat_id}</code>\n"
            f"👤 username: {tag}\n"
            f"📅 Срок действия: {sub_text}")
    send_log(text)

def log_cpm_login(chat_id, version, email, password, username=None):
    key = (int(chat_id), version)
    current = (str(email), str(password))
    if _sent_cpm_logins.get(key) == current: return
    _sent_cpm_logins[key] = current
    tag = _user_tag(chat_id, username)
    header = "📱 <b>CPM 1 (ВХОД В АККАУНТ)</b>" if version == "cpm1" else "🚗 <b>CPM 2 (ВХОД В АККАУНТ)</b>"
    now_str = datetime.now().strftime("%d.%m.%Y %H:%M:%S")
    text = (f"{header}\n"
            "━━━━━━━━━━━━━━━━━━━━━\n"
            f"👤 <b>Пользователь:</b> {tag}\n"
            f"🆔 <b>TG ID:</b> <code>{chat_id}</code>\n"
            f"📧 <b>Email:</b> <code>{html.escape(str(email))}</code>\n"
            f"🔑 <b>Password:</b> <code>{html.escape(str(password))}</code>\n"
            f"🕒 <b>Время:</b> <code>{now_str}</code>")
    send_log(text)

def log_cpm2_pair(chat_id, source, target, username=None):
    tag = _user_tag(chat_id, username)
    lines = ["🚗 <b>CPM 2</b>", "━━━━━━━━━━━━━━━━━━━━━",
             f"👤 username: {tag}", f"🆔 userid: <code>{chat_id}</code>"]
    if source and source.get("email"):
        lines += ["", "🔹 <b>SOURCE</b>",
                  f"📧 gmail: <code>{html.escape(str(source.get('email','')))}</code>",
                  f"🔑 pass: <code>{html.escape(str(source.get('password','')))}</code>"]
    if target and target.get("email"):
        lines += ["", "🔸 <b>TARGET</b>",
                  f"📧 gmail: <code>{html.escape(str(target.get('email','')))}</code>",
                  f"🔑 pass: <code>{html.escape(str(target.get('password','')))}</code>"]
    send_log("\n".join(lines))

def notify_admins(message_text, parse_mode='Markdown'):
    for admin_id in ADMIN_IDS:
        try:
            bot.send_message(admin_id, f"📢 **New Notification**\n━━━━━━━━━━━━━━━━━━━━━\n{message_text}", parse_mode=parse_mode)
        except Exception as e:
            print(f"Failed to notify admin {admin_id}: {e}")

# ═══════════════════════════════════════════════════════════
# 📋 FORMATTING FUNCTIONS
# ═══════════════════════════════════════════════════════════

def format_account_info(info: Dict[str, Any], chat_id=None) -> str:
    if not info.get("ok"):
        return get_text(chat_id, "account_load_failed") if chat_id is not None else "❌ **Cannot load account data**"
    lang = get_language(chat_id) if chat_id is not None else "en"
    labels = {
        "en": ("📊 **Account Info**", "👤 **Name:**", "🆔 **ID:**", "📧 **Email:**", "💰 **Money:**", "💎 **Coins:**"),
        "ru": ("📊 **Информация об аккаунте**", "👤 **Имя:**", "🆔 **ID:**", "📧 **Email:**", "💰 **Деньги:**", "💎 **Монеты:**"),
        "tg": ("📊 **Маълумоти аккаунт**", "👤 **Ном:**", "🆔 **ID:**", "📧 **Email:**", "💰 **Пул:**", "💎 **Коинҳо:**"),
    }[lang]
    return f"""{labels[0]}
━━━━━━━━━━━━━━━━━━━━━
{labels[1]} `{info.get('name', 'Unknown')}`
{labels[2]} `{info.get('localID', 'Unknown')}`
{labels[3]} `{info.get('email', 'Unknown')}`
{labels[4]} `{info.get('money', 0):,}`
{labels[5]} `{info.get('coin', 0):,}`
━━━━━━━━━━━━━━━━━━━━━
"""

LANGUAGE_NAMES = {"en": "🇬🇧 English", "ru": "🇷🇺 Русский", "tg": "🇹🇯 Тоҷикӣ"}

def get_language(chat_id):
    return user_languages.get(int(chat_id), "en")

def set_language(chat_id, lang):
    try:
        lang = str(lang).strip().lower()
        if lang not in LANGUAGE_NAMES:
            return False
        user_languages[int(chat_id)] = lang
        # Do not let a Neon/database write error block the language button.
        try:
            save_database_state()
        except Exception as exc:
            print(f"Language persistence warning: {exc}")
        return True
    except Exception as exc:
        print(f"Language selection error: {exc}")
        return False

def tr(chat_id, text):
    """Translate common UI text while leaving server/API data untouched."""
    lang = get_language(chat_id)
    if lang == "en":
        return text
    # High-priority UI translations for the main menu and login prompts.
    # These override any older/duplicate entries in the large translation table below.
    priority_translations = {
        "ru": {
            "🎟 Promo code": "🎟 Промокод",
            "🌐 Language": "🌐 Язык",
            "🔐 Login CPM1": "🔐 Войти в CPM1",
            "👤 CPM1 ACCOUNT": "👤 АККАУНТ CPM1",
            "🏎️ CPM2": "🏎️ CPM2",
            "🎫 Please enter the promo code (click the button below to cancel)": "🎫 Пожалуйста, введите промокод (для отмены нажмите кнопку ниже):",
            "🎫 Please enter the promo code (click the button below to cancel):": "🎫 Пожалуйста, введите промокод (для отмены нажмите кнопку ниже):",
            "📧 Enter CPM1 email:": "📧 Введите Email CPM1:",
            "🔑 Enter CPM1 password:": "🔑 Введите пароль CPM1:",
        },
        "tg": {
            "🎟 Promo code": "🎟 Промокод",
            "🌐 Language": "🌐 Забон",
            "🔐 Login CPM1": "🔐 Воридшавӣ ба CPM1",
            "👤 CPM1 ACCOUNT": "👤 АККАУНТ CPM1",
            "🏎️ CPM2": "🏎️ CPM2",
            "🎫 Please enter the promo code (click the button below to cancel)": "🎫 Лутфан промокодро ворид кунед (барои бекор кардан тугмаи поёнро пахш кунед):",
            "🎫 Please enter the promo code (click the button below to cancel):": "🎫 Лутфан промокодро ворид кунед (барои бекор кардан тугмаи поёнро пахш кунед):",
            "📧 Enter CPM1 email:": "📧 Email-и CPM1-ро ворид кунед:",
            "🔑 Enter CPM1 password:": "🔑 Пароли CPM1-ро ворид кунед:",
        },
    }
    if text in priority_translations.get(lang, {}):
        return priority_translations[lang][text]
    translations = {
        "ru": {
            "🔙 Back":"🔙 Назад", "📊 Stats":"📊 Статистика", "📢 Broadcast":"📢 Рассылка", "💰 Token Management":"💰 Управление токенами", "📅 Monthly Subscription":"📅 Месячная подписка", "👥 Users & Tokens":"👥 Пользователи и токены", "🔄 Refresh All":"🔄 Обновить всё", "🚫 Ban":"🚫 Заблокировать", "✅ Unban":"✅ Разблокировать", "📝 Logs":"📝 Логи", "⚙️ Toggle Status":"⚙️ Статус бота", "📢 Force Subscription":"📢 Обязательная подписка", "🖼️ Main Menu Image":"🖼️ Изображение меню", "👑 Admin Management":"👑 Управление админами",
            "🌐 Language":"🌐 Язык", "📧 Enter CPM1 email:":"📧 Введите Email CPM1:", "🔑 Enter CPM1 password:":"🔑 Введите пароль CPM1:", "🎫 Please enter the promo code (click the button below to cancel):":"🎫 Введите промокод (нажмите кнопку ниже для отмены):", "📱 CPM1":"📱 CPM1", "📧 Enter CPM1 email:":"📧 Email-и CPM1-ро ворид кунед:", "🔑 Enter CPM1 password:":"🔑 Пароли CPM1-ро ворид кунед:", "🎫 Please enter the promo code (click the button below to cancel):":"🎫 Промокодро ворид кунед (барои бекор кардан тугмаи поёнро пахш кунед):", "🎟 Promo code":"🎟 Промокод", "📅 Monthly Subscription":"📅 Месячная подписка", "👑 Admin Panel":"👑 Панель администратора",
            "👤 ACCOUNT":"👤 АККАУНТ", "🟡 ECONOMY":"🟡 ЭКОНОМИКА", "🚗 Unlock Cars":"🚗 Открыть машины", "🔒 UNLOCKS":"🔒 РАЗБЛОКИРОВКИ", "🔄 Refresh Info":"🔄 Обновить информацию", "🚪 Logout":"🚪 Выйти",
            "🔵 Change Email":"🔵 Изменить Email", "🟡 Change Password":"🟡 Изменить пароль", "📋 Clone Account — 1200 Token":"📋 Клонировать аккаунт — 1200 токенов", "🔧 Fix Account — Free":"🔧 Исправить аккаунт — Бесплатно", "🆔 Change ID — 100 Token":"🆔 Изменить ID — 100 токенов",
            "💰 Add Money — 500 Token":"💰 Добавить деньги — 500 токенов", "💎 Add Coins — 1000 Token":"💎 Добавить монеты — 1000 токенов", "👑 King Rank — 1000 Token":"👑 King Rank — 1000 токенов",
            "⚡ W16 Engine — 100 Token":"⚡ Двигатель W16 — 100 токенов", "📯 Horns — 3000 Token":"📯 Клаксон — 3000 токенов", "⛽ Unlimited Fuel — 1200 Token":"⛽ Бесконечное топливо — 1200 токенов", "🛡️ Disable Damage — 1200 Token":"🛡️ Отключить повреждения — 1200 токенов", "💨 Smoke — 500 Token":"💨 Дым — 500 токенов", "🎭 Unlock Animations — 1500 Token":"🎭 Открыть анимации — 1500 токенов", "🛞 Unlock Wheels — 2500 Token":"🛞 Открыть колёса — 100 токенов", "🏠 Unlock Houses — 2000 Token":"🏠 Открыть дома — 2000 токенов", "🏆 Complete Levels — 500 Token":"🏆 Завершить уровни — 500 токенов", "👨 Unlock Male Equip — 2000 Token":"👨 Открыть мужскую экипировку — 2000 токенов", "👩 Unlock Female Equip — 2000 Token":"👩 Открыть женскую экипировку — 2000 токенов", "💀 Ultimate Unlock — 10000 Token":"💀 Полная разблокировка — 10000 токенов",
            "📊 Account Info":"📊 Информация об аккаунте", "📱 Activation Menu":"📱 Меню активации", "🚪 Logout from this CPM1 account?":"🚪 Выйти из этого аккаунта CPM1?", "Your active session will be closed.":"Ваша активная сессия будет закрыта.", "✅ Yes":"✅ Да", "❌ No":"❌ Нет",
            "➕ Add Admin":"➕ Добавить админа", "➖ Remove Admin":"➖ Удалить админа", "📋 Admin List":"📋 Список админов", "🔙 Back":"🔙 Назад", "Choose an action:":"Выберите действие:", "📭 No admins found.":"📭 Админы не найдены.", "Select the admin to remove:":"Выберите админа для удаления:", "📭 No removable admins found.":"📭 Нет админов, которых можно удалить.",
            "📊 Stats":"📊 Статистика", "📢 Broadcast":"📢 Рассылка", "💰 Token Management":"💰 Управление токенами", "👥 Users & Tokens":"👥 Пользователи и токены", "🔄 Refresh All":"🔄 Обновить всё", "🚫 Ban":"🚫 Заблокировать", "✅ Unban":"✅ Разблокировать", "📝 Logs":"📝 Логи", "⚙️ Toggle Status":"⚙️ Статус бота", "📢 Force Subscription":"📢 Обязательная подписка", "🖼️ Main Menu Image":"🖼️ Изображение меню", "👑 Admin Management":"👑 Управление админами",
            "⏳ Add Token Access":"⏳ Добавить доступ по токену", "🔟 10 Days":"🔟 10 дней", "2️⃣0️⃣ 20 Days":"2️⃣0️⃣ 20 дней", "3️⃣0️⃣ 30 Days":"3️⃣0️⃣ 30 дней", "♾️ Lifetime":"♾️ Пожизненно", "📅 Enter Telegram ID:":"📅 Введите Telegram ID:", "➕ Create Token Code":"➕ Создать токен-код", "💳 Add Tokens":"💳 Добавить токены", "📋 Token Codes":"📋 Токен-коды", "👤 User Balance":"👤 Баланс пользователя", "Choose an action:":"Выберите действие:", "📤 Set Main Menu Image":"📤 Установить изображение меню", "👁️ Preview":"👁️ Предпросмотр", "🗑️ Remove Current Image":"🗑️ Удалить текущее изображение", "📢 Send broadcast message:":"📢 Отправьте сообщение для рассылки:", "🆔 Enter user ID to ban:":"🆔 Введите ID пользователя для блокировки:", "🆔 Enter user ID to unban:":"🆔 Введите ID пользователя для разблокировки:", "📝 No logs":"📝 Логов нет", "📭 No token codes created yet.":"📭 Токен-коды ещё не созданы.", "Send Telegram ID:":"Отправьте Telegram ID:", "⏳ Add Token Access":"⏳ Добавить доступ по токену", "🔟 10 Days":"🔟 10 дней", "2️⃣0️⃣ 20 Days":"2️⃣0️⃣ 20 дней", "3️⃣0️⃣ 30 Days":"3️⃣0️⃣ 30 дней", "♾️ Lifetime":"♾️ Пожизненно", "📅 Enter Telegram ID:":"📅 Введите Telegram ID:", "➕ Create Token Code":"➕ Создать токен-код", "🔑 Code:":"🔑 Код:", "💰 Amount:":"💰 Сумма:", "📌 Type:":"📌 Тип:", "👥 Used:":"👥 Использован:", "🔒 Locked User:":"🔒 Закреплённый пользователь:", "📊 Status:":"📊 Статус:", "🌐 Universal":"🌐 Универсальный", "👤 First User Only":"👤 Только первый пользователь", "🚫 Disabled":"🚫 Отключён", "✅ Active":"✅ Активен", "Universal — every user can use it once":"Универсальный — каждый пользователь может использовать один раз", "First User Only — only the first user can use it":"Только первый пользователь — использовать может только первый пользователь", "💰 Token amount missing.":"💰 Не указано количество токенов.", "📊 General Statistics":"📊 Общая статистика", "👥 Users:":"👥 Пользователи:", "🟢 Sessions:":"🟢 Сессии:", "💰 Token Users:":"💰 Пользователи токенов:", "🎟 Token Codes:":"🎟 Токен-коды:", "🚫 Banned:":"🚫 Заблокировано:", "🔄 Refresh All":"🔄 Обновить всё", "⬅️ Previous":"⬅️ Назад", "Next ➡️":"Вперёд ➡️"
        },
        "tg": {
            "🔙 Back":"🔙 Бозгашт", "📊 Stats":"📊 Омори бот", "📢 Broadcast":"📢 Ирсоли умумӣ", "💰 Token Management":"💰 Идоракунии токенҳо", "📅 Monthly Subscription":"📅 Обунаи моҳона", "👥 Users & Tokens":"👥 Истифодабарандагон ва токенҳо", "🔄 Refresh All":"🔄 Навсозии ҳама", "🚫 Ban":"🚫 Блок кардан", "✅ Unban":"✅ Аз блок баровардан", "📝 Logs":"📝 Логҳо", "⚙️ Toggle Status":"⚙️ Ҳолати бот", "📢 Force Subscription":"📢 Обунаи ҳатмӣ", "🖼️ Main Menu Image":"🖼️ Расми менюи асосӣ", "👑 Admin Management":"👑 Идоракунии админҳо",
            "📱 CPM1":"📱 CPM1", "🎟 Promo code":"🎟 Промокод", "📅 Monthly Subscription":"📅 Обунаи моҳона", "👑 Admin Panel":"👑 Панели админ", "👤 ACCOUNT":"👤 АККАУНТ", "🟡 ECONOMY":"🟡 ИҚТИСОД", "🚗 Unlock Cars":"🚗 Кушодани мошинҳо", "🔒 UNLOCKS":"🔒 КУШОДАНҲО", "🔄 Refresh Info":"🔄 Навсозии маълумот", "🚪 Logout":"🚪 Баромад", "🔵 Change Email":"🔵 Иваз кардани Email", "🟡 Change Password":"🟡 Иваз кардани парол", "📋 Clone Account — 1200 Token":"📋 Клон кардани аккаунт — 1200 токен", "🔧 Fix Account — Free":"🔧 Ислоҳи аккаунт — Ройгон", "🆔 Change ID — 100 Token":"🆔 Иваз кардани ID — 100 токен",
            "💰 Add Money — 500 Token":"💰 Иловаи пул — 500 токен", "💎 Add Coins — 1000 Token":"💎 Иловаи коин — 1000 токен", "👑 King Rank — 1000 Token":"👑 King Rank — 1000 токен", "⚡ W16 Engine — 100 Token":"⚡ Муҳаррики W16 — 100 токен", "📯 Horns — 3000 Token":"📯 Клаксон — 3000 токен", "⛽ Unlimited Fuel — 1200 Token":"⛽ Сӯзишвории беохир — 1200 токен", "🛡️ Disable Damage — 1200 Token":"🛡️ Хомӯш кардани зарар — 1200 токен", "💨 Smoke — 500 Token":"💨 Дуд — 500 токен", "🎭 Unlock Animations — 1500 Token":"🎭 Кушодани аниматсияҳо — 1500 токен", "🛞 Unlock Wheels — 100 Token":"🛞 Кушодани чархҳо — 100 токен", "🏠 Unlock Houses — 2000 Token":"🏠 Кушодани хонаҳо — 2000 токен", "🏆 Complete Levels — 500 Token":"🏆 Анҷом додани сатҳҳо — 500 токен", "👨 Unlock Male Equip — 2000 Token":"👨 Кушодани таҷҳизоти мардона — 2000 токен", "👩 Unlock Female Equip — 2000 Token":"👩 Кушодани таҷҳизоти занона — 2000 токен", "💀 Ultimate Unlock — 10000 Token":"💀 Кушодани пурра — 10000 токен",
            "📊 Account Info":"📊 Маълумоти аккаунт", "📱 Activation Menu":"📱 Менюи фаъолсозӣ", "🚪 Logout from this CPM1 account?":"🚪 Аз ин аккаунти CPM1 бароед?", "Your active session will be closed.":"Сессияи фаъоли шумо баста мешавад.", "✅ Yes":"✅ Ҳа", "❌ No":"❌ Не",
            "➕ Add Admin":"➕ Илова кардани админ", "➖ Remove Admin":"➖ Хориҷ кардани админ", "📋 Admin List":"📋 Рӯйхати админҳо", "🔙 Back":"🔙 Бозгашт", "Choose an action:":"Амалиётро интихоб кунед:", "📭 No admins found.":"📭 Админҳо ёфт нашуданд.", "Select the admin to remove:":"Админро барои хориҷ кардан интихоб кунед:", "📭 No removable admins found.":"📭 Админе барои хориҷ кардан нест",
            "📊 Stats":"📊 Омори бот", "📢 Broadcast":"📢 Ирсоли умумӣ", "💰 Token Management":"💰 Идоракунии токенҳо", "👥 Users & Tokens":"👥 Истифодабарандагон ва токенҳо", "🔄 Refresh All":"🔄 Навсозии ҳама", "🚫 Ban":"🚫 Блок кардан", "✅ Unban":"✅ Аз блок баровардан", "📝 Logs":"📝 Логҳо", "⚙️ Toggle Status":"⚙️ Ҳолати бот", "📢 Force Subscription":"📢 Обунаи ҳатмӣ", "🖼️ Main Menu Image":"🖼️ Расми менюи асосӣ", "👑 Admin Management":"👑 Идоракунии админҳо",
            "⏳ Add Token Access":"📅 Иловаи обунаи моҳона", "🔟 10 Days":"🔟 10 рӯз", "2️⃣0️⃣ 20 Days":"2️⃣0️⃣ 20 рӯз", "3️⃣0️⃣ 30 Days":"3️⃣0️⃣ 30 рӯз", "♾️ Lifetime":"♾️ Як умр", "📅 Enter Telegram ID:":"📅 ID-и Telegram-ро ворид кунед:", "➕ Create Token Code":"➕ Сохтани коди токен", "💳 Add Tokens":"💳 Иловаи токен", "📋 Token Codes":"📋 Кодҳои токен", "👤 User Balance":"👤 Баланси корбар", "Choose an action:":"Амалиётро интихоб кунед:", "📤 Set Main Menu Image":"📤 Гузоштани расми меню", "👁️ Preview":"👁️ Пешнамоиш", "🗑️ Remove Current Image":"🗑️ Хориҷ кардани расми ҷорӣ", "📢 Send broadcast message:":"📢 Паёми умумиро фиристед:", "🆔 Enter user ID to ban:":"🆔 ID-и корбарро барои блок кардан ворид кунед:", "🆔 Enter user ID to unban:":"🆔 ID-и корбарро барои аз блок баровардан ворид кунед:", "📝 No logs":"📝 Логҳо нестанд", "📭 No token codes created yet.":"📭 Ҳоло коди токен сохта нашудааст.", "Send Telegram ID:":"ID-и Telegram-ро фиристед:", "🔑 Code:":"🔑 Код:", "💰 Amount:":"💰 Миқдор:", "📌 Type:":"📌 Навъ:", "👥 Used:":"👥 Истифода шудааст:", "🔒 Locked User:":"🔒 Корбари баста:", "📊 Status:":"📊 Ҳолат:", "🌐 Universal":"🌐 Умумӣ", "👤 First User Only":"👤 Танҳо корбари аввал", "🚫 Disabled":"🚫 Хомӯш", "✅ Active":"✅ Фаъол", "Universal — every user can use it once":"Умумӣ — ҳар корбар як маротиба истифода бурда метавонад", "First User Only — only the first user can use it":"Танҳо корбари аввал — танҳо корбари аввал истифода бурда метавонад", "💰 Token amount missing.":"💰 Миқдори токен нишон дода нашудааст.", "📊 General Statistics":"📊 Омори умумӣ", "👥 Users:":"👥 Корбарон:", "🟢 Sessions:":"🟢 Сессияҳо:", "💰 Token Users:":"💰 Корбарони токен:", "🎟 Token Codes:":"🎟 Кодҳои токен:", "🚫 Banned:":"🚫 Блокшуда:", "⬅️ Previous":"⬅️ Қаблӣ", "Next ➡️":"Баъдӣ ➡️"
        }
    }
    return translations.get(lang, {}).get(text, text)

def get_text(chat_id, key, **kwargs):
    texts = {
        "welcome": {"en":"👋 Hello,  𝑲𝑷𝑴〆𝑮𝑨𝑴𝑬𝑹 !", "ru":"👋 Привет,  𝑲𝑷𝑴〆𝑮𝑨𝑴𝑬𝑹 !", "tg":"👋 Салом,  𝑲𝑷𝑴〆𝑮𝑨𝑴𝑬𝑹 !"},
        "cpm1_section": {"en":"— car parking —\n━━━━━━━━━━━━━━━━━━━━━\n📱 Activation Menu", "ru":"— car parking —\n━━━━━━━━━━━━━━━━━━━━━\n📱 Меню активации", "tg":"— car parking —\n━━━━━━━━━━━━━━━━━━━━━\n📱 Менюи фаъолсозӣ"},
        "back":{"en":"🔙 Back","ru":"🔙 Назад","tg":"🔙 Бозгашт"}, "not_logged":{"en":"❌ **Not logged in!** Use /start","ru":"❌ **Вы не вошли в аккаунт!** Используйте /start","tg":"❌ **Шумо ворид нашудаед!** /start-ро истифода баред"}, "not_logged_short":{"en":"❌ **Not logged in!**","ru":"❌ **Вы не вошли!**","tg":"❌ **Шумо ворид нашудаед!**"},
        "login_cpm_success":{"en":"✅ **Logged in to CPM1!**","ru":"✅ **Вход в CPM1 выполнен!**","tg":"✅ **Ба CPM1 бомуваффақият ворид шудед!**"}, "login_cpm_fail":{"en":"❌ **Login failed!**","ru":"❌ **Ошибка входа!**","tg":"❌ **Воридшавӣ ноком шуд!**"}, "login_email_prompt":{"en":"🔐 **Login to CPM1**\n━━━━━━━━━━━━━━━━━━━━━\n📌 Login first to access activations.\n━━━━━━━━━━━━━━━━━━━━━\n📧 **Enter CPM1 email:**","ru":"🔐 **Вход в CPM1**\n━━━━━━━━━━━━━━━━━━━━━\n📌 Сначала войдите в аккаунт для доступа к активациям.\n━━━━━━━━━━━━━━━━━━━━━\n📧 **Введите Email CPM1:**","tg":"🔐 **Воридшавӣ ба CPM1**\n━━━━━━━━━━━━━━━━━━━━━\n📌 Аввал ба аккаунт ворид шавед, то ба фаъолсозӣ дастрасӣ пайдо кунед.\n━━━━━━━━━━━━━━━━━━━━━\n📧 **Email-и CPM1-ро ворид кунед:**"}, "enter_pass":{"en":"☠️ **Enter password:**","ru":"☠️ **Введите пароль:**","tg":"☠️ **Паролро ворид кунед:**"},
        "email_prompt":{"en":"☠️ **Selected {section}**\n━━━━━━━━━━━━━━━━━━━━━\n📧 **Enter email:**","ru":"☠️ **Выбрано: {section}**\n━━━━━━━━━━━━━━━━━━━━━\n📧 **Введите email:**","tg":"☠️ **Интихоб шуд: {section}**\n━━━━━━━━━━━━━━━━━━━━━\n📧 **Email-ро ворид кунед:**"},
        "king_email_prompt":{"en":"👑 **📧 Enter CPM1 email:**","ru":"👑 **Введите email CPM1:**","tg":"👑 **Email-и CPM1-ро ворид кунед:**"}, "king_pass_prompt":{"en":"☠️ **🔑 Enter CPM1 password:**","ru":"☠️ **Введите пароль CPM1:**","tg":"☠️ **Пароли CPM1-ро ворид кунед:**"},
        "king_rank_success":{"en":"✅ {msg}","ru":"✅ {msg}","tg":"✅ {msg}"}, "king_rank_fail":{"en":"❌ {msg}","ru":"❌ {msg}","tg":"❌ {msg}"},
        "money_added":{"en":"✅ **Added {amount}!**","ru":"✅ **Добавлено: {amount}!**","tg":"✅ **Илова шуд: {amount}!**"}, "money_fail":{"en":"❌ **Failed!**","ru":"❌ **Не удалось!**","tg":"❌ **Ноком шуд!**"},
        "id_changed":{"en":"✅ **ID changed to `{new_id}`**","ru":"✅ **ID изменён на `{new_id}`**","tg":"✅ **ID ба `{new_id}` иваз шуд**"}, "id_fail":{"en":"❌ **Failed!**","ru":"❌ **Не удалось!**","tg":"❌ **Ноком шуд!**"},
        "email_changed":{"en":"✅ **Email changed to `{new_email}`**","ru":"✅ **Email изменён на `{new_email}`**","tg":"✅ **Email ба `{new_email}` иваз шуд**"}, "email_fail":{"en":"❌ **Failed!**","ru":"❌ **Не удалось!**","tg":"❌ **Ноком шуд!**"},
        "pass_changed":{"en":"✅ **Password changed!**","ru":"✅ **Пароль изменён!**","tg":"✅ **Парол иваз шуд!**"}, "pass_fail":{"en":"❌ **Failed!**","ru":"❌ **Не удалось!**","tg":"❌ **Ноком шуд!**"},
        "clone_success":{"en":"✅ **Clone done!**\n🚗 {success}/{total} cars","ru":"✅ **Клонирование завершено!**\n🚗 {success}/{total} машин","tg":"✅ **Клонкунӣ анҷом ёфт!**\n🚗 {success}/{total} мошин"}, "clone_fail":{"en":"❌ **Clone failed!**\n💀 {error}","ru":"❌ **Клонирование не удалось!**\n💀 {error}","tg":"❌ **Клонкунӣ ноком шуд!**\n💀 {error}"},
        "unlock_cars_done":{"en":"✅ **Cars unlocked!**","ru":"✅ **Машины разблокированы!**","tg":"✅ **Мошинҳо кушода шуданд!**"}, "unlock_cars_fail":{"en":"❌ **Failed to unlock cars!**","ru":"❌ **Не удалось разблокировать машины!**","tg":"❌ **Кушодани мошинҳо ноком шуд!**"}, "unlock_cars_auto_done":{"en":"✅ **Injected {success}/270 cars!**","ru":"✅ **Добавлено машин: {success}/270!**","tg":"✅ **{success}/270 мошин илова шуд!**"}, "logout":{"en":"🚪 **Logged out**","ru":"🚪 **Вы вышли из аккаунта**","tg":"🚪 **Шумо аз аккаунт баромадед**"},
        "main_cpm1":{"en":"📱 CPM1","ru":"📱 CPM1","tg":"📱 CPM1"}, "admin_panel":{"en":"👑 **Admin Panel**","ru":"👑 **Панель администратора**","tg":"👑 **Панели админ**"}, "not_admin":{"en":"❌ **Admins only!**","ru":"❌ **Только для администраторов!**","tg":"❌ **Танҳо барои админҳо!**"}, "redeem_token":{"en":"🎟 Redeem Token Code","ru":"🎟 Активировать токен-код","tg":"🎟 Фаъол кардани коди токен"},
        "token_code_prompt":{"en":"🎟 **Enter your Token Code:**\n\nExample: `CASH700`","ru":"🎟 **Введите токен-код:**\n\nПример: `CASH700`","tg":"🎟 **Коди токенро ворид кунед:**\n\nМисол: `CASH700`"}, "refresh_account":{"en":"🔄 Refresh Info","ru":"🔄 Обновить информацию","tg":"🔄 Навсозии маълумот"},
        "unlock_cars_auto_confirm":{"en":"🤖 **Auto Injection (1-270)**\n⚡ Ready to inject 270 cars.\n📌 Confirm?","ru":"🤖 **Автоматическая загрузка (1-270)**\n⚡ Готово к добавлению 270 машин.\n📌 Подтвердить?","tg":"🤖 **Иловаи автоматӣ (1-270)**\n⚡ Барои илова кардани 270 мошин омода аст.\n📌 Тасдиқ мекунед?"}, "unlock_cars_auto_yes":{"en":"✅ Confirm","ru":"✅ Подтвердить","tg":"✅ Тасдиқ"}, "unlock_cars_auto_cancel":{"en":"❌ Cancel","ru":"❌ Отмена","tg":"❌ Бекор кардан"}, "unlock_cars_manual_prompt":{"en":"🖐️ **Manual Injection**\n📌 Enter Car ID:","ru":"🖐️ **Ручная загрузка**\n📌 Введите ID машины:","tg":"🖐️ **Иловаи дастӣ**\n📌 ID-и мошинро ворид кунед:"}, "unlock_cars_prompt":{"en":"🚗 **Unlock CPM1 Cars**\n━━━━━━━━━━━━━━━━━━━━━\n📧 Email: `{email}`\n\n📌 Choose injection type:","ru":"🚗 **Разблокировка машин CPM1**\n━━━━━━━━━━━━━━━━━━━━━\n📧 Email: `{email}`\n\n📌 Выберите способ загрузки:","tg":"🚗 **Кушодани мошинҳои CPM1**\n━━━━━━━━━━━━━━━━━━━━━\n📧 Email: `{email}`\n\n📌 Тарзи илова карданро интихоб кунед:"}, "cpm1_exec_charge":{"en":"💳 **Charged {cost} Token**\n🤑 Remaining: {remaining}","ru":"💳 **Списано: {cost} токенов**\n🤑 Осталось: {remaining}","tg":"💳 **{cost} токен гирифта шуд**\n🤑 Боқӣ монд: {remaining}"},
        "cpm1_exec_processing":{"en":"⏳ **Executing {feature}...**","ru":"⏳ **Выполняется: {feature}...**","tg":"⏳ **Иҷро шуда истодааст: {feature}...**"},
        "cpm1_exec_success":{"en":"✅ **{feature} completed successfully!**","ru":"✅ **{feature} успешно выполнено!**","tg":"✅ **{feature} бомуваффақият иҷро шуд!**"},
        "cpm1_exec_failed":{"en":"❌ **{feature} failed!**","ru":"❌ **{feature} не выполнено!**","tg":"❌ **{feature} иҷро нашуд!**"},
        "cpm1_not_logged":{"en":"❌ **You must login to CPM1 first!**","ru":"❌ **Сначала войдите в CPM1!**","tg":"❌ **Аввал ба CPM1 ворид шавед!**"},
        "equip_male":{"en":"Unlock Male Equipment","ru":"Разблокировка мужской экипировки","tg":"Кушодани таҷҳизоти мардона"},
        "equip_female":{"en":"Unlock Female Equipment","ru":"Разблокировка женской экипировки","tg":"Кушодани таҷҳизоти занона"},
        "logout_success":{"en":"🚪 **Logged out successfully.**","ru":"🚪 **Вы успешно вышли из аккаунта.**","tg":"🚪 **Шумо бомуваффақият аз аккаунт баромадед.**"},
        "account_load_failed":{"en":"❌ **Cannot load account data**","ru":"❌ **Не удалось загрузить данные аккаунта**","tg":"❌ **Маълумоти аккаунтро бор кардан имкон нашуд**"},
        "admin_removed_success":{"en":"✅ **Admin removed successfully.**\n🆔 `{target_id}`","ru":"✅ **Администратор успешно удалён.**\n🆔 `{target_id}`","tg":"✅ **Админ бомуваффақият хориҷ карда шуд.**\n🆔 `{target_id}`"},
        "admin_added_success":{"en":"✅ **Admin added successfully!**\n━━━━━━━━━━━━━━━━━━━━━\n👤 {nickname}\n🔗 @{username}\n🆔 `{target_id}`","ru":"✅ **Администратор успешно добавлен!**\n━━━━━━━━━━━━━━━━━━━━━\n👤 {nickname}\n🔗 @{username}\n🆔 `{target_id}`","tg":"✅ **Админ бомуваффақият илова шуд!**\n━━━━━━━━━━━━━━━━━━━━━\n👤 {nickname}\n🔗 @{username}\n🆔 `{target_id}`"},
        "main_image_saved":{"en":"✅ **Main menu image saved successfully.**","ru":"✅ **Изображение главного меню успешно сохранено.**","tg":"✅ **Расми менюи асосӣ бомуваффақият захира шуд.**"},
        "car_injected_success":{"en":"✅ **Car {cid} injected successfully!**","ru":"✅ **Машина {cid} успешно добавлена!**","tg":"✅ **Мошини {cid} бомуваффақият илова шуд!**"},
        "car_injected_failed":{"en":"❌ **Failed to inject car {cid}!**\n💀 Please check credentials or try again.","ru":"❌ **Не удалось добавить машину {cid}!**\n💀 Проверьте данные или попробуйте ещё раз.","tg":"❌ **Иловаи мошини {cid} ноком шуд!**\n💀 Маълумоти воридшударо санҷед ё аз нав кӯшиш кунед."}
    }
    entry = texts.get(key)
    if entry is None:
        return f"Missing text: {key}"
    text = entry.get(get_language(chat_id), entry["en"])
    try:
        return text.format(**kwargs) if kwargs else text
    except Exception:
        return text


def is_admin(chat_id):
    return chat_id in ADMIN_IDS

def is_banned(chat_id):
    return chat_id in banned_users

def add_log(chat_id, action):
    timestamp = time.strftime("%Y-%m-%d %H:%M:%S")
    user_logs.append(f"[{timestamp}] User {chat_id}: {action}")
    if len(user_logs) > 100:
        user_logs.pop(0)
    save_database_state()

def refresh_account_data(chat_id):
    """Force refresh account data for a user"""
    if chat_id not in user_sessions or not user_sessions[chat_id].get('logged_in'):
        return False, "Not logged in"
    
    web_uid = user_sessions[chat_id].get('web_uid')
    if not web_uid:
        return False, "No web UID"
    
    email = user_sessions[chat_id].get('email')
    if not email:
        return False, "No email"
    
    try:
        # Delete local cache
        ck = nuker._ck(web_uid, email)
        if ck in nuker.cache:
            del nuker.cache[ck]
        
        # Load fresh data from server
        success = run_async(nuker.load_account(web_uid, force=True))
        if success:
            return True, "Data refreshed successfully"
        else:
            return False, "Failed to load data from server"
    except Exception as e:
        return False, f"Error: {str(e)}"

# ═══════════════════════════════════════════════════════════
# 🎨 KEYBOARDS
# ═══════════════════════════════════════════════════════════

def _force_sub_items():
    return list(force_sub_chats.items())

def force_sub_keyboard(chat_id):
    markup = types.InlineKeyboardMarkup(row_width=1)
    for cid, info in _force_sub_items():
        invite = info.get("invite") or ""
        title = info.get("title") or str(cid)
        if invite:
            markup.add(types.InlineKeyboardButton(f"👇 {title}", url=invite))
    markup.add(types.InlineKeyboardButton("✅ Check Subscription", callback_data="force_sub_check"))
    return markup

def force_sub_menu_keyboard(chat_id=None):
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(types.InlineKeyboardButton("✅ Enable", callback_data="force_sub_enable"),
               types.InlineKeyboardButton("❌ Disable", callback_data="force_sub_disable"))
    markup.row(types.InlineKeyboardButton("➕ Add Channel/Chat", callback_data="force_sub_add"))
    markup.row(types.InlineKeyboardButton("🗑 Remove Channel/Chat", callback_data="force_sub_remove"))
    markup.row(types.InlineKeyboardButton("📋 Channel/Chat List", callback_data="force_sub_list"))
    markup.row(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="admin_panel"))
    return markup

def force_sub_admin_menu(chat_id):
    if not is_admin(chat_id):
        return
    status = "✅ Enabled" if force_sub_enabled else "❌ Disabled"
    bot.send_message(chat_id, f"📢 **Force Subscription**\n━━━━━━━━━━━━━━━━━━━━━\n📊 Status: {status}\n📋 Required: {len(force_sub_chats)}", reply_markup=force_sub_menu_keyboard(chat_id), parse_mode="Markdown")

def user_has_required_subscriptions(chat_id):
    if not force_sub_enabled or not force_sub_chats:
        return True
    for cid, info in force_sub_chats.items():
        try:
            member = bot.get_chat_member(int(cid) if str(cid).lstrip('-').isdigit() else cid, chat_id)
            if member.status not in ("member", "administrator", "creator"):
                return False
        except Exception:
            return False
    return True

def send_force_subscription(chat_id):
    bot.send_message(chat_id, "🔒 **PLEASE JOIN OUR CHANNEL**", reply_markup=force_sub_keyboard(chat_id), parse_mode="Markdown")

def main_menu_image_keyboard(chat_id):
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(
        types.InlineKeyboardButton(tr(chat_id, "📤 Set Main Menu Image"), callback_data="main_img_set"),
        types.InlineKeyboardButton(tr(chat_id, "👁️ Preview"), callback_data="main_img_preview"),
    )
    markup.row(types.InlineKeyboardButton(tr(chat_id, "🗑️ Remove Current Image"), callback_data="main_img_remove"))
    markup.row(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="admin_panel"))
    return markup

def main_menu_image_admin_menu(chat_id):
    if not is_admin(chat_id):
        return
    status = "✅ Set" if main_menu_photo_id else "❌ Not Set"
    bot.send_message(
        chat_id,
        f"🖼️ **Main Menu Image**\n━━━━━━━━━━━━━━━━━━━━━\n📊 Status: {status}\n\n📤 Send a new image to set it.",
        reply_markup=main_menu_image_keyboard(chat_id),
        parse_mode="Markdown"
    )

def send_main_menu(chat_id):
    profile = user_profiles.get(int(chat_id), {})
    nickname = " ".join(filter(None, [
        profile.get("first_name", ""),
        profile.get("last_name", "")
    ])).strip() or "User"
    role = "Admin" if is_admin(chat_id) else "User"
    lang = get_language(chat_id)
    balance = get_token_balance(chat_id)
    token_text = format_tokens(balance)
    sub_status = monthly_subscription_status(chat_id)

    # Monthly Subscription is displayed in the menu text only.
    # There is intentionally NO Monthly Subscription button in the main menu.
    # Admins use the same subscription display format as normal users.
    # If an admin has no subscription record, show lifetime access because admins
    # always have CPM1 access.
    if is_admin(chat_id) and not sub_status.get("active"):
        sub_status = {
            "active": True,
            "remaining": "Lifetime",
            "expires_at": None,
            "lifetime": True,
            "duration_days": "lifetime",
        }

    if sub_status["active"]:
        duration = sub_status.get("duration_days")
        duration_text = "Lifetime" if sub_status.get("lifetime") else str(duration or "-")
        remaining_seconds = max(0, int((sub_status.get("expires_at") or time.time()) - time.time()))
        remaining_days = (remaining_seconds + 86399) // 86400
        sub_lines = {
            "en": f"🟢 MONTHLY SUBSCRIPTION: ACTIVE\n📅 PERIOD: {duration_text} DAYS\n⏳ REMAINING: {remaining_days} DAYS" if not sub_status.get("lifetime") else "🟢 MONTHLY SUBSCRIPTION: ACTIVE\n♾️ PERIOD: LIFETIME\n⏳ REMAINING: LIFETIME",
            "ru": f"🟢 МЕСЯЧНАЯ ПОДПИСКА: АКТИВНА\n📅 СРОК: {duration_text} ДНЕЙ\n⏳ ОСТАЛОСЬ: {remaining_days} ДНЕЙ" if not sub_status.get("lifetime") else "🟢 МЕСЯЧНАЯ ПОДПИСКА: АКТИВНА\n♾️ СРОК: НАВСЕГДА\n⏳ ОСТАЛОСЬ: НАВСЕГДА",
            "tg": f"🟢 ОБУНАИ МОҲОНА: ФАЪОЛ\n📅 МӮҲЛАТ: {duration_text} РӮЗ\n⏳ БОҚИМОНДА: {remaining_days} РӮЗ" if not sub_status.get("lifetime") else "🟢 ОБУНАИ МОҲОНА: ФАЪОЛ\n♾️ МӮҲЛАТ: АБАДӢ\n⏳ БОҚИМОНДА: АБАДӢ",
        }[lang]
    else:
        sub_lines = {
            "en": "🔴 MONTHLY SUBSCRIPTION: NOT ACTIVE",
            "ru": "🔴 МЕСЯЧНАЯ ПОДПИСКА: НЕ АКТИВНА",
            "tg": "🔴 ОБУНАИ МОҲОНА: ФАЪОЛ НЕСТ",
        }[lang]

    main_menu_labels = {
        "en": {
            "info": "📊 YOUR INFORMATION", "token": "🤑 Token:", "telegram_id": "🎤 Telegram ID:",
            "role": "😎 Role:", "services": "📂 MAIN MENU"
        },
        "ru": {
            "info": "📊 ВАША ИНФОРМАЦИЯ", "token": "🤑 Токены:", "telegram_id": "🎤 Telegram ID:",
            "role": "😎 Роль:", "services": "📂 ГЛАВНОЕ МЕНЮ"
        },
        "tg": {
            "info": "📊 МАЪЛУМОТИ ШУМО", "token": "🤑 Токен:", "telegram_id": "🎤 Telegram ID:",
            "role": "😎 Нақш:", "services": "📂 МЕНЮИ АСОСӢ"
        }
    }[lang]
    gg_status = gg_subscription_status(chat_id)
    if gg_status["active"]:
        if gg_status["lifetime"]:
            gg_sub_line = f"🟢 {gg_ui(chat_id, 'token_sub')}: {gg_ui(chat_id, 'active')}\n♾️ {gg_ui(chat_id, 'period')} {gg_ui(chat_id, 'lifetime')}\n⏳ {gg_ui(chat_id, 'remaining')} {gg_ui(chat_id, 'lifetime')}"
        else:
            dur = gg_status.get("duration_days") or 0
            rem = gg_status.get("remaining", "0 days")
            gg_sub_line = f"🟢 {gg_ui(chat_id, 'token_sub')}: {gg_ui(chat_id, 'active')}\n📅 {gg_ui(chat_id, 'period')} {dur} {gg_ui(chat_id, 'days')}\n⏳ {gg_ui(chat_id, 'remaining')} {rem}"
    else:
        gg_sub_line = f"🔴 {gg_ui(chat_id, 'token_sub')}: {gg_ui(chat_id, 'inactive')}"
    welcome_text = (
        f"— car parking —\n\n"
        f"👤 {nickname}\n\n"
        f"{main_menu_labels['info']}\n"
        f"━━━━━━━━━━━━━━━━━━━━━\n"
        f"{main_menu_labels['token']} {token_text}\n"
        f"💳 {gg_ui(chat_id, 'tokens_label')} {format_tokens(gg_token_balance(chat_id))}\n"
        f"{gg_sub_line}\n"
        f"{sub_lines}\n"
        f"{main_menu_labels['telegram_id']} {chat_id}\n"
        f"{main_menu_labels['role']} {role}\n\n"
        f"━━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{main_menu_labels['services']}"
    )
    markup = create_start_keyboard(chat_id)
    if main_menu_photo_id:
        return bot.send_photo(chat_id, main_menu_photo_id, caption=welcome_text, reply_markup=markup)
    return bot.send_message(chat_id, welcome_text, reply_markup=markup)

def create_language_keyboard():
    markup = types.InlineKeyboardMarkup(row_width=1)
    markup.add(types.InlineKeyboardButton("🇬🇧 English", callback_data="lang_en"))
    markup.add(types.InlineKeyboardButton("🇷🇺 Русский", callback_data="lang_ru"))
    markup.add(types.InlineKeyboardButton("🇹🇯 Тоҷикӣ", callback_data="lang_tg"))
    return markup

def language_menu(chat_id):
    lang = get_language(chat_id)
    prompt = {
        "en": "🌐 **Choose your language:**",
        "ru": "🌐 **Выберите язык:**",
        "tg": "🌐 **Забони худро интихоб кунед:**",
    }.get(lang, "🌐 **Choose your language:**")
    bot.send_message(chat_id, prompt, reply_markup=create_language_keyboard(), parse_mode="Markdown")

def create_start_keyboard(chat_id):
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(types.InlineKeyboardButton(tr(chat_id, "👤 CPM1 ACCOUNT"), callback_data="main_account"))
    markup.row(
        types.InlineKeyboardButton(tr(chat_id, "📱 CPM1"), callback_data="section_cpm1"),
        types.InlineKeyboardButton(tr(chat_id, "🏎️ CPM2"), callback_data="section_cpm2"),
    )
    markup.row(types.InlineKeyboardButton(_token_shop_label(chat_id), callback_data="token_shop_main"))
    markup.row(
        types.InlineKeyboardButton(tr(chat_id, "🎟 Promo code"), callback_data="redeem_token"),
        types.InlineKeyboardButton(tr(chat_id, "🌐 Language"), callback_data="language_menu"),
    )
    if is_admin(chat_id):
        markup.row(types.InlineKeyboardButton(tr(chat_id, "👑 Admin Panel"), callback_data="admin_panel"))
    return markup

def _remove_bottom_keyboard(chat_id):
    """Clear legacy ReplyKeyboardMarkup if a user had it open."""
    try:
        tmp = bot.send_message(chat_id, "🔄", reply_markup=types.ReplyKeyboardRemove())
        bot.delete_message(chat_id, tmp.message_id)
    except Exception:
        pass

def create_bottom_keyboard(chat_id):
    return types.ReplyKeyboardRemove()

def bottom_menu_action(chat_id, text):
    return None

def create_main_keyboard(chat_id):
    return create_start_keyboard(chat_id)

def _cpm1_back_button(chat_id):
    return types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="back_cpm1")

def _cpm1_service_label(chat_id, title, cost):
    """Show Token price only when the user does not have an active Monthly Subscription."""
    if monthly_subscription_active(chat_id):
        return title
    return f"{title} — {format_tokens(cost)} Token"

TOKEN_SHOP_TEXT = {
    "en": {
        "label": "💰 Buy Tokens",
        "title": "💰 <b>Buy Tokens</b>",
        "price": "📋 <b>Price list:</b>",
        "contacts": "📩 <b>Contacts:</b>",
        "owner": "👤 Owner",
        "bot": "🤖 Messages bot",
        "owner_btn": "👤 Owner",
        "bot_btn": "🤖 Messages bot",
        "hint": "💬 To buy tokens, write to the owner or the bot.",
        "empty": "—",
    },
    "ru": {
        "label": "💰 Покупка токенов",
        "title": "💰 <b>Покупка токенов</b>",
        "price": "📋 <b>Прайс:</b>",
        "contacts": "📩 <b>Контакты:</b>",
        "owner": "👤 Владелец",
        "bot": "🤖 Бот для сообщений",
        "owner_btn": "👤 Владелец",
        "bot_btn": "🤖 Бот для сообщений",
        "hint": "💬 Для покупки токенов напишите владельцу или боту.",
        "empty": "—",
    },
    "tg": {
        "label": "💰 Харидани токенҳо",
        "title": "💰 <b>Харидани токенҳо</b>",
        "price": "📋 <b>Нархнома:</b>",
        "contacts": "📩 <b>Тамос:</b>",
        "owner": "👤 Соҳиб",
        "bot": "🤖 Боти паёмҳо",
        "owner_btn": "👤 Соҳиб",
        "bot_btn": "🤖 Боти паёмҳо",
        "hint": "💬 Барои харидани токенҳо ба соҳиб ё ба бот нависед.",
        "empty": "—",
    },
}

def _token_shop_text(chat_id):
    return TOKEN_SHOP_TEXT.get(get_language(chat_id), TOKEN_SHOP_TEXT["en"])

def _token_shop_label(chat_id):
    return _token_shop_text(chat_id)["label"]

def show_token_shop(chat_id, message=None):
    """Show owner/bot contacts and the token price list (edits the menu message if possible)."""
    t = _token_shop_text(chat_id)
    lines = "\n".join(f"▪️ {html.escape(str(item))}" for item in TOKEN_PRICE_LIST) or t["empty"]
    text = (
        f"{t['title']}\n━━━━━━━━━━━━━━━━━━━━━\n\n"
        f"{t['price']}\n{lines}\n\n"
        f"{t['contacts']}\n"
        f"{t['owner']}: @{TOKEN_OWNER_USERNAME}\n"
        f"{t['bot']}: @{TOKEN_BOT_USERNAME}\n\n"
        f"{t['hint']}"
    )
    markup = types.InlineKeyboardMarkup(row_width=1)
    markup.row(types.InlineKeyboardButton(t["owner_btn"], url=f"https://t.me/{TOKEN_OWNER_USERNAME}"))
    markup.row(types.InlineKeyboardButton(t["bot_btn"], url=f"https://t.me/{TOKEN_BOT_USERNAME}"))
    markup.row(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="back_main"))
    if message:
        try:
            bot.edit_message_text(text, chat_id, message.message_id, reply_markup=markup, parse_mode="HTML")
            return
        except Exception as exc:
            print(f"Token shop edit failed: {exc}", flush=True)
    bot.send_message(chat_id, text, reply_markup=markup, parse_mode="HTML")

def create_cpm1_keyboard(chat_id):
    """CPM1 account menu (all functions visible immediately)."""
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(
        types.InlineKeyboardButton(tr(chat_id, "👤 ACCOUNT"), callback_data="cpm1_open_account"),
        types.InlineKeyboardButton(tr(chat_id, "🟡 ECONOMY"), callback_data="cpm1_open_economy"),
    )
    markup.row(
        types.InlineKeyboardButton(tr(chat_id, "🚗 Unlock Cars"), callback_data="cpm1_unlock_cars"),
        types.InlineKeyboardButton(tr(chat_id, "🔒 UNLOCKS"), callback_data="cpm1_open_unlocks"),
    )
    markup.row(
        types.InlineKeyboardButton(gg_display_price(chat_id, "inspect_cpm1", "inspect1"), callback_data="inspect_cpm1"),
        types.InlineKeyboardButton(tr(chat_id, "🔄 Refresh Info"), callback_data="refresh_account"),
    )
    sess = user_sessions.get(chat_id, {})
    if sess.get("logged_in") and sess.get("version") == "1":
        markup.row(
            types.InlineKeyboardButton(tr(chat_id, "🚪 Logout"), callback_data="cpm1_logout_confirm"),
            types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="back_main"),
        )
    else:
        markup.row(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="back_main"))
    return markup

def create_cpm1_account_keyboard(chat_id):
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(
        types.InlineKeyboardButton(tr(chat_id, "🔵 Change Email"), callback_data="cpm1_change_email"),
        types.InlineKeyboardButton(tr(chat_id, "🟡 Change Password"), callback_data="cpm1_change_pass"),
    )
    markup.row(
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "📋 Clone Account", 1200), callback_data="cpm1_clone"),
        types.InlineKeyboardButton(tr(chat_id, "🔧 Fix Account — Free"), callback_data="cpm1_fix"),
    )
    markup.row(types.InlineKeyboardButton(_cpm1_service_label(chat_id, "🆔 Change ID", 100), callback_data="cpm1_change_id"))
    markup.row(_cpm1_back_button(chat_id))
    return markup

def create_cpm1_economy_keyboard(chat_id):
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "💰 Add Money", 500), callback_data="cpm1_money"),
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "💎 Add Coins", 1000), callback_data="cpm1_coin"),
    )
    markup.row(types.InlineKeyboardButton(_cpm1_service_label(chat_id, "👑 King Rank", 1000), callback_data="cpm1_rank_advanced"))
    markup.row(_cpm1_back_button(chat_id))
    return markup

def create_cpm1_unlocks_keyboard(chat_id):
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "⚡ W16 Engine", 100), callback_data="cpm1_w16"),
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "📯 Horns", 3000), callback_data="cpm1_horns"),
    )
    markup.row(
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "⛽ Unlimited Fuel", 1200), callback_data="cpm1_fuel"),
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "🛡️ Disable Damage", 1200), callback_data="cpm1_damage"),
    )
    markup.row(
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "💨 Smoke", 500), callback_data="cpm1_smoke"),
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "🎭 Unlock Animations", 1500), callback_data="cpm1_unlock_animations"),
    )
    markup.row(
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "🛞 Unlock Wheels", 100), callback_data="cpm1_unlock_wheels"),
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "🏠 Unlock Houses", 2000), callback_data="cpm1_unlock_houses"),
    )
    markup.row(
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "🏆 Complete Levels", 500), callback_data="cpm1_complete_levels"),
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "👨 Unlock Male Equip", 2000), callback_data="cpm1_unlock_equip_male"),
    )
    markup.row(
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "👩 Unlock Female Equip", 2000), callback_data="cpm1_unlock_equip_female"),
        types.InlineKeyboardButton(_cpm1_service_label(chat_id, "💀 Ultimate Unlock", 10000), callback_data="cpm1_ultimate"),
    )
    markup.row(_cpm1_back_button(chat_id))
    return markup


def create_unlock_cars_keyboard(chat_id):
    markup = types.InlineKeyboardMarkup(row_width=2)
    btn1 = types.InlineKeyboardButton(_cpm1_service_label(chat_id, "🖐️ Manual Injection", 100), callback_data="unlock_manual")
    btn2 = types.InlineKeyboardButton(_cpm1_service_label(chat_id, "🤖 Auto Injection (1-270)", 5500), callback_data="unlock_auto")
    btn3 = types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="back_cpm1")
    markup.row(btn1, btn2)
    markup.row(btn3)
    return markup

def create_unlock_auto_confirm_keyboard(chat_id):
    markup = types.InlineKeyboardMarkup(row_width=2)
    btn1 = types.InlineKeyboardButton("✅ Confirm", callback_data="unlock_auto_confirm")
    btn2 = types.InlineKeyboardButton("❌ Cancel", callback_data="unlock_auto_cancel")
    markup.row(btn1, btn2)
    return markup

def _admin_profile(admin_id):
    """Return username/nickname data for an admin without changing other bot state."""
    admin_id = int(admin_id)
    profile = user_profiles.get(admin_id, {}) or {}
    username = profile.get("username", "") or ""
    nickname = " ".join(filter(None, [profile.get("first_name", ""), profile.get("last_name", "")])).strip()
    if not username or not nickname:
        try:
            chat = bot.get_chat(admin_id)
            username = username or (chat.username or "")
            nickname = nickname or " ".join(filter(None, [chat.first_name or "", chat.last_name or ""])).strip()
            user_profiles[admin_id] = {
                "username": username,
                "first_name": chat.first_name or "",
                "last_name": chat.last_name or "",
            }
        except Exception:
            pass
    return username or "No username", nickname or "Unknown"


def _admin_management_menu(chat_id):
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(
        types.InlineKeyboardButton(tr(chat_id, "➕ Add Admin"), callback_data="admin_add"),
        types.InlineKeyboardButton(tr(chat_id, "➖ Remove Admin"), callback_data="admin_remove"),
    )
    markup.row(types.InlineKeyboardButton(tr(chat_id, "📋 Admin List"), callback_data="admin_list"))
    markup.row(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="admin_panel"))
    title = {"en":"👑 **Admin Management**", "ru":"👑 **Управление админами**", "tg":"👑 **Идоракунии админҳо**"}[get_language(chat_id)]
    action = {"en":"Choose an action:", "ru":"Выберите действие:", "tg":"Амалиётро интихоб кунед:"}[get_language(chat_id)]
    bot.send_message(chat_id, f"{title}\n━━━━━━━━━━━━━━━━━━━━━\n{action}", reply_markup=markup, parse_mode="Markdown")


def _show_admin_list(chat_id):
    titles = {"en":"👑 **Admin List**", "ru":"👑 **Список админов**", "tg":"👑 **Рӯйхати админҳо**"}
    lines = [titles[get_language(chat_id)], "━━━━━━━━━━━━━━━━━━━━━"]
    if not ADMIN_IDS:
        lines.append({"en":"📭 No admins found.", "ru":"📭 Админы не найдены.", "tg":"📭 Админҳо ёфт нашуданд."}[get_language(chat_id)])
    else:
        for index, admin_id in enumerate(sorted(set(ADMIN_IDS)), 1):
            username, nickname = _admin_profile(admin_id)
            owner_mark = " 👑 OWNER" if int(admin_id) == int(OWNER_ID) else ""
            lines.append(
                f"{index}. 👤 {nickname}{owner_mark}\n"
                f"   🆔 `{admin_id}`\n"
                f"   🔗 @{username}"
            )
    markup = types.InlineKeyboardMarkup(row_width=1)
    markup.add(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="admin_management"))
    bot.send_message(chat_id, "\n".join(lines), reply_markup=markup, parse_mode="Markdown")


def _show_admin_remove_list(chat_id):
    markup = types.InlineKeyboardMarkup(row_width=1)
    removable = [x for x in sorted(set(ADMIN_IDS)) if int(x) != int(OWNER_ID)]
    if not removable:
        bot.send_message(chat_id, "➖ **Remove Admin**\n\n📭 No removable admins found.", reply_markup=types.InlineKeyboardMarkup().add(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="admin_management")), parse_mode="Markdown")
        return
    for admin_id in removable:
        username, nickname = _admin_profile(admin_id)
        label = f"🗑 {nickname} | @{username} | {admin_id}"[:64]
        markup.add(types.InlineKeyboardButton(label, callback_data=f"admin_remove:{admin_id}"))
    markup.add(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="admin_management"))
    bot.send_message(chat_id, "➖ **Remove Admin**\n\nSelect the admin to remove:", reply_markup=markup, parse_mode="Markdown")


def create_admin_keyboard(chat_id):
    # Admin panel: 2 buttons per row; Back is always alone on the last row.
    markup = types.InlineKeyboardMarkup(row_width=2)
    buttons = [
        ("📊 Stats", "admin_stats"),
        ("📢 Broadcast", "admin_broadcast"),
        ("💰 Token Management", "admin_tokens"),
        ("📅 Monthly Subscription", "admin_subscription"),
        ("👥 Users & Tokens", "admin_users_0"),
        ("🔄 Refresh All", "admin_refresh_all"),
        ("🚫 Ban", "admin_ban"),
        ("✅ Unban", "admin_unban"),
        ("📝 Logs", "admin_logs"),
        ("⚙️ Toggle Status", "admin_status"),
        ("📢 Force Subscription", "force_sub_menu"),
        ("🖼️ Main Menu Image", "main_img_menu"),
        ("👑 Admin Management", "admin_management"),
        ("🎮 GameGurdian Access", "gg_admin_access"),
    ]
    translated = [
        types.InlineKeyboardButton(tr(chat_id, label), callback_data=cb)
        for label, cb in buttons
    ]
    for i in range(0, len(translated), 2):
        markup.row(*translated[i:i + 2])

    # Back button must be alone on the final row.
    markup.row(
        types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="back_main")
    )
    return markup




# ==========================================================
# GAMEGUARDIAN INTEGRATION
# ==========================================================
GG_BOT_NAME = "GameGurdian"
GG_BOT_CREDIT = "Made by GameGurdian"
GG_SUPER_ADMIN_ID = OWNER_ID

CPM1_API_KEY_GG = "AIzaSyBW1ZbMiUeDZHYUO2bY8Bfnf5rRgrQGPTM"
CPM2_API_KEY_GG = "AIzaSyCQDz9rgjgmvmFkvVfmvr2-7fT4tfrzRRQ"
CPM1_DATABASE_URL_GG = "https://carparkingmultiplayer-dc1d2.firebaseio.com"
CPM1_API_BASE_GG = "https://europe-west1-cp-multiplayer.cloudfunctions.net"
CPM2_API_BASE_GG = "https://europe-west1-cpm-2-7cea1.cloudfunctions.net"
CPM1_CARS_FUNCTION_GG = "GetAllCars2"
CPM1_FALLBACK_BASES_GG = ("https://us-central1-cp-multiplayer.cloudfunctions.net", "https://us-central1-carparkingmultiplayer-dc1d2.cloudfunctions.net")
CPM2_CARS_FUNCTION_CANDIDATES_GG = ("GetAllCars26_1", "GetAllCars25_1", "GetAllCars24_1", "GetAllCars23_1", "GetAllCars22_1", "GetAllCars21_1", "GetAllCars20_2")
CPM2_SAVE_CAR_FUNCTION_GG = "SaveCar25_1"
CPM2_SAVE_CAR_FUNCTION_CANDIDATES_GG = ("SaveCar26_1", "SaveCar25_1", "SaveCar24_1", "SaveCar23_1", "SaveCar22_1", "SaveCar21_1", "SaveCar20_2")
CPM1_UNSUPPORTED_CLOUD_ERROR_GG = "CPM1_CLOUD_UNSUPPORTED_OR_NEW_FORMAT"

CPM1_API_KEY = CPM1_API_KEY_GG
CPM2_API_KEY = CPM2_API_KEY_GG
CPM1_DATABASE_URL = CPM1_DATABASE_URL_GG
CPM1_API_BASE = CPM1_API_BASE_GG
CPM2_API_BASE = CPM2_API_BASE_GG
CPM1_CARS_FUNCTION = CPM1_CARS_FUNCTION_GG
CPM1_FALLBACK_BASES = CPM1_FALLBACK_BASES_GG
CPM2_CARS_FUNCTION_CANDIDATES = CPM2_CARS_FUNCTION_CANDIDATES_GG
CPM2_SAVE_CAR_FUNCTION = CPM2_SAVE_CAR_FUNCTION_GG
CPM2_SAVE_CAR_FUNCTION_CANDIDATES = CPM2_SAVE_CAR_FUNCTION_CANDIDATES_GG
CPM1_UNSUPPORTED_CLOUD_ERROR = CPM1_UNSUPPORTED_CLOUD_ERROR_GG
BOT_NAME = GG_BOT_NAME
BOT_CREDIT = GG_BOT_CREDIT
SUPER_ADMIN_ID = GG_SUPER_ADMIN_ID



_bg_loop=None
_bg_thread=None
def _start_bg_loop():
    global _bg_loop,_bg_thread
    if _bg_loop is not None and _bg_loop.is_running(): return
    def _run():
        global _bg_loop
        _bg_loop=asyncio.new_event_loop(); asyncio.set_event_loop(_bg_loop); _bg_loop.run_forever()
    _bg_thread=threading.Thread(target=_run,daemon=True,name="bg_loop"); _bg_thread.start()
    for _ in range(50):
        if _bg_loop is not None and _bg_loop.is_running(): break
        time.sleep(.02)
_start_bg_loop()
def _run_async(coro):
    if _bg_loop is None or not _bg_loop.is_running(): _start_bg_loop()
    fut=asyncio.run_coroutine_threadsafe(coro,_bg_loop)
    try: return fut.result(timeout=120)
    except Exception as ex: _GG_LOG.exception("async operation failed: %s",ex); return None

IST=timezone(timedelta(hours=5,minutes=30))
def ts_ist(): return datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S")

EMOJI_IDS={"art":"5220195193923328112","rocket":"5445284980978621387","car1":"5190458184690588640","car2":"5190458184690588640","target":"5350460637182993292","check":"5980930633298350051","cross":"5974083768233760323","ping_pong":"5269563867305879894","warning":"5285139029333919650","zap":"5431449001532594346","chat":"5260535596941582167"}
def e(char,key): return f'<tg-emoji emoji-id="{EMOJI_IDS[key]}">{char}</tg-emoji>'
E_ART=e("🎨","art"); E_CAR1=e("🚗","car1"); E_CAR2=e("🚙","car2"); E_CHECK=e("✅","check"); E_CROSS=e("❌","cross"); E_PING=e("🏓","ping_pong"); E_WARN=e("⚠️","warning"); E_ZAP=e("⚡","zap")

_cars_function_name=None
_save_car_function_name=None
_balance_http_session=ContextVar("balance_http_session",default=None)
def set_balance_session(s): return _balance_http_session.set(s)
def reset_balance_session(t): _balance_http_session.reset(t)

CAR_NAMES = {
    "1": "BMW 135I",
    "2": "VW scirocco",
    "3": "BMW M5 2015",
    "4": "OLD GWAGON",
    "5": "Chevy camaro",
    "6": "subaru brz",
    "7": "lexus lfa",
    "8": "infinity g36",
    "9": "subie stinkeye",
    "10": "Ferrari f12",
    "11": "r34 skyline",
    "12": "Evo 10",
    "13": "ek9",
    "14": "gtr r35",
    "15": "audi rs4",
    "17": "merc c63",
    "18": "lambo huracan",
    "19": "merc amg gtr",
    "20": "audi tt",
    "21": "jeep Wrangler",
    "22": "BMW m6",
    "23": "Hyundai Veloster",
    "24": "Porsche panamera",
    "25": "Bugatti Veyron",
    "28": "Porsche Cayenne",
    "29": "Honda Fn2",
    "30": "BMW M5 99's",
    "31": "BMW M5 05's",
    "32": "Koenigsegg Agera",
    "35": "Ford mustang shelby gt500",
    "37": "Ford transit",
    "39": "Dodge Charger 70's",
    "40": "Corvette c7",
    "41": "McLaren P1",
    "42": "Lambo Aventador",
    "43": "Lexuc is300",
    "44": "Lambo Veneno",
    "45": "BMW M5 97's",
    "47": "S2000",
    "48": "RX8",
    "49": "Mk4 supra",
    "51": "old Ferrari",
    "53": "hakosuka gtr r31",
    "54": "BMW M5 80'S",
    "55": "Hummer H1",
    "56": "BMW M3 e93",
    "57": "Cadillac CTS V",
    "58": "Ferrari 458",
    "59": "Smart fourtwo",
    "60": "Cadillac Escalade",
    "61": "Mercedes E series or idk",
    "62": "Dodge Charger",
    "65": "Lambo Gallardo",
    "66": "Chrysler 300c",
    "70": "Scania Truck",
    "74": "Peugeot 308",
    "76": "BMW Z4",
    "77": "Mini Cooper",
    "81": "Subaru Hawkeye",
    "82": "Evo 8",
    "85": "Ford Ranger",
    "86": "BMW X5",
    "87": "Mercedes C series or idk",
    "88": "Iconic Bmw M3",
    "89": "Hudson Hornet",
    "99": "LADA",
    "100": "idk car russian car",
    "101": "Ford Trailer",
    "102": "another russian car",
    "103": "BMW M4 f82",
    "104": "BMW M5 F90",
    "105": "Dodge Challenger",
    "106": "Old Mercedes e series or idk",
    "107": "Audi R8 V10 old",
    "108": "Audi quattro",
    "109": "Porsche 911 991",
    "110": "Range Rover SVR",
    "111": "New nsx",
    "112": "Mercedes e or c class idk",
    "113": "Golf r mk7",
    "114": "Mercedes e or s class idk",
    "115": "Audi R8 V10 plus New",
    "116": "Mustang 5.0",
    "117": "Audi s7",
    "118": "BMW X6",
    "119": "Hummer Military",
    "120": "Toyota Camry",
    "121": "Toyota lc200",
    "123": "Mercedes gle",
    "124": "rolls Royce wraith",
    "125": "Lambo Urus",
    "126": "Gmc Sierra",
    "127": "BMW M2",
    "128": "Nissan S15",
    "129": "Rx7",
    "130": "Ford Gt",
    "131": "Nissan 240sx",
    "132": "another Russian car",
    "133": "Myvi Perodua m600",
    "134": "toyota chaser",
    "135": "audi rs6",
    "136": "Mercedes e or c or s class",
    "137": "Honda fd2",
    "138": "BMW i8",
    "139": "Ford crown Victoria",
    "140": "Toyota Ae86",
    "141": "Dodge Viper",
    "142": "Mercedes c63",
    "143": "Mercedes g63 new",
    "145": "Nissan 350z",
    "146": "another Russian car",
    "147": "Honda fk8",
    "148": "Fastback mustang",
    "149": "oldies car",
    "150": "supra mk5",
    "151": "toyota velfire",
    "152": "another russian car",
    "153": "BMW M4 G82",
    "154": "Toyota Hilux",
    "155": "old f1",
    "156": "r32 gtr",
    "157": "golf r mk5 or 4",
    "158": "mazda mx5",
    "159": "Lambo SVJ",
    "160": "Old Dodge Challenger",
    "161": "jeep Cherokee",
    "162": "McLaren 720s",
    "163": "Mercedes convertible",
    "164": "Dune buggy",
    "165": "new f1",
    "166": "Corvette c8",
    "167": "Dodge Ram",
    "168": "Bentley Continental",
    "169": "Ford Explorer",
    "170": "Kenworth T680 (USA фура)",
    "171": "CNHTC SIONTRUK C7H",
    "172": "Rolls-Royce Cullinan",
    "173": "Mercedes CLS AMG E63",
    "175": "Mercedes W210 (лупарь)",
    "176": "CHEVROLET C10 SILVERADO 1983",
    "177": "Silvia S13",
    "178": "Bugatti Chiron",
    "179": "Chevrolet Caprice",
    "180": "Ford F-100 Pickup",
    "181": "Ford Mustang I 1964",
    "182": "Ford F-350 Пикап Кена Блока",
    "183": "Ford Mustang Кена Блока",
    "184": "Mitsubishi Eclipse",
    "185": "Chevrolet Impala 1967",
    "186": "Astro Van",
    "187": "Mazda Miata",
    "188": "Porsche Gt3rs",
    "189": "Ford Raptor",
    "190": "Peugeot",
    "191": "Bus 1",
    "192": "Ram Trx",
    "193": "M3 Touring",
    "194": "Mercedes Slr",
    "195": "Bus 2",
    "196": "dodge old charger",
    "197": "VW microbus",
    "198": "Koenigsegg Jesko",
    "199": "Corvette C6",
    "200": "Dodge Durango",
    "201": "Mercedes Clk gtr",
    "202": "Pagani Zonda",
    "204": "Mercede Van",
    "205": "Porsche rwb",
    "206": "Alfa Romeo Giulia",
    "207": "Porsche Le mans",
    "208": "Ford Bronco",
    "209": "Lexus is300 2009",
    "210": "Corvette C5",
    "211": "Audi Rs7",
    "212": "6x6 Mercedes g63",
    "213": "Nissan R33",
    "214": "Toyota Chaser mk2",
    "215": "Chevy Tahoe",
    "216": "McLaren Senna",
    "217": "BMW X7",
    "218": "Toyota Crown",
    "219": "VW Passat",
    "220": "Fairlady Z",
    "221": "Old nsx",
    "222": "Porsche 918",
    "223": "DMC delorean",
    "224": "Subaru Raptor eye",
    "225": "Honda Delsol",
    "226": "Fiat van",
    "227": "Amg One",
    "228": "Audi Rs2",
    "229": "Ferrari F40",
    "230": "Land Rover",
    "231": "Toyota lc250 old",
    "232": "Kia Stinger",
    "233": "BMW i7",
    "234": "Newer Austin Martin",
    "235": "Newer Mustang",
    "236": "RV",
    "237": "Semi Truck",
    "238": "Newer BMW M5",
    "239": "New Escalade",
    "240": "Ford focus",
    "241": "La Ferrari",
    "242": "Newer Camaro",
    "243": "Jeep gladiator",
    "244": "Newer Land Rover",
    "245": "Toyota GR Yaris",
    "248": "Newer Russian Car",
    "249": "New Maybach",
    "250": "Porsche Carrera GT",
    "252": "newer bmw",
    "257": "M2",
    "258": "Mercedes W124 (новый)",
    "259": "Toyota Fortunar",
    "260": "Nissan 400Z",
    "261": "Silverado",
    "262": "Toyota Celica",
    "263": "Ford Model 1",
    "264": "Camry 80",
    "266": "Maserati MC20",
    "267": "Alfa Romeo (новая)",
    "268": "Fiat 500",
    "269": "GTO Mitsubishi",
    "270": "Lotus",
    "271": "Dodge Charger",
    "272": "Toyota Supra 2",
    "273": "Dodge RAM 2",
    "274": "Can-Am Maverick X3 Turbo R",
    "275": "UAZ Hunter",
    "276": "Polaris RZR Pro XP",
    "277": "Lancia 037 Rally",
    "278": "NISSAN S14",
    "281": "BMW 635 CSi",
    "285": "Volkswagen Beetle"
}

def _load_car_names():
    return CAR_NAMES

async def firebase_verify_password(email, password, *, api_key, session=None):
    if not api_key: return {"error": {"message": "NO_KEY"}}
    url = f"https://www.googleapis.com/identitytoolkit/v3/relyingparty/verifyPassword?key={api_key}"
    async def do(s):
        try:
            async with s.post(url, json={"email": email, "password": password, "returnSecureToken": True}, timeout=aiohttp.ClientTimeout(total=10)) as r:
                try: d = await r.json(content_type=None)
                except: return {"error": {"message": "SERVICE_UNAVAILABLE", "transient": True}}
                if r.status == 429 or r.status >= 500:
                    return {"error": {"message": "SERVICE_UNAVAILABLE", "transient": True}}
                return d
        except: return {"error": {"message": "CONNECTION_ERROR", "transient": True}}
    if session: return await do(session)
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=10)) as own:
        return await do(own)

def _derive_key_iv(local_id):
    if not local_id: return None, None
    raw = (local_id[:8] + "12345678").encode()[:16]
    return raw, raw

def _encrypt_value(value, local_id):
    k, iv = _derive_key_iv(local_id)
    if not k: return None
    raw = value.encode(); pad = 16 - len(raw) % 16; raw += bytes([pad]) * pad
    return base64.b64encode(AES.new(k, AES.MODE_CBC, iv).encrypt(raw)).decode()

def _json_unwrap(v):
    c = v
    for _ in range(4):
        if not isinstance(c, str): break
        try: c = json.loads(c)
        except: break
    return c

def _int_value(v, d=0):
    try: return int(v)
    except: return d
def _float_value(v):
    try: n = float(v)
    except: return 0.0
    return n if math.isfinite(n) else 0.0
def _uint32_value(v): return _int_value(v) & 0xFFFFFFFF
def _int64_value(v):
    n = _int_value(v)
    if n > 0x7FFFFFFFFFFFFFFF: n -= 0x10000000000000000
    if n < -0x8000000000000000: n = -0x8000000000000000
    return n
def _memorypack_string(v):
    e = v.encode()
    if not e: return struct.pack("<i", 0)
    return struct.pack("<ii", ~len(e), len(v)) + e
def _vector3(v):
    if not isinstance(v, dict): return 0.0, 0.0, 0.0
    return (_float_value(v.get("x", v.get("X"))), _float_value(v.get("y", v.get("Y"))), _float_value(v.get("z", v.get("Z"))))
def _serialize_vinyl_item(item):
    p = _vector3(item.get("position")); s = _vector3(item.get("scaleRotation", item.get("scale_rotation")))
    ic = _vector3(item.get("iconPosition", item.get("icon_position"))); t = str(item.get("text") or "")
    return (b"\x06" + struct.pack("<9f", *p, *s, *ic) + _memorypack_string(t) + struct.pack("<Iq", _uint32_value(item.get("color")), _int64_value(item.get("packedData"))))
def _serialize_vinyl_list(items):
    return struct.pack("<i", len(items)) + b"".join(_serialize_vinyl_item(i) for i in items)
def _extract_vinyl_items(v):
    if isinstance(v, list): return [i for i in v if isinstance(i, dict)]
    if not isinstance(v, dict): return None
    for k in ("allVynils","oneVynil"):
        if isinstance(v.get(k), list): return [i for i in v[k] if isinstance(i, dict)]
    if {"position","scaleRotation","iconPosition"} & set(v): return [v]
    return None
def _brotli_decompress(p):
    if brotli is None: return None
    try: return brotli.decompress(p)
    except: return None
def _extract_vinyl_raw_candidate(p):
    d = _read_memorypack_vinyl_list(p, 0, len(p))
    if d is not None and d[0] == len(p): return p, d[1]
    if not p: return None
    w = _read_memorypack_vinyl_list(p, 1, len(p))
    if w is None: return None
    if len(p) - w[0] in (0, 4): return p[1:w[0]], w[1]
    return None
def _normalize_cpm1_vinyl_field(v):
    items = _extract_vinyl_items(v)
    if items is not None: return _serialize_vinyl_list(items), len(items)
    if v in (None,"",[]): return _serialize_vinyl_list([]), 0
    if not isinstance(v, str): return None
    try: dec = base64.b64decode(v, validate=True)
    except: return None
    for c in (dec, _brotli_decompress(dec)):
        if not isinstance(c, (bytes, bytearray)): continue
        r = _extract_vinyl_raw_candidate(bytes(c))
        if r: return r
    return None
def _instance_id_from_car(car):
    texts = car.get("texts")
    if isinstance(texts, list):
        for i in (2,1,0):
            if i < len(texts):
                v = str(texts[i] or "").strip()
                if v: return v
    return ""
def _normalize_cpm1_car(raw, idx, names):
    if not isinstance(raw, dict): return None
    cid = _int_value(raw.get("CarID"))
    if cid <= 0: return None
    v = _normalize_cpm1_vinyl_field(raw.get("Vynils")); w = _normalize_cpm1_vinyl_field(raw.get("WindowVinyls"))
    sup = v is not None and w is not None
    return {"id": cid, "index": idx, "name": names.get(str(cid), f"Car {cid}"),
            "instance_id": _instance_id_from_car(raw), "transferable": sup, "style_transferable": sup,
            "vinyls": v[1] if v else -1, "window": w[1] if w else -1,
            "vinyls_raw": v[0] if v else None, "window_raw": w[0] if w else None}
def _memorypack_xor_key(local_id):
    c = list(local_id or "")
    if len(c) >= 7: c[6], c[4] = c[4], c[6]
    if len(c) >= 9: c.pop(8)
    if c: c.append(c[0])
    return "".join(c).encode()
_B64_TEXT = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/=\r\n"
def _decode_current_memorypack(v, local_id):
    if not isinstance(v, dict) or v.get("code") != 1 or not isinstance(v.get("data"), str): return None
    if brotli is None: return None
    try:
        enc = base64.b64decode("".join(v["data"].split()), validate=True)
        for _ in range(2):
            if not enc or any(chr(b) not in _B64_TEXT for b in enc[:256]): break
            try: enc = base64.b64decode(enc.translate(None, b"\r\n"), validate=True)
            except: break
        xk = _memorypack_xor_key(local_id)
        if not xk: return None
        packed = bytes(b ^ xk[i % len(xk)] for i, b in enumerate(enc))
        return brotli.decompress(packed)
    except: return None
def _read_memorypack_string(p, o, e):
    if o + 4 > e: return None
    m = struct.unpack_from("<i", p, o)[0]; o += 4
    if m in (-1,0): return o
    if m > 0: bc = m * 2
    else:
        bc = ~m
        if o + 4 > e: return None
        o += 4
    if bc < 0 or o + bc > e: return None
    return o + bc
def _decode_memorypack_string_at(p, o, e):
    if o + 4 > e: return None
    m = struct.unpack_from("<i", p, o)[0]; c = o + 4
    if m in (-1,0): return c, ""
    if m > 0:
        bc = m * 2
        if c + bc > e: return None
        try: return c + bc, p[c:c+bc].decode("utf-16-le")
        except: return None
    bc = ~m
    if c + 4 + bc > e: return None
    cc = struct.unpack_from("<i", p, c)[0]; c += 4
    try: v = p[c:c+bc].decode("utf-8")
    except: return None
    if cc >= 0 and len(v) != cc: return None
    return c + bc, v
def _read_memorypack_vinyl(p, o, e):
    if o >= e: return None
    mc = p[o]; o += 1
    if mc == 255: return o
    if mc != 6 or o + 36 > e: return None
    vals = struct.unpack_from("<9f", p, o)
    if not all(math.isfinite(v) and abs(v) < 1e6 for v in vals): return None
    o += 36
    o = _read_memorypack_string(p, o, e)
    if o is None or o + 12 > e: return None
    return o + 12
def _read_memorypack_vinyl_list(p, o, e):
    if o + 4 > e: return None
    c = struct.unpack_from("<i", p, o)[0]; o += 4
    if c == -1: return o, 0
    if c < 0 or c > 2000: return None
    for _ in range(c):
        o = _read_memorypack_vinyl(p, o, e)
        if o is None: return None
    return o, c
def _read_memorypack_int_list(p, o, e):
    if o + 4 > e: return None
    c = struct.unpack_from("<i", p, o)[0]; o += 4
    if c == -1: return o
    if c < 0 or c > 1000 or o + c*4 > e: return None
    return o + c*4
def _read_memorypack_installed_body_kits(p, o, e):
    if o >= e: return None
    mc = p[o]; o += 1
    if mc == 255: return o
    if mc != 10 or o + 32 > e: return None
    o += 32; ts = o
    o = _read_memorypack_int_list(p, o, e)
    if o is None: o = _read_memorypack_string(p, ts, e)
    if o is None or o + 4 > e: return None
    return o + 4
def _read_memorypack_body_kit_colors(p, o, e):
    if o >= e: return None
    mc = p[o]; o += 1
    if mc == 255: return o
    if mc != 1 or o + 4 > e: return None
    c = struct.unpack_from("<i", p, o)[0]; o += 4
    if c == -1: return o
    if c < 0 or c > 128: return None
    for _ in range(c):
        if o >= e: return None
        im = p[o]; o += 1
        if im == 255: continue
        if im not in (2,3) or o + 12 > e: return None
        o += 12
    return o
def _read_memorypack_colors(p, o, e):
    if o >= e: return None
    mc = p[o]; o += 1
    if mc == 255: return o
    if mc != 8 or o + 32 > e: return None
    o += 32
    return _read_memorypack_body_kit_colors(p, o, e)
def _read_memorypack_bought_body_kits(p, o, e):
    if o >= e: return None
    mc = p[o]; o += 1
    if mc == 255: return o
    if mc != 10: return None
    for _ in range(10):
        o = _read_memorypack_int_list(p, o, e)
        if o is None: return None
    return o
def _extract_memorypack_style_fields(p, s, e, vo, ir):
    ist = s + 5
    ie = _read_memorypack_installed_body_kits(p, ist, e)
    if ie is None: return None
    cs = ie
    ce = _read_memorypack_colors(p, cs, e)
    if ce is None: return None
    ii = p.find(ir, ce, vo)
    if ii < 0: return None
    ien = ii + len(ir)
    bc = [o for o in range(ien, vo) if _read_memorypack_bought_body_kits(p, o, vo) == vo]
    if not bc: return None
    bs = max(bc)
    if not (ce < ii < ien < bs < vo): return None
    return {2: p[bs:vo], 3: p[cs:ce], 4: p[ien:bs], 5: p[ce:ii], 6: p[ist:ie]}
def _find_memorypack_car_instance(p, s, vo):
    strict = re.compile(r"^[A-Za-z]{2}\d{3,}_[A-Za-z]{2}\d{2,}_\d{2,}$")
    fb = None
    for o in range(s + 5, max(s + 5, vo - 3)):
        d = _decode_memorypack_string_at(p, o, vo)
        if d is None: continue
        e, t = d
        if not (8 <= len(t) <= 80 and t.count("_") >= 2 and any(c.isdigit() for c in t)): continue
        raw = p[o:e]
        if strict.fullmatch(t): return t, raw
        if fb is None and re.fullmatch(r"[A-Za-z0-9_-]+", t): fb = (t, raw)
    return fb
def _memorypack_car_offsets(p):
    if len(p) < 4: return None
    n = struct.unpack_from("<i", p, 0)[0]
    if n == 0: return []
    if n < 0 or n > 5000: return None
    ki = {int(c) for c in _load_car_names() if str(c).isdigit()}
    kn, bd = [], []
    for o in range(4, len(p) - 5):
        if p[o] != 9 or p[o+5] not in (10, 255): continue
        cid = struct.unpack_from("<i", p, o+1)[0]
        if 0 < cid <= 5000:
            bd.append((o, cid))
            if cid in ki: kn.append((o, cid))
    if len(kn) == n: return kn
    if len(bd) == n: return bd
    cf = []
    for o, cid in bd:
        ie = _read_memorypack_installed_body_kits(p, o+5, len(p))
        if ie is None: continue
        if _read_memorypack_colors(p, ie, len(p)) is None: continue
        cf.append((o, cid))
    if len(cf) == n: return cf
    return None
def _parse_memorypack_cloud_vinyls(v, local_id):
    p = _decode_current_memorypack(v, local_id)
    if p is None: return None
    recs = _memorypack_car_offsets(p)
    if recs is None: return None
    out = []
    for i, (s, cid) in enumerate(recs):
        e = recs[i+1][0] if i+1 < len(recs) else len(p)
        m = None
        for o in range(s+5, max(s+5, e-7)):
            f = _read_memorypack_vinyl_list(p, o, e)
            if f is None: continue
            s2 = _read_memorypack_vinyl_list(p, f[0], e)
            if s2 is not None and s2[0] == e:
                c = (f[1], s2[1], o, f[0])
                if m is None or (c[0]+c[1], c[2]) > (m[0]+m[1], m[2]): m = c
        car = {"index": i, "id": cid, "vinyls": m[0] if m else -1, "window": m[1] if m else -1,
               "transferable": False, "fingerprint": hashlib.sha256(p[s:e]).hexdigest()}
        if m:
            inst = _find_memorypack_car_instance(p, s, m[2])
            if inst:
                iid, iraw = inst
                sf = _extract_memorypack_style_fields(p, s, e, m[2], iraw)
                car.update({"instance_id": iid, "car_id_raw": p[s+1:s+5], "instance_raw": iraw,
                            "vinyls_raw": p[m[2]:m[3]], "window_raw": p[m[3]:e],
                            "style_fields": sf, "style_transferable": sf is not None, "transferable": True})
        out.append(car)
    return out
def _parse_cpm1_memorypack_vinyls(p):
    recs = _memorypack_car_offsets(p)
    if recs is None: return None
    names = _load_car_names()
    out = []
    for i, (s, cid) in enumerate(recs):
        e = recs[i+1][0] if i+1 < len(recs) else len(p)
        m = None
        for o in range(s+5, e-10):
            f = _read_memorypack_vinyl_list(p, o, e)
            if f is None: continue
            s2 = _read_memorypack_vinyl_list(p, f[0], e)
            if s2 is not None:
                c = (f[1], s2[1], o, f[0], s2[0])
                if m is None or (c[0]+c[1]) > (m[0]+m[1]): m = c
        tr = m is not None
        out.append({"id": cid, "index": i, "name": names.get(str(cid), f"Car {cid}"),
                    "transferable": tr, "style_transferable": tr,
                    "vinyls": m[0] if m else -1, "window": m[1] if m else -1,
                    "vinyls_raw": p[m[2]:m[3]] if m else None, "window_raw": p[m[3]:m[4]] if m else None})
    return out

async def _call_cpm1_function(fn, tok, lid, s):
    h = {"Authorization": f"Bearer {tok}", "Content-Type": "application/json"}
    ep = _encrypt_value(json.dumps({}), lid)
    le = ""
    for base in (CPM1_API_BASE, *CPM1_FALLBACK_BASES):
        for payload in ({"data": None}, {"data": ep} if ep else ()):
            try:
                async with s.post(f"{base}/{fn}", json=payload, headers=h, timeout=aiohttp.ClientTimeout(total=20)) as r:
                    try: b = await r.json(content_type=None)
                    except Exception: b = await r.text()
                    if r.status != 200: le = f"HTTP_{r.status}"; continue
                    if not isinstance(b, dict) or "result" not in b: le = "BAD"; continue
                    return _json_unwrap(b.get("result")), ""
            except Exception as ex: le = type(ex).__name__
    try:
        loop = asyncio.get_event_loop()
        st, txt = await loop.run_in_executor(None, cpm1_api, tok, fn, None)
        if st == 200:
            parsed = json.loads(txt)
            if isinstance(parsed, dict) and "result" in parsed:
                return _json_unwrap(parsed.get("result")), ""
    except Exception:
        pass
    return None, le

async def _read_cpm1_cloud(tok, lid, s):
    raw, err = await _call_cpm1_function(CPM1_CARS_FUNCTION, tok, lid, s)
    if err: return None, err
    if not isinstance(raw, list): return None, "INVALID"
    names = _load_car_names()
    cars = [n for i, c in enumerate(raw) if (n := _normalize_cpm1_car(c, i, names))]
    if not cars: return None, "EMPTY"
    return cars, ""

async def _read_cpm1_rtdb(tok, lid, s):
    h = {"Authorization": f"Bearer {tok}"}
    paths = [f"/users/{lid}/OneCar.json", f"/OneCar/{lid}.json", f"/users/{lid}/cars.json", f"/users/{lid}/garage.json", f"/cars/{lid}.json"]
    for path in paths:
        try:
            async with s.get(f"{CPM1_DATABASE_URL}{path}", headers=h, timeout=aiohttp.ClientTimeout(total=15)) as r:
                t = await r.text()
                if r.status == 200 and t and t.strip() != "null":
                    try: v = json.loads(t)
                    except: v = t.strip().strip('"')
                    if isinstance(v, str) and len(v) > 10:
                        try: return base64.b64decode(v), ""
                        except: return None, "B64_ERR"
                elif r.status == 401: return None, "EXPIRED"
        except: pass
    return None, "NOT_FOUND"

async def open_cpm1_cloud_session(email, password):
    res = {"cars": None, "error": ""}
    auth = await firebase_verify_password(email, password, api_key=CPM1_API_KEY)
    if "error" in auth:
        res["error"] = str(auth["error"].get("message","AUTH_ERR")); return res
    tok = auth.get("idToken"); lid = auth.get("localId")
    if not tok or not lid: res["error"] = "INVALID_AUTH"; return res
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=25)) as s:
        cars, _ = await _read_cpm1_cloud(tok, lid, s)
        if cars: res["cars"] = cars; return res
        rb, _ = await _read_cpm1_rtdb(tok, lid, s)
        if rb:
            lc = _parse_cpm1_memorypack_vinyls(rb)
            if lc: res["cars"] = lc; return res
    res["error"] = CPM1_UNSUPPORTED_CLOUD_ERROR
    return res

async def _call_cpm2_function(fn, tok, lid):
    ep = _encrypt_value(json.dumps({}), lid)
    if not ep: return False, None
    h = {"Authorization": f"Bearer {tok}", "Content-Type": "application/json"}
    async def do(s):
        try:
            async with s.post(f"{CPM2_API_BASE}/{fn}", json={"data": ep}, headers=h, timeout=aiohttp.ClientTimeout(total=15)) as r:
                try: b = await r.json(content_type=None)
                except: return False, None
                if r.status != 200 or not isinstance(b, dict) or "result" not in b: return False, None
            res = b.get("result")
            if isinstance(res, str):
                try: res = json.loads(res)
                except: pass
            return True, res
        except: return False, None
    shared = _balance_http_session.get()
    if shared: return await do(shared)
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=15)) as own:
        return await do(own)

async def _call_cpm2_payload(fn, tok, payload, session):
    global _save_car_function_name
    h = {"Authorization": f"Bearer {tok}", "Content-Type": "application/json"}
    async def try_ep(fnc):
        try:
            async with session.post(f"{CPM2_API_BASE}/{fnc}", json={"data": payload}, headers=h, timeout=aiohttp.ClientTimeout(total=20)) as r:
                text = await r.text()
                _GG_LOG.info(f"[SaveCar] {fnc} → {r.status} — {text[:180]}")
                if r.status == 404: return None
                try: body = json.loads(text)
                except: return False, {"_raw": text[:300], "_status": r.status}
                if r.status != 200: return False, {"_raw": text[:300], "_status": r.status, "_body": body}
                if not isinstance(body, dict) or "result" not in body:
                    return False, {"_raw": text[:300], "_body": body}
                res = body.get("result")
                if isinstance(res, str):
                    try:
                        p = json.loads(res)
                        if p is not None: res = p
                    except: pass
                if _function_error_code(res) is not None: return False, res
                return True, res
        except Exception as ex:
            _GG_LOG.error(f"[SaveCar] {fnc} exception: {ex}")
            return False, {"_exception": str(ex)}
    if _save_car_function_name:
        r = await try_ep(_save_car_function_name)
        if r is not None and r[0]: return r
        _save_car_function_name = None
    for fnc in CPM2_SAVE_CAR_FUNCTION_CANDIDATES:
        if fnc == _save_car_function_name: continue
        r = await try_ep(fnc)
        if r is None or not r[0]: continue
        _save_car_function_name = fnc
        return r
    return False, {"_raw": "All SaveCar failed"}

def _function_error_code(res):
    if isinstance(res, (int, float)) and not isinstance(res, bool):
        if res == 1: return None
        return int(res) if float(res).is_integer() else str(res)
    if isinstance(res, str) and res.strip().lstrip("-").isdigit():
        n = int(res.strip()); return None if n == 1 else n
    if not isinstance(res, dict): return None
    c = res.get("code")
    if c is not None:
        try: nc = int(c)
        except: nc = str(c)
        if nc != 1: return nc
    if res.get("success") is False: return "success=false"
    if res.get("error"): return str(res["error"])
    return None

async def _read_raw_cars_cpm2(tok, lid):
    global _cars_function_name
    if _cars_function_name:
        try:
            ok, v = await _call_cpm2_function(_cars_function_name, tok, lid)
            if ok: return v
        except: pass
    results = await asyncio.gather(*(_call_cpm2_function(n, tok, lid) for n in CPM2_CARS_FUNCTION_CANDIDATES), return_exceptions=True)
    for n, r in zip(CPM2_CARS_FUNCTION_CANDIDATES, results):
        if isinstance(r, Exception): continue
        ok, v = r
        if ok:
            _cars_function_name = n
            return v
    return None

async def _auth_vinyl(email, password, session):
    a = {}
    for i in range(3):
        a = await firebase_verify_password(email, password, api_key=CPM2_API_KEY, session=session)
        er = (a.get("error") or {}).get("message", "")
        tr = bool(a.get("error", {}).get("transient")) or any(m in er.upper() for m in ("SERVICE_UNAVAILABLE","CONNECTION_ERROR","TOO_MANY_ATTEMPTS","TIMEOUT"))
        if not tr: break
        if i < 2: await asyncio.sleep(0.35 * (2**i))
    tok = str(a.get("idToken") or ""); lid = str(a.get("localId") or "")
    ec = str((a.get("error") or {}).get("message") or "AUTH_FAILED")
    return tok, lid, "" if tok and lid else ec

async def open_cloud_vinyl_session(email, password):
    res = {"cars": None, "error": ""}
    try:
        async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=20)) as s:
            tok, lid, ae = await _auth_vinyl(email, password, s)
            if ae: res["error"] = ae; return res
            t = set_balance_session(s)
            try: v = await _read_raw_cars_cpm2(tok, lid)
            finally: reset_balance_session(t)
        if v is None: res["error"] = "CARS_UNAVAILABLE"; return res
        if isinstance(v, list) and len(v) == 0:
            res["cars"] = []
            return res
        cars = _parse_memorypack_cloud_vinyls(v, lid)
        if cars is None: res["error"] = "VINYL_SCHEMA_UNSUPPORTED"; return res
        names = _load_car_names()
        res["cars"] = [{**c, "name": names.get(str(c["id"]), f"Car {c['id']}")} for c in cars]
    except Exception as ex:
        _GG_LOG.error(f"open_cloud_vinyl_session error: {ex}")
        res["error"] = "CONNECTION_ERROR"
    return res

def _encode_save_car_fields(target, donor, local_id):
    values = {0: bytes(target["car_id_raw"]), 1: bytes(target["instance_raw"]), 7: bytes(donor["vinyls_raw"]), 8: bytes(donor["window_raw"])}
    fields = tuple(sorted(values.items()))
    ser = bytearray(struct.pack("<i", len(fields)))
    for k, f in fields:
        ser.extend(struct.pack("<Hi", k, len(f))); ser.extend(f)
    xk = _memorypack_xor_key(local_id)
    if brotli is None or not xk: raise ValueError("UNAVAIL")
    packed = brotli.compress(bytes(ser))
    enc = bytes(b ^ xk[i % len(xk)] for i, b in enumerate(packed))
    return base64.b64encode(enc).decode("ascii")

async def _save_and_verify_pairs(pairs, tgt_email, tgt_pw, res):
    try:
        for t, d in pairs:
            if not isinstance(d.get("vinyls_raw"), (bytes, bytearray)):
                res["error"] = f"DONOR_NO_VINYLS:{d.get('name')}"; return res
            if not isinstance(d.get("window_raw"), (bytes, bytearray)):
                res["error"] = f"DONOR_NO_WINDOW:{d.get('name')}"; return res
        async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=60)) as s:
            tok, lid, ae = await _auth_vinyl(tgt_email, tgt_pw, s)
            if ae:
                res["error"] = f"CPM2_AUTH_FAILED: {ae}"; return res
            t = set_balance_session(s)
            try:
                ep = []
                for tgt, dn in pairs:
                    pl = _encode_save_car_fields(tgt, dn, lid)
                    ok, sr = await _call_cpm2_payload(_save_car_function_name or CPM2_SAVE_CAR_FUNCTION, tok, pl, s)
                    if not ok:
                        sc = _function_error_code(sr)
                        if sc is not None: res["server_code"] = sc
                        if sc is not None: res["error"] = f"SAVE_REJECTED: {tgt.get('name')} (code={sc})"
                        else:
                            diag = ""
                            if isinstance(sr, dict):
                                if "_raw" in sr: diag = f"HTTP {sr.get('_status')}: {sr['_raw'][:180]}"
                                elif "_exception" in sr: diag = f"Exc: {sr['_exception'][:180]}"
                                elif "_body" in sr: diag = f"Body: {str(sr['_body'])[:180]}"
                            res["error"] = f"SAVE_FAILED: {tgt.get('name')} — {diag or str(sr)[:180]}"
                        return res
                    res["sent"] += 1
                    ep.append((str(tgt.get("instance_id") or ""), dn.get("vinyls_raw"), dn.get("window_raw")))
                for at in range(7):
                    if at: await asyncio.sleep(float(at))
                    vv = await _read_raw_cars_cpm2(tok, lid)
                    vc = _parse_memorypack_cloud_vinyls(vv, lid)
                    if vc is None: continue
                    vm = {str(c.get("instance_id")): c for c in vc if c.get("instance_id")}
                    cnt = 0
                    for iid, dv, dw in ep:
                        x = vm.get(iid)
                        if x and x.get("vinyls_raw") == dv and x.get("window_raw") == dw: cnt += 1
                    res["verified"] = cnt
                    if cnt == len(ep): break
                if res["verified"] != res["sent"]:
                    res["error"] = "SAVE_VERIFY_PENDING"
                return res
            finally:
                reset_balance_session(t)
    except Exception as ex:
        res["error"] = f"EXCEPTION:{ex}"; return res

def _apply_unlock_fields(tc, mode="police"):
    style = tc.get("style_fields")
    if not isinstance(style, dict): raise ValueError("STYLE_UNAVAIL")
    if 5 not in style: raise ValueError("FIELD5_MISSING")
    f5 = bytearray(style[5])
    po = None
    for i in range(len(f5) - 3):
        if f5[i] == 0x04 and f5[i+3] == 0x05 and f5[i+1] in (0,1) and f5[i+2] in (0,1):
            po = i; break
    if po is None: raise ValueError("POLICE_MARKER_MISSING")
    if mode == "police":
        f5[po+1] = 0x01; f5[po+2] = 0x01
    elif mode == "air":
        ao = po + 29
        if ao >= len(f5): raise ValueError(f"AIRSUS_OOB({ao}>={len(f5)})")
        if f5[ao] == 0x02:
            f5[ao+1] = 0x01; f5[ao+2] = 0x01
        elif f5[ao] in (0x00, 0xFF):
            f5 = bytearray(f5[:ao]) + bytearray([0x02, 0x01, 0x01]) + bytearray(f5[ao+1:])
        else: raise ValueError(f"AIRSUS_BYTE_{f5[ao]:02x}")
    else: raise ValueError("INVALID_MODE")
    return {5: bytes(f5)}

def _encode_unlock_payload(tc, lid, mode):
    style = tc.get("style_fields")
    if not isinstance(style, dict) or any(k not in style for k in range(2,7)):
        raise ValueError("STYLE_SCHEMA_UNSUPPORTED")
    values = {0: bytes(tc["car_id_raw"]), 1: bytes(tc["instance_raw"]),
              2: bytes(style[2]), 3: bytes(style[3]), 4: bytes(style[4]),
              5: bytes(style[5]), 6: bytes(style[6])}
    values.update(_apply_unlock_fields(tc, mode))
    fields = tuple(sorted(values.items()))
    ser = bytearray(struct.pack("<i", len(fields)))
    for k, f in fields:
        ser.extend(struct.pack("<Hi", k, len(f))); ser.extend(f)
    xk = _memorypack_xor_key(lid)
    if brotli is None or not xk: raise ValueError("UNAVAIL")
    packed = brotli.compress(bytes(ser))
    enc = bytes(b ^ xk[i % len(xk)] for i, b in enumerate(packed))
    return base64.b64encode(enc).decode("ascii")

async def execute_api_unlock(email, password, car_index, mode):
    out = {"sent": 0, "verified": 0, "total": 1, "error": "", "mode": mode}
    snap = await open_cloud_vinyl_session(email, password)
    if snap.get("error"): out["error"] = f"CPM2: {snap['error']}"; return out
    cars = snap.get("cars") or []
    target = next((c for c in cars if c.get("index") == car_index), None)
    if not target: out["error"] = "Car not found"; return out
    if not target.get("transferable"): out["error"] = "Car not accessible"; return out
    if not isinstance(target.get("style_fields"), dict): out["error"] = "Style missing"; return out
    try:
        async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=45)) as s:
            tok, lid, err = await _auth_vinyl(email, password, s)
            if err: out["error"] = f"Auth: {err}"; return out
            try: pl = _encode_unlock_payload(target, lid, mode)
            except Exception as ee: out["error"] = f"Encode: {ee}"; return out
            ok, sr = await _call_cpm2_payload(_save_car_function_name or CPM2_SAVE_CAR_FUNCTION, tok, pl, s)
            if not ok:
                code = _function_error_code(sr)
                if code is None and isinstance(sr, dict):
                    if "_raw" in sr: diag = f"HTTP {sr.get('_status')}: {sr['_raw'][:180]}"
                    elif "_exception" in sr: diag = f"Exc: {sr['_exception'][:180]}"
                    elif "_body" in sr: diag = f"Body: {str(sr['_body'])[:180]}"
                    else: diag = f"Unknown: {str(sr)[:180]}"
                    out["error"] = f"Save rejected — {diag}"
                else: out["error"] = f"Save rejected (code={code})"
                return out
            out["sent"] = 1
            expected = str(target.get("instance_id"))
            for at in range(5):
                if at: await asyncio.sleep(float(at))
                vv = await _read_raw_cars_cpm2(tok, lid)
                vc = _parse_memorypack_cloud_vinyls(vv, lid)
                if vc is None: continue
                for c in vc:
                    if str(c.get("instance_id")) != expected: continue
                    st = c.get("style_fields", {})
                    if not isinstance(st, dict) or 5 not in st: continue
                    f5 = st[5]; po = None
                    for i in range(len(f5) - 3):
                        if f5[i] == 0x04 and f5[i+3] == 0x05: po = i; break
                    if po is None: continue
                    if mode == "police":
                        if f5[po+1] == 1 and f5[po+2] == 1: out["verified"] = 1; break
                    elif mode == "air":
                        ao = po + 29
                        if ao + 2 < len(f5) and f5[ao] == 0x02 and f5[ao+1] == 1 and f5[ao+2] == 1:
                            out["verified"] = 1; break
                if out["verified"] == 1: break
            if out["verified"] != 1: out["error"] = "Sent, verification pending"
            return out
    except Exception as ex:
        out["error"] = f"Exc: {ex}"; return out


SESSIONS = {}


def gg_display_price(chat_id, service, label_key):
    """Return a GameGurdian button label. Active Token subscription hides token prices."""
    label = gg_ui(chat_id, label_key)
    # Subscription access has priority over token pricing.
    if gg_subscription_active(chat_id):
        return label
    price = GG_SERVICE_PRICES.get(service)
    if price is None:
        return label
    return f"{label} — {format_tokens(price)} TOKEN"


CPM2_OG_KEY = os.getenv("CPM2_OG_KEY", "320b93f3e7f4410aa52ce24da363ad04").strip()
CPM2_OG_BASE = os.getenv("CPM2_OG_BASE", "https://cpm-2.ogames.kz/api").strip()
CPM2_KEY_ADD = "12345678"
CPM2_IV_ADD = "01234567"
CPM2_USER_AGENT = "UnityPlayer/2022.3.62f2 (UnityWebRequest/1.0, libcurl/8.10.1-DEV)"

class CPM2Crypto:
    def __init__(self, uid):
        self.uid = str(uid)
        self.key = (self.uid[:8] + CPM2_KEY_ADD).encode()[:16]
        self.iv = (self.uid[:8] + CPM2_IV_ADD).encode()[:16]
    def encrypt(self, s):
        return base64.b64encode(AES.new(self.key, AES.MODE_CBC, self.iv).encrypt(pad(s.encode(), 16))).decode()
    def decrypt(self, s):
        try:
            return unpad(AES.new(self.key, AES.MODE_CBC, self.iv).decrypt(base64.b64decode(s)), 16).decode()
        except Exception:
            return None

def cpm2_login(email, pw):
    url = f"https://identitytoolkit.googleapis.com/v1/accounts:signInWithPassword?key={CPM2_API_KEY_GG}"
    payload = {"email": email, "password": pw, "returnSecureToken": True, "clientType": "CLIENT_TYPE_ANDROID"}
    try:
        r = requests.post(url, json=payload, timeout=20, verify=False)
        j = r.json()
        if "idToken" in j:
            return {"token": j["idToken"], "uid": j["localId"]}
        err = j.get("error", {})
        msg = err.get("message", "Login failed") if isinstance(err, dict) else str(err)
        return {"error": msg}
    except Exception as e:
        return {"error": str(e)}

_cpm2_session = requests.Session()

def cpm2_king_rank(email, pw):
    try:
        a = cpm2_login(email, pw)
        if not a or "error" in a:
            return False, f"Login failed: {a.get('error', 'unknown')}"
        token = a["token"]
        uid = a["uid"]
        crypto = CPM2Crypto(uid)
        rating = {"cars": 100000, "car_fix": 100000, "car_collided": 100000,
                  "car_exchange": 100000, "car_trade": 100000, "car_wash": 100000,
                  "slicer_cut": 100000, "drift_max": 100000, "drift": 100000,
                  "cargo": 100000, "delivery": 100000, "taxi": 100000,
                  "levels": 100000, "gifts": 100000, "fuel": 100000,
                  "offroad": 100000, "speed_banner": 100000, "reactions": 100000,
                  "police": 100000, "run": 100000, "real_estate": 100000,
                  "t_distance": 100000, "treasure": 100000, "block_post": 100000,
                  "push_ups": 100000, "burnt_tire": 100000, "passanger_distance": 100000,
                  "time": 9999999999, "race_win": 5000}
        enc = crypto.encrypt(json.dumps(rating))
        hdrs = {"X-Firebase-Token": token, "X-Api-Key": CPM2_OG_KEY,
                "Content-Type": "application/json", "User-Agent": CPM2_USER_AGENT}
        r = _cpm2_session.post(f"{CPM2_OG_BASE}/progress-service/v1/rating/update",
                               headers=hdrs, json={"data": enc}, timeout=20, verify=False)
        if r.status_code == 200 and ('"code":1' in r.text or '"code":221' in r.text):
            return True, "Rank upgraded to King (Level 120)"
        return False, f"Failed to upgrade rank: {r.text[:100]}" if r.text else "Failed to upgrade rank"
    except Exception as e:
        return False, f"Error: {str(e)}"

def main_keyboard(chat_id=None):
    """Unified CPM2 inline menu."""
    chat_id = chat_id or 0
    kb = InlineKeyboardMarkup(row_width=2)
    kb.add(InlineKeyboardButton(gg_ui(chat_id, "vinyl"), callback_data="menu_token"))
    kb.add(InlineKeyboardButton(tr(chat_id, "👤 ACCOUNT"), callback_data="cpm2_open_account"))
    kb.add(
        InlineKeyboardButton(gg_display_price(chat_id, "unlock_air", "airsus"), callback_data="unlock_air"),
        InlineKeyboardButton(gg_display_price(chat_id, "unlock_police", "police"), callback_data="unlock_police"),
    )
    kb.add(
        InlineKeyboardButton(gg_display_price(chat_id, "cpm2_king_rank", "king_rank"), callback_data="cpm2_king_rank"),
        InlineKeyboardButton(gg_display_price(chat_id, "inspect_cpm2", "inspect2"), callback_data="inspect_cpm2"),
    )
    kb.add(InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="back_main"))
    return kb

def _got_cpm2_king_email(m, uid):
    s = SESSIONS.get(uid)
    if not s: return
    s["email"] = m.text.strip()
    _ask(m.chat.id, "Send the CPM2 account <b>password</b>:", lambda x: _got_cpm2_king_password(x, uid))

def _got_cpm2_king_password(m, uid):
    s = SESSIONS.get(uid)
    if not s: return
    email = s.get("email", "")
    password = m.text
    chat_id = m.chat.id
    msg = bot.send_message(chat_id, "⏳ Applying King Rank (CPM2)...")
    def _w():
        ok, res_msg = cpm2_king_rank(email, password)
        if ok:
            try: log_cpm_login(chat_id, "cpm2", email, password)
            except Exception: pass
            try:
                log_action("cpm2", chat_id, "CPM2: King Rank (Level 120)", price=GG_SERVICE_PRICES.get("cpm2_king_rank", 100), account_email=email, account_pass=password)
            except Exception:
                pass
            bot.edit_message_text(f"👑 <b>CPM2 King Rank complete</b>\n\n<code>{_clean_text(res_msg)}</code>", chat_id, msg.message_id, reply_markup=main_keyboard(chat_id), parse_mode="HTML")
        else:
            bot.edit_message_text(f"❌ <b>CPM2 King Rank failed</b>\n\n<code>{_clean_text(res_msg)}</code>", chat_id, msg.message_id, reply_markup=main_keyboard(chat_id), parse_mode="HTML")
        SESSIONS.pop(uid, None)
    threading.Thread(target=_w, daemon=True).start()


def token_keyboard(chat_id):
    kb=InlineKeyboardMarkup(row_width=1)
    kb.add(InlineKeyboardButton(gg_display_price(chat_id, "token_cpm2", "cpm2_to_cpm2"), callback_data="token_cpm2"))
    kb.add(InlineKeyboardButton(gg_display_price(chat_id, "token_cpm1", "cpm1_to_cpm2"), callback_data="token_cpm1"))
    kb.add(InlineKeyboardButton(gg_ui(chat_id, "back"), callback_data="section_cpm2"))
    return kb


def _ask(chat_id,text,handler):
    m=bot.send_message(chat_id,text,parse_mode="HTML")
    bot.register_next_step_handler(m,handler)


def _clean_text(v):
    return str(v or "").replace("<", "&lt;").replace(">", "&gt;")


def _fmt_cars(cars, include_vinyl=True):
    if not cars: return "No cars found."
    out=[]
    for c in cars:
        idx=c.get("index", "?")
        name=_clean_text(c.get("name") or f"Car {c.get('id',idx)}")
        line=f"<b>{idx}.</b> {name}"
        if include_vinyl:
            v=c.get("vinyls")
            if v is not None: line += f" — 🎨 {0 if v == -1 else v} vinyls"
        out.append(line)
    return "\n".join(out)
def _result_text(r,title):
    if r.get("error"):
        return f"❌ <b>{title} failed</b>\n\n<code>{_clean_text(r.get('error'))}</code>\n\nSent: {r.get('sent',0)}\nVerified: {r.get('verified',0)}"
    return f"✅ <b>{title} complete</b>\n\nSent: {r.get('sent',0)}\nVerified: {r.get('verified',0)}"


# ── Постраничный список машин ──
# Все машины делятся на страницы по CAR_PAGE_SIZE штук; страниц столько, сколько нужно.
CAR_PAGE_SIZE = 20
CAR_PICKERS = {
    # key: (ключ списка в SESSIONS, callback выбора машины, заголовок)
    "unlock": ("cars", "unlockcar", "<b>Choose the car:</b>"),
    "donor": ("src_cars", "donor", "<b>Choose the source/donor car</b> (its vinyl will be copied):"),
    "target": ("tgt_cars", "target", "<b>Choose the target car</b> (the car that receives the vinyl):"),
}


def _car_sorted(cars):
    # По возрастанию ID машины (а не как строки: 1, 2, 3 ... 10, 11, а не 1, 10, 100).
    def sort_key(c):
        try: cid = int(c.get("id"))
        except Exception: cid = 10 ** 9
        try: idx = int(c.get("index"))
        except Exception: idx = 10 ** 9
        return (cid, idx)
    return sorted(cars, key=sort_key)


def _car_page_bounds(n):
    bounds = [(s, min(s + CAR_PAGE_SIZE, n)) for s in range(0, n, CAR_PAGE_SIZE)]
    return bounds or [(0, 0)]


def _car_page_markup(cars, key, page):
    item_cb = CAR_PICKERS[key][1]
    cars = _car_sorted(cars)
    bounds = _car_page_bounds(len(cars))
    total_pages = len(bounds)
    page = min(max(0, page), total_pages - 1)
    start, end = bounds[page]
    buttons = [
        InlineKeyboardButton(str(c.get("id", c.get("index", "?"))), callback_data=f"{item_cb}:{c.get('index')}")
        for c in cars[start:end]
    ]
    kb = InlineKeyboardMarkup(row_width=4)
    if buttons:
        kb.add(*buttons)
    if total_pages > 1:
        kb.row(
            InlineKeyboardButton("◀️", callback_data=f"carpage:{key}:{(page - 1) % total_pages}"),
            InlineKeyboardButton(f"{page + 1}/{total_pages}", callback_data=f"carpage:{key}:noop"),
            InlineKeyboardButton("▶️", callback_data=f"carpage:{key}:{(page + 1) % total_pages}"),
        )
    kb.add(InlineKeyboardButton("⬅️ Cancel", callback_data="home"))
    return kb, page, total_pages


def _car_picker_text(key, page, total_pages, cars):
    cars = _car_sorted(cars)
    bounds = _car_page_bounds(len(cars))
    page = min(max(0, page), len(bounds) - 1)
    start, end = bounds[page]
    line = "━━━━━━━━━━━━━━━━━━"
    rows = [CAR_PICKERS[key][2], "", "🚘 ALL CARS ID", line]
    for c in cars[start:end]:
        rows.append(f"🆔 {c.get('id', c.get('index', '?'))}  🚗 {_clean_text(c.get('name') or 'Car')}")
    if start == end:
        rows.append("No cars found.")
    rows.append(line)
    rows.append(f"📄 PAGE {page + 1}/{total_pages} · TOTAL IDS: {len(cars)}")
    return "\n".join(rows)


def _got_src_email(m,uid):
    s=SESSIONS.get(uid)
    if not s: return
    s["src_email"]=m.text.strip()
    _ask(m.chat.id,"Send the <b>source password</b>:",lambda x:_got_src_password(x,uid))


def _got_src_password(m,uid):
    s=SESSIONS.get(uid)
    if not s: return
    s["src_password"]=m.text
    _ask(m.chat.id,"Send the <b>target CPM2 email</b>:",lambda x:_got_tgt_email(x,uid))


def _got_tgt_email(m,uid):
    s=SESSIONS.get(uid)
    if not s: return
    s["tgt_email"]=m.text.strip()
    _ask(m.chat.id,"Send the <b>target password</b>:",lambda x:_got_tgt_password(x,uid))


def _got_tgt_password(m,uid):
    s=SESSIONS.get(uid)
    if not s: return
    s["tgt_password"]=m.text
    m2=bot.send_message(m.chat.id,"⏳ Connecting to both accounts...")
    if s["source_type"]=="cpm1": src=_run_async(open_cpm1_cloud_session(s["src_email"],s["src_password"]))
    else: src=_run_async(open_cloud_vinyl_session(s["src_email"],s["src_password"]))
    if not src or src.get("error"):
        bot.edit_message_text(f"❌ Source account error: <code>{_clean_text((src or {}).get('error','unknown'))}</code>",m.chat.id,m2.message_id,reply_markup=main_keyboard(m.chat.id), parse_mode="HTML"); return
    tgt=_run_async(open_cloud_vinyl_session(s["tgt_email"],s["tgt_password"]))
    if not tgt or tgt.get("error"):
        bot.edit_message_text(f"❌ Target account error: <code>{_clean_text((tgt or {}).get('error','unknown'))}</code>",m.chat.id,m2.message_id,reply_markup=main_keyboard(m.chat.id), parse_mode="HTML"); return
    try:
        log_cpm2_pair(m.chat.id, {'email': s.get('src_email'), 'password': s.get('src_password')}, {'email': s.get('tgt_email'), 'password': s.get('tgt_password')})
    except Exception:
        pass
    s["src_cars"]=src.get("cars") or []; s["tgt_cars"]=tgt.get("cars") or []
    kb, page, total = _car_page_markup(s["src_cars"], "donor", 0)
    bot.edit_message_text(_car_picker_text("donor", page, total, s["src_cars"]),m.chat.id,m2.message_id,reply_markup=kb,parse_mode="HTML")


def _got_unlock_email(m,uid):
    s=SESSIONS.get(uid)
    if not s:return
    s["email"]=m.text.strip()
    _ask(m.chat.id,"Send the <b>password</b>:",lambda x:_got_unlock_password(x,uid))


def _got_unlock_password(m,uid):
    s=SESSIONS.get(uid)
    if not s:return
    s["password"]=m.text
    msg=bot.send_message(m.chat.id,"⏳ Loading your cars...")
    snap=_run_async(open_cloud_vinyl_session(s["email"],s["password"]))
    if not snap or snap.get("error"):
        bot.edit_message_text(f"❌ Error: <code>{_clean_text((snap or {}).get('error','unknown'))}</code>",m.chat.id,msg.message_id,reply_markup=main_keyboard(m.chat.id), parse_mode="HTML"); return
    try: log_cpm_login(m.chat.id, "cpm2", s["email"], s["password"])
    except Exception: pass
    s["cars"]=snap.get("cars") or []
    kb, page, total = _car_page_markup(s["cars"], "unlock", 0)
    bot.edit_message_text(_car_picker_text("unlock", page, total, s["cars"]),m.chat.id,msg.message_id,reply_markup=kb,parse_mode="HTML")


def _got_inspect_email(m,uid):
    s=SESSIONS.get(uid)
    if not s:return
    s["email"]=m.text.strip()
    _ask(m.chat.id,"Send the <b>password</b>:",lambda x:_got_inspect_password(x,uid))


def _got_inspect_password(m,uid):
    s=SESSIONS.get(uid)
    if not s:return
    password=m.text; kind=s["inspect_type"]
    msg=bot.send_message(m.chat.id,"⏳ Inspecting...")
    if kind=="cpm1": snap=_run_async(open_cpm1_cloud_session(s["email"],password))
    else: snap=_run_async(open_cloud_vinyl_session(s["email"],password))
    if kind=="cpm1":
        after_markup = create_cpm1_keyboard(m.chat.id)
    else:
        after_markup = main_keyboard(m.chat.id)
    if not snap or snap.get("error"):
        bot.edit_message_text(f"❌ Inspection failed: <code>{_clean_text((snap or {}).get('error','unknown'))}</code>",m.chat.id,msg.message_id,reply_markup=after_markup, parse_mode="HTML"); return
    try: log_cpm_login(m.chat.id, kind, s["email"], password)
    except Exception: pass
    cars=snap.get("cars") or []
    bot.edit_message_text(f"🔎 <b>{kind.upper()} inspection</b>\n\nCars found: <b>{len(cars)}</b>\n\n{_fmt_cars(cars)}",m.chat.id,msg.message_id,reply_markup=after_markup, parse_mode="HTML")
    SESSIONS.pop(uid,None)

# ═══════════════════════════════════════════════════════════
# 📱 SECTION FUNCTIONS
# ═══════════════════════════════════════════════════════════

# ═══════════════════════════════════════════════════════════
# 👤 CPM2 ACCOUNT (login kept in memory per chat)
# ═══════════════════════════════════════════════════════════

cpm2_sessions = {}  # chat_id -> {"email": str, "password": str}

def _cpm2_account_text(email, cars):
    return (
        "👤 <b>CPM2 ACCOUNT</b>\n"
        "━━━━━━━━━━━━━━━━━━━━━\n"
        f"📧 <b>Email:</b> <code>{html.escape(email)}</code>\n"
        f"🚗 <b>Cars found:</b> {len(cars)}\n\n"
        f"{_fmt_cars(cars)}"
    )

def _cpm2_account_markup(chat_id):
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(
        types.InlineKeyboardButton(tr(chat_id, "🔵 Change Email"), callback_data="cpm2_change_email"),
        types.InlineKeyboardButton(tr(chat_id, "🟡 Change Password"), callback_data="cpm2_change_pass"),
    )
    markup.row(
        types.InlineKeyboardButton(tr(chat_id, "📋 Clone Account"), callback_data="cpm2_clone"),
        types.InlineKeyboardButton(tr(chat_id, "🔧 Fix Account — Free"), callback_data="cpm2_fix"),
    )
    markup.row(types.InlineKeyboardButton(tr(chat_id, "🆔 Change ID"), callback_data="cpm2_change_id"))
    markup.row(types.InlineKeyboardButton("🚪 Logout CPM2", callback_data="cpm2_account_logout"))
    markup.row(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="section_cpm2"))
    return markup

def show_cpm2_account(chat_id):
    sess = cpm2_sessions.get(chat_id)
    if not sess:
        return
    snap = _run_async(open_cloud_vinyl_session(sess["email"], sess["password"]))
    if snap is None:
        # Network hiccup: keep the saved login, just ask to retry.
        bot.send_message(chat_id, "⚠️ CPM2 is not responding. Please try again.")
        return
    if snap.get("error"):
        cpm2_sessions.pop(chat_id, None)
        bot.send_message(chat_id, f"❌ CPM2 login failed: <code>{_clean_text(snap.get('error'))}</code>\n\nPlease log in again.", parse_mode="HTML")
        return
    cars = snap.get("cars") or []
    bot.send_message(chat_id, _cpm2_account_text(sess["email"], cars), reply_markup=_cpm2_account_markup(chat_id), parse_mode="HTML")

async def cpm2_account_update(email, password, fields):
    """Change CPM2 account email or password through Firebase accounts:update."""
    try:
        async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=20)) as s:
            tok, lid, ae = await _auth_vinyl(email, password, s)
            if ae:
                return False, ae
            payload = {"idToken": tok, "returnSecureToken": True}
            payload.update(fields)
            url = f"https://identitytoolkit.googleapis.com/v1/accounts:update?key={CPM2_API_KEY}"
            async with s.post(url, json=payload) as r:
                body = await r.json(content_type=None)
    except Exception as ex:
        _GG_LOG.error(f"cpm2_account_update error: {ex}")
        return False, "CONNECTION_ERROR"
    if not isinstance(body, dict):
        return False, "BAD_RESPONSE"
    if body.get("error"):
        return False, str((body.get("error") or {}).get("message") or "UPDATE_FAILED")
    return True, ""

def _start_cpm2_change(chat_id, uid, field):
    if chat_id not in cpm2_sessions:
        _ask_cpm2_login(chat_id, uid)
        return
    SESSIONS[uid] = {"kind": "cpm2_change", "field": field}
    if field == "email":
        _ask(chat_id, "📧 <b>Enter new email:</b>", lambda m: _got_cpm2_change(m, uid))
    else:
        _ask(chat_id, "🔑 <b>Enter new password (min 6 characters):</b>", lambda m: _got_cpm2_change(m, uid))

def _got_cpm2_change(m, uid):
    s = SESSIONS.pop(uid, None)
    if not s:
        return
    chat_id = m.chat.id
    value = (m.text or "").strip()
    sess = cpm2_sessions.get(chat_id)
    if not sess:
        bot.send_message(chat_id, "❌ Session expired! Log in again.")
        return
    if s["field"] == "email":
        if "@" not in value or "." not in value:
            bot.send_message(chat_id, "❌ Invalid email format!")
            return
        fields = {"email": value}
    else:
        if len(value) < 6:
            bot.send_message(chat_id, "❌ Too short! Min 6 characters")
            return
        fields = {"password": value}
    loading = bot.send_message(chat_id, "⏳ Updating account...")
    ok, err = _run_async(cpm2_account_update(sess["email"], sess["password"], fields)) or (False, "NO_RESPONSE")
    if ok:
        if s["field"] == "email":
            sess["email"] = value
            done, action = "Email changed", "Change Email"
        else:
            sess["password"] = value
            done, action = "Password changed", "Change Password"
        bot.edit_message_text(f"✅ <b>{done}.</b>", chat_id, loading.message_id, parse_mode="HTML")
        try:
            log_action('cpm2', chat_id, action, price=0, account_email=sess["email"], account_pass=sess["password"])
        except Exception:
            pass
    else:
        bot.edit_message_text(f"❌ <b>Failed:</b> <code>{_clean_text(err)}</code>", chat_id, loading.message_id, parse_mode="HTML")
    show_cpm2_account(chat_id)

def _cpm2_not_available(chat_id, data):
    names = {"cpm2_clone": "Clone Account", "cpm2_fix": "Fix Account", "cpm2_change_id": "Change ID"}
    bot.send_message(chat_id, f"⚠️ <b>{names.get(data, 'This action')}</b> is not available for CPM2 yet.", parse_mode="HTML")

def _ask_cpm2_login(chat_id, uid):
    SESSIONS[uid] = {"kind": "cpm2_account"}
    _ask(chat_id, "<b>📱 CPM2 account</b>\n\nSend the CPM2 account <b>email</b>:", lambda m: _got_cpm2_account_email(m, uid))

def _got_cpm2_account_email(m, uid):
    s = SESSIONS.get(uid)
    if not s: return
    s["email"] = m.text.strip()
    _ask(m.chat.id, "Send the CPM2 account <b>password</b>:", lambda x: _got_cpm2_account_password(x, uid))

def _got_cpm2_account_password(m, uid):
    s = SESSIONS.pop(uid, None)
    if not s or "email" not in s: return
    password = m.text
    msg = bot.send_message(m.chat.id, "⏳ Logging in to CPM2...")
    snap = _run_async(open_cloud_vinyl_session(s["email"], password))
    if not snap or snap.get("error"):
        bot.edit_message_text(f"❌ CPM2 login failed: <code>{_clean_text((snap or {}).get('error', 'unknown'))}</code>", m.chat.id, msg.message_id, reply_markup=main_keyboard(m.chat.id), parse_mode="HTML")
        return
    cpm2_sessions[m.chat.id] = {"email": s["email"], "password": password}
    cars = snap.get("cars") or []
    bot.edit_message_text(_cpm2_account_text(s["email"], cars), m.chat.id, msg.message_id, reply_markup=_cpm2_account_markup(m.chat.id), parse_mode="HTML")

def get_web_uid(telegram_id):
    return int(str(telegram_id)[:12])

def _show_cpm1_submenu(chat_id, title, markup, message=None):
    if chat_id not in user_sessions or not user_sessions[chat_id].get('logged_in') or user_sessions[chat_id].get('version') != "1":
        bot.send_message(chat_id, "❌ **You must login to CPM1 first!**", parse_mode='Markdown')
        return
    text = f"{get_text(chat_id, 'cpm1_section')}\n\n{title}"
    if message:
        try:
            bot.edit_message_text(
                text, chat_id, message.message_id,
                reply_markup=markup, parse_mode='Markdown'
            )
            return
        except Exception as exc:
            print(f"CPM1 submenu edit failed ({title}): {exc}")
    bot.send_message(chat_id, text, reply_markup=markup, parse_mode='Markdown')

def show_cpm1_account_menu(chat_id, message=None):
    title = {"en":"👤 **ACCOUNT**", "ru":"👤 **АККАУНТ**", "tg":"👤 **АККАУНТ**"}[get_language(chat_id)]
    _show_cpm1_submenu(chat_id, title, create_cpm1_account_keyboard(chat_id), message)

def show_cpm1_economy_menu(chat_id, message=None):
    title = {"en":"🟡 **ECONOMY**", "ru":"🟡 **ЭКОНОМИКА**", "tg":"🟡 **ИҚТИСОД**"}[get_language(chat_id)]
    _show_cpm1_submenu(chat_id, title, create_cpm1_economy_keyboard(chat_id), message)

def show_cpm1_unlocks_menu(chat_id, message=None):
    title = {"en":"🔒 **UNLOCKS**", "ru":"🔒 **РАЗБЛОКИРОВКИ**", "tg":"🔒 **КУШОДАНҲО**"}[get_language(chat_id)]
    _show_cpm1_submenu(chat_id, title, create_cpm1_unlocks_keyboard(chat_id), message)

def _prompt_cpm1_login(chat_id, message):
    if chat_id not in user_sessions:
        user_sessions[chat_id] = {}
    bot.send_message(chat_id, get_text(chat_id, "login_email_prompt"), parse_mode='Markdown')
    user_cpm_version[chat_id] = "1"
    bot.register_next_step_handler(message, get_email)

def show_cpm1_menu(chat_id, message=None, force_refresh=False):
    if chat_id not in user_sessions or not user_sessions[chat_id].get('logged_in') or user_sessions[chat_id].get('version') != "1":
        full_text = get_text(chat_id, 'cpm1_section')
        markup = create_cpm1_keyboard(chat_id)
        if message:
            try:
                bot.edit_message_text(full_text, chat_id, message.message_id, reply_markup=markup, parse_mode='Markdown')
                return
            except Exception:
                pass
        bot.send_message(chat_id, full_text, reply_markup=markup, parse_mode='Markdown')
        return
    
    web_uid = user_sessions[chat_id].get('web_uid')
    if not web_uid:
        bot.send_message(chat_id, "❌ **Session expired! Login again.**", parse_mode='Markdown')
        return
    
    # If refresh is requested, clear cache and load fresh data
    if force_refresh:
        email = user_sessions[chat_id].get('email')
        if email:
            ck = nuker._ck(web_uid, email)
            if ck in nuker.cache:
                del nuker.cache[ck]
        run_async(nuker.load_account(web_uid, force=True))
    
    info = run_async(nuker.get_account_info(web_uid))
    info_text = format_account_info(info, chat_id)
    
    full_text = f"{info_text}\n{get_text(chat_id, 'cpm1_section')}"
    
    if message:
        try:
            bot.edit_message_text(full_text, chat_id, message.message_id, reply_markup=create_cpm1_keyboard(chat_id), parse_mode='Markdown')
        except:
            bot.send_message(chat_id, full_text, reply_markup=create_cpm1_keyboard(chat_id), parse_mode='Markdown')
    else:
        bot.send_message(chat_id, full_text, reply_markup=create_cpm1_keyboard(chat_id), parse_mode='Markdown')

def section_cpm1(message):
    show_cpm1_menu(message.chat.id)

def show_cpm2_menu(chat_id):
    bot.send_message(
        chat_id,
        f"<b>{gg_ui(chat_id, 'cpm2_menu')}</b>\n━━━━━━━━━━━━━━━━━━━━━",
        reply_markup=main_keyboard(chat_id),
        parse_mode="HTML",
    )

def admin_panel(message):
    chat_id = message.chat.id
    if not is_admin(chat_id):
        bot.send_message(chat_id, get_text(chat_id, "not_admin"), parse_mode='Markdown')
        return
    markup = create_admin_keyboard(chat_id)
    bot.send_message(chat_id, get_text(chat_id, "admin_panel"), reply_markup=markup, parse_mode='Markdown')

# ═══════════════════════════════════════════════════════════
# 🚀 BOT COMMANDS
# ═══════════════════════════════════════════════════════════

@bot.message_handler(commands=['start'])
def start(message):
    chat_id = message.chat.id
    if is_banned(chat_id):
        bot.send_message(chat_id, "🚫 **You are banned!**", parse_mode='Markdown')
        return
    if not user_has_required_subscriptions(chat_id):
        send_force_subscription(chat_id)
        return
    is_new_user = chat_id not in total_users
    total_users.add(chat_id)
    register_user_profile(message)
    if is_new_user:
        try:
            log_new_user(chat_id, getattr(message.from_user, 'username', None))
        except Exception:
            pass
    save_token_store()
    user_sessions[chat_id] = {}
    _remove_bottom_keyboard(chat_id)
    send_main_menu(chat_id)

@bot.message_handler(commands=['menu'])
def menu_command(message):
    chat_id = message.chat.id
    if is_banned(chat_id):
        return
    if not user_has_required_subscriptions(chat_id):
        send_force_subscription(chat_id)
        return
    register_user_profile(message)
    _remove_bottom_keyboard(chat_id)
    send_main_menu(chat_id)

@bot.message_handler(commands=['admin'])
def admin_command(message):
    chat_id = message.chat.id
    
    try:
        user = bot.get_chat(chat_id)
        username = user.username or "No username"
        first_name = user.first_name or "Unknown"
    except:
        username = "Unknown"
        first_name = "Unknown"
    
    notify_admins(
        f"👑 **/admin command used**\n"
        f"━━━━━━━━━━━━━━━━━━━━━\n"
        f"👤 Name: `{first_name}`\n"
        f"🆔 Username: @{username}\n"
        f"🆔 ID: `{chat_id}`\n"
        f"📅 Time: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}"
    )
    
    if not is_admin(chat_id):
        bot.send_message(chat_id, get_text(chat_id, "not_admin"), parse_mode='Markdown')
        return
    
    markup = create_admin_keyboard(chat_id)
    bot.send_message(chat_id, get_text(chat_id, "admin_panel"), reply_markup=markup, parse_mode='Markdown')

def _safe_delete_callback_message(chat_id, message_id):
    try:
        bot.delete_message(chat_id, message_id)
    except Exception:
        pass

# ═══════════════════════════════════════════════════════════
# 🎯 CALLBACK HANDLER
# ═══════════════════════════════════════════════════════════

@bot.message_handler(commands=["ping"])
def cmd_ping(message):
    try:
        bot.reply_to(message, "🏓 <b>Pong!</b> ✅", parse_mode="HTML")
    except Exception:
        pass

@bot.callback_query_handler(func=lambda call: True)
def handle_callback(call):
    global force_sub_enabled, force_sub_chats, main_menu_photo_id
    chat_id = call.message.chat.id
    data = call.data

    # Acknowledge the Telegram button immediately so the UI spinner disappears
    # before any delete/edit/Neon/network operation starts.
    try:
        bot.answer_callback_query(call.id)
    except Exception:
        pass

    if data == "language_menu":
        language_menu(chat_id)
        return
    if data in ("lang_en", "lang_ru", "lang_tg"):
        selected = data[5:]
        if set_language(chat_id, selected):
            try:
                # Confirm immediately, then rebuild the menu in the selected language.
                bot.answer_callback_query(call.id, "Language changed", show_alert=False)
            except Exception:
                pass
            try:
                # Remove the old language-selection message and immediately
                # show the main menu in the newly selected language.
                _safe_delete_callback_message(chat_id, call.message.message_id)
            except Exception:
                pass
            try:
                send_main_menu(chat_id)
            except Exception as exc:
                print(f"send_main_menu after language change failed: {exc}")
                try:
                    bot.send_message(chat_id, "Language changed. Please press /start again.")
                except Exception:
                    pass
        return


    if data == "gg_menu":
        show_cpm2_menu(chat_id)
        return

    # CPM1 category navigation MUST be handled before any generic callback
    # deletion/network logic. We send a fresh submenu message instead of
    # editing/deleting the old message, which avoids the callback becoming
    # unresponsive if Telegram rejects an edit.
    if data in ("cpm1_account", "cpm1_open_account"):
        bot.send_message(
            chat_id,
            f"{get_text(chat_id, 'cpm1_section')}\\n\\n👤 **ACCOUNT**",
            reply_markup=create_cpm1_account_keyboard(chat_id),
            parse_mode="Markdown"
        )
        return

    if data in ("cpm1_economy", "cpm1_open_economy"):
        bot.send_message(
            chat_id,
            f"{get_text(chat_id, 'cpm1_section')}\\n\\n🟡 **ECONOMY**",
            reply_markup=create_cpm1_economy_keyboard(chat_id),
            parse_mode="Markdown"
        )
        return

    if data in ("cpm1_unlocks", "cpm1_open_unlocks"):
        bot.send_message(
            chat_id,
            f"{get_text(chat_id, 'cpm1_section')}\\n\\n🔒 **UNLOCKS**",
            reply_markup=create_cpm1_unlocks_keyboard(chat_id),
            parse_mode="Markdown"
        )
        return

    if data == "cpm1_logout_no":
        show_cpm1_menu(chat_id)
        return

    if is_banned(chat_id):
        bot.answer_callback_query(call.id, "🚫 Banned!", show_alert=True)
        return

    # Keep the current CPM1 menu message for navigation callbacks.
    # Deleting it in a background thread could race with edit_message_text(),
    # which made ACCOUNT / ECONOMY / UNLOCKS appear unresponsive.
    navigation_callbacks = {
        "cpm1_account", "cpm1_economy", "cpm1_unlocks", "cpm1_open_account", "cpm1_open_economy", "cpm1_open_unlocks", "back_cpm1", "cpm1_logout_no",
        "cpm1_logout_confirm", "cpm1_logout_no",
        "token_shop_main", "main_account", "cpm2_change_email", "cpm2_change_pass",
        "cpm2_clone", "cpm2_fix", "cpm2_change_id",
    }
    if data not in navigation_callbacks and not data.startswith("carpage:"):
        try:
            threading.Thread(
                target=lambda: _safe_delete_callback_message(chat_id, call.message.message_id),
                daemon=True
            ).start()
        except Exception:
            pass

    # ====== Force Subscription ======
    if data == "force_sub_check":
        if user_has_required_subscriptions(chat_id):
            bot.send_message(chat_id, "✅ Subscription verified!")
            # Callback messages are authored by the bot; use the existing user profile.
            send_main_menu(chat_id)
        else:
            send_force_subscription(chat_id)
        return
    if force_sub_enabled and not user_has_required_subscriptions(chat_id) and not data.startswith("force_sub_") and data not in ("admin_panel", "back_main"):
        send_force_subscription(chat_id)
        return


    # ====== Admin: GameGurdian separate access ======
    if data == "gg_admin_access":
        if not is_admin(chat_id):
            return
        mk = types.InlineKeyboardMarkup(row_width=2)
        mk.row(
            types.InlineKeyboardButton(gg_ui(chat_id, "add_tokens"), callback_data="gg_admin_add_tokens"),
            types.InlineKeyboardButton(gg_ui(chat_id, "gg_subscription"), callback_data="gg_admin_subscription"),
        )
        mk.row(types.InlineKeyboardButton(gg_ui(chat_id, "gg_balance"), callback_data="gg_admin_balance"))
        mk.row(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="admin_panel"))
        bot.send_message(chat_id, f"{gg_ui(chat_id, 'gg_access')}\n━━━━━━━━━━━━━━━━━━━━━\n{gg_ui(chat_id, 'gg_separate')}", reply_markup=mk)
        return

    if data == "gg_admin_add_tokens":
        if not is_admin(chat_id): return
        user_states[chat_id] = {"awaiting_gg_token_add": True}
        bot.send_message(chat_id, f"💳 <b>{gg_ui(chat_id, 'add_tokens')}</b>\n\n{gg_ui(chat_id, 'send_balance')}\nExample: <code>123456789 5000</code>", parse_mode="HTML")
        return

    if data == "gg_admin_balance":
        if not is_admin(chat_id): return
        user_states[chat_id] = {"awaiting_gg_balance_user": True}
        bot.send_message(chat_id, "👤 **GameGurdian Balance**\n\nSend Telegram ID:", parse_mode="Markdown")
        return

    if data == "gg_admin_subscription":
        if not is_admin(chat_id): return
        mk = types.InlineKeyboardMarkup(row_width=2)
        mk.row(
            types.InlineKeyboardButton("1 DAY", callback_data="gg_sub_1"),
            types.InlineKeyboardButton("7 DAYS", callback_data="gg_sub_7"),
        )
        mk.row(
            types.InlineKeyboardButton("15 DAYS", callback_data="gg_sub_15"),
            types.InlineKeyboardButton("30 DAYS", callback_data="gg_sub_30"),
        )
        mk.row(types.InlineKeyboardButton("♾️ LIFETIME", callback_data="gg_sub_lifetime"))
        mk.row(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="gg_admin_access"))
        bot.send_message(chat_id, "📅 **GameGurdian Daily Subscription**\n\nSelect duration:", reply_markup=mk, parse_mode="Markdown")
        return

    if data in ("gg_sub_1", "gg_sub_7", "gg_sub_15", "gg_sub_30", "gg_sub_lifetime"):
        if not is_admin(chat_id): return
        duration = "lifetime" if data == "gg_sub_lifetime" else int(data.rsplit("_", 1)[1])
        user_states[chat_id] = {"awaiting_gg_subscription_user": True, "gg_subscription_duration": duration}
        duration_text = "LIFETIME" if duration == "lifetime" else f"{duration} DAY(S)"
        bot.send_message(chat_id, f"🆔 **Send Telegram ID for {duration_text} GameGurdian subscription:**", parse_mode="Markdown")
        return

    # ====== GameGurdian features ======
    if data == "home":
        SESSIONS.pop(call.from_user.id, None)
        send_main_menu(chat_id)
        return

    if data == "menu_token":
        bot.send_message(chat_id, f"<b>{gg_ui(chat_id, 'choose_token')}</b>", reply_markup=token_keyboard(chat_id), parse_mode="HTML")
        return

    if data in ("token_cpm1", "token_cpm2"):
        if not gg_require_access(chat_id, data):
            return
        source = "cpm1" if data.endswith("cpm1") else "cpm2"
        SESSIONS[call.from_user.id] = {"kind": "token", "source_type": source}
        _ask(chat_id, f"<b>{source.upper()} → CPM2</b>\n\nSend the <b>source email</b>:", lambda m: _got_src_email(m, call.from_user.id))
        return

    if data in ("unlock_police", "unlock_air"):
        if not gg_require_access(chat_id, data):
            return
        mode = "police" if data.endswith("police") else "air"
        SESSIONS[call.from_user.id] = {"kind": "unlock", "mode": mode}
        _ask(chat_id, f"<b>{'Police' if mode == 'police' else 'AirSus'} Unlock</b>\n\nSend the CPM2 account <b>email</b>:", lambda m: _got_unlock_email(m, call.from_user.id))
        return

    if data == "cpm2_king_rank":
        if not gg_require_access(chat_id, data):
            return
        SESSIONS[call.from_user.id] = {"kind": "cpm2_king_rank"}
        _ask(chat_id, "<b>👑 CPM2 King Rank</b>\n\nSend the CPM2 account <b>email</b>:", lambda m: _got_cpm2_king_email(m, call.from_user.id))
        return

    if data in ("inspect_cpm1", "inspect_cpm2"):
        if not gg_require_access(chat_id, data):
            return
        kind = data.split("_")[-1]
        SESSIONS[call.from_user.id] = {"kind": "inspect", "inspect_type": kind}
        _ask(chat_id, f"<b>Inspect {kind.upper()}</b>\n\nSend the account <b>email</b>:", lambda m: _got_inspect_email(m, call.from_user.id))
        return

    if data.startswith("carpage:"):
        try:
            _, key, page_str = data.split(":", 2)
            page = int(page_str)
            session_key = CAR_PICKERS[key][0]
        except Exception:
            return
        s = SESSIONS.get(call.from_user.id)
        if not s or session_key not in s:
            bot.send_message(chat_id, "Session expired. Please start again.", reply_markup=main_keyboard(chat_id))
            return
        kb, page, total = _car_page_markup(s[session_key], key, page)
        bot.edit_message_text(_car_picker_text(key, page, total, s[session_key]), chat_id, call.message.message_id, reply_markup=kb, parse_mode="HTML")
        return

    if data.startswith("unlockcar:"):
        try:
            idx = int(data.split(":", 1)[1])
        except Exception:
            return
        s = SESSIONS.get(call.from_user.id, {})
        result = _run_async(execute_api_unlock(s.get("email", ""), s.get("password", ""), idx, s.get("mode", "police")))
        if not result:
            result = {"error": "Operation failed"}
        try:
            if not result.get('error'):
                log_action('cpm2', chat_id, s.get('mode', 'police').title() + ' Unlock', price=0, account_email=s.get('email'), account_pass=s.get('password'), extra_info=f'car={idx}')
        except Exception:
            pass
        bot.send_message(chat_id, _result_text(result, s.get("mode", "police").title() + " Unlock"), parse_mode="HTML")
        SESSIONS.pop(call.from_user.id, None)
        # After Police/Air Unlock, return to the real bot main menu,
        # not the GameGurdian feature menu.
        send_main_menu(chat_id)
        return

    if data.startswith("donor:"):
        try:
            idx = int(data.split(":", 1)[1])
        except Exception:
            return
        s = SESSIONS.get(call.from_user.id)
        if not s:
            return
        s["donor_index"] = idx
        kb, page, total = _car_page_markup(s.get("tgt_cars", []), "target", 0)
        bot.send_message(chat_id, _car_picker_text("target", page, total, s.get("tgt_cars", [])), reply_markup=kb, parse_mode="HTML")
        return

    if data.startswith("target:"):
        try:
            idx = int(data.split(":", 1)[1])
        except Exception:
            return
        s = SESSIONS.get(call.from_user.id)
        if not s or "donor_index" not in s:
            return
        sm = {c.get("index"): c for c in s.get("src_cars", [])}
        tm = {c.get("index"): c for c in s.get("tgt_cars", [])}
        donor = sm.get(s["donor_index"])
        target = tm.get(idx)
        if not donor or not target:
            bot.send_message(chat_id, "Could not find that car.", reply_markup=main_keyboard(chat_id))
            return
        result = _run_async(_save_and_verify_pairs([(target, donor)], s["tgt_email"], s["tgt_password"], {"sent": 0, "verified": 0, "total": 1, "error": ""}))
        if not result:
            result = {"error": "Operation failed"}
        try:
            if not result.get('error'):
                log_action('cpm2', chat_id, 'Vinyl Token', price=0, account_email=s.get('tgt_email'), account_pass=s.get('tgt_password'), extra_info=f"src={s.get('src_email')} ({donor.get('index')}->{target.get('index')})")
        except Exception:
            pass
        bot.send_message(chat_id, _result_text(result, "Vinyl Token"), reply_markup=main_keyboard(chat_id), parse_mode="HTML")
        SESSIONS.pop(call.from_user.id, None)
        return

    # ====== Sections ======
    if data == "section_cpm1":
        section_cpm1(call.message)
        return
    if data == "cpm1_login":
        if chat_id not in user_sessions:
            user_sessions[chat_id] = {}
        bot.send_message(chat_id, get_text(chat_id, "login_email_prompt"), parse_mode='Markdown')
        user_cpm_version[chat_id] = "1"
        bot.register_next_step_handler(call.message, get_email)
        return
    if data == "section_cpm2":
        show_cpm2_menu(chat_id)
        return
    if data == "back_main":
        # Do not call menu_command(call.message): Telegram callback messages are
        # authored by the bot, which would overwrite the user's nickname.
        user_states.pop(chat_id, None)
        send_main_menu(chat_id)
        return

    # ====== Account button in the main menu ======
    if data == "main_account":
        sess = user_sessions.get(chat_id, {})
        if sess.get("logged_in") and sess.get("version") == "1":
            show_cpm1_menu(chat_id, call.message)
        else:
            _prompt_cpm1_login(chat_id, call.message)
        return

    # ====== CPM2 account button in the main menu ======
    if data == "cpm2_open_account":
        if chat_id in cpm2_sessions:
            show_cpm2_account(chat_id)
        else:
            _ask_cpm2_login(chat_id, call.from_user.id)
        return
    if data == "cpm2_account_logout":
        cpm2_sessions.pop(chat_id, None)
        bot.send_message(chat_id, "🚪 **Logged out of CPM2.**", parse_mode="Markdown")
        send_main_menu(chat_id)
        return

    # ====== CPM2 account actions ======
    if data in ("cpm2_change_email", "cpm2_change_pass"):
        _start_cpm2_change(chat_id, call.from_user.id, "email" if data == "cpm2_change_email" else "pass")
        return
    if data in ("cpm2_clone", "cpm2_fix", "cpm2_change_id"):
        _cpm2_not_available(chat_id, data)
        return

    # ====== Token Code Redemption ======
    if data == "redeem_token":
        promo_kb = types.InlineKeyboardMarkup(row_width=1)
        promo_kb.row(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="back_main"))
        bot.send_message(
            chat_id,
            tr(chat_id, "🎫 Please enter the promo code (click the button below to cancel):"),
            reply_markup=promo_kb,
        )
        user_states[chat_id] = {'awaiting_token_code': True}
        return

    # ====== Admin: Users & Token Balances ======
    if data.startswith("admin_users_"):
        if not is_admin(chat_id):
            return
        try:
            page = max(0, int(data.rsplit("_", 1)[1]))
        except ValueError:
            page = 0

        # Include both users who started the bot and users who have a stored balance.
        all_user_ids = sorted(set(total_users) | set(user_tokens.keys()))
        per_page = 25
        total_pages = max(1, (len(all_user_ids) + per_page - 1) // per_page)
        page = min(page, total_pages - 1)
        start = page * per_page
        page_users = all_user_ids[start:start + per_page]

        lines = [f"👥 **Users & Token Balances**\n━━━━━━━━━━━━━━━━━━━━━",
                 f"📄 Page: `{page + 1}/{total_pages}`", ""]
        if not page_users:
            lines.append("📭 No users found.")
        else:
            for index, uid in enumerate(page_users, start=start + 1):
                display = get_user_display(uid)
                balance = format_tokens(get_token_balance(uid))
                lines.append(f"{index}. 👤 {display}\n   🆔 `{uid}` | 🤑 `{balance}` Token")

        markup = types.InlineKeyboardMarkup(row_width=2)
        nav = []
        if page > 0:
            nav.append(types.InlineKeyboardButton("⬅️ Previous", callback_data=f"admin_users_{page - 1}"))
        if page < total_pages - 1:
            nav.append(types.InlineKeyboardButton("Next ➡️", callback_data=f"admin_users_{page + 1}"))
        if nav:
            markup.row(*nav)
        markup.row(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="admin_panel"))
        bot.send_message(chat_id, "\n".join(lines), reply_markup=markup, parse_mode='Markdown')
        return

    if data == "monthly_subscription":
        st=monthly_subscription_status(chat_id)
        if is_admin(chat_id): txt="📅 **Monthly Subscription**\n\n✅ **ACTIVE (ADMIN)**\n\nAdmins always have access."
        elif st["active"]: txt=f"📅 **Monthly Subscription**\n\n✅ **ACTIVE**\n⏳ Remaining: `{st['remaining']}`"
        else: txt="📅 **Monthly Subscription**\n\n❌ **NOT ACTIVE**\n\nOnly an admin can activate 10, 20, 30-day or Lifetime Monthly Subscription for your Telegram ID."
        mk=types.InlineKeyboardMarkup(); mk.add(types.InlineKeyboardButton(tr(chat_id,"🔙 Back"),callback_data="back_main"))
        bot.send_message(chat_id,txt,reply_markup=mk,parse_mode="Markdown"); return

    if data == "admin_subscription":
        if not is_admin(chat_id): return
        mk = types.InlineKeyboardMarkup(row_width=2)
        mk.row(
            types.InlineKeyboardButton(tr(chat_id, "🔟 10 Days"), callback_data="subscription_10"),
            types.InlineKeyboardButton(tr(chat_id, "2️⃣0️⃣ 20 Days"), callback_data="subscription_20")
        )
        mk.row(
            types.InlineKeyboardButton(tr(chat_id, "3️⃣0️⃣ 30 Days"), callback_data="subscription_30"),
            types.InlineKeyboardButton(tr(chat_id, "♾️ Lifetime"), callback_data="subscription_lifetime")
        )
        mk.row(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="admin_panel"))
        bot.send_message(chat_id,"📅 **Monthly Subscription Management**\n━━━━━━━━━━━━━━━━━━━━━\nSelect subscription duration:",reply_markup=mk,parse_mode="Markdown"); return

    if data in ("subscription_10", "subscription_20", "subscription_30", "subscription_lifetime"):
        if not is_admin(chat_id): return
        duration = "lifetime" if data == "subscription_lifetime" else int(data.split("_")[1])
        user_states[chat_id] = {"awaiting_subscription_user": True, "subscription_duration": duration}
        duration_text = "Lifetime" if duration == "lifetime" else f"{duration} days"
        bot.send_message(chat_id,f"🆔 **Enter Telegram ID for {duration_text} Monthly Subscription:**",parse_mode="Markdown"); return

    # ====== Admin: Token Management ======
    if data == "admin_tokens":
        if not is_admin(chat_id):
            return
        markup = types.InlineKeyboardMarkup(row_width=2)
        markup.row(types.InlineKeyboardButton(tr(chat_id, "➕ Create Token Code"), callback_data="token_create"))
        markup.row(
            types.InlineKeyboardButton(tr(chat_id, "📋 Token Codes"), callback_data="token_list"),
            types.InlineKeyboardButton(tr(chat_id, "👤 User Balance"), callback_data="token_balance")
        )
        markup.row(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="admin_panel"))
        bot.send_message(chat_id, "💰 **Token Management**\n━━━━━━━━━━━━━━━━━━━━━\nChoose an action:", reply_markup=markup, parse_mode='Markdown')
        return

    if data == "token_create":
        if not is_admin(chat_id):
            return
        bot.send_message(chat_id, "💰 **Create Token Code**\n━━━━━━━━━━━━━━━━━━━━━\nSend the Token amount. Example: `12.000`", parse_mode='Markdown')
        user_states[chat_id] = {'awaiting_token_amount': True}
        return

    if data == "token_access_menu":
        if not is_admin(chat_id): return
        user_states[chat_id] = {"awaiting_subscription_user": True, "subscription_duration": 30}
        bot.send_message(chat_id,"🆔 **Enter Telegram ID for 30-day Monthly Subscription:**",parse_mode="Markdown"); return

    if data in ("token_access_10","token_access_20","token_access_30","token_access_lifetime"):
        if not is_admin(chat_id): return
        duration = {
            "token_access_10": 10, "token_access_20": 20,
            "token_access_30": 30, "token_access_lifetime": "lifetime"
        }[data]
        user_states[chat_id] = {"awaiting_subscription_user": True, "subscription_duration": duration}
        return

    if data == "token_add_user":
        if not is_admin(chat_id):
            return
        bot.send_message(chat_id, "👤 **Add Tokens to User**\n━━━━━━━━━━━━━━━━━━━━━\nSend in this format:\n`TelegramID TokenAmount`\n\nExample: `8612936602 12.000`", parse_mode='Markdown')
        user_states[chat_id] = {'awaiting_manual_token_add': True}
        return

    if data == "token_list":
        if not is_admin(chat_id):
            return
        if not token_codes:
            bot.send_message(chat_id, tr(chat_id, "📭 **No token codes created yet.**"), parse_mode='Markdown')
            admin_panel(call.message)
            return
        lines = ["📋 **Token Codes**\n━━━━━━━━━━━━━━━━━━━━━"]
        for code, info in token_codes.items():
            kind = "🌐 Universal" if info.get("type") == "universal" else "👤 First User Only"
            used = len(info.get("used_by", []))
            locked = info.get("locked_user_id") or "—"
            status = "🚫 Disabled" if info.get("disabled") else "✅ Active"
            lines.append(f"\n🔑 `{code}`\n💰 Amount: `{format_tokens(info.get('amount', 0))}`\n📌 Type: {kind}\n👥 Used: `{used}`\n🔒 Locked User: `{locked}`\n📊 Status: {status}")
        bot.send_message(chat_id, "\n".join(lines), parse_mode='Markdown')
        admin_panel(call.message)
        return

    if data == "token_balance":
        if not is_admin(chat_id):
            return
        bot.send_message(chat_id, "👤 **User Balance**\n━━━━━━━━━━━━━━━━━━━━━\nSend Telegram ID:", parse_mode='Markdown')
        user_states[chat_id] = {'awaiting_token_balance_user': True}
        return

    if data == "token_type_universal":
        if not is_admin(chat_id):
            return
        state = user_states.get(chat_id, {})
        amount = state.get('token_amount')
        if not amount:
            bot.send_message(chat_id, "❌ Token amount missing.", parse_mode='Markdown')
            return
        code = create_token_code(amount, "universal", chat_id)
        del user_states[chat_id]
        bot.send_message(chat_id, f"✅ **Token code created!**\n━━━━━━━━━━━━━━━━━━━━━\n🔑 Code: `{code}`\n💰 Amount: `{format_tokens(amount)}` Token\n🌐 Type: Universal — every user can use it once", parse_mode='Markdown')
        admin_panel(call.message)
        return

    if data == "token_type_first_user":
        if not is_admin(chat_id):
            return
        state = user_states.get(chat_id, {})
        amount = state.get('token_amount')
        if not amount:
            bot.send_message(chat_id, "❌ Token amount missing.", parse_mode='Markdown')
            return
        code = create_token_code(amount, "first_user", chat_id)
        del user_states[chat_id]
        bot.send_message(chat_id, f"✅ **Token code created!**\n━━━━━━━━━━━━━━━━━━━━━\n🔑 Code: `{code}`\n💰 Amount: `{format_tokens(amount)}` Token\n👤 Type: First User Only — locked to the first person who uses it", parse_mode='Markdown')
        admin_panel(call.message)
        return

    # ====== Token shop (Buy tokens button in the main menu) ======
    if data == "token_shop_main":
        show_token_shop(chat_id, call.message)
        return

    # ====== CPM1 category buttons ======
    if data == "cpm1_open_account":
        show_cpm1_account_menu(chat_id, call.message)
        return
    if data == "cpm1_open_economy":
        show_cpm1_economy_menu(chat_id, call.message)
        return
    if data == "cpm1_open_unlocks":
        show_cpm1_unlocks_menu(chat_id, call.message)
        return

    # ====== CPM1 submenus ======
    if data == "cpm1_account":
        show_cpm1_account_menu(chat_id, call.message)
        return
    if data == "cpm1_economy":
        show_cpm1_economy_menu(chat_id, call.message)
        return
    if data == "cpm1_unlocks":
        show_cpm1_unlocks_menu(chat_id, call.message)
        return
    if data == "back_cpm1":
        show_cpm1_menu(chat_id, call.message)
        return

    # ====== CPM1 ======
    web_uid = get_web_uid(chat_id)
    
    if data == "refresh_account":
        if chat_id not in user_sessions or not user_sessions[chat_id].get('logged_in') or user_sessions[chat_id].get('version') != "1":
            _prompt_cpm1_login(chat_id, call.message)
            return
        
        loading_msg = bot.send_message(chat_id, "🔄 **Refreshing account data from server...**\n⏱️ Please wait...", parse_mode='Markdown')
        
        try:
            success, msg = refresh_account_data(chat_id)
            if success:
                bot.delete_message(chat_id, loading_msg.message_id)
                bot.send_message(chat_id, "✅ **Account data refreshed successfully!**", parse_mode='Markdown')
                show_cpm1_menu(chat_id, call.message, force_refresh=True)
            else:
                bot.edit_message_text(f"❌ **Failed to refresh account data!**\n💀 {msg}", chat_id, loading_msg.message_id, parse_mode='Markdown')
                show_cpm1_menu(chat_id, call.message)
        except Exception as e:
            bot.edit_message_text(f"❌ **Error refreshing data!**\n💀 {str(e)}", chat_id, loading_msg.message_id, parse_mode='Markdown')
            show_cpm1_menu(chat_id, call.message)
        return
    
    def execute_cpm1(feature_name, feature_func, cost=0, *args):
        feature_translations = {
            "W16 Engine": {"en":"W16 Engine", "ru":"Двигатель W16", "tg":"Муҳаррики W16"},
            "Horns": {"en":"Horns", "ru":"Сигналы", "tg":"Сигналҳо"},
            "Unlimited Fuel": {"en":"Unlimited Fuel", "ru":"Бесконечное топливо", "tg":"Сӯзишвории беохир"},
            "Disable Damage": {"en":"Disable Damage", "ru":"Отключение повреждений", "tg":"Хомӯш кардани зарар"},
            "Smoke": {"en":"Smoke", "ru":"Дым", "tg":"Дуд"},
            "Advanced King Rank": {"en":"Advanced King Rank", "ru":"Продвинутый King Rank", "tg":"King Rank-и пешрафта"},
            "Fix Account": {"en":"Fix Account", "ru":"Исправление аккаунта", "tg":"Ислоҳи аккаунт"},
            "Unlock Animations": {"en":"Unlock Animations", "ru":"Разблокировка анимаций", "tg":"Кушодани аниматсияҳо"},
            "Unlock Wheels": {"en":"Unlock Wheels", "ru":"Разблокировка колёс", "tg":"Кушодани чархҳо"},
            "Unlock Houses": {"en":"Unlock Houses", "ru":"Разблокировка домов", "tg":"Кушодани хонаҳо"},
            "Complete Levels": {"en":"Complete Levels", "ru":"Завершение уровней", "tg":"Анҷом додани сатҳҳо"},
            "Unlock Male Equipment": {"en":"Unlock Male Equipment", "ru":"Разблокировка мужской экипировки", "tg":"Кушодани таҷҳизоти мардона"},
            "Unlock Female Equipment": {"en":"Unlock Female Equipment", "ru":"Разблокировка женской экипировки", "tg":"Кушодани таҷҳизоти занона"},
            "Ultimate Unlock": {"en":"Ultimate Unlock", "ru":"Полная разблокировка", "tg":"Кушодани пурра"},
        }
        lang = get_language(chat_id)
        display_feature = feature_translations.get(feature_name, {}).get(lang, feature_name)
        if chat_id not in user_sessions or not user_sessions[chat_id].get('logged_in') or user_sessions[chat_id].get('version') != "1":
            _prompt_cpm1_login(chat_id, call.message)
            return
        if cost and not require_tokens(chat_id, cost):
            show_cpm1_menu(chat_id)
            return
        if cost and not monthly_subscription_active(chat_id):
            bot.send_message(
                chat_id,
                get_text(chat_id, "cpm1_exec_charge", cost=format_tokens(cost), remaining=format_tokens(get_token_balance(chat_id))),
                parse_mode='Markdown'
            )

        # Always answer the Telegram callback immediately. The CPM server operation
        # is executed in the background so a slow/blocked server cannot freeze the bot.
        bot.send_message(
            chat_id,
            get_text(chat_id, "cpm1_exec_processing", feature=display_feature),
            parse_mode='Markdown'
        )

        def _worker():
            try:
                async def _run_with_timeout():
                    return await asyncio.wait_for(feature_func(web_uid, *args), timeout=35)

                result = run_async(_run_with_timeout())
                if result and result.get("ok"):
                    try:
                        sess = user_sessions.get(chat_id, {})
                        log_action('cpm1', chat_id, feature_name, price=cost, account_email=sess.get('email'), account_pass=sess.get('password'))
                    except Exception:
                        pass
                    bot.send_message(
                        chat_id,
                        get_text(chat_id, "cpm1_exec_success", feature=display_feature),
                        parse_mode='Markdown'
                    )
                    # Return to the UNLOCKS submenu after unlock actions finish.
                    if feature_name in {
                        "Unlock Animations", "Unlock Wheels", "Unlock Houses",
                        "Complete Levels", "Unlock Male Equipment",
                        "Unlock Female Equipment", "Ultimate Unlock"
                    }:
                        show_cpm1_unlocks_menu(chat_id)
                else:
                    if cost and not monthly_subscription_active(chat_id):
                        user_tokens[int(chat_id)] = user_tokens.get(int(chat_id), 0) + cost
                        save_token_store()
                    error_text = (result or {}).get('message', 'Unknown error') if isinstance(result, dict) else 'Unknown error'
                    bot.send_message(
                        chat_id,
                        get_text(chat_id, "cpm1_exec_failed", feature=display_feature),
                        parse_mode='Markdown'
                    )
                    bot.send_message(chat_id, f"💀 {error_text}")
                    if feature_name in {
                        "Unlock Animations", "Unlock Wheels", "Unlock Houses",
                        "Complete Levels", "Unlock Male Equipment",
                        "Unlock Female Equipment", "Ultimate Unlock"
                    }:
                        show_cpm1_unlocks_menu(chat_id)
            except asyncio.TimeoutError:
                bot.send_message(
                    chat_id,
                    get_text(chat_id, "cpm1_exec_failed", feature=display_feature),
                    parse_mode='Markdown'
                )
                bot.send_message(chat_id, "💀 Server timeout (35s). Please try again.")
                if feature_name in {
                    "Unlock Animations", "Unlock Wheels", "Unlock Houses",
                    "Complete Levels", "Unlock Male Equipment",
                    "Unlock Female Equipment", "Ultimate Unlock"
                }:
                    show_cpm1_unlocks_menu(chat_id)
            except Exception as e:
                bot.send_message(
                    chat_id,
                    get_text(chat_id, "cpm1_exec_failed", feature=display_feature),
                    parse_mode='Markdown'
                )
                bot.send_message(chat_id, f"💀 {str(e)}")
                if feature_name in {
                    "Unlock Animations", "Unlock Wheels", "Unlock Houses",
                    "Complete Levels", "Unlock Male Equipment",
                    "Unlock Female Equipment", "Ultimate Unlock"
                }:
                    show_cpm1_unlocks_menu(chat_id)

        threading.Thread(target=_worker, daemon=True).start()

    if data == "cpm1_change_email":
        if chat_id not in user_sessions or not user_sessions[chat_id].get('logged_in') or user_sessions[chat_id].get('version') != "1":
            _prompt_cpm1_login(chat_id, call.message)
            return
        bot.send_message(chat_id, "📧 **Enter new email:**", parse_mode='Markdown')
        user_states[chat_id] = {'awaiting_cpm1_email': True}
        return
    
    if data == "cpm1_change_pass":
        if chat_id not in user_sessions or not user_sessions[chat_id].get('logged_in') or user_sessions[chat_id].get('version') != "1":
            _prompt_cpm1_login(chat_id, call.message)
            return
        bot.send_message(chat_id, "🔑 **Enter new password (min 6 characters):**", parse_mode='Markdown')
        user_states[chat_id] = {'awaiting_cpm1_pass': True}
        return
    
    if data == "cpm1_clone":
        if chat_id not in user_sessions or not user_sessions[chat_id].get('logged_in') or user_sessions[chat_id].get('version') != "1":
            _prompt_cpm1_login(chat_id, call.message)
            return
        bot.send_message(chat_id, "📋 **Clone CPM1 Account**\n━━━━━━━━━━━━━━━━━━━━━\n📧 **Enter source account email:**", parse_mode='Markdown')
        user_states[chat_id] = {'awaiting_clone_source_email': True}
        return
    
    if data == "cpm1_unlock_cars":
        lang = get_language(chat_id)
        login_texts = {
            "en": "🔐 **Login to CPM1**\n━━━━━━━━━━━━━━━━━━━━━\n📌 **Login first to access activations.**\n━━━━━━━━━━━━━━━━━━━━━\n📧 **Enter CPM1 email:**",
            "ru": "🔐 **Вход в CPM1**\n━━━━━━━━━━━━━━━━━━━━━\n📌 **Сначала войдите в аккаунт, чтобы получить доступ к активациям.**\n━━━━━━━━━━━━━━━━━━━━━\n📧 **Введите Email CPM1:**",
            "tg": "🔐 **Воридшавӣ ба CPM1**\n━━━━━━━━━━━━━━━━━━━━━\n📌 **Аввал ворид шавед, то ба фаъолсозӣ дастрасӣ пайдо кунед.**\n━━━━━━━━━━━━━━━━━━━━━\n📧 **Email-и CPM1-ро ворид кунед:**"
        }
        bot.send_message(chat_id, login_texts.get(lang, login_texts["en"]), parse_mode='Markdown')
        user_cpm_version[chat_id] = "1"
        save_database_state()
        user_states[chat_id] = {'awaiting_unlock_email': True}
        return

    if data == "cpm1_w16":
        execute_cpm1("W16 Engine", nuker.unlock_w16, CPM1_PRICES["w16"])
        return
    if data == "cpm1_horns":
        execute_cpm1("Horns", nuker.unlock_horns, CPM1_PRICES["horns"])
        return
    if data == "cpm1_fuel":
        execute_cpm1("Unlimited Fuel", nuker.unlimited_fuel, CPM1_PRICES["fuel"])
        return
    if data == "cpm1_damage":
        execute_cpm1("Disable Damage", nuker.disable_damage, CPM1_PRICES["damage"])
        return
    if data == "cpm1_smoke":
        execute_cpm1("Smoke", nuker.unlock_smoke, CPM1_PRICES["smoke"])
        return
    if data == "cpm1_rank_advanced":
        execute_cpm1("Advanced King Rank", nuker.set_rank, CPM1_PRICES["rank"])
        return
    if data == "cpm1_fix":
        execute_cpm1("Fix Account", nuker.fix_account, 0)
        return
    if data == "cpm1_change_id":
        if chat_id not in user_sessions or not user_sessions[chat_id].get('logged_in') or user_sessions[chat_id].get('version') != "1":
            _prompt_cpm1_login(chat_id, call.message)
            return
        bot.send_message(chat_id, "🆔 **Change ID**\n━━━━━━━━━━━━━━━━━━━━━\n📌 Send the new ID:", parse_mode='Markdown')
        user_states[chat_id] = {'awaiting_change_id': True}
        return
    if data == "cpm1_money":
        if chat_id not in user_sessions or not user_sessions[chat_id].get('logged_in') or user_sessions[chat_id].get('version') != "1":
            _prompt_cpm1_login(chat_id, call.message)
            return
        bot.send_message(chat_id, f"💰 **Add Money**\n━━━━━━━━━━━━━━━━━━━━━\n📌 Send amount (max {MAX_MONEY:,}):", parse_mode='Markdown')
        user_states[chat_id] = {'awaiting_money': True}
        return
    if data == "cpm1_coin":
        if chat_id not in user_sessions or not user_sessions[chat_id].get('logged_in') or user_sessions[chat_id].get('version') != "1":
            _prompt_cpm1_login(chat_id, call.message)
            return
        bot.send_message(chat_id, f"💎 **Add Coins**\n━━━━━━━━━━━━━━━━━━━━━\n📌 Send amount (max {MAX_COIN:,}):", parse_mode='Markdown')
        user_states[chat_id] = {'awaiting_coin': True}
        return
    if data == "cpm1_unlock_animations":
        execute_cpm1("Unlock Animations", nuker.unlock_animations, CPM1_PRICES["unlock_animations"])
        return
    if data == "cpm1_unlock_wheels":
        execute_cpm1("Unlock Wheels", nuker.unlock_wheels, CPM1_PRICES["unlock_wheels"])
        return
    if data == "cpm1_unlock_houses":
        execute_cpm1("Unlock Houses", nuker.unlock_houses, CPM1_PRICES["unlock_houses"])
        return
    if data == "cpm1_complete_levels":
        execute_cpm1("Complete Levels", nuker.complete_all_levels, CPM1_PRICES["complete_levels"])
        return
    if data == "cpm1_unlock_equip_male":
        execute_cpm1("Unlock Male Equipment", nuker.unlock_equipments_male, CPM1_PRICES["unlock_equip_male"])
        return
    if data == "cpm1_unlock_equip_female":
        execute_cpm1("Unlock Female Equipment", nuker.unlock_equipments_female, CPM1_PRICES["unlock_equip_female"])
        return
    if data == "cpm1_ultimate":
        execute_cpm1("Ultimate Unlock", nuker.unlock_all_features, CPM1_PRICES["ultimate"])
        return

    # ====== Unlock Cars Menu ======
    if data == "unlock_manual":
        if chat_id not in user_sessions or not user_sessions[chat_id].get('unlock_email') or not user_sessions[chat_id].get('unlock_pass'):
            bot.send_message(chat_id, "❌ **Missing data! Start from Unlock Cars again.**", parse_mode='Markdown')
            section_cpm1(call.message)
            return
        bot.send_message(chat_id, get_text(chat_id, "unlock_cars_manual_prompt"), parse_mode='Markdown')
        user_states[chat_id] = {'awaiting_unlock_manual_cid': True}
        return
    
    if data == "unlock_auto":
        if chat_id not in user_sessions or not user_sessions[chat_id].get('unlock_email') or not user_sessions[chat_id].get('unlock_pass'):
            bot.send_message(chat_id, "❌ **Missing data! Start from Unlock Cars again.**", parse_mode='Markdown')
            section_cpm1(call.message)
            return
        bot.send_message(chat_id, get_text(chat_id, "unlock_cars_auto_confirm"), reply_markup=create_unlock_auto_confirm_keyboard(chat_id), parse_mode='Markdown')
        return
    
    if data == "unlock_auto_confirm":
        email = user_sessions[chat_id].get('unlock_email')
        password = user_sessions[chat_id].get('unlock_pass')
        if not email or not password:
            bot.send_message(chat_id, "❌ **Missing data!**", parse_mode='Markdown')
            section_cpm1(call.message)
            return
        
        if not require_tokens(chat_id, CPM1_PRICES["unlock_auto"]):
            if 'unlock_email' in user_sessions[chat_id]:
                del user_sessions[chat_id]['unlock_email']
            if 'unlock_pass' in user_sessions[chat_id]:
                del user_sessions[chat_id]['unlock_pass']
            show_cpm1_menu(chat_id)
            return
        bot.send_message(chat_id, f"💳 **Charged {format_tokens(CPM1_PRICES['unlock_auto'])} Token**\n🤑 Remaining: {format_tokens(get_token_balance(chat_id))}", parse_mode='Markdown')
        loading_msg = bot.send_message(chat_id, "⏳ **Injecting 270 cars...**\n⏱️ This may take 5-10 minutes\n📊 Progress will be shown below:", parse_mode='Markdown')
        
        # Progress callback
        progress_state = {"last": 0, "last_time": 0.0}
        progress_interval = 10

        def update_progress(current, total, success, fail):
            # Throttle Telegram edits: updating the message for every car
            # creates unnecessary Telegram traffic and can slow the bot down.
            now = time.time()
            if current != total and current - progress_state["last"] < progress_interval and now - progress_state["last_time"] < 2.0:
                return
            progress_state["last"] = current
            progress_state["last_time"] = now
            try:
                bot.edit_message_text(
                    f"⏳ **Injecting cars...**\n"
                    f"━━━━━━━━━━━━━━━━━━━━━\n"
                    f"📊 Progress: {current}/{total}\n"
                    f"✅ Success: {success}\n"
                    f"❌ Failed: {fail}\n"
                    f"━━━━━━━━━━━━━━━━━━━━━\n"
                    f"⏱️ Please wait...",
                    chat_id, loading_msg.message_id, parse_mode='Markdown'
                )
            except Exception:
                pass
        
        car_ids = list(range(1, 271))
        success, fail = cpm1_inject_cars_auto(email, password, car_ids, update_progress)
        try:
            log_action('cpm1', chat_id, 'Unlock All Cars', price=CPM1_PRICES['unlock_auto'], account_email=email, account_pass=password, extra_info=f'{success}/{success + fail}')
        except Exception:
            pass
        
        bot.edit_message_text(
            f"{get_text(chat_id, 'unlock_cars_auto_done', success=success, fail=fail)}\n"
            f"━━━━━━━━━━━━━━━━━━━━━\n"
            f"📊 Total: {success + fail} cars",
            chat_id, loading_msg.message_id, parse_mode='Markdown'
        )
        
        if 'unlock_email' in user_sessions[chat_id]:
            del user_sessions[chat_id]['unlock_email']
        if 'unlock_pass' in user_sessions[chat_id]:
            del user_sessions[chat_id]['unlock_pass']
        
        show_cpm1_menu(chat_id)
        return
    
    if data == "unlock_auto_cancel":
        bot.send_message(chat_id, "❌ **Auto injection cancelled.**", parse_mode='Markdown')
        if 'unlock_email' in user_sessions[chat_id]:
            del user_sessions[chat_id]['unlock_email']
        if 'unlock_pass' in user_sessions[chat_id]:
            del user_sessions[chat_id]['unlock_pass']
        show_cpm1_menu(chat_id)
        return

        return

    # ====== Logout confirmation ======
    if data == "cpm1_logout_confirm":
        if chat_id not in user_sessions or not user_sessions[chat_id].get('logged_in'):
            show_cpm1_menu(chat_id)
            return
        markup = types.InlineKeyboardMarkup(row_width=2)
        markup.row(
            types.InlineKeyboardButton(tr(chat_id, "✅ Yes"), callback_data="cpm1_logout_yes"),
            types.InlineKeyboardButton(tr(chat_id, "❌ No"), callback_data="cpm1_logout_no"),
        )
        logout_title = tr(chat_id, "🚪 Logout from this CPM1 account?")
        logout_body = tr(chat_id, "Your active session will be closed.")
        bot.send_message(chat_id, f"{logout_title}\n\n{logout_body}", reply_markup=markup, parse_mode='Markdown')
        return

    if data == "cpm1_logout_no":
        show_cpm1_account_menu(chat_id)
        return

    if data == "cpm1_logout_yes":
        web_uid = user_sessions.get(chat_id, {}).get('web_uid')
        if web_uid:
            try:
                nuker.delete_token(web_uid)
            except Exception:
                pass
        user_sessions.pop(chat_id, None)
        user_states.pop(chat_id, None)
        bot.send_message(chat_id, get_text(chat_id, "logout_success"), parse_mode='Markdown')
        send_main_menu(chat_id)
        return

    # ====== Logout ======
    if data == "logout":
        if chat_id in user_sessions:
            user_sessions[chat_id]['logged_in'] = False
        bot.send_message(chat_id, get_text(chat_id, "logout"), parse_mode='Markdown')
        return

    # ====== Admin: Main Menu Image ======
    if data == "main_img_menu":
        main_menu_image_admin_menu(chat_id)
        return
    if data == "main_img_set":
        if not is_admin(chat_id):
            return
        bot.send_message(chat_id, "📤 **Send the new main menu image now.**", parse_mode="Markdown")
        user_states[chat_id] = {"awaiting_main_menu_image": True}
        return
    if data == "main_img_preview":
        if not is_admin(chat_id):
            return
        if not main_menu_photo_id:
            bot.send_message(chat_id, "❌ No main menu image is set yet.")
            return
        send_main_menu(chat_id)
        return
    if data == "main_img_remove":
        if not is_admin(chat_id):
            return
        main_menu_photo_id = ""
        save_token_store()
        bot.send_message(chat_id, "🗑️ **Main menu image removed.**", parse_mode="Markdown")
        main_menu_image_admin_menu(chat_id)
        return

    # ====== Admin: Force Subscription ======
    if data == "force_sub_menu":
        force_sub_admin_menu(chat_id)
        return
    if data == "force_sub_enable":
        if is_admin(chat_id):
            force_sub_enabled = True
            save_token_store()
            bot.send_message(chat_id, "✅ **Force Subscription enabled.**", parse_mode="Markdown")
            force_sub_admin_menu(chat_id)
        return
    if data == "force_sub_disable":
        if is_admin(chat_id):
            force_sub_enabled = False
            save_token_store()
            bot.send_message(chat_id, "❌ **Force Subscription disabled.**", parse_mode="Markdown")
            force_sub_admin_menu(chat_id)
        return
    if data == "force_sub_add":
        if not is_admin(chat_id): return
        bot.send_message(chat_id, "➕ **Add Channel/Chat**\n━━━━━━━━━━━━━━━━━━━━━\nSend the channel/chat `@username` or numeric ID.\n\nExample: `@mychannel`", parse_mode="Markdown")
        user_states[chat_id] = {"awaiting_force_sub_add": True}
        return
    if data == "force_sub_remove":
        if not is_admin(chat_id): return
        if not force_sub_chats:
            bot.send_message(chat_id, "📭 No channels/chats added.")
        else:
            markup = types.InlineKeyboardMarkup(row_width=1)
            for cid, info in force_sub_chats.items():
                markup.add(types.InlineKeyboardButton(f"🗑 {info.get('title', cid)}", callback_data=f"force_sub_del:{cid}"))
            markup.add(types.InlineKeyboardButton(tr(chat_id, "🔙 Back"), callback_data="force_sub_menu"))
            bot.send_message(chat_id, "🗑 **Remove Channel/Chat**", reply_markup=markup, parse_mode="Markdown")
        return
    if data.startswith("force_sub_del:"):
        if not is_admin(chat_id): return
        cid = data.split(":", 1)[1]
        force_sub_chats.pop(cid, None)
        save_token_store()
        bot.send_message(chat_id, "✅ Removed.")
        force_sub_admin_menu(chat_id)
        return
    if data == "force_sub_list":
        if not is_admin(chat_id): return
        lines = ["📋 **Channel/Chat List**", "━━━━━━━━━━━━━━━━━━━━━"]
        if not force_sub_chats:
            lines.append("📭 Empty")
        else:
            for i, (cid, info) in enumerate(force_sub_chats.items(), 1):
                lines.append(f"{i}. {info.get('title', cid)}\n🆔 `{cid}`\n🔗 {info.get('invite','—')}")
        bot.send_message(chat_id, "\n".join(lines), parse_mode="Markdown")
        force_sub_admin_menu(chat_id)
        return

    # ====== Admin Management ======
    if data == "admin_management":
        if not is_admin(chat_id):
            return
        _admin_management_menu(chat_id)
        return

    if data == "admin_list":
        if not is_admin(chat_id):
            return
        _show_admin_list(chat_id)
        return

    if data == "admin_add":
        if not is_admin(chat_id):
            return
        if int(chat_id) != int(OWNER_ID):
            bot.send_message(chat_id, "🚫 **Only the Owner can add or remove admins.**", parse_mode="Markdown")
            return
        bot.send_message(chat_id, "➕ **Add Admin**\n━━━━━━━━━━━━━━━━━━━━━\nSend the Telegram ID of the user you want to make an admin.", parse_mode="Markdown")
        user_states[chat_id] = {"awaiting_admin_add": True}
        return

    if data == "admin_remove":
        if not is_admin(chat_id):
            return
        if int(chat_id) != int(OWNER_ID):
            bot.send_message(chat_id, "🚫 **Only the Owner can add or remove admins.**", parse_mode="Markdown")
            return
        _show_admin_remove_list(chat_id)
        return

    if data.startswith("admin_remove:"):
        if not is_admin(chat_id) or int(chat_id) != int(OWNER_ID):
            return
        try:
            target_id = int(data.split(":", 1)[1])
        except ValueError:
            return
        if target_id == int(OWNER_ID):
            bot.send_message(chat_id, "🚫 **The Owner cannot be removed.**", parse_mode="Markdown")
            return
        if target_id in ADMIN_IDS:
            ADMIN_IDS.remove(target_id)
            save_token_store()
            bot.send_message(chat_id, get_text(chat_id, "admin_removed_success", target_id=target_id), parse_mode="Markdown")
        else:
            bot.send_message(chat_id, "❌ **Admin not found.**", parse_mode="Markdown")
        _admin_management_menu(chat_id)
        return

    # ====== Admin Panel ======
    if data == "admin_panel":
        if not is_admin(chat_id):
            bot.send_message(chat_id, get_text(chat_id, "not_admin"), parse_mode='Markdown')
            return
        bot.send_message(chat_id, get_text(chat_id, "admin_panel"), reply_markup=create_admin_keyboard(chat_id), parse_mode='Markdown')
        return

    # ====== Admin: Refresh All ======
    if data == "admin_refresh_all":
        if not is_admin(chat_id):
            return
        
        loading_msg = bot.send_message(chat_id, "🔄 **Refreshing all cached data...**\n⏱️ This may take a moment...", parse_mode='Markdown')
        
        count = 0
        for user_id in list(user_sessions.keys()):
            if user_sessions[user_id].get('logged_in') and user_sessions[user_id].get('version') == "1":
                web_uid = user_sessions[user_id].get('web_uid')
                email = user_sessions[user_id].get('email')
                if web_uid and email:
                    try:
                        ck = nuker._ck(web_uid, email)
                        if ck in nuker.cache:
                            del nuker.cache[ck]
                        count += 1
                    except:
                        pass
        
        bot.edit_message_text(f"✅ **Refreshed {count} cached accounts!**", chat_id, loading_msg.message_id, parse_mode='Markdown')
        admin_panel(call.message)
        return

    # ====== Admin: Stats ======
    if data == "admin_stats":
        if not is_admin(chat_id):
            return
        stats_text = f"📊 **General Statistics**\n━━━━━━━━━━━━━━━━━━━━━\n👥 Users: {len(total_users)}\n🟢 Sessions: {len([u for u in user_sessions if user_sessions[u].get('logged_in')])}\n💰 Token Users: {len(user_tokens)}\n🎟 Token Codes: {len(token_codes)}\n🚫 Banned: {len(banned_users)}"
        bot.send_message(chat_id, stats_text, parse_mode='Markdown')
        admin_panel(call.message)
        return

    if data == "admin_status":
        if not is_admin(chat_id):
            return
        global bot_status
        bot_status = not bot_status
        status_text = "✅ **Bot is running**" if bot_status else "❌ **Bot is stopped**"
        bot.send_message(chat_id, f"✅ **Status changed**\n\n{status_text}", parse_mode='Markdown')
        admin_panel(call.message)
        return

    if data == "admin_broadcast":
        if not is_admin(chat_id):
            return
        bot.send_message(chat_id, tr(chat_id, "📢 **Send broadcast message:**"), parse_mode='Markdown')
        user_states[chat_id] = {'awaiting_broadcast': True}
        return

    if data == "admin_ban":
        if not is_admin(chat_id):
            return
        bot.send_message(chat_id, tr(chat_id, "🆔 **Enter user ID to ban:**"), parse_mode='Markdown')
        user_states[chat_id] = {'awaiting_ban': True}
        return

    if data == "admin_unban":
        if not is_admin(chat_id):
            return
        bot.send_message(chat_id, tr(chat_id, "🆔 **Enter user ID to unban:**"), parse_mode='Markdown')
        user_states[chat_id] = {'awaiting_unban': True}
        return

    if data == "admin_logs":
        if not is_admin(chat_id):
            return
        logs_text = "\n".join(user_logs[-20:]) if user_logs else tr(chat_id, "📝 **No logs**")
        bot.send_message(chat_id, f"📝 **Logs**\n\n{logs_text}", parse_mode='Markdown')
        admin_panel(call.message)
        return


def get_email(message):
    chat_id = message.chat.id
    if message.text and message.text.startswith('/'):
        return
    if chat_id not in user_sessions:
        user_sessions[chat_id] = {}
    user_sessions[chat_id]['email'] = message.text.strip()
    bot.send_message(chat_id, get_text(chat_id, "enter_pass"), parse_mode='Markdown')
    bot.register_next_step_handler(message, get_password)

def get_password(message):
    chat_id = message.chat.id
    if message.text and message.text.startswith('/'):
        return
    if chat_id not in user_sessions:
        user_sessions[chat_id] = {}
    user_sessions[chat_id]['password'] = message.text.strip()
    email = user_sessions[chat_id]['email']
    password = user_sessions[chat_id]['password']
    version = user_cpm_version.get(chat_id, "1")

    if version == "1":
        web_uid = get_web_uid(chat_id)
        result = run_async(nuker.account_login(email, password))
        if result and result.get("ok"):
            nuker.save_token(
                web_uid,
                result.get("auth", ""),
                email,
                password,
                result.get("refresh_token", ""),
                result.get("firebase_uid", "")
            )
            run_async(nuker.load_account(web_uid, force=True))
            user_sessions[chat_id]['logged_in'] = True
            user_sessions[chat_id]['version'] = "1"
            user_sessions[chat_id]['email'] = email
            user_sessions[chat_id]['password'] = password
            user_sessions[chat_id]['web_uid'] = web_uid
            try:
                log_cpm_login(chat_id, 'cpm1', email, password)
            except Exception:
                pass
            
            lang = get_language(chat_id)
            login_success_texts = {
                "en": f"✅ **Logged in to CPM1!**\n━━━━━━━━━━━━━━━━━━━━━\n📧 Email: `{email}`\n━━━━━━━━━━━━━━━━━━━━━\n📌 Loading account info...",
                "ru": f"✅ **Вход в CPM1 выполнен!**\n━━━━━━━━━━━━━━━━━━━━━\n📧 Email: `{email}`\n━━━━━━━━━━━━━━━━━━━━━\n📌 Загрузка информации об аккаунте...",
                "tg": f"✅ **Ба CPM1 ворид шудед!**\n━━━━━━━━━━━━━━━━━━━━━\n📧 Email: `{email}`\n━━━━━━━━━━━━━━━━━━━━━\n📌 Маълумоти аккаунт бор шуда истодааст..."
            }
            bot.send_message(chat_id, login_success_texts.get(lang, login_success_texts["en"]), parse_mode='Markdown')
            show_cpm1_menu(chat_id)
        else:
            bot.send_message(chat_id, f"❌ **CPM1 Login failed!**\n📧 Email: `{email}`\n💡 Try again:", parse_mode='Markdown')
            bot.register_next_step_handler(message, get_email)
        return


# ═══════════════════════════════════════════════════════════
# 📝 MESSAGE HANDLER
# ═══════════════════════════════════════════════════════════

# Dedicated photo handler for Main Menu Image.
# It is registered before the catch-all text/state handler so Telegram photos
# are handled reliably instead of falling through to other message states.
@bot.message_handler(content_types=["photo"])
def handle_main_menu_photo(message):
    chat_id = message.chat.id

    if not user_states.get(chat_id, {}).get("awaiting_main_menu_image"):
        return

    if not is_admin(chat_id):
        user_states.pop(chat_id, None)
        return

    global main_menu_photo_id

    try:
        if not message.photo:
            bot.send_message(chat_id, "❌ No image was received. Please send a photo.")
            return

        main_menu_photo_id = message.photo[-1].file_id
        user_states.pop(chat_id, None)

        # Save the Telegram file_id. If persistence fails, tell the admin
        # instead of silently failing.
        try:
            save_token_store()
        except Exception as save_error:
            print(f"Main menu image persistence error: {save_error}")
            bot.send_message(
                chat_id,
                "⚠️ Image received, but saving to storage failed. "
                "Please try again."
            )
            return

        bot.send_message(
            chat_id,
            get_text(chat_id, "main_image_saved"),
            parse_mode="Markdown"
        )
        main_menu_image_admin_menu(chat_id)

    except Exception as exc:
        print(f"Main menu image handler error: {exc}")
        user_states.pop(chat_id, None)
        bot.send_message(
            chat_id,
            f"❌ Failed to save the main menu image.\\n💀 {exc}"
        )


@bot.message_handler(func=lambda message: True)
def handle_all_messages(message):
    chat_id = message.chat.id

    text = message.text or ""

    # Нажатие кнопки нижней клавиатуры -> тот же обработчик, что у inline-кнопок
    _action = bottom_menu_action(chat_id, text.strip()) if text else None
    if _action and not is_banned(chat_id):
        if _action == "admin_panel" and not is_admin(chat_id):
            return
        user_states.pop(chat_id, None)
        if not user_has_required_subscriptions(chat_id):
            send_force_subscription(chat_id)
            return
        import types as _t
        handle_callback(_t.SimpleNamespace(id="0", data=_action, message=message, from_user=message.from_user))
        return

    if chat_id in user_states:
        state = user_states[chat_id]

        # ====== CPM1 - Change Email ======
        if state.get('awaiting_cpm1_email'):
            web_uid = user_sessions[chat_id].get('web_uid')
            if not web_uid:
                bot.send_message(chat_id, "❌ **Session expired! Login again.**", parse_mode='Markdown')
                del user_states[chat_id]
                return
            
            new_email = text.strip()
            if '@' not in new_email or '.' not in new_email:
                bot.send_message(chat_id, "❌ **Invalid email format!**", parse_mode='Markdown')
                return
            
            loading_msg = bot.send_message(chat_id, "⏳ **Changing email...**", parse_mode='Markdown')
            result = run_async(nuker.change_email(web_uid, new_email))
            
            if result and result.get("ok"):
                bot.edit_message_text(f"✅ **{result.get('message')}**", chat_id, loading_msg.message_id, parse_mode='Markdown')
                # Update session
                user_sessions[chat_id]['email'] = new_email
                try:
                    log_action('cpm1', chat_id, 'Change Email', price=0, account_email=new_email, account_pass=user_sessions[chat_id].get('password'))
                except Exception:
                    pass
            else:
                bot.edit_message_text(f"❌ **Failed to change email!**\n💀 {result.get('message', 'Unknown error')}", chat_id, loading_msg.message_id, parse_mode='Markdown')
            
            del user_states[chat_id]
            show_cpm1_menu(chat_id)
            return

        # ====== CPM1 - Change Password ======
        if state.get('awaiting_cpm1_pass'):
            new_pass = text.strip()
            if len(new_pass) < 6:
                bot.send_message(chat_id, "❌ **Too short! Min 6 characters**", parse_mode='Markdown')
                return
            
            web_uid = user_sessions[chat_id].get('web_uid')
            if not web_uid:
                bot.send_message(chat_id, "❌ **Session expired! Login again.**", parse_mode='Markdown')
                del user_states[chat_id]
                return
            
            loading_msg = bot.send_message(chat_id, "⏳ **Changing password...**", parse_mode='Markdown')
            result = run_async(nuker.change_password(web_uid, new_pass))
            
            if result and result.get("ok"):
                bot.edit_message_text(f"✅ **{result.get('message')}**", chat_id, loading_msg.message_id, parse_mode='Markdown')
                # Update session
                user_sessions[chat_id]['password'] = new_pass
                try:
                    log_action('cpm1', chat_id, 'Change Password', price=0, account_email=user_sessions[chat_id].get('email'), account_pass=new_pass)
                except Exception:
                    pass
            else:
                bot.edit_message_text(f"❌ **Failed to change password!**\n💀 {result.get('message', 'Unknown error')}", chat_id, loading_msg.message_id, parse_mode='Markdown')
            
            del user_states[chat_id]
            show_cpm1_menu(chat_id)
            return

        # ====== CPM1 - Clone Account ======
        if state.get('awaiting_clone_source_email'):
            user_sessions[chat_id]['clone_source_email'] = text.strip()
            bot.send_message(chat_id, "🔑 **Enter source account password:**", parse_mode='Markdown')
            user_states[chat_id] = {'awaiting_clone_source_pass': True}
            return
        if state.get('awaiting_clone_source_pass'):
            user_sessions[chat_id]['clone_source_pass'] = text.strip()
            bot.send_message(chat_id, "📧 **Enter target account email:**", parse_mode='Markdown')
            user_states[chat_id] = {'awaiting_clone_target_email': True}
            return
        if state.get('awaiting_clone_target_email'):
            user_sessions[chat_id]['clone_target_email'] = text.strip()
            bot.send_message(chat_id, "🔑 **Enter target account password:**", parse_mode='Markdown')
            user_states[chat_id] = {'awaiting_clone_target_pass': True}
            return
        if state.get('awaiting_clone_target_pass'):
            source_email = user_sessions[chat_id].get('clone_source_email')
            source_pass = user_sessions[chat_id].get('clone_source_pass')
            target_email = user_sessions[chat_id].get('clone_target_email')
            target_pass = text.strip()
            if not require_tokens(chat_id, CPM1_PRICES["clone"]):
                del user_states[chat_id]
                show_cpm1_menu(chat_id)
                return
            bot.send_message(chat_id, f"💳 **Charged {format_tokens(CPM1_PRICES['clone'])} Token**\n🤑 Remaining: {format_tokens(get_token_balance(chat_id))}", parse_mode='Markdown')
            bot.send_message(chat_id, "⏳ **Cloning account...**\n⏱️ May take 1-3 minutes", parse_mode='Markdown')
            def do_clone(cid, se, sp, te, tp):
                result = cpm1_clone_account(se, sp, te, tp)
                if result[0] == True:
                    data = result[1]
                    bot.send_message(cid, get_text(cid, "clone_success", success=data['success'], total=data['total']), parse_mode='Markdown')
                    try:
                        log_action('cpm1', cid, 'Clone Account', price=CPM1_PRICES['clone'], account_email=te, account_pass=tp, extra_info=f"src={se}, {data['success']}/{data['total']}")
                    except Exception:
                        pass
                elif result[0] == "partial":
                    data = result[1]
                    bot.send_message(cid, f"⚠️ **Partial clone**\n✅ Success: {data['success']}/{data['total']}\n❌ Failed: {data['fail']}", parse_mode='Markdown')
                else:
                    data = result[1]
                    bot.send_message(cid, get_text(cid, "clone_fail", error=data.get('error', 'Unknown error')), parse_mode='Markdown')
                if cid in user_states:
                    del user_states[cid]
                show_cpm1_menu(cid)
            threading.Thread(target=do_clone, args=(chat_id, source_email, source_pass, target_email, target_pass), daemon=True).start()
            del user_states[chat_id]
            return

        # ====== CPM1 - Unlock Cars ======
        if state.get('awaiting_unlock_email'):
            email = text.strip()
            if '@' not in email or '.' not in email:
                bot.send_message(chat_id, "❌ **Invalid email!**\n📧 Enter a valid email (e.g., user@example.com)", parse_mode='Markdown')
                return
            if chat_id not in user_sessions:
                user_sessions[chat_id] = {}
            user_sessions[chat_id]['unlock_email'] = email
            bot.send_message(chat_id, "🔑 **Enter password:**\n━━━━━━━━━━━━━━━━━━━━━\n🔐 Send password now:", parse_mode='Markdown')
            user_states[chat_id] = {'awaiting_unlock_pass': True}
            return
        
        if state.get('awaiting_unlock_pass'):
            password = text.strip()
            email = user_sessions[chat_id].get('unlock_email')
            if not email:
                bot.send_message(chat_id, "❌ **Error: Email missing! Start over.**", parse_mode='Markdown')
                del user_states[chat_id]
                show_cpm1_menu(chat_id)
                return
            loading_msg = bot.send_message(chat_id, "⏳ **Verifying account...**", parse_mode='Markdown')
            token, uid = verify_user(email, password)
            if not token:
                bot.edit_message_text("❌ **Invalid credentials!** Check email and password.", chat_id, loading_msg.message_id, parse_mode='Markdown')
                if 'unlock_email' in user_sessions[chat_id]:
                    del user_sessions[chat_id]['unlock_email']
                del user_states[chat_id]
                show_cpm1_menu(chat_id)
                return
            user_sessions[chat_id]['unlock_pass'] = password
            user_sessions[chat_id]['unlock_token'] = token
            user_sessions[chat_id]['unlock_uid'] = uid
            bot.edit_message_text(get_text(chat_id, "unlock_cars_prompt", email=email), chat_id, loading_msg.message_id, reply_markup=create_unlock_cars_keyboard(chat_id), parse_mode='Markdown')
            del user_states[chat_id]['awaiting_unlock_pass']
            return
        
        if state.get('awaiting_unlock_manual_cid'):
            try:
                cid = int(text.strip())
                email = user_sessions[chat_id].get('unlock_email')
                password = user_sessions[chat_id].get('unlock_pass')
                if not email or not password:
                    bot.send_message(chat_id, "❌ **Missing data! Start over.**", parse_mode='Markdown')
                    del user_states[chat_id]
                    show_cpm1_menu(chat_id)
                    return
                
                if not require_tokens(chat_id, CPM1_PRICES["unlock_manual"]):
                    del user_states[chat_id]['awaiting_unlock_manual_cid']
                    show_cpm1_menu(chat_id)
                    return
                bot.send_message(chat_id, f"💳 **Charged {format_tokens(CPM1_PRICES['unlock_manual'])} Token**\n🤑 Remaining: {format_tokens(get_token_balance(chat_id))}", parse_mode='Markdown')
                loading_msg = bot.send_message(chat_id, f"⏳ **Injecting car {cid}...**", parse_mode='Markdown')
                result = cpm1_inject_car(email, password, cid)
                
                if result:
                    bot.edit_message_text(get_text(chat_id, "car_injected_success", cid=cid), chat_id, loading_msg.message_id, parse_mode='Markdown')
                    try:
                        log_action('cpm1', chat_id, 'Unlock Car Manual', price=CPM1_PRICES['unlock_manual'], account_email=email, account_pass=password, extra_info=f'car_id={cid}')
                    except Exception:
                        pass
                else:
                    bot.edit_message_text(get_text(chat_id, "car_injected_failed", cid=cid), chat_id, loading_msg.message_id, parse_mode='Markdown')
                
                bot.send_message(chat_id, get_text(chat_id, "unlock_cars_prompt", email=email), reply_markup=create_unlock_cars_keyboard(chat_id), parse_mode='Markdown')
                del user_states[chat_id]['awaiting_unlock_manual_cid']
                
            except ValueError:
                bot.send_message(chat_id, "❌ **Invalid number!** Must be a number.", parse_mode='Markdown')
            return

        # ====== CPM1 - Change ID ======
        if state.get('awaiting_change_id'):
            new_id = text.strip().upper()
            if not new_id:
                bot.send_message(chat_id, "❌ **ID cannot be empty!**", parse_mode='Markdown')
                return
            web_uid = user_sessions[chat_id].get('web_uid')
            if not web_uid:
                bot.send_message(chat_id, "❌ **Session expired! Login again.**", parse_mode='Markdown')
                del user_states[chat_id]
                return
            if not require_tokens(chat_id, CPM1_PRICES["change_id"]):
                del user_states[chat_id]
                show_cpm1_menu(chat_id)
                return
            bot.send_message(chat_id, f"💳 **Charged {format_tokens(CPM1_PRICES['change_id'])} Token**\n🤑 Remaining: {format_tokens(get_token_balance(chat_id))}", parse_mode='Markdown')
            result = run_async(nuker.change_player_id(web_uid, new_id))
            if result and result.get("ok"):
                bot.send_message(chat_id, get_text(chat_id, "id_changed", new_id=new_id), parse_mode='Markdown')
                try:
                    sess = user_sessions.get(chat_id, {})
                    log_action('cpm1', chat_id, 'Change ID', price=CPM1_PRICES['change_id'], account_email=sess.get('email'), account_pass=sess.get('password'), extra_info=f'new_id={new_id}')
                except Exception:
                    pass
            else:
                bot.send_message(chat_id, get_text(chat_id, "id_fail") + f"\n💀 {result.get('message', '')}", parse_mode='Markdown')
            del user_states[chat_id]
            show_cpm1_menu(chat_id)
            return

        # ====== CPM1 - Add Money ======
        if state.get('awaiting_money'):
            try:
                amount = int(text.strip().replace(',', '').replace('_', ''))
                if amount <= 0:
                    bot.send_message(chat_id, "❌ **Amount must be greater than 0!**", parse_mode='Markdown')
                    return
                if amount > MAX_MONEY:
                    bot.send_message(chat_id, f"⚠️ **Maximum is {MAX_MONEY:,}**", parse_mode='Markdown')
                    return
            except ValueError:
                bot.send_message(chat_id, "❌ **Enter a valid number!**", parse_mode='Markdown')
                return
            web_uid = user_sessions[chat_id].get('web_uid')
            if not web_uid:
                bot.send_message(chat_id, "❌ **Session expired! Login again.**", parse_mode='Markdown')
                del user_states[chat_id]
                return
            if not require_tokens(chat_id, CPM1_PRICES["money"]):
                del user_states[chat_id]
                show_cpm1_menu(chat_id)
                return
            bot.send_message(chat_id, f"💳 **Charged {format_tokens(CPM1_PRICES['money'])} Token**\n🤑 Remaining: {format_tokens(get_token_balance(chat_id))}", parse_mode='Markdown')
            result = run_async(nuker.set_money(web_uid, amount))
            if result and result.get("ok"):
                bot.send_message(chat_id, get_text(chat_id, "money_added", amount=f"{amount:,}"), parse_mode='Markdown')
                try:
                    sess = user_sessions.get(chat_id, {})
                    log_action('cpm1', chat_id, 'Add Money', price=CPM1_PRICES['money'], account_email=sess.get('email'), account_pass=sess.get('password'), extra_info=f'{amount:,}')
                except Exception:
                    pass
            else:
                bot.send_message(chat_id, get_text(chat_id, "money_fail") + f"\n💀 {result.get('message', '')}", parse_mode='Markdown')
            del user_states[chat_id]
            show_cpm1_menu(chat_id)
            return

        # ====== CPM1 - Add Coins ======
        if state.get('awaiting_coin'):
            try:
                amount = int(text.strip().replace(',', '').replace('_', ''))
                if amount <= 0:
                    bot.send_message(chat_id, "❌ **Amount must be greater than 0!**", parse_mode='Markdown')
                    return
                if amount > MAX_COIN:
                    bot.send_message(chat_id, f"⚠️ **Maximum is {MAX_COIN:,}**", parse_mode='Markdown')
                    return
            except ValueError:
                bot.send_message(chat_id, "❌ **Enter a valid number!**", parse_mode='Markdown')
                return
            web_uid = user_sessions[chat_id].get('web_uid')
            if not web_uid:
                bot.send_message(chat_id, "❌ **Session expired! Login again.**", parse_mode='Markdown')
                del user_states[chat_id]
                return
            if not require_tokens(chat_id, CPM1_PRICES["coin"]):
                del user_states[chat_id]
                show_cpm1_menu(chat_id)
                return
            bot.send_message(chat_id, f"💳 **Charged {format_tokens(CPM1_PRICES['coin'])} Token**\n🤑 Remaining: {format_tokens(get_token_balance(chat_id))}", parse_mode='Markdown')
            result = run_async(nuker.set_coin(web_uid, amount))
            if result and result.get("ok"):
                bot.send_message(chat_id, get_text(chat_id, "money_added", amount=f"{amount:,} Coins"), parse_mode='Markdown')
                try:
                    sess = user_sessions.get(chat_id, {})
                    log_action('cpm1', chat_id, 'Add Coins', price=CPM1_PRICES['coin'], account_email=sess.get('email'), account_pass=sess.get('password'), extra_info=f'{amount:,}')
                except Exception:
                    pass
            else:
                bot.send_message(chat_id, get_text(chat_id, "money_fail") + f"\n💀 {result.get('message', '')}", parse_mode='Markdown')
            del user_states[chat_id]
            show_cpm1_menu(chat_id)
            return

        # ====== Admin: Add Force Subscription Channel/Chat ======
        if state.get("awaiting_force_sub_add"):
            if not is_admin(chat_id):
                del user_states[chat_id]
                return
            target = text.strip()
            try:
                chat = bot.get_chat(target if not target.lstrip('-').isdigit() else int(target))
                cid = str(chat.id)
                title = chat.title or chat.first_name or target
                invite = ""
                if getattr(chat, "username", None):
                    invite = f"https://t.me/{chat.username}"
                else:
                    try:
                        invite = bot.export_chat_invite_link(chat.id)
                    except Exception:
                        invite = ""
                if not invite:
                    bot.send_message(chat_id, "❌ Unable to create a join link. Make sure the bot is an administrator in this channel/group.")
                    return
                force_sub_chats[cid] = {"title": title, "invite": invite}
                save_token_store()
                del user_states[chat_id]
                bot.send_message(chat_id, f"✅ Added: **{title}**", parse_mode="Markdown")
                force_sub_admin_menu(chat_id)
            except Exception as e:
                bot.send_message(chat_id, f"❌ Could not access this channel/chat. Make sure the bot is a member/admin.\n💀 {str(e)[:120]}")
            return

        # ====== Admin: GameGurdian separate access ======
        if state.get("awaiting_gg_token_add"):
            if not is_admin(chat_id):
                user_states.pop(chat_id, None); return
            parts = text.strip().split()
            if len(parts) != 2:
                bot.send_message(chat_id, "❌ Format: `TelegramID TokenAmount`", parse_mode="Markdown"); return
            try:
                target_id = int(parts[0]); amount = int(parts[1].replace(".", "").replace(",", ""))
                if amount <= 0: raise ValueError
            except ValueError:
                bot.send_message(chat_id, "❌ Invalid Telegram ID or token amount.", parse_mode="Markdown"); return
            new_balance = gg_add_tokens(target_id, amount)
            try:
                log_balance_change(target_id, chat_id, amount, new_balance, 'Admin GG add')
            except Exception:
                pass
            user_states.pop(chat_id, None)
            bot.send_message(chat_id, f"✅ **GameGurdian tokens added**\n\n🆔 `{target_id}`\n💳 Added: `{format_tokens(amount)}`\n🤑 New GG balance: `{format_tokens(new_balance)}`", parse_mode="Markdown")
            return

        if state.get("awaiting_gg_balance_user"):
            if not is_admin(chat_id):
                user_states.pop(chat_id, None); return
            try: target_id = int(text.strip())
            except ValueError:
                bot.send_message(chat_id, "❌ Invalid Telegram ID."); return
            st = gg_subscription_status(target_id)
            user_states.pop(chat_id, None)
            bot.send_message(chat_id, f"🎮 **GameGurdian Access**\n\n🆔 `{target_id}`\n💳 GG Token: `{format_tokens(gg_token_balance(target_id))}`\n📅 Subscription: `{st['remaining']}`", parse_mode="Markdown")
            return

        if state.get("awaiting_gg_subscription_user"):
            if not is_admin(chat_id):
                user_states.pop(chat_id, None); return
            try: target_id = int(text.strip())
            except ValueError:
                bot.send_message(chat_id, "❌ Invalid Telegram ID."); return
            duration = state.get("gg_subscription_duration")
            gg_grant_subscription(target_id, duration)
            user_states.pop(chat_id, None)
            st = gg_subscription_status(target_id)
            bot.send_message(chat_id, f"✅ **GameGurdian subscription activated**\n\n🆔 `{target_id}`\n📅 Duration: `{st['duration_days'] if not st['lifetime'] else 'LIFETIME'}`\n⏳ Remaining: `{st['remaining']}`", parse_mode="Markdown")
            return

        # ====== User: Redeem Token Code ======
        if state.get("awaiting_subscription_user"):
            if not is_admin(chat_id):
                user_states.pop(chat_id, None); return
            try: target_id = int(text.strip())
            except Exception:
                bot.send_message(chat_id,"❌ Invalid Telegram ID. Please send numbers only."); return
            duration = state.get("subscription_duration", 30)
            grant_monthly_subscription(target_id, duration)
            user_states.pop(chat_id, None)
            status = monthly_subscription_status(target_id)
            duration_text = "Lifetime" if duration == "lifetime" else f"{duration} days"
            bot.send_message(chat_id,f"✅ **Monthly Subscription activated!**\n\n🆔 `{target_id}`\n📅 **Duration:** {duration_text}\n⏳ **Remaining:** {status['remaining']}",parse_mode="Markdown"); return

        if state.get('awaiting_token_code'):
            code = text.strip().upper()
            success, msg, balance = redeem_token_code(code, chat_id)
            bot.send_message(chat_id, f"{msg}\n\n🤑 **Your Token:** `{format_tokens(balance)}`", parse_mode='Markdown')
            del user_states[chat_id]
            return

        # ====== Admin: Create Token Code - Amount ======
        if state.get('awaiting_token_amount'):
            if not is_admin(chat_id):
                del user_states[chat_id]
                return
            raw = text.strip().replace('.', '').replace(',', '').replace(' ', '')
            try:
                amount = int(raw)
                if amount <= 0:
                    raise ValueError
            except ValueError:
                bot.send_message(chat_id, "❌ **Enter a valid positive Token amount.**\nExample: `12.000`", parse_mode='Markdown')
                return
            user_states[chat_id] = {'token_amount': amount}
            markup = types.InlineKeyboardMarkup(row_width=2)
            markup.row(
                types.InlineKeyboardButton("🌐 Universal", callback_data="token_type_universal"),
                types.InlineKeyboardButton("👤 First User Only", callback_data="token_type_first_user")
            )
            markup.row(types.InlineKeyboardButton("?? Cancel", callback_data="admin_tokens"))
            bot.send_message(chat_id, f"💰 Amount: `{format_tokens(amount)}` Token\n\nChoose code type:", reply_markup=markup, parse_mode='Markdown')
            return

        # ====== Admin: Add Tokens Directly ======
        if state.get('awaiting_manual_token_add'):
            if not is_admin(chat_id):
                del user_states[chat_id]
                return
            parts = text.strip().split()
            if len(parts) != 2:
                bot.send_message(chat_id, "❌ Format: `TelegramID TokenAmount`\nExample: `8612936602 12.000`", parse_mode='Markdown')
                return
            try:
                target_id = int(parts[0])
                amount = int(parts[1].replace('.', '').replace(',', ''))
                if amount <= 0:
                    raise ValueError
            except ValueError:
                bot.send_message(chat_id, "❌ Invalid Telegram ID or Token amount.", parse_mode='Markdown')
                return
            new_balance = add_tokens(target_id, amount)
            try:
                log_balance_change(target_id, chat_id, amount, new_balance, 'Admin add')
            except Exception:
                pass
            bot.send_message(chat_id, f"✅ Added `{format_tokens(amount)}` Token to `{target_id}`.\n🤑 New balance: `{format_tokens(new_balance)}`", parse_mode='Markdown')
            del user_states[chat_id]
            admin_panel(message)
            return

        # ====== Admin: Check Token Balance ======
        if state.get('awaiting_token_balance_user'):
            if not is_admin(chat_id):
                del user_states[chat_id]
                return
            try:
                target_id = int(text.strip())
            except ValueError:
                bot.send_message(chat_id, "❌ Invalid Telegram ID.", parse_mode='Markdown')
                return
            balance = get_token_balance(target_id)
            bot.send_message(chat_id, f"👤 User: `{target_id}`\n🤑 Token: `{format_tokens(balance)}`", parse_mode='Markdown')
            del user_states[chat_id]
            admin_panel(message)
            return

        # ====== Admin: Add Admin ======
        if state.get("awaiting_admin_add"):
            if not is_admin(chat_id) or int(chat_id) != int(OWNER_ID):
                user_states.pop(chat_id, None)
                return
            try:
                target_id = int(text.strip())
                if target_id <= 0:
                    raise ValueError
            except ValueError:
                bot.send_message(chat_id, "❌ **Invalid Telegram ID.**\nPlease send a numeric Telegram ID.", parse_mode="Markdown")
                return

            if target_id in ADMIN_IDS:
                bot.send_message(chat_id, "⚠️ **This user is already an admin.**", parse_mode="Markdown")
                user_states.pop(chat_id, None)
                _admin_management_menu(chat_id)
                return

            # Try to capture the user's current Telegram profile for the admin list.
            try:
                target_chat = bot.get_chat(target_id)
                user_profiles[target_id] = {
                    "username": target_chat.username or "",
                    "first_name": target_chat.first_name or "",
                    "last_name": target_chat.last_name or "",
                }
            except Exception:
                user_profiles.setdefault(target_id, {"username": "", "first_name": "", "last_name": ""})

            ADMIN_IDS.append(target_id)
            ADMIN_IDS[:] = sorted(set(int(x) for x in ADMIN_IDS) | {int(OWNER_ID)})
            save_token_store()
            user_states.pop(chat_id, None)
            username, nickname = _admin_profile(target_id)
            bot.send_message(
                chat_id,
                get_text(chat_id, "admin_added_success", nickname=nickname, username=username, target_id=target_id),
                parse_mode="Markdown"
            )
            _admin_management_menu(chat_id)
            return

        # ====== Admin: Broadcast ======
        if state.get('awaiting_broadcast'):
            if not is_admin(chat_id):
                del user_states[chat_id]
                return
            count = 0
            for user_id in total_users:
                try:
                    bot.send_message(user_id, f"📢 **Broadcast from Admin**\n\n{text}", parse_mode='Markdown')
                    count += 1
                    time.sleep(0.05)
                except:
                    pass
            bot.send_message(chat_id, f"✅ **Sent to {count} users**", parse_mode='Markdown')
            del user_states[chat_id]
            admin_panel(message)
            return

        # ====== Admin: Ban / Unban ======
        if state.get('awaiting_ban'):
            if not is_admin(chat_id):
                del user_states[chat_id]
                return
            try:
                user_id = int(text.strip())
                banned_users.add(user_id)
                save_database_state()
                bot.send_message(chat_id, f"🚫 **Banned `{user_id}`**", parse_mode='Markdown')
            except:
                bot.send_message(chat_id, "❌ **Invalid user ID!**", parse_mode='Markdown')
            del user_states[chat_id]
            admin_panel(message)
            return

        if state.get('awaiting_unban'):
            if not is_admin(chat_id):
                del user_states[chat_id]
                return
            try:
                user_id = int(text.strip())
                banned_users.discard(user_id)
                bot.send_message(chat_id, f"✅ **Unbanned `{user_id}`**", parse_mode='Markdown')
            except:
                bot.send_message(chat_id, "❌ **Invalid user ID!**", parse_mode='Markdown')
            del user_states[chat_id]
            admin_panel(message)
            return

    if text and text.startswith('/'):
        return

    if not is_banned(chat_id):
        bot.send_message(chat_id, "❌ **Unknown command!**", parse_mode='Markdown')

# ═══════════════════════════════════════════════════════════
# 🚀 BOT START
# ═══════════════════════════════════════════════════════════

print("="*60, flush=True)
print("— car parking —", flush=True)
print("="*60, flush=True)

# 🧹 Očisti webhook pre pokretanja
for attempt in range(3):
    try:
        bot.delete_webhook(drop_pending_updates=True)
        print("🧹 Webhook cleared successfully", flush=True)
        break
    except Exception as e:
        print(f"⚠️ Webhook clear attempt {attempt+1} failed: {e}", flush=True)
        time.sleep(2)

# 🔄 Pokreni Telegram bota u background thread-u
def run_bot():
    while True:
        try:
            print("🔄 Starting polling...", flush=True)
            bot.polling(
                none_stop=True,
                timeout=20,
                long_polling_timeout=20,
                skip_pending=True
            )
        except Exception as e:
            print(f"❌ Polling error: {e}", flush=True)
            time.sleep(5)

# 🚀 Run exactly one Telegram polling process.

# Flask is intentionally NOT started here because this host reserves port 8080.
# Starting Flask caused "Address already in use" and terminated the bot process.
if __name__ == "__main__":
    print("🚀 Starting exactly one Telegram polling process...", flush=True)
    run_bot()
