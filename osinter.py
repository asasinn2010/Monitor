import os
import sys
import json
import asyncio
import re
import math
import difflib
import time
import hashlib
import secrets
import urllib.request
import urllib.error
import logging
import ssl
from datetime import datetime, timedelta, timezone
from collections import defaultdict
from contextlib import asynccontextmanager
from typing import Optional, List, Dict, Any

# Налаштування часового поясу України
try:
    import zoneinfo
    KYIV_TZ = zoneinfo.ZoneInfo("Europe/Kyiv")
except Exception:
    KYIV_TZ = timezone(timedelta(hours=3))

from fastapi import FastAPI, WebSocket, WebSocketDisconnect, Depends, HTTPException, Header, Request
from fastapi.responses import HTMLResponse
from fastapi.middleware.cors import CORSMiddleware
from pydantic import BaseModel
import aiosqlite

from telethon import TelegramClient, events
from telethon.errors import SessionPasswordNeededError, ApiIdInvalidError
from telethon.tl.functions.channels import JoinChannelRequest

# --- ОПЦІОНАЛЬНІ ЗАЛЕЖНОСТІ (OSINT Search Engine v2) ---
try:
    from rapidfuzz import fuzz
except ImportError:
    fuzz = None

try:
    import ahocorasick
    HAS_AHOCORASICK = True
except ImportError:
    HAS_AHOCORASICK = False

try:
    import spacy
    nlp = spacy.load("uk_core_news_sm")
    HAS_SPACY = True
except Exception:
    HAS_SPACY = False

# ==========================================
# 1. КОНФІГУРАЦІЯ ТА ЛОГУВАННЯ
# ==========================================
API_ID = 23700972
API_HASH = "7050f9cad1b2dcec3251779ec7e99298"
AI_KEY = "AIzaSyBp2L4_auHIOZnazMuCXZkIXO1qG7wKDb0"

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
SESSIONS_DIR = os.path.join(BASE_DIR, "sessions")
DB_FILE = os.path.join(BASE_DIR, "osinter.db")
os.makedirs(SESSIONS_DIR, exist_ok=True)

system_logs = []
class UILogHandler(logging.Handler):
    def emit(self, record):
        log_entry = {
            "time": datetime.now(KYIV_TZ).strftime("%H:%M:%S"),
            "level": record.levelname,
            "msg": self.format(record)
        }
        system_logs.insert(0, log_entry)
        if len(system_logs) > 300:
            system_logs.pop()

logger = logging.getLogger("OSINTer")
logger.setLevel(logging.INFO)@app.post("/api/ai/action")
logger.addHandler(UILogHandler())
logging.getLogger("telethon").setLevel(logging.WARNING)

telegram_clients = {}

TRUSTED_SOURCES = [
    "Суспільне", "Українська правда", "Мілітарний", "Армія TV", 
    "Генеральний штаб", "ГУР", "СБУ", "ДПСУ", "Радіо Свобода", 
    "Еспресо", "Цензор", "Повернись живим", "DIUkraine"
]

class AppAuthRequest(BaseModel): username: str; password: str
class UserStatusReq(BaseModel): status: str
class PhoneRequest(BaseModel): phone: str
class CodeRequest(BaseModel): phone: str; code: str; phone_code_hash: str; password: Optional[str] = None
class AIRequest(BaseModel): text: str; mode: Optional[str] = 'general'
class SettingsRequest(BaseModel): hype_threshold: int
class GroupRequest(BaseModel): group_name: str; channel_id: str; channel_name: Optional[str] = ""
class BulkGroupRequest(BaseModel): group_name: str; channels: List[Dict[str, Any]]
class SearchRequest(BaseModel): query: str; limit: int; fuzzy: bool; threshold: int = 80
class BookmarkRequest(BaseModel): source: str; text: str; link: str; time: str
class ClearDBRequest(BaseModel): 
    target: str
    username: Optional[str] = None
class TasksSaveRequest(BaseModel): tasks: List[Dict[str, Any]]
class LiveStatusRequest(BaseModel): is_live: bool
class AdminLiveStatusRequest(BaseModel): is_live: bool

class TopologyRequest(BaseModel): period: str
class GraphSaveRequest(BaseModel):
    period: str
    nodes: List[Dict[str, Any]]
    edges: List[Dict[str, Any]]
    ai_summary: str

class GraphModeRequest(BaseModel): mode: str

server_monitoring_state = {}
processed_links_set = set()
processed_links_queue = []

# ==========================================
# 2. АНАЛІТИЧНЕ ЯДРО V2 (NLP + Aho-Corasick)
# ==========================================
class NLPProcessor:
    """Відповідає за лемматизацію та нормалізацію тексту"""
    @staticmethod
    def normalize_and_lemmatize(text: str) -> tuple[str, str]:
        if not text: return "", ""
        # 1. Нормалізація (Жорсткі правила для ворога)
        t = text.replace("РФ", "рф").replace("Рф", "рф")
        t = t.replace("Росія", "росія").replace("РОСІЯ", "росія").replace("Росії", "росії")
        t = t.replace("Москва", "москва").replace("МОСКВА", "москва")
        
        # 2. Лемматизація
        if HAS_SPACY:
            doc = nlp(t.lower())
            lemmatized = " ".join([token.lemma_ for token in doc])
        else:
            # Fallback стемінг
            words = re.findall(r'[a-zA-Zа-яА-ЯіїєґІЇЄҐ0-9\-]+', t.lower())
            lemmatized = " ".join([SmartSearch.stem(w) for w in words])
            
        return t, lemmatized

    @staticmethod
    def lemmatize_word(word: str) -> str:
        if HAS_SPACY:
            return nlp(word.lower())[0].lemma_
        return SmartSearch.stem(word.lower())

class AhoCorasickAutomaton:
    """Швидкий $O(N)$ пошук ключових слів у тексті з перевіркою меж слів"""
    def __init__(self):
        self.automaton = None
        self.fallback_trie = {}
        if HAS_AHOCORASICK:
            self.automaton = ahocorasick.Automaton()

    def build(self, keywords: set):
        if HAS_AHOCORASICK:
            self.automaton = ahocorasick.Automaton()
            for idx, key in enumerate(keywords):
                self.automaton.add_word(key, (idx, key))
            self.automaton.make_automaton()
        else:
            self.fallback_trie = {}
            for word in keywords:
                node = self.fallback_trie
                for char in word:
                    if char not in node: node[char] = {}
                    node = node[char]
                node['__end__'] = word

    def search(self, text: str) -> set:
        found = set()
        text_len = len(text)
        if HAS_AHOCORASICK:
            if self.automaton and len(self.automaton) > 0:
                for end_index, (insert_order, original_value) in self.automaton.iter(text):
                    start_index = end_index - len(original_value) + 1
                    left_ok = start_index == 0 or not (text[start_index - 1].isalnum() or text[start_index - 1] == '-')
                    right_ok = end_index == text_len - 1 or not (text[end_index + 1].isalnum() or text[end_index + 1] == '-')
                    if left_ok and right_ok:
                        found.add(original_value)
        else:
            for i in range(text_len):
                left_ok = i == 0 or not (text[i - 1].isalnum() or text[i - 1] == '-')
                if not left_ok: continue
                node = self.fallback_trie
                for j in range(i, text_len):
                    char = text[j]
                    if char not in node: break
                    node = node[char]
                    if '__end__' in node:
                        right_ok = j == text_len - 1 or not (text[j + 1].isalnum() or text[j + 1] == '-')
                        if right_ok:
                            found.add(node['__end__'])
        return found

global_automaton = AhoCorasickAutomaton()

class SmartSearch:
    SYNONYMS = {
        "шахед": ["герань", "мопед", "бпла", "дрон", "безпілотник", "shahed"],
        "вибух": ["бавовна", "приліт", "удар", "хлопок", "вибухи"],
        "росія": ["рф", "русня", "московія", "кацапія", "ворог", "запорєбрік"],
        "зсу": ["сили оборони", "наші", "українські військові", "війська"],
        "ппо": ["зрк", "протиповітряна", "відбиття", "patriot", "nasams", "iris-t"],
        "тцк": ["військкомат", "тцк та сп", "мобілізація", "повістка"]
    }

    @staticmethod
    def stem(word: str) -> str:
        if len(word) <= 4: return word
        return re.sub(r'(ами|ями|ою|єю|ів|їв|ям|ам|ах|ях|ій|ий|им|их|ому|їм|ть|ти|ся|сь|а|у|е|о|и|і|ї|я)$', '', word)

class TextProcessor:
    @staticmethod
    def normalize_text(text: str) -> str:
        if not text: return ""
        t = text.replace("РФ", "рф").replace("Рф", "рф")
        t = t.replace("Росія", "росія").replace("РОСІЯ", "росія").replace("Росії", "росії")
        t = t.replace("Москва", "москва").replace("МОСКВА", "москва")
        return t

    @staticmethod
    def extract_entities(text: str) -> dict:
        w_matches = re.findall(r'(?i)\b(шахед[и]?|ланцет[и]?|f-16|himars|іскандер[и]?|калібр[и]?|су-34|міг-31к|ракет[аи]|дрон[и]?)\b', text)
        l_matches = re.findall(r'(?i)(?:біля|в|у|по|на)\s+([А-ЯІЇЄҐ][а-яіїєґ]+)', text)
        return {"weapons": list(set(w.lower() for w in w_matches)), "locations": list(set(l_matches))}

    @staticmethod
    def boolean_match(text: str, query: str, smart: bool = False) -> bool:
        if not query: return True
        t = text.lower()
        q = query.lower()
        text_words = set(re.findall(r'[a-zA-Zа-яА-ЯіїєґІЇЄҐ0-9\-]+', t)) if smart else set()
        
        def match_part(part: str) -> bool:
            part = part.strip()
            if not part: return True
            if smart: return SmartSearch.is_match(part, text_words, t)
            else: return part in t

        if " not " in q:
            parts = q.split(" not ")
            if match_part(parts[1]): return False
            q = parts[0]
            
        if " near/" in q:
            near_match = re.search(r'(\w+)\s+near/(\d+)\s+(\w+)', q)
            if near_match:
                w1, dist, w2 = near_match.groups()
                pattern = f"{w1}.{{0,{int(dist)*10}}}{w2}|{w2}.{{0,{int(dist)*10}}}{w1}"
                if not re.search(pattern, t): return False
                q = re.sub(r'\w+\s+near/\d+\s+\w+', '', q).strip()
                if not q: return True
                
        if " and " in q: return all(match_part(p) for p in q.split(" and ") if p.strip())
        if " or " in q: return any(match_part(p) for p in q.split(" or ") if p.strip())
        return match_part(q)

class EngineV2:
    @staticmethod
    def compile_automaton(monitoring_state: dict):
        keywords = set()
        for state in monitoring_state.values():
            if not state.get("is_live"): continue
            for task in state.get("tasks", []):
                if not task.get("active"): continue
                query = task.get("query", "").lower()
                clean_words = re.findall(r'\b(?!(?:and|or|not|near)\b)[a-zа-яіїєґ0-9\-]+\b', query)
                for w in clean_words:
                    keywords.add(w)
                    keywords.add(NLPProcessor.lemmatize_word(w))
                    for base, syns in SmartSearch.SYNONYMS.items():
                        if w == base or w in syns:
                            keywords.add(base)
                            keywords.update(syns)
        global_automaton.build(keywords)

    @staticmethod
    def fast_boolean_match(lemmatized_text: str, raw_text: str, query: str, found_keywords: set, smart: bool = False) -> bool:
        if not query: return True
        q = query.lower()
        
        def match_part(part: str) -> bool:
            part = part.strip()
            if not part: return True
            
            if smart:
                lemmatized_part = NLPProcessor.lemmatize_word(part)
                search_terms = [part, lemmatized_part]
                for k, v in SmartSearch.SYNONYMS.items():
                    if part == k or part in v: search_terms.extend([k] + v)
                
                for term in search_terms:
                    if term in found_keywords: return True
                    pattern = r'\b' + re.escape(term) + r'\b'
                    if re.search(pattern, lemmatized_text) or re.search(pattern, raw_text.lower()):
                        return True
                return False
            else:
                pattern = r'\b' + re.escape(part) + r'\b'
                return bool(re.search(pattern, raw_text.lower()))

        if " not " in q:
            parts = q.split(" not ")
            if match_part(parts[1]): return False
            q = parts[0]
            
        if " near/" in q:
            near_match = re.search(r'(\w+)\s+near/(\d+)\s+(\w+)', q)
            if near_match:
                w1, dist, w2 = near_match.groups()
                pattern = f"{w1}.{{0,{int(dist)*10}}}{w2}|{w2}.{{0,{int(dist)*10}}}{w1}"
                if not re.search(pattern, raw_text.lower()): return False
                q = re.sub(r'\w+\s+near/\d+\s+\w+', '', q).strip()
                if not q: return True
                
        if " and " in q: return all(match_part(p) for p in q.split(" and ") if p.strip())
        if " or " in q: return any(match_part(p) for p in q.split(" or ") if p.strip())
        return match_part(q)

class GeoAnalyzer:
    GEO_TERMS = {
        "UA": ["київ", "харків", "одеса", "зсу", "генштаб", "україна", "львів", "дніпро", "тцк", "сп"],
        "RU": ["росія", "москва", "рф", "белгород", "курск", "вс рф", "сво", "кремль"]
    }
    @staticmethod
    def analyze(text: str, channel_name: str) -> dict:
        combined = (str(channel_name) + " " + str(text)).lower()
        scores = {"UA": 0, "RU": 0, "Unknown": 0.1}
        for reg, terms in GeoAnalyzer.GEO_TERMS.items():
            scores[reg] += sum(0.5 for t in terms if t in combined)
        ru_chars = len(re.findall(r'[ыэъё]', combined))
        uk_chars = len(re.findall(r'[іїєґ]', combined))
        if ru_chars > uk_chars * 2 or ru_chars >= 3: scores["RU"] += 1.0
        elif uk_chars > ru_chars * 2 or uk_chars >= 3: scores["UA"] += 1.0
        best = max(scores, key=scores.get)
        return {"region": best if scores[best] >= 0.5 else "Unknown"}

async def call_gemini(prompt: str, key: str):
    if not key: return None, "Не вказано API ключ"
    models = ["gemini-1.5-flash", "gemini-1.5-pro", "gemini-flash-latest"]
    data = json.dumps({"contents": [{"parts": [{"text": prompt}]}]}).encode('utf-8')
    ctx = ssl._create_unverified_context()
    loop = asyncio.get_event_loop()
    last_error = "Невідома помилка"
    for model in models:
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent?key={key}"
        req = urllib.request.Request(url, data=data, headers={'Content-Type': 'application/json'})
        retries = 3
        for attempt in range(retries):
            try:
                def fetch():
                    try:
                        with urllib.request.urlopen(req, timeout=15, context=ctx) as response:
                            return json.loads(response.read().decode('utf-8'))
                    except urllib.error.HTTPError as http_err:
                        err_body = http_err.read().decode('utf-8')
                        raise Exception(f"HTTP {http_err.code}: {err_body}")
                    except Exception as e:
                        raise Exception(str(e))
                res_data = await loop.run_in_executor(None, fetch)
                if res_data and 'candidates' in res_data and res_data['candidates']:
                    return res_data['candidates'][0]['content']['parts'][0]['text'], None
            except Exception as e:
                err_str = str(e)
                last_error = err_str
                if "429" in err_str or "quota" in err_str.lower() or "exhausted" in err_str.lower():
                    logger.warning(f"Gemini API ліміт на {model}. Затримка 5 сек (Спроба {attempt+1}/{retries})...")
                    await asyncio.sleep(5)
                    continue 
                break 
    logger.warning(f"ШІ недоступний. Остання помилка: {last_error}")
    return None, last_error

# ==========================================
# 3. ФУНКЦІЇ ДОПОМІЖНІ ТА WEBSOCKET
# ==========================================
async def update_stats(username: str, field: str):
    now = datetime.now(KYIV_TZ).strftime("%Y-%m-%d %H:%M:%S")
    async with aiosqlite.connect(DB_FILE) as db:
        await db.execute(f"""
            INSERT INTO user_stats (username, {field}, last_active, last_login)
            VALUES (?, 1, ?, ?)
            ON CONFLICT(username) DO UPDATE SET
              {field} = {field} + 1,
              last_active = excluded.last_active
              {', last_login = excluded.last_login' if field == 'total_logins' else ''}
        """, (username, now, now))
        await db.commit()

class ConnectionManager:
    def __init__(self):
        self.active_connections = []
    async def connect(self, ws: WebSocket, username: str):
        await ws.accept()
        self.active_connections.append({"ws": ws, "user": username})
    def disconnect(self, ws: WebSocket):
        self.active_connections = [c for c in self.active_connections if c["ws"] != ws]

manager = ConnectionManager()

async def telegram_event_handler(event):
    if not event.raw_text: return
    
    norm_text, lemma_text = NLPProcessor.normalize_and_lemmatize(event.raw_text)
    
    try: 
        chat = await event.get_chat()
        source = getattr(chat, 'title', 'Private')
        username = getattr(chat, 'username', None)
    except: 
        source = "Unknown"
        username = None

    geo = GeoAnalyzer.analyze(norm_text, source)

    fwd_source = None
    if event.fwd_from:
        fwd_source = event.fwd_from.from_name
        if not fwd_source:
            try:
                ent = await event.client.get_entity(event.fwd_from.from_id)
                fwd_source = getattr(ent, 'title', getattr(ent, 'username', 'Unknown'))
            except: pass

    if username: link = f"https://t.me/{username}/{event.id}"
    else:
        chat_id_str = str(event.chat_id)
        if chat_id_str.startswith("-100"): chat_id_str = chat_id_str[4:]
        elif chat_id_str.startswith("-"): chat_id_str = chat_id_str[1:]
        link = f"https://t.me/c/{chat_id_str}/{event.id}"

    global processed_links_set, processed_links_queue
    if link in processed_links_set: return
    processed_links_set.add(link)
    processed_links_queue.append(link)
    if len(processed_links_queue) > 5000: processed_links_set.discard(processed_links_queue.pop(0))

    found_in_text = global_automaton.search(lemma_text + " " + norm_text.lower())

    for current_username, state_data in server_monitoring_state.items():
        if not state_data.get("is_live", False): continue
            
        matched_tasks = []
        for task in state_data.get("tasks", []):
            if not task.get("active", True): continue
            
            target = task.get("target", "all")
            if target != "all":
                target_channels = task.get("targetChannels", [])
                if source not in target_channels: continue
            
            smart_mode = task.get("smart", False)
            if EngineV2.fast_boolean_match(lemma_text, norm_text, task.get("query", ""), found_in_text, smart=smart_mode):
                matched_tasks.append(task.get("name", "Unknown"))
        
        if matched_tasks:
            msg_payload = {
                "id": event.id, "time": datetime.now(KYIV_TZ).strftime("%Y-%m-%d %H:%M:%S"),
                "channel": source, "text": norm_text, "link": link,
                "fwd_source": fwd_source, "isIpso": False, "ipsoScore": 0,
                "region": geo['region'], "tasks": matched_tasks, "hasMedia": bool(event.media)
            }
            
            async with aiosqlite.connect(DB_FILE) as db:
                await db.execute("INSERT INTO messages (username, time, source, task_name, text, lemmatized_text, link, fwd_source, is_ipso) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
                                 (current_username, msg_payload["time"], source, ", ".join(matched_tasks), norm_text, lemma_text, link, fwd_source, 0))
                await db.commit()
            
            await update_stats(current_username, 'total_messages')
                
            for conn in manager.active_connections:
                if conn["user"] == current_username:
                    try: await conn["ws"].send_json({"type": "message", "data": msg_payload})
                    except: pass

# ==========================================
# 4. БАЗА ДАНИХ ТА ЗАПУСК
# ==========================================
@asynccontextmanager
async def lifespan(app: FastAPI):
    logger.info("Ініціалізація V2 Engine та міграція БД...")
    async with aiosqlite.connect(DB_FILE) as db:
        await db.execute("PRAGMA journal_mode=WAL;")
        
        await db.execute('''CREATE TABLE IF NOT EXISTS users (id INTEGER PRIMARY KEY AUTOINCREMENT, username TEXT UNIQUE, password_hash TEXT, role TEXT, status TEXT, created_at TEXT)''')
        await db.execute('''CREATE TABLE IF NOT EXISTS api_tokens (token TEXT PRIMARY KEY, username TEXT, created_at TEXT)''')
        await db.execute('''CREATE TABLE IF NOT EXISTS user_logs (id INTEGER PRIMARY KEY AUTOINCREMENT, username TEXT, action TEXT, details TEXT, time TEXT)''')
        await db.execute('''CREATE TABLE IF NOT EXISTS messages (id INTEGER PRIMARY KEY AUTOINCREMENT, username TEXT, time TEXT, source TEXT, task_name TEXT, text TEXT, lemmatized_text TEXT DEFAULT '', link TEXT, fwd_source TEXT, is_ipso INTEGER DEFAULT 0)''')
        await db.execute('''CREATE TABLE IF NOT EXISTS settings (username TEXT, key TEXT, value TEXT, PRIMARY KEY (username, key))''')
        await db.execute('''CREATE TABLE IF NOT EXISTS channel_groups (id INTEGER PRIMARY KEY AUTOINCREMENT, username TEXT, group_name TEXT, channel_id TEXT, channel_name TEXT, UNIQUE(username, group_name, channel_id))''')
        await db.execute('''CREATE TABLE IF NOT EXISTS bookmarks (id INTEGER PRIMARY KEY AUTOINCREMENT, username TEXT, source TEXT, text TEXT, link TEXT, time TEXT)''')
        await db.execute('''CREATE TABLE IF NOT EXISTS network_snapshots (id INTEGER PRIMARY KEY AUTOINCREMENT, username TEXT, created_at TEXT, period TEXT, nodes TEXT, edges TEXT, ai_summary TEXT)''')
        await db.execute('''CREATE TABLE IF NOT EXISTS user_tasks (username TEXT PRIMARY KEY, tasks_json TEXT)''')
        await db.execute('''CREATE TABLE IF NOT EXISTS user_telegram_sessions (phone TEXT, username TEXT NOT NULL, created_at TEXT, PRIMARY KEY(phone, username))''')
        await db.execute('''CREATE TABLE IF NOT EXISTS user_stats (username TEXT PRIMARY KEY, total_messages INTEGER DEFAULT 0, total_searches INTEGER DEFAULT 0, total_ai_requests INTEGER DEFAULT 0, total_bookmarks INTEGER DEFAULT 0, total_logins INTEGER DEFAULT 0, last_active TEXT, last_login TEXT)''')

        await db.execute('''CREATE TABLE IF NOT EXISTS message_embeddings (msg_id INTEGER PRIMARY KEY, embedding BLOB)''')

        try: await db.execute("ALTER TABLE network_snapshots ADD COLUMN ai_summary TEXT DEFAULT ''")
        except Exception: pass
        
        try: await db.execute("ALTER TABLE messages ADD COLUMN lemmatized_text TEXT DEFAULT ''")
        except Exception: pass

        tables_to_migrate = ['messages', 'channel_groups', 'bookmarks', 'settings', 'network_snapshots']
        for table in tables_to_migrate:
            async with db.execute(f"PRAGMA table_info({table})") as cursor:
                columns = [row[1] for row in await cursor.fetchall()]
                if 'username' not in columns:
                    try: await db.execute(f"ALTER TABLE {table} ADD COLUMN username TEXT DEFAULT 'Admin'")
                    except Exception: pass

        await db.execute("DROP TABLE IF EXISTS messages_fts")
        await db.execute("CREATE VIRTUAL TABLE messages_fts USING fts5(text, lemmatized_text, source, username, content=messages, content_rowid=id)")
        await db.execute("DROP TRIGGER IF EXISTS m_ins")
        await db.execute("CREATE TRIGGER m_ins AFTER INSERT ON messages BEGIN INSERT INTO messages_fts(rowid, text, lemmatized_text, source, username) VALUES (new.id, new.text, new.lemmatized_text, new.source, new.username); END;")
        
        await db.execute("CREATE INDEX IF NOT EXISTS idx_username_time ON messages(username, time)")
        
        admin_pass = hashlib.sha256("Prokop4yk23694!".encode()).hexdigest()
        await db.execute("INSERT OR IGNORE INTO users (username, password_hash, role, status, created_at) VALUES (?, ?, 'admin', 'approved', ?)",
                         ("Admin", admin_pass, datetime.now(KYIV_TZ).strftime("%Y-%m-%d %H:%M:%S")))
        await db.commit()

        logger.info("Завантаження стану моніторингу (24/7 Engine)...")
        async with db.execute("SELECT username, tasks_json FROM user_tasks") as cursor:
            for row in await cursor.fetchall():
                if row[0] not in server_monitoring_state: server_monitoring_state[row[0]] = {"is_live": False, "tasks": []}
                server_monitoring_state[row[0]]["tasks"] = json.loads(row[1]) if row[1] else []
                
        async with db.execute("SELECT username, value FROM settings WHERE key='is_live'") as cursor:
            for row in await cursor.fetchall():
                if row[0] not in server_monitoring_state: server_monitoring_state[row[0]] = {"is_live": False, "tasks": []}
                server_monitoring_state[row[0]]["is_live"] = (row[1] == 'true')
                
        EngineV2.compile_automaton(server_monitoring_state)
    
    logger.info("БД SQLite готова.")
    for file in os.listdir(SESSIONS_DIR):
        if file.endswith(".session"):
            phone = file.replace(".session", "")
            client = TelegramClient(os.path.join(SESSIONS_DIR, phone), API_ID, API_HASH)
            await client.connect()
            if await client.is_user_authorized():
                telegram_clients[phone] = client
                client.add_event_handler(telegram_event_handler, events.NewMessage)
                logger.info(f"✅ Акаунт {phone} онлайн.")
            else: await client.disconnect()
    yield
    for client in telegram_clients.values(): await client.disconnect()

app = FastAPI(title="OSINTer Web", lifespan=lifespan)
app.add_middleware(CORSMiddleware, allow_origins=["*"], allow_credentials=True, allow_methods=["*"], allow_headers=["*"])

# ==========================================
# 5. СИСТЕМА АВТОРИЗАЦІЇ ТА API
# ==========================================
async def get_current_user(authorization: str = Header(None)):
    if not authorization or not authorization.startswith("Bearer "): raise HTTPException(status_code=401, detail="Немає токена")
    token = authorization.split(" ")[1]
    async with aiosqlite.connect(DB_FILE) as db:
        async with db.execute("SELECT username FROM api_tokens WHERE token=?", (token,)) as cursor:
            row = await cursor.fetchone()
            if not row: raise HTTPException(status_code=401, detail="Невірний токен")
            async with db.execute("SELECT role, status FROM users WHERE username=?", (row[0],)) as c2:
                user = await c2.fetchone()
                if not user or user[1] != 'approved': raise HTTPException(status_code=403, detail="Акаунт не підтверджено")
                return {"username": row[0], "role": user[0], "status": user[1]}

async def get_admin_user(user: dict = Depends(get_current_user)):
    if user['role'] != 'admin': raise HTTPException(status_code=403, detail="Потрібні права адміністратора")
    return user

async def log_action(username: str, action: str, details: str = ""):
    async with aiosqlite.connect(DB_FILE) as db:
        await db.execute("INSERT INTO user_logs (username, action, details, time) VALUES (?, ?, ?, ?)",
                         (username, action, str(details)[:200], datetime.now(KYIV_TZ).strftime("%Y-%m-%d %H:%M:%S")))
        await db.commit()

@app.post("/api/app_auth/register")
async def app_register(req: AppAuthRequest):
    if not req.username.strip() or not req.password.strip(): return {"error": "Логін та пароль не можуть бути порожніми."}
    pwd_hash = hashlib.sha256(req.password.encode()).hexdigest()
    async with aiosqlite.connect(DB_FILE) as db:
        try:
            await db.execute("INSERT INTO users (username, password_hash, role, status, created_at) VALUES (?, ?, 'user', 'pending', ?)",
                             (req.username, pwd_hash, datetime.now(KYIV_TZ).strftime("%Y-%m-%d %H:%M:%S")))
            await db.commit()
            return {"status": "ok", "message": "Реєстрація успішна. Очікуйте підтвердження адміністратора."}
        except aiosqlite.IntegrityError: return {"error": "Користувач з таким логіном вже існує"}

@app.post("/api/app_auth/login")
async def app_login(req: AppAuthRequest):
    pwd_hash = hashlib.sha256(req.password.encode()).hexdigest()
    async with aiosqlite.connect(DB_FILE) as db:
        async with db.execute("SELECT status, role FROM users WHERE username=? AND password_hash=?", (req.username, pwd_hash)) as cursor:
            user = await cursor.fetchone()
            if not user: return {"error": "Невірний логін або пароль"}
            if user[0] == 'pending': return {"error": "Ваш акаунт ще не підтверджено адміністратором."}
            if user[0] == 'blocked': return {"error": "Ваш акаунт заблоковано."}
            token = secrets.token_hex(32)
            await db.execute("INSERT INTO api_tokens (token, username, created_at) VALUES (?, ?, ?)", (token, req.username, datetime.now(KYIV_TZ).strftime("%Y-%m-%d %H:%M:%S")))
            await db.commit()
            await update_stats(req.username, 'total_logins')
            await log_action(req.username, "Авторизація", "Вхід у систему")
            return {"token": token, "username": req.username, "role": user[1]}

@app.get("/api/app_auth/me")
async def app_me(user: dict = Depends(get_current_user)):
    return user

# --- ЕНДПОІНТИ АДМІНІСТРАТОРА ---
@app.get("/api/admin/users")
async def get_all_users(admin: dict = Depends(get_admin_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        async with db.execute("SELECT id, username, role, status, created_at FROM users ORDER BY created_at DESC") as cursor:
            return [{"id": r[0], "username": r[1], "role": r[2], "status": r[3], "created_at": r[4]} for r in await cursor.fetchall()]

@app.post("/api/admin/users/{user_id}/status")
async def change_user_status(user_id: int, req: UserStatusReq, admin: dict = Depends(get_admin_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        async with db.execute("SELECT username FROM users WHERE id=?", (user_id,)) as cursor:
            row = await cursor.fetchone()
            if not row: return {"error": "Користувача не знайдено"}
            username = row[0]
            if username == 'Admin': return {"error": "Неможливо змінити статус адміністратора"}
        await db.execute("UPDATE users SET status=? WHERE id=?", (req.status, user_id))
        await db.commit()
    await log_action(admin['username'], "Зміна статусу", f"Користувач {username} -> {req.status}")
    return {"status": "ok"}

@app.post("/api/admin/user/{username}/live_status")
async def admin_set_live_status(username: str, req: AdminLiveStatusRequest, admin: dict = Depends(get_admin_user)):
    val = 'true' if req.is_live else 'false'
    async with aiosqlite.connect(DB_FILE) as db:
        await db.execute("INSERT OR REPLACE INTO settings (username, key, value) VALUES (?, 'is_live', ?)", (username, val))
        await db.commit()
    if username not in server_monitoring_state: server_monitoring_state[username] = {"is_live": False, "tasks": []}
    server_monitoring_state[username]['is_live'] = req.is_live
    EngineV2.compile_automaton(server_monitoring_state)
    await log_action(admin['username'], "Моніторинг", f"Адмін: {'УВІМКНЕНО' if req.is_live else 'ЗУПИНЕНО'} для {username}")
    return {"status": "ok"}

@app.post("/api/admin/user/{username}/graph_mode")
async def admin_set_graph_mode(username: str, req: GraphModeRequest, admin: dict = Depends(get_admin_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        await db.execute("INSERT OR REPLACE INTO settings (username, key, value) VALUES (?, 'graph_mode', ?)", (username, req.mode))
        await db.commit()
    await log_action(admin['username'], "Режим графа", f"{username} -> {req.mode}")
    return {"status": "ok"}

@app.delete("/api/admin/users/{user_id}")
async def delete_user(user_id: int, admin: dict = Depends(get_admin_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        async with db.execute("SELECT username FROM users WHERE id=?", (user_id,)) as cursor:
            row = await cursor.fetchone()
            if not row: return {"error": "Користувача не знайдено"}
            username = row[0]
            if username == 'Admin': return {"error": "Неможливо видалити адміністратора"}
        await db.execute("DELETE FROM users WHERE id=?", (user_id,))
        await db.execute("DELETE FROM api_tokens WHERE username=?", (username,))
        await db.commit()
    await log_action(admin['username'], "Видалення", f"Видалено {username}")
    return {"status": "ok"}

@app.get("/api/admin/logs")
async def get_system_logs(admin: dict = Depends(get_admin_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        async with db.execute("SELECT id, username, action, details, time FROM user_logs ORDER BY id DESC LIMIT 500") as cursor:
            return [{"id": r[0], "username": r[1], "action": r[2], "details": r[3], "time": r[4]} for r in await cursor.fetchall()]

@app.get("/api/admin/stats")
async def get_admin_stats(admin: dict = Depends(get_admin_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        query = """
            SELECT u.username, u.role, u.status, 
                   IFNULL(s.total_messages, 0), IFNULL(s.total_searches, 0), 
                   IFNULL(s.total_ai_requests, 0), IFNULL(s.total_bookmarks, 0), 
                   IFNULL(s.total_logins, 0), s.last_active, s.last_login,
                   IFNULL((SELECT value FROM settings WHERE key='is_live' AND username=u.username), 'false') as is_live,
                   IFNULL((SELECT value FROM settings WHERE key='graph_mode' AND username=u.username), 'individual') as graph_mode
            FROM users u
            LEFT JOIN user_stats s ON u.username = s.username
            ORDER BY u.created_at DESC
        """
        async with db.execute(query) as cursor:
            return [{"username": r[0], "role": r[1], "status": r[2], "messages": r[3], "searches": r[4], "ai": r[5], "bookmarks": r[6], "logins": r[7], "last_active": r[8], "last_login": r[9], "is_live": r[10]=='true', "graph_mode": r[11]} for r in await cursor.fetchall()]

@app.get("/api/admin/user/{username}/detail")
async def get_user_detail(username: str, admin: dict = Depends(get_admin_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        async with db.execute("SELECT tasks_json FROM user_tasks WHERE username=?", (username,)) as c:
            row = await c.fetchone()
            tasks = json.loads(row[0]) if row else []
        async with db.execute("SELECT DISTINCT group_name FROM channel_groups WHERE username=?", (username,)) as c:
            groups = [r[0] for r in await c.fetchall()]
        async with db.execute("SELECT phone, created_at FROM user_telegram_sessions WHERE username=?", (username,)) as c:
            sessions = [{"phone": r[0], "created": r[1]} for r in await c.fetchall()]
        async with db.execute("SELECT source, COUNT(*) FROM messages WHERE username=? GROUP BY source ORDER BY COUNT(*) DESC LIMIT 5", (username,)) as c:
            top_sources = [{"source": r[0], "count": r[1]} for r in await c.fetchall()]
        return {"tasks": tasks, "groups": groups, "sessions": sessions, "top_sources": top_sources}

@app.post("/api/admin/clear_db")
async def clear_database(req: ClearDBRequest, admin: dict = Depends(get_admin_user)):
    if req.target == 'messages':
        async with aiosqlite.connect(DB_FILE) as db:
            if req.username:
                await db.execute("DELETE FROM messages WHERE username=?", (req.username,))
                await db.execute("DELETE FROM network_snapshots WHERE username=?", (req.username,))
                await db.execute("UPDATE user_stats SET total_messages=0, total_searches=0, total_ai_requests=0 WHERE username=?", (req.username,))
                await db.execute("INSERT INTO messages_fts(messages_fts) VALUES('rebuild')")
                await db.commit()
                await log_action(admin['username'], "Очищення БД", f"Видалено архів юзера {req.username}")
            else:
                await db.execute("DELETE FROM messages")
                await db.execute("DELETE FROM messages_fts")
                await db.execute("DELETE FROM network_snapshots")
                await db.execute("UPDATE user_stats SET total_messages=0, total_searches=0, total_ai_requests=0")
                await db.commit()
                await db.execute("VACUUM")
                await log_action(admin['username'], "Очищення БД", "Глобальне очищення")
        return {"status": "ok"}
    return {"error": "Невідома ціль"}

# --- ЕНДПОІНТИ КОРИСТУВАЧА ---
@app.get("/api/state")
async def get_state(user: dict = Depends(get_current_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        async with db.execute("SELECT key, value FROM settings WHERE username=?", (user['username'],)) as cursor:
            settings = {r[0]: r[1] for r in await cursor.fetchall()}
        async with db.execute("SELECT phone FROM user_telegram_sessions WHERE username=?", (user['username'],)) as cursor:
            user_phones = [r[0] for r in await cursor.fetchall()]
    return {"sessions": [p for p in user_phones if p in telegram_clients], "settings": settings, "logs": system_logs}

@app.post("/api/settings")
async def save_settings(req: SettingsRequest, user: dict = Depends(get_current_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        await db.execute("INSERT OR REPLACE INTO settings (username, key, value) VALUES (?, 'hype_threshold', ?)", (user['username'], str(req.hype_threshold)))
        await db.commit()
    return {"status": "ok"}

@app.post("/api/live_status")
async def set_live_status(req: LiveStatusRequest, user: dict = Depends(get_current_user)):
    username = user['username']
    async with aiosqlite.connect(DB_FILE) as db:
        await db.execute("INSERT OR REPLACE INTO settings (username, key, value) VALUES (?, 'is_live', ?)", (username, 'true' if req.is_live else 'false'))
        await db.commit()
    if username not in server_monitoring_state: server_monitoring_state[username] = {"is_live": False, "tasks": []}
    server_monitoring_state[username]["is_live"] = req.is_live
    EngineV2.compile_automaton(server_monitoring_state)
    return {"status": "ok"}

@app.get("/api/tasks")
async def get_user_tasks(user: dict = Depends(get_current_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        async with db.execute("SELECT tasks_json FROM user_tasks WHERE username=?", (user['username'],)) as cursor:
            row = await cursor.fetchone()
            if row: return {"tasks": json.loads(row[0])}
            return {"tasks": []}

@app.post("/api/tasks")
async def save_user_tasks(req: TasksSaveRequest, user: dict = Depends(get_current_user)):
    username = user['username']
    async with aiosqlite.connect(DB_FILE) as db:
        await db.execute("INSERT OR REPLACE INTO user_tasks (username, tasks_json) VALUES (?, ?)", (username, json.dumps(req.tasks)))
        await db.commit()
    if username not in server_monitoring_state: server_monitoring_state[username] = {"is_live": False, "tasks": []}
    server_monitoring_state[username]["tasks"] = req.tasks
    EngineV2.compile_automaton(server_monitoring_state)
    return {"status": "ok"}

@app.get("/api/channels")
async def get_all_channels(user: dict = Depends(get_current_user)):
    all_channels = []
    async with aiosqlite.connect(DB_FILE) as db:
        async with db.execute("SELECT phone FROM user_telegram_sessions WHERE username=?", (user['username'],)) as cursor:
            user_phones = [r[0] for r in await cursor.fetchall()]
    unique_channels = {}
    for phone in user_phones:
        client = telegram_clients.get(phone)
        if not client or not client.is_connected(): continue
        try:
            dialogs = await client.get_dialogs(limit=None)
            for d in dialogs:
                if d.is_channel or d.is_group:
                    cid = str(d.id)
                    if cid not in unique_channels:
                        unique_channels[cid] = {"id": cid, "title": getattr(d, 'title', 'Unknown'), "username": getattr(d.entity, 'username', None), "subs": getattr(d.entity, 'participants_count', 0) or 0, "phone": phone}
        except Exception: pass
    return {"status": "ok", "channels": list(unique_channels.values())}

@app.get("/api/groups")
async def get_groups(user: dict = Depends(get_current_user)):
    groups = defaultdict(list)
    async with aiosqlite.connect(DB_FILE) as db:
        async with db.execute("SELECT group_name, channel_id, channel_name FROM channel_groups WHERE username=?", (user['username'],)) as cursor:
            for r in await cursor.fetchall(): groups[r[0]].append({"id": r[1], "name": r[2]})
    return {"status": "ok", "groups": dict(groups)}

@app.post("/api/groups")
async def add_to_group(req: GroupRequest, user: dict = Depends(get_current_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        await db.execute("INSERT OR IGNORE INTO channel_groups (username, group_name, channel_id, channel_name) VALUES (?, ?, ?, ?)", (user['username'], req.group_name, req.channel_id, req.channel_name))
        await db.commit()
    return {"status": "ok"}

@app.post("/api/groups/bulk")
async def add_bulk_groups(req: BulkGroupRequest, user: dict = Depends(get_current_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        for c in req.channels:
            await db.execute("INSERT OR IGNORE INTO channel_groups (username, group_name, channel_id, channel_name) VALUES (?, ?, ?, ?)", (user['username'], req.group_name, c['id'], c['name']))
        await db.commit()
    return {"status": "ok"}

@app.delete("/api/groups/{group_name}")
async def delete_group(group_name: str, user: dict = Depends(get_current_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        await db.execute("DELETE FROM channel_groups WHERE username=? AND group_name=?", (user['username'], group_name))
        await db.commit()
    return {"status": "ok"}

@app.post("/api/auth/send_code")
async def auth_send(req: PhoneRequest, user: dict = Depends(get_current_user)):
    phone = req.phone.replace("+", "").replace(" ", "")
    if phone in telegram_clients and telegram_clients[phone].is_connected():
        client = telegram_clients[phone]
        if await client.is_user_authorized():
            async with aiosqlite.connect(DB_FILE) as db:
                await db.execute("INSERT OR REPLACE INTO user_telegram_sessions (phone, username, created_at) VALUES (?, ?, ?)", (phone, user['username'], datetime.now(KYIV_TZ).strftime("%Y-%m-%d %H:%M:%S")))
                await db.commit()
            return {"status": "already_authorized"}

    client = TelegramClient(os.path.join(SESSIONS_DIR, phone), API_ID, API_HASH)
    await client.connect()
    if await client.is_user_authorized():
        telegram_clients[phone] = client
        client.add_event_handler(telegram_event_handler, events.NewMessage)
        async with aiosqlite.connect(DB_FILE) as db:
            await db.execute("INSERT OR REPLACE INTO user_telegram_sessions (phone, username, created_at) VALUES (?, ?, ?)", (phone, user['username'], datetime.now(KYIV_TZ).strftime("%Y-%m-%d %H:%M:%S")))
            await db.commit()
        return {"status": "already_authorized"}
        
    res = await client.send_code_request(req.phone)
    telegram_clients[phone] = client
    return {"phone_code_hash": res.phone_code_hash, "dest": "Додаток" if hasattr(res.type, 'App') else "СМС"}

@app.post("/api/auth/verify")
async def auth_verify(req: CodeRequest, user: dict = Depends(get_current_user)):
    phone = req.phone.replace("+", "").replace(" ", "")
    client = telegram_clients.get(phone)
    if not client: return {"error": "Сесія не знайдена"}
    try:
        if req.password: await client.sign_in(password=req.password)
        else: await client.sign_in(req.phone, req.code, phone_code_hash=req.phone_code_hash)
        client.add_event_handler(telegram_event_handler, events.NewMessage)
        async with aiosqlite.connect(DB_FILE) as db:
            await db.execute("INSERT OR REPLACE INTO user_telegram_sessions (phone, username, created_at) VALUES (?, ?, ?)", (phone, user['username'], datetime.now(KYIV_TZ).strftime("%Y-%m-%d %H:%M:%S")))
            await db.commit()
        return {"status": "ok"}
    except SessionPasswordNeededError: return {"error": "2FA_NEEDED"}
    except Exception as e: return {"error": str(e)}

@app.delete("/api/auth/session/{phone}")
async def delete_session(phone: str, user: dict = Depends(get_current_user)):
    phone_clean = phone.replace("+", "").replace(" ", "")
    async with aiosqlite.connect(DB_FILE) as db:
        if user['role'] != 'admin':
            async with db.execute("SELECT username FROM user_telegram_sessions WHERE phone=? AND username=?", (phone_clean, user['username'])) as cursor:
                if not await cursor.fetchone(): return {"error": "Відмовлено в доступі"}
        await db.execute("DELETE FROM user_telegram_sessions WHERE phone=? AND username=?", (phone_clean, user['username']))
        async with db.execute("SELECT COUNT(*) FROM user_telegram_sessions WHERE phone=?", (phone_clean,)) as cursor:
            remaining_count = (await cursor.fetchone())[0]
        await db.commit()

    if remaining_count == 0:
        client = telegram_clients.get(phone_clean)
        if client:
            await client.disconnect()
            del telegram_clients[phone_clean]
        session_path = os.path.join(SESSIONS_DIR, f"{phone_clean}.session")
        if os.path.exists(session_path):
            try: os.remove(session_path)
            except: pass
    return {"status": "ok"}

@app.post("/api/archive/search")
async def search_archive(req: SearchRequest, user: dict = Depends(get_current_user)):
    await update_stats(user['username'], 'total_searches')
    async with aiosqlite.connect(DB_FILE) as db:
        if req.fuzzy and fuzz and req.query:
            cursor = await db.execute("SELECT time, source, text, link, is_ipso FROM messages WHERE username=? ORDER BY id DESC LIMIT 5000", (user['username'],))
            rows = await cursor.fetchall()
            res = [{"time": r[0], "source": r[1], "text": r[2], "link": r[3], "isIpso": bool(r[4])} for r in rows if fuzz.partial_ratio(req.query.lower(), r[2].lower()) >= req.threshold][:req.limit]
        else:
            if req.query:
                fts_q = req.query.replace('%', '*').replace('_', '?') + '*'
                try: cursor = await db.execute(f"SELECT m.time, m.source, m.text, m.link, m.is_ipso FROM messages m JOIN messages_fts f ON m.id = f.rowid WHERE messages_fts MATCH ? AND m.username=? ORDER BY m.id DESC LIMIT ?", (fts_q, user['username'], req.limit))
                except: cursor = await db.execute("SELECT time, source, text, link, is_ipso FROM messages WHERE username=? AND text LIKE ? ORDER BY id DESC LIMIT ?", (user['username'], f"%{req.query}%", req.limit))
            else:
                cursor = await db.execute("SELECT time, source, text, link, is_ipso FROM messages WHERE username=? ORDER BY id DESC LIMIT ?", (user['username'], req.limit))
            res = [{"time": r[0], "source": r[1], "text": r[2], "link": r[3], "isIpso": bool(r[4])} for r in await cursor.fetchall()]
        return {"results": res}

@app.get("/api/results/latest")
async def get_latest_results(user: dict = Depends(get_current_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        cursor = await db.execute("SELECT id, time, source, text, link, fwd_source, is_ipso, task_name FROM messages WHERE username=? AND task_name != '' AND task_name IS NOT NULL ORDER BY id DESC LIMIT 500", (user['username'],))
        rows = await cursor.fetchall()
        res = [{"id": r[0], "time": r[1], "channel": r[2], "text": r[3], "link": r[4], "fwd_source": r[5], "isIpso": bool(r[6]), "ipsoScore": 0, "region": "Unknown", "tasks": r[7].split(', ') if r[7] else [], "hasMedia": False} for r in rows]
        return {"results": res}

@app.post("/api/bookmarks")
async def save_bookmark(req: BookmarkRequest, user: dict = Depends(get_current_user)):
    await update_stats(user['username'], 'total_bookmarks')
    async with aiosqlite.connect(DB_FILE) as db:
        await db.execute("INSERT INTO bookmarks (username, time, source, text, link) VALUES (?, ?, ?, ?, ?)", (user['username'], req.time, req.source, req.text, req.link))
        await db.commit()
    return {"status": "ok"}

@app.get("/api/network/latest")
async def get_latest_graph(user: dict = Depends(get_current_user)):
    async with aiosqlite.connect(DB_FILE) as db:
        async with db.execute("SELECT value FROM settings WHERE username=? AND key='graph_mode'", (user['username'],)) as cursor:
            row = await cursor.fetchone()
            mode = row[0] if row else 'individual'
        target_username = 'Admin' if mode == 'shared' else user['username']
        async with db.execute("SELECT period, nodes, edges, ai_summary FROM network_snapshots WHERE username=? ORDER BY id DESC LIMIT 1", (target_username,)) as cursor:
            row = await cursor.fetchone()
            if row: return {"status": "ok", "period": row[0], "nodes": json.loads(row[1]), "edges": json.loads(row[2]), "ai_summary": row[3], "mode": mode}
            return {"status": "empty", "nodes": [], "edges": [], "mode": mode}

@app.post("/api/network/topology")
async def build_topology(req: TopologyRequest, user: dict = Depends(get_current_user)):
    try:
        async with aiosqlite.connect(DB_FILE) as db:
            async with db.execute("SELECT value FROM settings WHERE username=? AND key='graph_mode'", (user['username'],)) as cursor:
                row = await cursor.fetchone()
                mode = row[0] if row else 'individual'
                
            target_username = 'Admin' if mode == 'shared' else user['username']
            
            if mode == 'shared': query, params = "SELECT source, fwd_source, COUNT(*) FROM messages WHERE fwd_source IS NOT NULL", []
            else: query, params = "SELECT source, fwd_source, COUNT(*) FROM messages WHERE username=? AND fwd_source IS NOT NULL", [target_username]
            
            now = datetime.now(KYIV_TZ)
            cutoff_time = None
            if req.period == '24h': cutoff_time = (now - timedelta(days=1)).strftime("%Y-%m-%d %H:%M:%S")
            elif req.period == '7d': cutoff_time = (now - timedelta(days=7)).strftime("%Y-%m-%d %H:%M:%S")
            elif req.period == '30d': cutoff_time = (now - timedelta(days=30)).strftime("%Y-%m-%d %H:%M:%S")
                
            if cutoff_time:
                query += " AND time >= ?"
                params.append(cutoff_time)
                
            query += " GROUP BY source, fwd_source"
            
            async with db.execute(query, params) as cursor:
                rows = await cursor.fetchall()
                
            nodes_map, edges_map, node_degrees = {}, {}, defaultdict(int)
            for source, fwd_source, weight in rows:
                if not fwd_source or not source: continue
                if source == "Unknown" or fwd_source == "Unknown": continue
                node_degrees[source] += weight; node_degrees[fwd_source] += weight
                if source not in nodes_map: nodes_map[source] = GeoAnalyzer.analyze("", source)['region']
                if fwd_source not in nodes_map: nodes_map[fwd_source] = GeoAnalyzer.analyze("", fwd_source)['region']
                edges_map[f"{fwd_source}-{source}"] = {"source": fwd_source, "target": source, "weight": weight}

            nodes = [{"id": n, "label": n, "region": r, "degree": node_degrees[n], "size": min(max(30, node_degrees[n] * 5), 80)} for n, r in nodes_map.items()]
            
            ai_summary = "Аналіз тематики не проводився."
            text_query = "SELECT text FROM messages WHERE fwd_source IS NOT NULL" if mode == 'shared' else "SELECT text FROM messages WHERE username=? AND fwd_source IS NOT NULL"
            text_params = [] if mode == 'shared' else [target_username]
            if cutoff_time:
                text_query += " AND time >= ?"
                text_params.append(cutoff_time)
            text_query += " ORDER BY id DESC LIMIT 50"
            
            async with db.execute(text_query, text_params) as cursor: text_rows = await cursor.fetchall()
            if text_rows:
                combined_text = "\n".join([r[0] or "" for r in text_rows])[:15000]
                prompt = "Ти OSINT-аналітик. Ось вибірка перехоплених повідомлень з Telegram. Визнач 1-3 головні теми або наративи, які зараз циркулюють у цій мережі. Відповідай дуже коротко, одним реченням."
                ai_res, err = await call_gemini(f"{prompt}\n\nПовідомлення:\n{combined_text}", AI_KEY)
                ai_summary = TextProcessor.normalize_text(ai_res) if ai_res else "Не вдалося згенерувати тематику ШІ."

            await log_action(user['username'], "Генерація графа", f"Період: {req.period}. Знайдено {len(nodes)} вузлів")
            return {"nodes": nodes, "edges": list(edges_map.values()), "ai_summary": ai_summary, "target_username": target_username}
    except Exception as e:
        logger.error(f"Помилка генерації графа: {e}")
        raise HTTPException(status_code=500, detail=f"Помилка сервера: {str(e)}")

@app.post("/api/network/save")
async def save_graph(req: GraphSaveRequest, user: dict = Depends(get_current_user)):
    try:
        async with aiosqlite.connect(DB_FILE) as db:
            async with db.execute("SELECT value FROM settings WHERE username=? AND key='graph_mode'", (user['username'],)) as cursor:
                row = await cursor.fetchone()
                mode = row[0] if row else 'individual'
            target_username = 'Admin' if mode == 'shared' else user['username']
            await db.execute("INSERT INTO network_snapshots (username, created_at, period, nodes, edges, ai_summary) VALUES (?, ?, ?, ?, ?, ?)",
                             (target_username, datetime.now(KYIV_TZ).strftime("%Y-%m-%d %H:%M:%S"), req.period, json.dumps(req.nodes), json.dumps(req.edges), req.ai_summary))
            await db.commit()
        return {"status": "ok"}
    except Exception as e:
        logger.error(f"Помилка збереження графа: {e}")
        raise HTTPException(status_code=500, detail=str(e))

@app.post("/api/ai/action")
async def ai_action(req: AIRequest, user: dict = Depends(get_current_user)):
    await update_stats(user['username'], 'total_ai_requests')
    text = req.text.lower()
    await log_action(user['username'], "Запит до ШІ", f"Режим: {req.mode}")
    
    if req.mode == 'query':
        prompt = f"""Ти — професійний військовий OSINT-аналітик та експерт з баз даних.
Твоє завдання: перетворити запит користувача на точний булевий запит для нашої внутрішньої системи моніторингу Telegram.

ПРАВИЛА СИНТАКСИСУ СИСТЕМИ:
1. Підтримувані оператори: AND, OR, NOT. Їх писати ТІЛЬКИ ВЕЛИКИМИ літерами.
2. Оператор близькості: NEAR/N (де N - максимальна кількість слів між термінами). Наприклад: приліт NEAR/5 київ.
3. Використовуй дужки () для групування логіки.
4. ВАЖЛИВО: Назви "росія", "рф", "москва" тощо ЗАВЖДИ пиши з маленької літери. 
5. Використовуй ключові слова в базовій формі (називний відмінок), додавай синоніми через OR для розширення пошуку (наприклад: (шахед OR дрон OR бпла)).

Запит користувача: "{text}"

Поверни результат строго у форматі JSON (без маркдауну, без блоків коду):
{{
  "query": "тут згенерований булевий запит",
  "explanation": "коротке пояснення логіки запиту (1-2 речення)"
}}"""
    elif req.mode == 'summary':
        prompt = f"Зроби коротке військово-аналітичне OSINT-резюме (1-2 речення) цього тексту. Текст:\n{text}"
    
    gemini_res, ai_err = await call_gemini(prompt, AI_KEY)
    
    if gemini_res: 
        if req.mode == 'query':
            try:
                clean_res = gemini_res.replace('```json', '').replace('```', '').strip()
                parsed_data = json.loads(clean_res)
                return {"result": f"**ОПТИМАЛЬНИЙ ЗАПИТ:**\n`{parsed_data.get('query', '')}`\n\n✨ **Логіка:** {parsed_data.get('explanation', '')}"}
            except json.JSONDecodeError:
                return {"result": TextProcessor.normalize_text(gemini_res)}
        else:
            return {"result": TextProcessor.normalize_text(gemini_res)}

    await asyncio.sleep(0.5) 
    err_note = f"\n\n*(⚠️ ШІ повернув помилку: {ai_err[:150]}... Використано локальний алгоритм)*" if ai_err else ""
    
    if req.mode == 'query':
        ignore_words = ['знайти', 'пошук', 'інформація', 'про', 'для', 'в', 'на', 'під', 'над']
        words = [x for x in text.replace(',', ' ').replace('.', ' ').split() if len(x)>3 and x not in ignore_words]
        words = ["росія" if w.lower() in ["росія", "росію", "росії"] else w for w in words]
        words = ["рф" if w.lower() == "рф" else w for w in words]
        if not words: return {"result": "**ОПТИМАЛЬНИЙ ЗАПИТ:**\n`росія`\n\n" + err_note}
        return {"result": f"**ОПТИМАЛЬНИЙ ЗАПИТ:**\n`{' AND '.join(words)}`\n\n" + err_note}
    else:
        return {"result": f"✨ Суть: Йдеться про {' '.join(text.split()[:8])}..." + err_note}

@app.websocket("/ws/live")
async def ws_endpoint(ws: WebSocket, token: str = None):
    if not token:
        await ws.close(code=1008)
        return
    async with aiosqlite.connect(DB_FILE) as db:
        async with db.execute("SELECT username FROM api_tokens WHERE token=?", (token,)) as cursor:
            row = await cursor.fetchone()
            if not row:
                await ws.close(code=1008)
                return
            username = row[0]

    await manager.connect(ws, username)
    try:
        while True:
            await ws.receive_json()
    except WebSocketDisconnect: manager.disconnect(ws)

# ==========================================
# 7. REACT FRONTEND (SPA)
# ==========================================
REACT_HTML = r"""
<!DOCTYPE html>
<html lang="uk">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>OSINTer Web V2</title>
    <script src="https://cdn.tailwindcss.com"></script>
    <script src="https://unpkg.com/@babel/standalone/babel.min.js"></script>
    <script src="https://cdnjs.cloudflare.com/ajax/libs/cytoscape/3.26.0/cytoscape.min.js"></script>
    <script type="importmap">
      { "imports": { "react": "https://esm.sh/react@18.2.0", "react-dom/client": "https://esm.sh/react-dom@18.2.0/client", "lucide-react": "https://esm.sh/lucide-react@0.292.0" } }
    </script>
    <style>
        body { background-color: #0f172a; color: #e2e8f0; font-family: system-ui, sans-serif; margin:0; }
        .tab-btn { padding: 10px 14px; text-align: left; border-radius: 6px; display: flex; align-items: center; gap: 10px; transition: 0.2s; font-size: 14px; width: 100%;}
        .tab-btn:hover { background-color: #1e293b; }
        .tab-active { background-color: #1e293b; border-left: 4px solid #3b82f6; color: white; font-weight: 600; }
        ::-webkit-scrollbar { width: 6px; height: 6px;}
        ::-webkit-scrollbar-thumb { background: #334155; border-radius: 3px; }
        #cy { width: 100%; height: 100%; background-color: #020617; border-radius: 8px;}
        .break-all-words { word-break: break-word; overflow-wrap: break-word; }
        .loader { border: 4px solid #1e293b; border-top: 4px solid #3b82f6; border-radius: 50%; width: 40px; height: 40px; animation: spin 1s linear infinite; }
        @keyframes spin { 0% { transform: rotate(0deg); } 100% { transform: rotate(360deg); } }
    </style>
</head>
<body>
    <div id="root"></div>
    <script type="text/babel" data-type="module">
        import React, { useState, useEffect, useRef } from 'react';
        import { createRoot } from 'react-dom/client';
        import { Settings, Activity, Database, Terminal, ShieldAlert, Brain, Target, Play, Square, Share2, FolderOpen, MessageCircle, FileText, Trash2, ChevronRight, ChevronDown, Bookmark, Copy, Menu, X, Volume2, VolumeX, Plus, RefreshCw, LogIn, Users, Loader2, User as UserIcon, Edit2, BarChart2, Bell } from 'lucide-react';

        const TRUSTED = ["Суспільне", "Українська правда", "Мілітарний", "Армія TV", "Генеральний штаб", "ГУР", "СБУ", "ДПСУ", "Радіо Свобода", "Еспресо", "Цензор", "Повернись живим", "DIUkraine"];

        function getSafeStorage(key, def) {
            try {
                const val = window.localStorage.getItem(key);
                if (val !== null) return JSON.parse(val);
            } catch(e) {}
            return def;
        }

        const HighlightText = ({ text, matchedTasks, allTasks }) => {
            if (!text || typeof text !== 'string') return <span>{text}</span>;
            try {
                if (!Array.isArray(matchedTasks) || matchedTasks.length === 0) return <span>{text}</span>;
                const safeAllTasks = Array.isArray(allTasks) ? allTasks : [];
                const activeQueries = safeAllTasks.filter(t => matchedTasks.includes(t.name)).map(t => t.query);
                let wordsToHighlight = [];
                const stopWords = ['and', 'or', 'not', 'near'];
                activeQueries.forEach(q => {
                    if (typeof q === 'string') {
                        const parts = q.split(/[\s()"/]+/).filter(w => w.trim().length > 2 && !stopWords.includes(w.toLowerCase()));
                        wordsToHighlight.push(...parts);
                    }
                });
                
                const uniqueWords = [...new Set(wordsToHighlight.filter(Boolean))];
                if (uniqueWords.length === 0) return <span>{text}</span>;
                
                const escapedWords = uniqueWords.map(w => w.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'));
                const regex = new RegExp(`(${escapedWords.join('|')})`, 'gi');
                const chunks = String(text).split(regex);
                
                return <span>{chunks.map((chunk, i) => {
                    if (i % 2 === 1) return <mark key={i} className="bg-yellow-400 text-black px-1 rounded font-bold">{chunk}</mark>;
                    return <span key={i}>{chunk}</span>;
                })}</span>;
            } catch(e) { 
                return <span>{text}</span>; 
            }
        };

        let sharedAudioCtx = null;
        const playSound = (type, enabled) => {
            if(!enabled) return;
            try {
                if (!sharedAudioCtx) sharedAudioCtx = new (window.AudioContext || window.webkitAudioContext)();
                if (sharedAudioCtx.state === 'suspended') sharedAudioCtx.resume();
                const osc = sharedAudioCtx.createOscillator();
                const gain = sharedAudioCtx.createGain();
                osc.connect(gain); gain.connect(sharedAudioCtx.destination);
                
                const now = sharedAudioCtx.currentTime;

                if (type === 'alert') {
                    osc.type = 'sawtooth';
                    osc.frequency.setValueAtTime(600, now);
                    osc.frequency.linearRampToValueAtTime(800, now + 0.1);
                    osc.frequency.linearRampToValueAtTime(600, now + 0.2);
                    gain.gain.setValueAtTime(0.05, now);
                    gain.gain.linearRampToValueAtTime(0.001, now + 0.3);
                    osc.start(now); osc.stop(now + 0.3);
                } else if (type === 'chime') {
                    osc.type = 'sine';
                    osc.frequency.setValueAtTime(523.25, now); 
                    gain.gain.setValueAtTime(0.1, now);
                    gain.gain.exponentialRampToValueAtTime(0.001, now + 1.0);
                    osc.start(now); osc.stop(now + 1.0);
                } else if (type === 'sonar') {
                    osc.type = 'sine';
                    osc.frequency.setValueAtTime(1000, now);
                    gain.gain.setValueAtTime(0.1, now);
                    gain.gain.exponentialRampToValueAtTime(0.001, now + 1.5);
                    osc.start(now); osc.stop(now + 1.5);
                } else {
                    osc.type = 'sine';
                    osc.frequency.setValueAtTime(800, now);
                    gain.gain.setValueAtTime(0.1, now);
                    gain.gain.exponentialRampToValueAtTime(0.001, now + 0.15);
                    osc.start(now); osc.stop(now + 0.15);
                }
            } catch(e) {}
        };

        const requestNotificationPermission = async () => {
            if (!("Notification" in window)) {
                alert("Ваш браузер не підтримує веб-сповіщення.");
                return;
            }
            if (window.isSecureContext === false) {
                alert("🔒 Обмеження браузера: Спливаючі сповіщення працюють ТІЛЬКИ через захищене з'єднання (HTTPS) або на локальному комп'ютері (localhost).\n\nЗараз ви використовуєте звичайний HTTP, тому браузер автоматично блокує цей запит.");
                return;
            }
            if (Notification.permission === "granted") {
                alert("Сповіщення вже увімкнені!");
                return;
            }
            const perm = await Notification.requestPermission();
            if (perm === "granted") {
                new Notification("OSINTer", { body: "Спливаючі сповіщення успішно активовані!" });
            } else {
                alert("Ви відхилили дозвіл на сповіщення, або вони заблоковані в налаштуваннях сайту (натисніть на значок налаштувань зліва від адреси сайту).");
            }
        };

        const notifyNewMessage = (msg) => {
            if ("Notification" in window && Notification.permission === "granted") {
                if (document.hidden) {
                    const title = `🚨 OSINTer: ${msg.channel}`;
                    const options = { body: msg.text.substring(0, 100) + '...' };
                    new Notification(title, options);
                }
            }
        };

        function App() {
            const [appToken, setAppToken] = useState(() => {
                try { return JSON.parse(window.localStorage.getItem('osinter_app_token')) || ''; } catch { return ''; }
            });
            const [appUser, setAppUser] = useState(null);
            const [authChecking, setAuthChecking] = useState(true);
            const [authMode, setAuthMode] = useState('login');
            const [authUsername, setAuthUsername] = useState('');
            const [authPassword, setAuthPassword] = useState('');
            const [authError, setAuthError] = useState('');
            const [authSuccess, setAuthSuccess] = useState('');

            const [tab, setTab] = useState(() => getSafeStorage('osinter_tab', 'live'));
            const [state, setState] = useState({sessions: [], settings: {}, logs: []});
            const [sidebarOpen, setSidebarOpen] = useState(false);
            
            const [soundEnabled, setSoundEnabled] = useState(() => getSafeStorage('osinter_sound', true));
            const soundRef = useRef(soundEnabled);
            const [soundType, setSoundType] = useState(() => getSafeStorage('osinter_sound_type', 'beep'));
            const soundTypeRef = useRef(soundType);

            const [hypeThresh, setHypeThresh] = useState(20);
            const [authPhone, setAuthPhone] = useState(''); const [authCode, setAuthCode] = useState(''); 
            const [authPwd, setAuthPwd] = useState(''); const [authStep, setAuthStep] = useState(0); const [authHash, setAuthHash] = useState('');
            
            const [tasks, setTasks] = useState([]);
            const [tasksLoaded, setTasksLoaded] = useState(false);

            const [taskName, setTaskName] = useState('');
            const [taskQuery, setTaskQuery] = useState('');
            const [taskTarget, setTaskTarget] = useState('all');
            const [taskSmart, setTaskSmart] = useState(true);
            const [editingIndex, setEditingIndex] = useState(-1);
            const [isLive, setIsLive] = useState(false);
            const ws = useRef(null);
            const [results, setResults] = useState([]);
            const [channels, setChannels] = useState([]);
            const [groups, setGroups] = useState({});
            const [newGroup, setNewGroup] = useState('');
            const [channelsLoading, setChannelsLoading] = useState(false);
            const [selectedChannels, setSelectedChannels] = useState([]);
            const [archiveQuery, setArchiveQuery] = useState('');
            const [archiveRes, setArchiveRes] = useState([]);
            const [archiveMode, setArchiveMode] = useState('table');
            const [archiveFuzzy, setArchiveFuzzy] = useState(false);
            const [archiveThreshold, setArchiveThreshold] = useState(80);
            const [selectedMsg, setSelectedMsg] = useState(null); 
            const [expandedNodes, setExpandedNodes] = useState({});
            const [aiInput, setAiInput] = useState('');
            const [aiResult, setAiResult] = useState('');
            
            const [graphSelectedNode, setGraphSelectedNode] = useState(null);
            const [graphPeriod, setGraphPeriod] = useState('7d');
            const [graphLoading, setGraphLoading] = useState(false);
            const [graphSummary, setGraphSummary] = useState("");
            const [graphModeStatus, setGraphModeStatus] = useState('individual');
            
            const [adminUsers, setAdminUsers] = useState([]);
            const [adminLogs, setAdminLogs] = useState([]);
            const [adminStats, setAdminStats] = useState([]);
            const [adminTab, setAdminTab] = useState('overview');
            const [selectedUserDetail, setSelectedUserDetail] = useState(null);

            const cyRef = useRef(null);
            const cyInstance = useRef(null);

            const apiFetch = async (url, options = {}) => {
                const headers = { ...options.headers, 'Content-Type': 'application/json' };
                const storedTokenRaw = window.localStorage.getItem('osinter_app_token');
                let currentToken = appToken;
                if (storedTokenRaw) {
                    try { currentToken = JSON.parse(storedTokenRaw); } catch(e) { currentToken = storedTokenRaw; }
                }
                if (currentToken) headers['Authorization'] = `Bearer ${currentToken}`;
                
                const res = await fetch(url, { ...options, headers });
                if (!res.ok) {
                    if (res.status === 401 || res.status === 403) {
                        window.localStorage.removeItem('osinter_app_token');
                        setAppToken(''); setAppUser(null);
                    }
                    let msg = "Помилка сервера";
                    try { const d = await res.json(); msg = d.detail || d.error || msg; } catch(e) {}
                    throw new Error(msg);
                }
                return res;
            };

            const handleAuth = async () => {
                setAuthError(''); setAuthSuccess('');
                if (!authUsername.trim() || !authPassword.trim()) {
                    setAuthError('Логін та пароль обов\'язкові для заповнення!');
                    return;
                }
                try {
                    const endpoint = authMode === 'login' ? '/api/app_auth/login' : '/api/app_auth/register';
                    const r = await fetch(endpoint, { method: 'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify({username: authUsername, password: authPassword}) });
                    const d = await r.json();
                    if (d.error) { setAuthError(d.error); return; }
                    
                    if (authMode === 'login') {
                        window.localStorage.setItem('osinter_app_token', JSON.stringify(d.token));
                        setAppToken(d.token);
                        setAppUser({username: d.username, role: d.role});
                    } else {
                        setAuthSuccess(d.message);
                        setAuthMode('login');
                        setAuthPassword('');
                    }
                } catch(e) { setAuthError('Помилка з\'єднання із сервером'); }
            };

            const fetchState = () => {
                if(!appUser) return;
                apiFetch('/api/state').then(r=>r.json()).then(d => {
                    setState({
                        sessions: Array.isArray(d.sessions) ? d.sessions : [],
                        settings: d.settings || {},
                        logs: Array.isArray(d.logs) ? d.logs : []
                    });
                    if(d.settings && d.settings.hype_threshold && hypeThresh===20) setHypeThresh(parseInt(d.settings.hype_threshold));
                    if(d.settings && d.settings.is_live !== undefined) setIsLive(d.settings.is_live === 'true');
                }).catch(()=>{});
            };

            const toggleLive = async () => {
                const newStatus = !isLive;
                setIsLive(newStatus); 
                try {
                    await apiFetch('/api/live_status', {method: 'POST', body: JSON.stringify({is_live: newStatus})});
                } catch(e) { console.error(e); setIsLive(!newStatus); }
            };

            const loadAdminData = async () => {
                if (appUser && appUser.role === 'admin') {
                    try {
                        const r1 = await apiFetch('/api/admin/users'); 
                        const d1 = await r1.json();
                        if(Array.isArray(d1)) setAdminUsers(d1);

                        const r2 = await apiFetch('/api/admin/logs'); 
                        const d2 = await r2.json();
                        if(Array.isArray(d2)) setAdminLogs(d2);
                        
                        const r3 = await apiFetch('/api/admin/stats');
                        const d3 = await r3.json();
                        if(Array.isArray(d3)) setAdminStats(d3);
                    } catch(e) { console.error("Admin fetch error:", e.message); }
                }
            };
            
            const loadUserDetail = async (username) => {
                try {
                    const r = await apiFetch(`/api/admin/user/${username}/detail`);
                    const d = await r.json();
                    
                    const statsRes = await apiFetch('/api/admin/stats');
                    const statsD = await statsRes.json();
                    const uStats = statsD.find(s => s.username === username);
                    
                    setSelectedUserDetail({...d, username, is_live: uStats?.is_live, graph_mode: uStats?.graph_mode});
                    setAdminTab('detail');
                } catch(e) { alert("Помилка: " + e.message); }
            };

            const loadStaticGraph = async () => {
                if(!window.cytoscape || !cyRef.current) return;
                try {
                    const r = await apiFetch('/api/network/latest');
                    const d = await r.json();
                    setGraphModeStatus(d.mode || 'individual');
                    
                    if(d.status === 'empty') {
                        setGraphSummary("Даних немає. Побудуйте граф для аналізу.");
                        return renderCyto([], []);
                    }
                    
                    setGraphSummary(d.ai_summary || "Аналіз тематики не проводився.");
                    
                    const elements = [];
                    d.nodes.forEach(n => {
                        elements.push({
                            data: { id: n.id, label: n.label, size: n.size, degree: n.degree },
                            position: { x: n.x, y: n.y }, 
                            classes: n.region === 'UA' ? 'ua' : (n.region === 'RU' ? 'ru' : 'unknown')
                        });
                    });
                    d.edges.forEach(e => {
                        elements.push({data: {id: `${e.source}-${e.target}`, source: e.source, target: e.target, weight: e.weight}});
                    });
                    
                    renderCyto(elements, 'preset'); 
                } catch (e) { console.error("Помилка завантаження графа:", e); }
            };

            const rebuildGraph = async () => {
                if(!window.cytoscape || !cyRef.current) return;
                setGraphLoading(true);
                setGraphSummary("ШІ аналізує тематику повідомлень...");
                try {
                    const r = await apiFetch('/api/network/topology', {method: 'POST', body: JSON.stringify({period: graphPeriod})});
                    const d = await r.json();
                    
                    if(d.nodes.length === 0) {
                        setGraphLoading(false);
                        setGraphSummary("За обраний період не знайдено зв'язків.");
                        return alert("За обраний період не знайдено зв'язків у ваших повідомленнях.");
                    }
                    
                    setGraphSummary(d.ai_summary);

                    const elements = [];
                    d.nodes.forEach(n => {
                        elements.push({
                            data: { id: n.id, label: n.label, size: n.size, degree: n.degree, region: n.region },
                            classes: n.region === 'UA' ? 'ua' : (n.region === 'RU' ? 'ru' : 'unknown')
                        });
                    });
                    d.edges.forEach(e => {
                        elements.push({data: {id: `${e.source}-${e.target}`, source: e.source, target: e.target, weight: e.weight}});
                    });

                    renderCyto(elements, 'cose', async (cy) => {
                        const finalNodes = cy.nodes().map(n => ({
                            id: n.id(), label: n.data('label'), region: n.data('region') || 'Unknown', 
                            degree: n.data('degree'), size: n.data('size'),
                            x: n.position('x'), y: n.position('y') 
                        }));
                        const finalEdges = cy.edges().map(e => ({source: e.data('source'), target: e.data('target'), weight: e.data('weight')}));
                        
                        try {
                            await apiFetch('/api/network/save', {method: 'POST', body: JSON.stringify({period: graphPeriod, nodes: finalNodes, edges: finalEdges, ai_summary: d.ai_summary || "Аналіз відсутній"})});
                        } catch(err) { console.error("Помилка збереження", err); }
                        
                        setGraphLoading(false);
                    });

                } catch (e) { 
                    alert(e.message); 
                    setGraphLoading(false); 
                    setGraphSummary("Помилка побудови графа.");
                }
            };

            const renderCyto = (elements, layoutName, onStopCallback = null) => {
                if (cyInstance.current) cyInstance.current.destroy();
                
                const layoutOptions = layoutName === 'preset' 
                    ? { name: 'preset' } 
                    : { 
                        name: 'cose', animate: true, animationDuration: 1000,
                        nodeRepulsion: function( node ){ return 8000000; }, nodeOverlap: 100,
                        idealEdgeLength: function( edge ){ return 250; }, edgeElasticity: function( edge ){ return 100; }, 
                        nestingFactor: 5, gravity: 100, numIter: 2000,
                        stop: function() { if(onStopCallback) onStopCallback(cyInstance.current); }
                    };

                cyInstance.current = cytoscape({
                    container: cyRef.current, 
                    elements,
                    style: [
                        {
                            selector: 'node', 
                            style: {
                                'label': 'data(label)', 
                                'color': '#e2e8f0', 
                                'font-size': '12px',
                                'font-weight': '600',
                                'text-valign': 'top',
                                'text-halign': 'center',
                                'text-margin-y': -8,
                                'text-background-opacity': 0.85,
                                'text-background-color': '#0f172a',
                                'text-background-padding': '4px',
                                'text-background-shape': 'roundrectangle',
                                'text-border-opacity': 1,
                                'text-border-width': 1,
                                'text-border-color': '#334155',
                                'width': 'data(size)',
                                'height': 'data(size)',
                                'z-index': 10
                            }
                        },
                        {selector: '.ua', style: {'background-color': '#3b82f6', 'border-width': 3, 'border-color': '#fbbf24'}},
                        {selector: '.ru', style: {'background-color': '#ef4444', 'border-width': 3, 'border-color': '#f87171'}},
                        {selector: '.unknown', style: {'background-color': '#64748b', 'border-width': 2, 'border-color': '#94a3b8'}},
                        {
                            selector: 'edge', 
                            style: {
                                'width': 'mapData(weight, 1, 20, 1.5, 8)', 
                                'line-color': '#475569', 
                                'curve-style': 'bezier', 
                                'target-arrow-shape': 'triangle', 
                                'target-arrow-color': '#475569', 
                                'opacity': 0.4,
                                'arrow-scale': 1.2,
                                'z-index': 1
                            }
                        },
                        {
                            selector: 'node.highlighted',
                            style: {'background-color': '#10b981', 'border-color': '#fff', 'border-width': 4, 'text-background-color': '#10b981', 'color': '#020617', 'z-index': 9999}
                        },
                        {
                            selector: 'edge.highlighted',
                            style: {'line-color': '#10b981', 'target-arrow-color': '#10b981', 'opacity': 1, 'z-index': 9998, 'width': 3}
                        }
                    ], 
                    layout: layoutOptions
                });

                cyInstance.current.on('tap', 'node', function(evt){
                    const node = evt.target;
                    cyInstance.current.elements().removeClass('highlighted');
                    cyInstance.current.elements().style('opacity', 0.15);
                    node.style('opacity', 1);
                    node.addClass('highlighted');
                    const connectedEdges = node.connectedEdges();
                    connectedEdges.style('opacity', 1);
                    connectedEdges.addClass('highlighted');
                    connectedEdges.connectedNodes().style('opacity', 1);

                    setGraphSelectedNode({
                        id: node.id(), degree: node.data('degree'),
                        region: node.hasClass('ua') ? 'UA' : node.hasClass('ru') ? 'RU' : 'Unknown'
                    });
                });

                cyInstance.current.on('tap', function(evt){
                    if(evt.target === cyInstance.current){
                        cyInstance.current.elements().removeClass('highlighted');
                        cyInstance.current.elements().style('opacity', 1);
                        cyInstance.current.edges().style('opacity', 0.4);
                        setGraphSelectedNode(null);
                    }
                });
            };

            useEffect(() => {
                if (appUser && appToken) {
                    apiFetch('/api/tasks').then(r=>r.json()).then(d => {
                        if(d.tasks) setTasks(d.tasks);
                        setTasksLoaded(true);
                    }).catch(()=>{ setTasksLoaded(true); });
                } else { setTasksLoaded(false); }
            }, [appUser, appToken]);

            useEffect(() => {
                if (tasksLoaded && appUser && appToken) {
                    const tasksToSave = tasks.map(t => {
                        let targetChannels = [];
                        const safeGroups = groups || {};
                        if (t.target && t.target !== 'all' && safeGroups[t.target]) { targetChannels = (safeGroups[t.target] || []).map(c => c.name); }
                        return { ...t, targetChannels };
                    });
                    apiFetch('/api/tasks', {method: 'POST', body: JSON.stringify({tasks: tasksToSave})}).catch(()=>{});
                }
            }, [tasks, groups, tasksLoaded, appUser, appToken]);

            useEffect(() => {
                if (appUser && appToken) {
                    apiFetch('/api/results/latest').then(r=>r.json()).then(d => {
                        if(d.results && d.results.length > 0) {
                            setResults(d.results);
                        }
                    }).catch(()=>{});
                }
            }, [appUser, appToken]);

            useEffect(() => { window.localStorage.setItem('osinter_tab', JSON.stringify(tab)); }, [tab]);
            useEffect(() => { window.localStorage.setItem('osinter_sound', JSON.stringify(soundEnabled)); soundRef.current = soundEnabled; }, [soundEnabled]);
            useEffect(() => { window.localStorage.setItem('osinter_sound_type', JSON.stringify(soundType)); soundTypeRef.current = soundType; }, [soundType]);
            
            useEffect(() => { 
                if (appToken) window.localStorage.setItem('osinter_app_token', JSON.stringify(appToken)); 
                else window.localStorage.removeItem('osinter_app_token');
            }, [appToken]);

            useEffect(() => {
                if (appToken) {
                    apiFetch('/api/app_auth/me')
                        .then(r=>r.json())
                        .then(d => {
                            if (d && d.username) setAppUser(d);
                            else { setAppUser(null); setAppToken(''); window.localStorage.removeItem('osinter_app_token'); }
                        })
                        .catch(e => {
                            setAppUser(null); setAppToken(''); window.localStorage.removeItem('osinter_app_token');
                        }).finally(() => { setAuthChecking(false); });
                } else {
                    setAuthChecking(false);
                }
            }, []);

            useEffect(() => {
                if(appUser) {
                    apiFetch('/api/channels').then(r=>r.json()).then(d => {if(d.channels) setChannels(d.channels);}).catch(()=>{});
                    apiFetch('/api/groups').then(r=>r.json()).then(d => {if(d.groups) setGroups(d.groups);}).catch(()=>{});
                    fetchState();
                    const int = setInterval(fetchState, 5000); 
                    return ()=>clearInterval(int);
                }
            }, [appUser]);

            useEffect(() => {
                if (tab === 'admin') loadAdminData();
            }, [tab, appUser]);

            useEffect(() => {
                if(appUser && appToken && tasksLoaded) {
                    const wsProtocol = window.location.protocol === 'https:' ? 'wss:' : 'ws:';
                    ws.current = new WebSocket(`${wsProtocol}//${window.location.host}/ws/live?token=${appToken}`);
                    
                    ws.current.onmessage = e => {
                        const d = JSON.parse(e.data);
                        if(d.type === 'message') {
                            setResults(p => {
                                const pSafe = Array.isArray(p) ? p : [];
                                const newResults = [d.data, ...pSafe].slice(0, 500); // Ліміт результатів 500
                                if(d.data.isIpso) playSound('alert', soundRef.current);
                                else playSound(soundTypeRef.current, soundRef.current);
                                
                                notifyNewMessage(d.data);
                                return newResults;
                            });
                        }
                    };
                } else {
                    if (ws.current) ws.current.close();
                }
                return () => { if(ws.current) ws.current.close(); };
            }, [appUser, appToken, tasksLoaded]);

            useEffect(() => {
                if(tab === 'graph') { loadStaticGraph(); }
            }, [tab]);

            const askAI = async (id, text, mode) => {
                setResults(p => (Array.isArray(p) ? p : []).map(m => m.id === id ? {...m, ai: '⏳ Запит до ШІ...'} : m));
                try {
                    const r = await apiFetch('/api/ai/action', {method:'POST', body:JSON.stringify({text, mode})});
                    const d = await r.json();
                    setResults(p => (Array.isArray(p) ? p : []).map(m => m.id === id ? {...m, ai: d.result} : m));
                } catch(e) { setResults(p => (Array.isArray(p) ? p : []).map(m => m.id === id ? {...m, ai: '❌ Помилка: '+e.message} : m)); }
            };

            const saveBookmark = async (m) => {
                try {
                    await apiFetch('/api/bookmarks', {method:'POST', body:JSON.stringify({source: m.source||m.channel, text: m.text, link: m.link, time: m.time})});
                    alert('Збережено в закладки!');
                } catch(e) { alert(e.message); }
            }

            if (authChecking) {
                return (
                    <div className="min-h-screen bg-slate-950 flex flex-col items-center justify-center p-4">
                        <div className="loader mb-4"></div>
                        <div className="text-slate-400 font-mono animate-pulse">Перевірка безпеки...</div>
                    </div>
                );
            }

            if (!appUser) {
                return (
                    <div className="min-h-screen bg-slate-950 flex items-center justify-center p-4">
                        <div className="bg-slate-900 border border-slate-800 p-8 rounded-xl max-w-md w-full shadow-2xl relative overflow-hidden">
                            <div className="absolute top-0 left-0 right-0 h-1 bg-gradient-to-r from-blue-600 to-purple-600"></div>
                            <h1 className="text-2xl font-bold text-white mb-2 flex items-center justify-center gap-2 tracking-tighter"><ShieldAlert className="text-blue-500"/> OSINTer Core</h1>
                            <p className="text-slate-400 text-center text-sm mb-8 font-mono">Restricted Access Gateway</p>
                            
                            <div className="flex mb-6 bg-slate-800 rounded p-1">
                                <button onClick={()=>{setAuthMode('login'); setAuthError(''); setAuthSuccess('');}} className={`flex-1 py-2 text-sm font-bold rounded transition ${authMode==='login'?'bg-blue-600 text-white':'text-slate-400 hover:text-white'}`}>Вхід</button>
                                <button onClick={()=>{setAuthMode('register'); setAuthError(''); setAuthSuccess('');}} className={`flex-1 py-2 text-sm font-bold rounded transition ${authMode==='register'?'bg-blue-600 text-white':'text-slate-400 hover:text-white'}`}>Реєстрація</button>
                            </div>

                            {authError && <div className="mb-4 p-3 bg-red-900/30 border border-red-500/50 text-red-400 text-sm rounded text-center">{authError}</div>}
                            {authSuccess && <div className="mb-4 p-3 bg-green-900/30 border border-green-500/50 text-green-400 text-sm rounded text-center">{authSuccess}</div>}

                            <div className="space-y-4">
                                <div>
                                    <label className="text-xs text-slate-400 font-bold mb-1 block">ЛОГІН</label>
                                    <input value={authUsername} onChange={e=>setAuthUsername(e.target.value)} className="w-full bg-slate-800 border border-slate-700 p-3 rounded outline-none focus:border-blue-500 transition text-white" placeholder="admin" />
                                </div>
                                <div>
                                    <label className="text-xs text-slate-400 font-bold mb-1 block">ПАРОЛЬ</label>
                                    <input type="password" value={authPassword} onChange={e=>setAuthPassword(e.target.value)} className="w-full bg-slate-800 border border-slate-700 p-3 rounded outline-none focus:border-blue-500 transition text-white" placeholder="••••••••" />
                                </div>
                                <button onClick={handleAuth} className="w-full bg-blue-600 hover:bg-blue-500 py-3 rounded font-bold transition shadow-[0_0_15px_rgba(37,99,235,0.2)] mt-2">
                                    {authMode === 'login' ? 'Увійти в систему' : 'Подати заявку на доступ'}
                                </button>
                            </div>
                        </div>
                    </div>
                );
            }

            const renderAdmin = () => {
                const changeStatus = async (userId, status) => {
                    try {
                        await apiFetch(`/api/admin/users/${userId}/status`, {method:'POST', body:JSON.stringify({status})});
                        loadAdminData();
                    } catch(e) { alert(e.message); }
                };
                const deleteUser = async (userId, username) => {
                    if(!confirm(`Точно видалити ${username || 'користувача'}?`)) return;
                    try {
                        await apiFetch(`/api/admin/users/${userId}`, {method:'DELETE'});
                        loadAdminData();
                    } catch(e) { alert(e.message); }
                };

                const clearDatabase = async () => {
                    if(!confirm("⚠️ УВАГА! Це назавжди видалить ВСІ повідомлення з архіву ДЛЯ ВСІХ. Ви впевнені?")) return;
                    try {
                        await apiFetch('/api/admin/clear_db', {method: 'POST', body: JSON.stringify({target: 'messages'})});
                        alert("Глобальну базу даних успішно очищено! Місце на диску звільнено.");
                        loadAdminData();
                    } catch(e) { alert(e.message); }
                };

                const clearUserDatabase = async (targetUsername) => {
                    if(!confirm(`⚠️ УВАГА! Це видалить ВСІ зібрані повідомлення та графи користувача ${targetUsername}. Продовжити?`)) return;
                    try {
                        await apiFetch('/api/admin/clear_db', {method: 'POST', body: JSON.stringify({target: 'messages', username: targetUsername})});
                        alert(`Базу даних користувача ${targetUsername} успішно очищено!`);
                        loadAdminData();
                        loadUserDetail(targetUsername);
                    } catch(e) { alert(e.message); }
                };

                const toggleUserLive = async (targetUsername, currentLiveStatus) => {
                    const newStatus = !currentLiveStatus;
                    const actionName = newStatus ? 'Увімкнути' : 'Зупинити';
                    if(!confirm(`${actionName} фоновий моніторинг для ${targetUsername}?`)) return;
                    
                    setSelectedUserDetail(prev => ({...prev, is_live: newStatus}));
                    try {
                        await apiFetch(`/api/admin/user/${targetUsername}/live_status`, {
                            method: 'POST', 
                            body: JSON.stringify({is_live: newStatus})
                        });
                        loadAdminData();
                    } catch(e) { 
                        alert(e.message); 
                        setSelectedUserDetail(prev => ({...prev, is_live: currentLiveStatus}));
                    }
                };

                const toggleGraphMode = async (targetUsername, currentMode) => {
                    const newMode = currentMode === 'shared' ? 'individual' : 'shared';
                    setSelectedUserDetail(prev => ({...prev, graph_mode: newMode}));
                    try {
                        await apiFetch(`/api/admin/user/${targetUsername}/graph_mode`, {method: 'POST', body: JSON.stringify({mode: newMode})});
                        loadAdminData();
                    } catch(e) { 
                        alert(e.message); 
                        setSelectedUserDetail(prev => ({...prev, graph_mode: currentMode})); 
                    }
                };
                
                const totalMessages = adminStats.reduce((acc, curr) => acc + curr.messages, 0);
                const totalSearches = adminStats.reduce((acc, curr) => acc + curr.searches, 0);
                const totalAi = adminStats.reduce((acc, curr) => acc + curr.ai, 0);

                return (
                    <div className="p-4 md:p-6 w-full max-w-full overflow-hidden flex flex-col h-full">
                        <div className="flex justify-between items-center mb-6 shrink-0">
                            <h2 className="text-xl md:text-2xl font-bold flex items-center gap-2"><Users className="text-purple-400"/> Дашборд Адміністратора</h2>
                            <button onClick={loadAdminData} className="px-4 py-2 bg-slate-800 rounded font-bold border border-slate-700 transition hover:bg-slate-700">Оновити</button>
                        </div>
                        
                        <div className="flex gap-2 mb-6 shrink-0 border-b border-slate-800 pb-2 overflow-x-auto">
                            <button onClick={() => setAdminTab('overview')} className={`px-4 py-2 rounded-t-lg font-bold transition ${adminTab === 'overview' ? 'bg-purple-600 text-white' : 'text-slate-400 hover:text-white'}`}>Огляд Системи</button>
                            <button onClick={() => setAdminTab('logs')} className={`px-4 py-2 rounded-t-lg font-bold transition ${adminTab === 'logs' ? 'bg-purple-600 text-white' : 'text-slate-400 hover:text-white'}`}>Журнал дій (Логи)</button>
                            {selectedUserDetail && <button className="px-4 py-2 rounded-t-lg font-bold bg-slate-800 text-blue-400">Деталі: {selectedUserDetail.username}</button>}
                        </div>

                        <div className="flex-1 overflow-y-auto">
                            {adminTab === 'overview' && (
                                <div className="space-y-6">
                                    <div className="grid grid-cols-1 md:grid-cols-4 gap-4">
                                        <div className="bg-slate-800 border border-slate-700 p-4 rounded shadow-lg">
                                            <div className="text-slate-400 text-sm mb-1">Всього Користувачів</div>
                                            <div className="text-2xl font-bold text-white">{adminStats.length}</div>
                                        </div>
                                        <div className="bg-slate-800 border border-slate-700 p-4 rounded shadow-lg">
                                            <div className="text-slate-400 text-sm mb-1">Зібрано Повідомлень</div>
                                            <div className="text-2xl font-bold text-blue-400">{totalMessages.toLocaleString()}</div>
                                        </div>
                                        <div className="bg-slate-800 border border-slate-700 p-4 rounded shadow-lg">
                                            <div className="text-slate-400 text-sm mb-1">Архівних Пошуків</div>
                                            <div className="text-2xl font-bold text-green-400">{totalSearches.toLocaleString()}</div>
                                        </div>
                                        <div className="bg-slate-800 border border-slate-700 p-4 rounded shadow-lg">
                                            <div className="text-slate-400 text-sm mb-1">Запитів до ШІ</div>
                                            <div className="text-2xl font-bold text-purple-400">{totalAi.toLocaleString()}</div>
                                        </div>
                                    </div>
                                    
                                    <div className="bg-slate-800 rounded border border-slate-700 overflow-hidden shadow-lg">
                                        <div className="p-4 bg-slate-900 border-b border-slate-700 font-bold">Статистика Користувачів</div>
                                        <div className="overflow-x-auto">
                                            <table className="w-full text-left text-sm min-w-[800px]">
                                                <thead className="bg-slate-900 text-xs text-slate-400">
                                                    <tr>
                                                        <th className="p-3">Логін</th>
                                                        <th className="p-3">Статус</th>
                                                        <th className="p-3 text-center">Повідомлень</th>
                                                        <th className="p-3 text-center">Пошуків</th>
                                                        <th className="p-3 text-center">AI Запитів</th>
                                                        <th className="p-3">Остання активність</th>
                                                        <th className="p-3 text-right">Управління</th>
                                                    </tr>
                                                </thead>
                                                <tbody>
                                                    {adminStats.map((u, idx) => {
                                                        const baseUser = adminUsers.find(x => x.username === u.username);
                                                        const userId = baseUser ? baseUser.id : null;
                                                        return (
                                                            <tr key={idx} className="border-t border-slate-700/50 hover:bg-slate-700/30 transition">
                                                                <td className="p-3 font-bold">
                                                                    {u.username}
                                                                    {u.role==='admin' ? <span className="text-[10px] bg-purple-900/50 text-purple-300 border border-purple-800 px-1 rounded ml-2">ADMIN</span> : null}
                                                                </td>
                                                                <td className="p-3">
                                                                    {u.status === 'pending' ? <span className="text-yellow-400">Очікує</span> : null}
                                                                    {u.status === 'approved' ? <span className="text-green-400">Активний</span> : null}
                                                                    {u.status === 'blocked' ? <span className="text-red-400">Заблокований</span> : null}
                                                                </td>
                                                                <td className="p-3 text-center font-mono text-blue-300">{u.messages}</td>
                                                                <td className="p-3 text-center font-mono text-green-300">{u.searches}</td>
                                                                <td className="p-3 text-center font-mono text-purple-300">{u.ai}</td>
                                                                <td className="p-3 text-xs opacity-60 font-mono">{u.last_active ? u.last_active.split(' ')[0] : 'Ніколи'}</td>
                                                                <td className="p-3 text-right">
                                                                    <div className="inline-flex gap-2 justify-end">
                                                                        <button onClick={() => loadUserDetail(u.username)} className="text-xs bg-blue-900/50 text-blue-400 px-2 py-1 rounded border border-blue-800 hover:bg-blue-800 transition">Деталі</button>
                                                                        {u.role !== 'admin' && userId ? (
                                                                            <>
                                                                                {u.status !== 'approved' ? <button onClick={()=>changeStatus(userId, 'approved')} className="text-xs bg-green-900/50 text-green-400 px-2 py-1 rounded border border-green-800 hover:bg-green-800">Підтв</button> : null}
                                                                                {u.status !== 'blocked' ? <button onClick={()=>changeStatus(userId, 'blocked')} className="text-xs bg-orange-900/50 text-orange-400 px-2 py-1 rounded border border-orange-800 hover:bg-orange-800">Блок</button> : null}
                                                                                <button onClick={()=>deleteUser(userId, u.username)} className="text-xs bg-red-900/50 text-red-400 px-2 py-1 rounded border border-red-800 hover:bg-red-800"><Trash2 size={12}/></button>
                                                                            </>
                                                                        ) : null}
                                                                    </div>
                                                                </td>
                                                            </tr>
                                                        );
                                                    })}
                                                </tbody>
                                            </table>
                                        </div>
                                    </div>
                                    
                                    <div className="bg-slate-800 rounded border border-red-900/50 p-4 shadow-lg flex items-center justify-between">
                                        <div>
                                            <h3 className="font-bold text-red-400 flex items-center gap-2"><Trash2 size={18}/> Глобальне очищення</h3>
                                            <p className="text-sm opacity-70">Видалення всіх повідомлень та кешів графів з бази даних.</p>
                                        </div>
                                        <button onClick={clearDatabase} className="bg-red-900/50 hover:bg-red-800 text-red-400 border border-red-800 px-6 py-2 rounded font-bold transition shadow-md">
                                            Очистити БД
                                        </button>
                                    </div>
                                </div>
                            )}

                            {adminTab === 'logs' && (
                                <div className="bg-slate-800 rounded border border-slate-700 overflow-hidden shadow-lg flex flex-col h-full min-h-[500px]">
                                    <div className="overflow-y-auto flex-1 p-2 scrollbar-thin">
                                        <table className="w-full text-left text-[11px] font-mono">
                                            <thead className="bg-slate-900 sticky top-0"><tr><th className="p-2">Час</th><th className="p-2">Юзер</th><th className="p-2">Дія</th><th className="p-2">Деталі</th></tr></thead>
                                            <tbody>
                                                {adminLogs.map(l => (
                                                    <tr key={l.id} className="border-t border-slate-700/50 hover:bg-slate-700/30">
                                                        <td className="p-2 opacity-50">{l.time ? String(l.time).split(' ')[1] : ''}</td>
                                                        <td className="p-2 text-blue-400 font-bold">{l.username}</td>
                                                        <td className="p-2 text-green-400">{l.action}</td>
                                                        <td className="p-2 opacity-80 truncate max-w-[200px]" title={l.details}>{l.details}</td>
                                                    </tr>
                                                ))}
                                            </tbody>
                                        </table>
                                    </div>
                                </div>
                            )}

                            {adminTab === 'detail' && selectedUserDetail && (
                                <div className="space-y-6">
                                    <div className="grid grid-cols-1 lg:grid-cols-2 gap-6">
                                        <div className="bg-slate-800 border border-slate-700 p-4 rounded shadow-lg relative">
                                            {selectedUserDetail.is_live ? (
                                                <button onClick={() => toggleUserLive(selectedUserDetail.username, true)} className="absolute top-4 right-4 bg-red-600/80 hover:bg-red-500 text-white text-xs px-3 py-1 rounded flex items-center gap-1 font-bold shadow-lg transition">
                                                    <Square size={12}/> Зупинити Live
                                                </button>
                                            ) : (
                                                <button onClick={() => toggleUserLive(selectedUserDetail.username, false)} className="absolute top-4 right-4 bg-green-600/80 hover:bg-green-500 text-white text-xs px-3 py-1 rounded flex items-center gap-1 font-bold shadow-lg transition">
                                                    <Play size={12}/> Увімкнути Live
                                                </button>
                                            )}
                                            
                                            <h3 className="font-bold mb-4 flex items-center gap-2"><Activity size={18}/> Завдання (Тригери)</h3>
                                            <div className="space-y-2 mt-4">
                                                {(selectedUserDetail.tasks || []).map((t, i) => (
                                                    <div key={i} className="bg-slate-900 p-2 rounded border border-slate-700 text-sm">
                                                        <div className="font-bold text-blue-400">{t.name} {t.active ? <span className="text-[10px] text-green-400 ml-1">ON</span> : <span className="text-[10px] text-red-400 ml-1">OFF</span>}</div>
                                                        <div className="font-mono text-xs opacity-70 truncate">{t.query}</div>
                                                    </div>
                                                ))}
                                                {(selectedUserDetail.tasks || []).length === 0 && <div className="text-sm opacity-50 italic">Немає завдань</div>}
                                            </div>
                                        </div>

                                        <div className="bg-slate-800 border border-slate-700 p-4 rounded shadow-lg relative">
                                            <div className="absolute top-4 right-4 flex items-center gap-2">
                                                <span className="text-xs opacity-60">Режим графа:</span>
                                                <button onClick={() => toggleGraphMode(selectedUserDetail.username, selectedUserDetail.graph_mode)} className={`text-xs px-2 py-1 rounded font-bold transition ${selectedUserDetail.graph_mode === 'shared' ? 'bg-purple-600 text-white' : 'bg-slate-700 text-slate-300'}`}>
                                                    {selectedUserDetail.graph_mode === 'shared' ? 'Спільний' : 'Індивідуальний'}
                                                </button>
                                            </div>
                                            
                                            <h3 className="font-bold mb-4 flex items-center gap-2"><FolderOpen size={18}/> Групи та Сесії</h3>
                                            <div className="mb-4 mt-6">
                                                <div className="text-xs uppercase opacity-50 mb-2">Групи каналів</div>
                                                <div className="flex flex-wrap gap-2">
                                                    {(selectedUserDetail.groups || []).map((g, i) => <span key={i} className="bg-slate-700 px-2 py-1 rounded text-xs">{g}</span>)}
                                                    {(selectedUserDetail.groups || []).length === 0 && <div className="text-sm opacity-50 italic">Немає груп</div>}
                                                </div>
                                            </div>
                                            <div>
                                                <div className="text-xs uppercase opacity-50 mb-2">Авторизовані Telegram-сесії</div>
                                                <div className="space-y-2">
                                                    {(selectedUserDetail.sessions || []).map((s, i) => (
                                                        <div key={i} className="flex justify-between bg-slate-900 p-2 rounded border border-slate-700 text-sm font-mono">
                                                            <span>{s.phone}</span>
                                                            <span className="opacity-50 text-xs">{s.created ? s.created.split(' ')[0] : 'N/A'}</span>
                                                        </div>
                                                    ))}
                                                    {(selectedUserDetail.sessions || []).length === 0 && <div className="text-sm opacity-50 italic">Немає підключених акаунтів</div>}
                                                </div>
                                            </div>
                                        </div>
                                        
                                        <div className="col-span-1 lg:col-span-2 bg-slate-800 border border-slate-700 p-4 rounded shadow-lg">
                                            <h3 className="font-bold mb-4 flex items-center gap-2"><BarChart2 size={18}/> Топ джерел користувача</h3>
                                            <div className="flex flex-wrap gap-4">
                                                {(selectedUserDetail.top_sources || []).map((src, i) => (
                                                    <div key={i} className="bg-slate-900 px-4 py-2 rounded border border-slate-700 flex flex-col items-center min-w-[120px]">
                                                        <span className="text-sm font-bold truncate max-w-[100px]" title={src.source}>{src.source}</span>
                                                        <span className="text-blue-400 font-mono mt-1">{src.count} реп.</span>
                                                    </div>
                                                ))}
                                                {(selectedUserDetail.top_sources || []).length === 0 && <div className="text-sm opacity-50 italic">Недостатньо даних</div>}
                                            </div>
                                        </div>

                                        <div className="col-span-1 lg:col-span-2 bg-slate-800 rounded border border-red-900/50 p-4 shadow-lg flex flex-col md:flex-row items-start md:items-center justify-between gap-4 mt-2">
                                            <div>
                                                <h3 className="font-bold text-red-400 flex items-center gap-2"><Trash2 size={18}/> Персональне очищення бази</h3>
                                                <p className="text-sm opacity-70">Видалення всіх зібраних повідомлень та кешів графів виключно для користувача <strong className="text-white">{selectedUserDetail.username}</strong>.</p>
                                            </div>
                                            <button onClick={() => clearUserDatabase(selectedUserDetail.username)} className="bg-red-900/50 hover:bg-red-800 text-red-400 border border-red-800 px-6 py-2 rounded font-bold transition shadow-md whitespace-nowrap">
                                                Очистити архів юзера
                                            </button>
                                        </div>

                                    </div>
                                </div>
                            )}
                        </div>
                    </div>
                );
            };

            const renderAccounts = () => {
                const saveSettings = async () => {
                    try { await apiFetch('/api/settings', {method:'POST', body:JSON.stringify({hype_threshold: hypeThresh})}); alert("Збережено!"); }
                    catch(e) { alert(e.message); }
                };
                const doAuth = async () => {
                    try {
                        if(authStep === 1) {
                            const r = await apiFetch('/api/auth/send_code', {method:'POST', body: JSON.stringify({phone: authPhone})});
                            const d = await r.json();
                            if(d.phone_code_hash) { setAuthHash(d.phone_code_hash); setAuthStep(2); }
                            else if(d.status === 'already_authorized') { setAuthStep(0); fetchState(); }
                        } else {
                            const r = await apiFetch('/api/auth/verify', {method:'POST', body: JSON.stringify({phone: authPhone, code: authCode, phone_code_hash: authHash, password: authPwd})});
                            const d = await r.json();
                            if(d.status === 'ok') { setAuthStep(0); fetchState(); }
                            else if(d.error === '2FA_NEEDED') setAuthStep(3);
                            else alert(d.error);
                        }
                    } catch(e) { alert(e.message); }
                };

                const logoutSession = async (phone) => {
                    if(!confirm(`Ви точно хочете відв'язати сесію ${phone} від вашого акаунту?`)) return;
                    try {
                        await apiFetch(`/api/auth/session/${encodeURIComponent(phone)}`, {method: 'DELETE'});
                        fetchState();
                    } catch(e) { alert(e.message); }
                };

                return (
                    <div className="p-4 md:p-6 w-full">
                        <div className="max-w-4xl grid grid-cols-1 md:grid-cols-2 gap-6">
                            <div className="flex flex-col">
                                <h2 className="text-xl md:text-2xl font-bold mb-4 md:mb-6">⚙️ Менеджер Телефонів</h2>
                                {authStep === 0 && (
                                    <div className="space-y-4">
                                        <div className="bg-slate-800 p-4 rounded border border-slate-700">
                                            <h3 className="text-sm opacity-50 mb-3">СЕСІЇ ({(state.sessions || []).length})</h3>
                                            {(Array.isArray(state.sessions) ? state.sessions : []).map(s => (
                                                <div key={s} className="flex justify-between items-center p-2 border-b border-slate-700 font-mono">
                                                    <span>{s}</span>
                                                    <div className="flex items-center gap-3">
                                                        <span className="text-green-500 text-xs">Online</span>
                                                        <button onClick={() => logoutSession(s)} className="text-red-400 hover:text-red-300 p-1 transition" title="Видалити сесію">
                                                            <Trash2 size={16}/>
                                                        </button>
                                                    </div>
                                                </div>
                                            ))}
                                        </div>
                                        <button onClick={()=>setAuthStep(1)} className="bg-blue-600 w-full py-2 rounded font-bold transition hover:bg-blue-500">+ Додати акаунт</button>
                                    </div>
                                )}
                                {authStep > 0 && (
                                    <div className="bg-slate-800 p-4 md:p-6 rounded border border-slate-700">
                                        {authStep===1 && <input value={authPhone} onChange={e=>setAuthPhone(e.target.value)} placeholder="+380..." className="w-full p-3 bg-slate-900 rounded mb-4" />}
                                        {authStep===2 && <input value={authCode} onChange={e=>setAuthCode(e.target.value)} placeholder="Код" className="w-full p-3 bg-slate-900 rounded mb-4 text-center text-xl tracking-widest" />}
                                        {authStep===3 && <input type="password" value={authPwd} onChange={e=>setAuthPwd(e.target.value)} placeholder="2FA Пароль" className="w-full p-3 bg-slate-900 rounded mb-4 text-center" />}
                                        <button onClick={doAuth} className="bg-blue-600 w-full py-3 rounded font-bold">Далі</button>
                                        <button onClick={()=>setAuthStep(0)} className="w-full py-2 mt-2 text-sm opacity-50 transition hover:text-white">Скасувати</button>
                                    </div>
                                )}
                            </div>
                            <div>
                                <h2 className="text-xl md:text-2xl font-bold mb-4 md:mb-6">Налаштування Системи</h2>
                                <div className="bg-slate-800 p-4 rounded border border-slate-700 space-y-4">
                                    <div>
                                        <label className="block text-sm opacity-70 mb-1">Звук сповіщення</label>
                                        <div className="flex gap-2">
                                            <select value={soundType} onChange={e=>setSoundType(e.target.value)} className="w-full p-2 bg-slate-900 rounded border border-slate-700 outline-none">
                                                <option value="beep">Короткий сигнал (Beep)</option>
                                                <option value="chime">Дзвіночок (Chime)</option>
                                                <option value="sonar">Сонар (Sonar)</option>
                                                <option value="alert">Тривога (Alert)</option>
                                            </select>
                                            <button onClick={() => playSound(soundType, true)} className="px-4 bg-slate-700 hover:bg-slate-600 rounded transition font-bold flex items-center justify-center" title="Тест звуку"><Play size={16}/></button>
                                        </div>
                                    </div>
                                    
                                    <div>
                                        <label className="block text-sm opacity-70 mb-1">Push-сповіщення (Браузер)</label>
                                        <button onClick={requestNotificationPermission} className="w-full p-2 bg-slate-900 hover:bg-slate-700 rounded border border-slate-700 transition text-sm flex items-center justify-center gap-2 font-bold">
                                            <Bell size={16}/> Дозволити спливаючі вікна
                                        </button>
                                        <p className="text-[10px] opacity-50 mt-1 text-center">Сповіщення з'являтимуться лише коли вкладка браузера згорнута або у фоні.</p>
                                    </div>

                                    <div className="border-t border-slate-700 my-2 pt-2">
                                        <label className="block text-sm opacity-70 mb-1">Поріг Hype Detector</label>
                                        <input type="number" value={hypeThresh} onChange={e=>setHypeThresh(e.target.value)} className="w-full p-2 bg-slate-900 rounded border border-slate-700" />
                                    </div>
                                    <button onClick={saveSettings} className="w-full py-2 bg-green-600 hover:bg-green-500 rounded font-bold transition mt-2">Зберегти налаштування</button>
                                </div>
                            </div>
                        </div>
                    </div>
                );
            };

            const renderChannels = () => {
                const load = async () => {
                    setChannelsLoading(true);
                    try {
                        const r1 = await apiFetch('/api/channels'); const d1 = await r1.json(); setChannels(Array.isArray(d1.channels) ? d1.channels : []);
                        const r2 = await apiFetch('/api/groups'); const d2 = await r2.json(); setGroups(d2.groups||{});
                    } catch(e) { alert(e.message); }
                    setChannelsLoading(false);
                    setSelectedChannels([]);
                };

                const deleteGroup = async (groupName) => {
                    if(!confirm(`Ви точно хочете видалити групу "${groupName}"?`)) return;
                    try { await apiFetch(`/api/groups/${encodeURIComponent(groupName)}`, {method: 'DELETE'}); load(); } catch(e) { alert(e.message); }
                };

                const addBulkToGroup = async () => {
                    const groupSelect = document.getElementById('bulkGroupSelect').value;
                    if(!groupSelect) return alert("Оберіть групу!");
                    const safeChannels = Array.isArray(channels) ? channels : [];
                    const payload = safeChannels.filter(c => selectedChannels.includes(c.id)).map(c => ({id: c.id, name: c.title}));
                    try {
                        await apiFetch('/api/groups/bulk', { method: 'POST', body: JSON.stringify({ group_name: groupSelect, channels: payload }) });
                        alert(`✅ ${payload.length} каналів додано до групи "${groupSelect}"`);
                        load();
                    } catch(e) { alert(e.message); }
                };

                const safeChannels = Array.isArray(channels) ? channels : [];

                return (
                    <div className="p-4 md:p-6 w-full">
                        <div className="flex flex-col md:flex-row md:justify-between md:items-center gap-4 mb-6">
                            <h2 className="text-xl md:text-2xl font-bold"><FolderOpen className="inline"/> Канали та Групи</h2>
                            <button onClick={load} disabled={channelsLoading} className="px-6 py-2 bg-blue-600 rounded font-bold w-full md:w-auto transition hover:bg-blue-500">
                                {channelsLoading ? 'Оновлення...' : 'Оновити список'}
                            </button>
                        </div>

                        {selectedChannels.length > 0 && (
                            <div className="bg-blue-900/50 p-4 flex flex-col md:flex-row gap-4 items-center rounded border border-blue-500/30 mb-6 shadow-lg animate-in slide-in-from-top-2">
                                <span className="font-bold whitespace-nowrap">Вибрано каналів: {selectedChannels.length}</span>
                                <div className="flex w-full md:w-auto flex-1 gap-2">
                                    <select id="bulkGroupSelect" className="bg-slate-900 p-2 rounded border border-slate-700 flex-1 outline-none">
                                        <option value="">-- Оберіть групу --</option>
                                        {Object.keys(groups || {}).map(g=><option key={g} value={g}>{g}</option>)}
                                    </select>
                                    <button onClick={addBulkToGroup} className="bg-green-600 px-4 py-2 rounded font-bold hover:bg-green-500 transition shadow-md whitespace-nowrap">
                                        <Plus className="inline" size={18}/> Додати обрані
                                    </button>
                                </div>
                            </div>
                        )}

                        <div className="flex flex-col lg:flex-row gap-6">
                            <div className="flex-1 bg-slate-800 rounded border border-slate-700 overflow-x-auto shadow-lg max-h-[70vh]">
                                <table className="w-full text-left text-sm min-w-[400px]">
                                    <thead className="bg-slate-900 shadow-md sticky top-0 z-10">
                                        <tr>
                                            <th className="p-3 w-10">
                                                <input type="checkbox" className="w-4 h-4 rounded cursor-pointer"
                                                    onChange={e => setSelectedChannels(e.target.checked ? safeChannels.map(c=>c.id) : [])} 
                                                    checked={selectedChannels.length === safeChannels.length && safeChannels.length > 0} 
                                                />
                                            </th>
                                            <th className="p-3">Назва</th>
                                            <th className="p-3">Підписники</th>
                                        </tr>
                                    </thead>
                                    <tbody>
                                        {safeChannels.sort((a,b)=>b.subs-a.subs).map(c => (
                                            <tr key={c.id} className="border-t border-slate-700 hover:bg-slate-700/50 transition-colors">
                                                <td className="p-3">
                                                    <input type="checkbox" className="w-4 h-4 rounded cursor-pointer"
                                                        checked={selectedChannels.includes(c.id)} 
                                                        onChange={e => {
                                                            if(e.target.checked) setSelectedChannels([...selectedChannels, c.id]);
                                                            else setSelectedChannels(selectedChannels.filter(id => id !== c.id));
                                                        }}
                                                    />
                                                </td>
                                                <td className="p-3 font-bold truncate max-w-[150px] md:max-w-[200px]" title={c.title}>{c.title}</td>
                                                <td className="p-3 text-blue-400 font-mono">{(c.subs||0).toLocaleString()}</td>
                                            </tr>
                                        ))}
                                    </tbody>
                                </table>
                            </div>
                            <div className="flex-1 flex flex-col gap-4">
                                <div className="flex gap-2">
                                    <input value={newGroup} onChange={e=>setNewGroup(e.target.value)} placeholder="Створити групу..." className="flex-1 p-2 bg-slate-800 rounded border border-slate-700" />
                                    <button onClick={()=>{if(newGroup){setGroups({...groups, [newGroup]:[]}); setNewGroup('');}}} className="px-4 bg-blue-600 rounded font-bold transition hover:bg-blue-500">+</button>
                                </div>
                                <div className="space-y-4">
                                    {Object.entries(groups || {}).map(([name, items]) => (
                                        <div key={name} className="bg-slate-800 p-4 rounded border border-slate-700 shadow-md">
                                            <div className="flex justify-between items-center mb-2">
                                                <h3 className="font-bold text-lg">{name} <span className="text-xs opacity-50">({(items||[]).length})</span></h3>
                                                <button onClick={() => deleteGroup(name)} className="text-red-400 hover:text-red-300 transition" title="Видалити групу"><Trash2 size={16}/></button>
                                            </div>
                                            <div className="text-sm opacity-70 space-y-1 max-h-40 overflow-y-auto pr-2">{(Array.isArray(items)?items:[]).map(i=><div key={i.id} className="truncate" title={i.name}>- {i.name}</div>)}</div>
                                        </div>
                                    ))}
                                </div>
                            </div>
                        </div>
                    </div>
                );
            };

            const renderLiveSearch = () => {
                const editTask = (index) => {
                    const t = tasks[index];
                    setTaskName(t.name);
                    setTaskQuery(t.query);
                    setTaskTarget(t.target || 'all');
                    setTaskSmart(t.smart !== false);
                    setEditingIndex(index);
                };

                const saveTask = () => {
                    if(!taskName || !taskQuery) return;
                    if(editingIndex >= 0) {
                        const newTasks = [...tasks];
                        newTasks[editingIndex] = {name: taskName, query: taskQuery, active: true, target: taskTarget, smart: taskSmart};
                        setTasks(newTasks);
                        setEditingIndex(-1);
                    } else {
                        setTasks([...(Array.isArray(tasks)?tasks:[]), {name: taskName, query: taskQuery, active: true, target: taskTarget, smart: taskSmart}]); 
                    }
                    setTaskName(''); setTaskQuery('');
                };

                const cancelEdit = () => {
                    setEditingIndex(-1);
                    setTaskName(''); setTaskQuery('');
                };

                return (
                    <div className="p-4 md:p-6 w-full">
                        <div className="flex flex-col md:flex-row md:justify-between items-start md:items-center mb-4 md:mb-6 gap-4">
                            <h2 className="text-xl md:text-2xl font-bold flex items-center gap-2"><Activity/> Live-Пошук (Завдання)</h2>
                            <button onClick={toggleLive} className={`w-full md:w-auto px-6 py-3 rounded font-bold text-base md:text-lg flex justify-center items-center gap-2 transition ${isLive ? 'bg-red-600 shadow-[0_0_15px_red]' : 'bg-green-600 shadow-[0_0_15px_green]'}`}>
                                {isLive ? <Square size={20}/> : <Play size={20}/>} {isLive ? 'ЗУПИНКА' : 'ЗАПУСК LIVE'}
                            </button>
                        </div>

                        <div className={`p-4 md:p-6 rounded border mb-6 shadow-xl transition-all ${editingIndex >= 0 ? 'bg-slate-800 border-blue-500' : 'bg-slate-800 border-slate-700'}`}>
                            <div className="flex justify-between items-center mb-4">
                                <h3 className="font-bold">{editingIndex >= 0 ? '✏️ Редагування завдання' : 'Створити нове завдання'}</h3>
                                {editingIndex >= 0 && <button onClick={cancelEdit} className="text-slate-400 hover:text-white text-xs underline">Скасувати</button>}
                            </div>
                            
                            <div className="flex flex-col gap-3 mb-2">
                                <div className="flex flex-col md:flex-row gap-2 md:gap-4">
                                    <input value={taskName} onChange={e=>setTaskName(e.target.value)} placeholder="Назва (напр. 'Шахеди')" className="w-full md:w-1/4 p-3 bg-slate-900 rounded border border-slate-700 focus:border-blue-500 outline-none transition" />
                                    <input value={taskQuery} onChange={e=>setTaskQuery(e.target.value)} placeholder="Запит (AND, OR, NOT, NEAR/x)" className="flex-1 p-3 bg-slate-900 rounded font-mono text-blue-300 border border-slate-700 focus:border-blue-500 outline-none transition" />
                                </div>
                                
                                <div className="flex flex-col md:flex-row gap-3 items-center bg-slate-900/50 p-3 rounded border border-slate-700">
                                    <span className="text-sm font-bold opacity-70 whitespace-nowrap">Фільтр джерел:</span>
                                    <select value={taskTarget} onChange={e=>setTaskTarget(e.target.value)} className="bg-slate-800 p-2 rounded border border-slate-600 outline-none flex-1 md:flex-none w-full md:w-auto">
                                        <option value="all">🌐 Пошук по всіх джерелах</option>
                                        {Object.keys(groups || {}).map(g => <option key={g} value={g}>📂 Група: {g}</option>)}
                                    </select>
                                    
                                    <label className="flex items-center gap-2 cursor-pointer text-sm font-bold text-yellow-400 w-full md:w-auto md:ml-4 bg-yellow-900/20 px-3 py-2 rounded border border-yellow-700/50 transition hover:bg-yellow-900/40">
                                        <input type="checkbox" checked={taskSmart} onChange={e=>setTaskSmart(e.target.checked)} className="w-4 h-4" /> 
                                        🧠 Smart Пошук
                                    </label>
                                    
                                    <button onClick={saveTask} className={`ml-0 md:ml-auto w-full md:w-auto px-6 py-2 rounded font-bold transition ${editingIndex >= 0 ? 'bg-blue-600 hover:bg-blue-500' : 'bg-green-600 hover:bg-green-500'}`}>
                                        {editingIndex >= 0 ? 'Зберегти зміни' : 'Додати'}
                                    </button>
                                </div>
                            </div>
                            
                            <div className="flex flex-wrap gap-2 mt-4">
                                {["AND", "OR", "NOT", "NEAR/5", '""', "()"].map(op => <button key={op} onClick={()=>setTaskQuery(p => p + ` ${op} `)} className="px-3 py-1 bg-slate-700 rounded text-xs font-mono transition hover:bg-slate-600">{op}</button>)}
                            </div>
                        </div>

                        <div className="bg-slate-800 rounded border border-slate-700 p-2 md:p-4 shadow-inner">
                            <h3 className="font-bold mb-4">Список активних тригерів</h3>
                            {(Array.isArray(tasks)?tasks:[]).map((t,i) => (
                                <div key={i} className={`flex flex-col md:flex-row md:items-center justify-between p-3 rounded mb-2 border gap-2 transition ${t.active ? 'bg-slate-900 border-green-500/30' : 'bg-slate-900/50 border-slate-700 opacity-50'} ${editingIndex === i ? 'opacity-20 pointer-events-none' : ''}`}>
                                    <div className="overflow-hidden">
                                        <div className="font-bold truncate text-lg flex items-center flex-wrap gap-2">
                                            {t.name}
                                            {t.smart !== false ? <span className="text-[10px] bg-yellow-600/30 text-yellow-400 border border-yellow-600/50 px-1.5 py-0.5 rounded ml-1">🧠 SMART</span> : null}
                                            {t.target && t.target !== 'all' ? <span className="text-[10px] bg-blue-600/30 text-blue-300 border border-blue-600/50 px-1.5 py-0.5 rounded ml-1">📂 {t.target}</span> : null}
                                        </div>
                                        <div className="text-xs md:text-sm font-mono text-blue-400 break-all mt-1">{t.query}</div>
                                    </div>
                                    <div className="flex items-center justify-between md:justify-end gap-4 shrink-0 mt-2 md:mt-0">
                                        <label className="flex items-center gap-2 cursor-pointer group">
                                            <input type="checkbox" checked={t.active} onChange={()=>{const ts=[...(Array.isArray(tasks)?tasks:[])]; ts[i].active=!ts[i].active; setTasks(ts);}} className="w-4 h-4" /> 
                                            <span className="group-hover:text-white transition">Активно</span>
                                        </label>
                                        <button onClick={()=>editTask(i)} className="text-blue-400 p-2 hover:bg-blue-900/20 rounded transition" title="Редагувати"><Edit2 size={16}/></button>
                                        <button onClick={()=>setTasks((Array.isArray(tasks)?tasks:[]).filter((_,idx)=>idx!==i))} className="text-red-400 p-2 hover:bg-red-900/20 rounded transition"><Trash2 size={18}/></button>
                                    </div>
                                </div>
                            ))}
                            {(Array.isArray(tasks)?tasks:[]).length === 0 ? <div className="text-center p-6 opacity-30 italic">Список завдань порожній...</div> : null}
                        </div>
                    </div>
                );
            };

            const renderResults = () => {
                return (
                    <div className="p-4 md:p-6 w-full max-w-full overflow-hidden">
                        <div className="flex justify-between items-center mb-6">
                            <h2 className="text-xl md:text-2xl font-bold"><Target className="inline"/> Результати (З підсвіткою)</h2>
                            <div className="flex gap-2">
                                <button onClick={() => {
                                    if (appUser && appToken) {
                                        apiFetch('/api/results/latest').then(r=>r.json()).then(d => {
                                            if(d.results) setResults(d.results);
                                        }).catch(()=>{});
                                    }
                                }} className="px-4 py-2 bg-blue-600 rounded text-sm font-bold transition hover:bg-blue-500">Оновити</button>
                                <button onClick={()=>setResults([])} className="px-4 py-2 bg-slate-800 rounded text-sm font-bold border border-slate-700 transition hover:bg-slate-700">Очистити екран</button>
                            </div>
                        </div>
                        <div className="space-y-4">
                            {(Array.isArray(results)?results:[]).length===0 ? <div className="p-12 text-center opacity-50 bg-slate-800 rounded border border-slate-700 shadow-inner break-words">Тут з'являться повідомлення, що відповідають вашим тригерам...</div> : null}
                            {(Array.isArray(results)?results:[]).map((m,i) => {
                                const isTrusted = TRUSTED.some(t=>(m.channel||'').includes(t));
                                return (
                                    <div key={`${m.id}-${i}`} className={`p-4 rounded border-l-4 ${m.isIpso?'border-red-500 bg-red-900/10':'border-blue-500 bg-slate-900'} shadow-xl transition-all hover:bg-slate-800/80 w-full overflow-hidden`}>
                                        <div className="flex justify-between items-start mb-2 gap-2">
                                            <div className="overflow-hidden">
                                                <span className="font-bold text-base md:text-lg break-words block">{m.channel}</span>
                                                {isTrusted ? <span className="text-[10px] text-cyan-400 font-bold border border-cyan-400/30 px-1 rounded inline-block mt-1">✅ ПЕРЕВІРЕНО</span> : null}
                                                {m.fwd_source ? <div className="text-xs opacity-60 text-blue-300 mt-1 break-words">⮑ Репост від: {m.fwd_source}</div> : null}
                                                <div className="text-[10px] font-bold text-blue-400 mt-1 uppercase tracking-tight break-words">Тригер: {(Array.isArray(m.tasks)?m.tasks:[]).join(', ')}</div>
                                            </div>
                                            <span className="text-[10px] md:text-xs font-mono opacity-50 bg-slate-800 px-2 py-1 rounded shadow-inner shrink-0 text-right whitespace-nowrap">{m.time || ''}</span>
                                        </div>
                                        
                                        <div className="text-sm md:text-base my-4 leading-relaxed whitespace-pre-wrap text-slate-200 bg-slate-950/40 p-3 rounded border border-slate-800 break-all-words max-h-[600px] overflow-y-auto scrollbar-thin">
                                            <HighlightText text={m.text} matchedTasks={m.tasks} allTasks={tasks} />
                                        </div>
                                        
                                        {m.ai ? (
                                            <div className="mt-2 mb-4 p-3 bg-purple-900/20 border border-purple-800/50 rounded text-purple-200 text-xs md:text-sm font-mono whitespace-pre-wrap animate-in fade-in slide-in-from-top-1 break-words">
                                                <div className="text-[10px] uppercase opacity-50 mb-1 font-bold">AI Аналіз (Gemini)</div>
                                                {m.ai}
                                            </div>
                                        ) : null}
                                        
                                        <div className="flex flex-wrap gap-2 mt-3 pt-3 border-t border-slate-800">
                                            <a href={m.link} target="_blank" className="flex-1 min-w-[100px] py-2.5 bg-slate-800 hover:bg-slate-700 border border-slate-700 rounded text-sm text-center flex justify-center items-center gap-2 font-bold transition shadow-sm break-all"><Copy size={16}/> Лінк</a>
                                            <button onClick={()=>askAI(m.id, m.text, 'summary')} className="flex-1 min-w-[100px] py-2.5 bg-purple-900/40 hover:bg-purple-800 border border-purple-700 rounded text-sm flex justify-center items-center gap-2 font-bold transition shadow-sm"><Brain size={16}/> Суть</button>
                                            <a href={`https://api.whatsapp.com/send?text=${encodeURIComponent((m.text||'').substring(0,250)+'... \n'+m.link)}`} target="_blank" className="flex-1 min-w-[100px] py-2.5 bg-green-700 hover:bg-green-600 rounded text-sm text-center flex justify-center items-center gap-2 font-bold transition shadow-sm"><MessageCircle size={16}/> WA</a>
                                        </div>
                                    </div>
                                )
                            })}
                        </div>
                    </div>
                );
            };

            const renderArchive = () => {
                const search = async () => {
                    try {
                        const r = await apiFetch('/api/archive/search', {method:'POST', body:JSON.stringify({query: archiveQuery, limit:200, fuzzy: archiveFuzzy, threshold: archiveThreshold})});
                        const d = await r.json(); 
                        setArchiveRes(Array.isArray(d.results) ? d.results : []);
                    } catch(e) { alert(e.message); }
                };

                const toggleNode = (id) => setExpandedNodes(prev => ({...prev, [id]: !prev[id]}));

                const buildTree = () => {
                    const tree = {};
                    (Array.isArray(archiveRes)?archiveRes:[]).forEach(m => {
                        if (!m.time) return;
                        const d = new Date(m.time);
                        const y = d.getFullYear() || 'Unknown';
                        const mo = d.toLocaleString('uk-UA', { month: 'long' }) || 'Unknown';
                        const s = m.source || 'Unknown';
                        if(!tree[s]) tree[s] = {};
                        if(!tree[s][y]) tree[s][y] = {};
                        if(!tree[s][y][mo]) tree[s][y][mo] = [];
                        tree[s][y][mo].push(m);
                    });
                    return tree;
                };

                const treeData = buildTree();

                return (
                    <div className="p-4 md:p-6 w-full">
                        <h2 className="text-xl md:text-2xl font-bold mb-4"><Database className="inline"/> Архів (FTS5)</h2>
                        <div className="flex flex-col md:flex-row gap-2 md:gap-4 mb-4 bg-slate-800 p-4 rounded border border-slate-700 md:items-center shadow-lg">
                            <input value={archiveQuery} onChange={e=>setArchiveQuery(e.target.value)} placeholder="Текст для пошуку..." className="flex-1 p-2 bg-slate-900 rounded border border-slate-700 outline-none focus:border-blue-500 transition" />
                            <div className="flex items-center gap-2 text-sm justify-between">
                                <label className="flex items-center gap-2 cursor-pointer"><input type="checkbox" checked={archiveFuzzy} onChange={e=>setArchiveFuzzy(e.target.checked)}/> Fuzzy</label>
                                {archiveFuzzy ? <input type="number" value={archiveThreshold} onChange={e=>setArchiveThreshold(Number(e.target.value))} className="w-16 p-1 bg-slate-900 rounded text-center border border-slate-700" title="Поріг %"/> : null}
                                <button onClick={search} className="px-6 py-2 bg-blue-600 rounded font-bold transition hover:bg-blue-500 shadow-md">Знайти</button>
                            </div>
                            <div className="hidden md:block border-l border-slate-600 h-8 mx-2"></div>
                            <div className="flex gap-2 w-full md:w-auto">
                                <button onClick={()=>setArchiveMode('table')} className={`flex-1 md:flex-none px-4 py-2 rounded text-sm font-bold transition ${archiveMode==='table'?'bg-slate-600':'bg-slate-900 hover:bg-slate-700'}`}>Таблиця</button>
                                <button onClick={()=>setArchiveMode('tree')} className={`flex-1 md:flex-none px-4 py-2 rounded text-sm font-bold transition ${archiveMode==='tree'?'bg-slate-600':'bg-slate-900 hover:bg-slate-700'}`}>Дерево</button>
                            </div>
                        </div>
                        
                        <div className="bg-slate-800 rounded border border-slate-700 p-2 md:p-4 shadow-xl min-h-[300px]">
                            {(Array.isArray(archiveRes)?archiveRes:[]).length === 0 ? <div className="text-center p-12 opacity-30 italic break-words">Введіть запит для пошуку в базі даних...</div> : null}
                            {archiveMode === 'table' ? (
                                <div className="space-y-2">
                                    {(Array.isArray(archiveRes)?archiveRes:[]).map((r,i) => (
                                        <div key={i} onDoubleClick={()=>setSelectedMsg(r)} onClick={()=>window.innerWidth<768&&setSelectedMsg(r)} className="p-3 bg-slate-900 rounded border-l-2 border-slate-600 hover:bg-slate-700 cursor-pointer transition shadow-sm break-words">
                                            <div className="flex justify-between text-[10px] md:text-xs opacity-50 mb-1 font-mono"><span>{r.source}</span><span>{r.time}</span></div>
                                            <p className="text-xs md:text-sm line-clamp-2 leading-relaxed">{r.text}</p>
                                        </div>
                                    ))}
                                </div>
                            ) : (
                                <div className="space-y-2 font-mono text-[10px] md:text-sm">
                                    {Object.entries(treeData).map(([src, years]) => (
                                        <div key={src} className="ml-1 md:ml-2 overflow-hidden">
                                            <div onClick={()=>toggleNode(src)} className="flex items-center gap-2 cursor-pointer font-bold py-1.5 hover:text-blue-400 transition">
                                                {expandedNodes[src] ? <ChevronDown size={14}/> : <ChevronRight size={14}/>} <span className="truncate">📢 {src}</span>
                                            </div>
                                            {expandedNodes[src] ? Object.entries(years).map(([yr, months]) => (
                                                <div key={yr} className="ml-4 md:ml-6 border-l border-slate-700 pl-2">
                                                    <div onClick={()=>toggleNode(src+yr)} className="flex items-center gap-2 cursor-pointer text-blue-300 py-1.5 hover:text-blue-200">
                                                        {expandedNodes[src+yr] ? <ChevronDown size={12}/> : <ChevronRight size={12}/>} 📅 {yr}
                                                    </div>
                                                    {expandedNodes[src+yr] ? Object.entries(months).map(([mo, msgs]) => (
                                                        <div key={mo} className="ml-4 md:ml-6 border-l border-slate-700 pl-2">
                                                            <div onClick={()=>toggleNode(src+yr+mo)} className="flex items-center gap-2 cursor-pointer text-green-400 py-1.5 hover:text-green-300">
                                                                {expandedNodes[src+yr+mo] ? <ChevronDown size={12}/> : <ChevronRight size={12}/>} 📂 {mo} ({(msgs||[]).length})
                                                            </div>
                                                            {expandedNodes[src+yr+mo] ? (Array.isArray(msgs)?msgs:[]).map((m, i) => (
                                                                <div key={i} onDoubleClick={()=>setSelectedMsg(m)} onClick={()=>window.innerWidth<768&&setSelectedMsg(m)} className="ml-4 md:ml-6 py-1 text-slate-300 hover:text-white cursor-pointer flex gap-2 transition-colors overflow-hidden">
                                                                    <span className="opacity-50 shrink-0 font-mono">[{m.time ? String(m.time).split(' ')[1] : ''}]</span> <span className="truncate break-words">{m.text}</span>
                                                                </div>
                                                            )) : null}
                                                        </div>
                                                    )) : null}
                                                </div>
                                            )) : null}
                                        </div>
                                    ))}
                                </div>
                            )}
                        </div>

                        {selectedMsg ? (
                            <div className="fixed inset-0 bg-black/80 flex items-center justify-center z-[100] p-2 md:p-6 transition-all animate-in fade-in">
                                <div className="bg-slate-900 border border-slate-700 rounded-lg max-w-2xl w-full max-h-[90vh] flex flex-col shadow-2xl overflow-hidden">
                                    <div className="p-3 md:p-4 border-b border-slate-700 flex justify-between items-center bg-slate-800 rounded-t-lg shadow-sm">
                                        <h3 className="font-bold text-sm md:text-base truncate break-words">{selectedMsg.source} <span className="text-[10px] md:text-xs font-mono opacity-50 ml-2">{selectedMsg.time}</span></h3>
                                        <button onClick={()=>setSelectedMsg(null)} className="text-red-400 hover:text-red-300 font-bold p-2 transition hover:rotate-90 duration-200">X</button>
                                    </div>
                                    <div className="p-4 md:p-6 overflow-y-auto flex-1 whitespace-pre-wrap text-xs md:text-sm leading-relaxed text-slate-200 scrollbar-thin break-all-words">
                                        {selectedMsg.text}
                                    </div>
                                    <div className="p-3 md:p-4 border-t border-slate-700 bg-slate-800 rounded-b-lg flex flex-wrap gap-2">
                                        <a href={selectedMsg.link} target="_blank" className="px-3 py-2 bg-slate-700 rounded flex gap-2 items-center text-xs md:text-sm hover:bg-slate-600 font-bold transition shadow-md"><Copy size={14}/> Лінк</a>
                                        <button onClick={()=>{navigator.clipboard.writeText(selectedMsg.text); alert('Скопійовано')}} className="px-3 py-2 bg-slate-700 rounded flex gap-2 items-center text-xs md:text-sm hover:bg-slate-600 font-bold transition shadow-md"><FileText size={14}/> Текст</button>
                                        <button onClick={()=>saveBookmark(selectedMsg)} className="px-3 py-2 bg-yellow-600 rounded flex gap-2 items-center text-xs md:text-sm font-bold hover:bg-yellow-500 ml-auto transition shadow-md"><Bookmark size={14}/> В закладки</button>
                                    </div>
                                </div>
                            </div>
                        ) : null}
                    </div>
                );
            };

            const renderAI = () => {
                const generate = async () => {
                    setAiResult('⏳ Генерація...');
                    try {
                        const r = await apiFetch('/api/ai/action', {method:'POST', body:JSON.stringify({text: aiInput, mode: 'query'})});
                        const d = await r.json(); setAiResult(d.result);
                    } catch(e) { setAiResult('❌ ' + e.message); }
                };
                return (
                    <div className="p-4 md:p-6 w-full h-full overflow-y-auto">
                        <div className="max-w-3xl mx-auto">
                            <h2 className="text-xl md:text-2xl font-bold mb-6"><Brain className="inline"/> AI Конструктор Запитів (Gemini)</h2>
                            <div className="bg-slate-800 p-4 md:p-6 rounded border border-slate-700 space-y-4 shadow-2xl">
                                <p className="text-sm opacity-70 leading-relaxed italic">Опишіть людською мовою те, що ви шукаєте. Система автоматично згенерує синтаксис для Live-пошуку.</p>
                                <textarea value={aiInput} onChange={e=>setAiInput(e.target.value)} rows="4" className="w-full p-3 bg-slate-900 rounded border border-slate-700 focus:border-purple-500 outline-none transition shadow-inner placeholder:opacity-30" placeholder="Приклад: Знайди повідомлення про переміщення ТЦК у Києві, виключи офіційні сторінки..."></textarea>
                                <button onClick={generate} className="w-full py-3 bg-purple-600 rounded font-bold transition hover:bg-purple-500 shadow-md shadow-purple-500/20 transform active:scale-[0.99]">Згенерувати запит</button>
                                {aiResult ? (
                                    <div className="mt-4 animate-in zoom-in-95 duration-200">
                                        <div className="bg-slate-900 p-4 rounded border border-slate-700 whitespace-pre-wrap font-mono text-sm text-green-400 shadow-inner break-words">{aiResult}</div>
                                        <button onClick={()=>{
                                            const match = aiResult.match(/`([^`]+)`/);
                                            const query = match ? match[1] : "помилка"; 
                                            setTasks(prev => [...(Array.isArray(prev)?prev:[]), {name: "AI Запит (" + (aiInput.substring(0,10)) + ")", query: query, active: true, target: 'all', smart: true}]);
                                            setTab('live');
                                            setSidebarOpen(false);
                                        }} className="mt-4 w-full py-3 bg-blue-600 rounded font-bold hover:bg-blue-500 transition shadow-lg flex justify-center items-center gap-2 shadow-blue-500/20">🚀 ПЕРЕНЕСТИ ТА ЗАПУСТИТИ В LIVE</button>
                                    </div>
                                ) : null}
                            </div>
                        </div>
                    </div>
                );
            };

            const renderLogs = () => (
                <div className="p-4 md:p-6 w-full flex flex-col h-[85vh]">
                    <h2 className="text-xl md:text-2xl font-bold mb-4 flex items-center gap-2"><Terminal/> Системні Логи</h2>
                    <div className="flex-1 bg-black p-4 rounded border border-slate-800 font-mono text-[10px] md:text-xs overflow-y-auto flex flex-col-reverse shadow-inner">
                        <div className="space-y-1">
                            {(Array.isArray(state.logs) ? state.logs : []).map((l,i)=>{
                                let c = "text-slate-400";
                                if(l.level==='ERROR' || l.level==='CRITICAL') c = "text-red-500 font-bold";
                                else if(l.level==='WARNING') c = "text-yellow-500";
                                else if(l.msg.includes('✅') || l.msg.includes('🚀')) c = "text-green-400";
                                return <div key={i} className={`${c} py-0.5 border-b border-white/5 break-words`}><span className="opacity-40 select-none">[{l.time}]</span> {l.msg}</div>
                            })}
                            {(Array.isArray(state.logs) ? state.logs : []).length === 0 ? <div className="text-slate-600 italic">Службові повідомлення відсутні...</div> : null}
                        </div>
                    </div>
                </div>
            );

            const TABS = [
                {id:'accounts', icon:Settings, label:'Акаунти'}, {id:'channels', icon:FolderOpen, label:'Канали'}, 
                {id:'live', icon:Activity, label:'Live-Пошук'}, {id:'results', icon:Target, label:'Результати'},
                {id:'graph', icon:Share2, label:'Граф Мереж'}, {id:'archive', icon:Database, label:'Архів'},
                {id:'ai', icon:Brain, label:'AI Тригери'}, {id:'logs', icon:Terminal, label:'Логи'}
            ];
            
            if (appUser && appUser.role === 'admin') {
                TABS.push({id:'admin', icon:Users, label:'Адміністрування'});
            }

            return (
                <div className="flex min-h-screen w-full relative">
                    {/* МОБІЛЬНЕ МЕНЮ (Header) */}
                    <div className="md:hidden fixed top-0 left-0 right-0 h-14 bg-slate-900 border-b border-slate-800 flex justify-between items-center px-4 z-[60] shadow-2xl">
                        <div className="font-bold text-lg text-blue-500 flex items-center gap-2"><ShieldAlert size={20}/> OSINTer</div>
                        <div className="flex items-center gap-3">
                            <button onClick={()=>setSoundEnabled(!soundEnabled)} className="p-2 text-slate-400">
                                {soundEnabled ? <Volume2 size={20}/> : <VolumeX size={20} className="opacity-40"/>}
                            </button>
                            <button onClick={()=>setSidebarOpen(true)} className="p-2 bg-slate-800 rounded shadow-md"><Menu /></button>
                        </div>
                    </div>

                    {/* OVERLAY FOR MOBILE SIDEBAR */}
                    {sidebarOpen ? <div className="fixed inset-0 bg-black/70 z-[70] md:hidden backdrop-blur-sm transition-all" onClick={()=>setSidebarOpen(false)}></div> : null}

                    {/* SIDEBAR (Desktop & Mobile Drawer) */}
                    <div className={`fixed top-0 bottom-0 left-0 w-64 bg-slate-900 border-r border-slate-800 p-4 flex flex-col gap-1 overflow-y-auto z-[80] transition-transform duration-300 ease-in-out ${sidebarOpen ? 'translate-x-0' : '-translate-x-full'} md:translate-x-0 shadow-2xl`}>
                        <div className="flex justify-between items-center mb-8 px-2 mt-2 md:mt-0">
                            <div className="font-bold text-xl text-blue-500 flex items-center gap-2 tracking-tighter"><ShieldAlert size={26}/> OSINTer Web</div>
                            <button onClick={()=>setSidebarOpen(false)} className="md:hidden text-slate-400 hover:text-white p-1 bg-slate-800 rounded"><X size={20}/></button>
                        </div>
                        <div className="space-y-0.5">
                            {TABS.map(t => (
                                <button key={t.id} onClick={()=>{setTab(t.id); setSidebarOpen(false);}} className={`tab-btn group ${tab===t.id?'tab-active':''}`}>
                                    <t.icon size={18} className={`transition-transform duration-200 group-hover:scale-110 ${tab===t.id?(t.id==='admin'?'text-purple-400':'text-blue-400'):''}`}/> 
                                    <span className="flex-1">{t.label}</span>
                                    {t.id === 'results' && (Array.isArray(results)?results:[]).length > 0 ? <span className="bg-blue-600 text-white text-[10px] px-1.5 py-0.5 rounded-full font-bold animate-pulse">{(Array.isArray(results)?results:[]).length}</span> : null}
                                </button>
                            ))}
                        </div>
                        <div className="mt-auto pt-6 border-t border-slate-800/50">
                            <div className="flex justify-between items-center bg-slate-950/40 p-3 rounded-xl border border-white/5">
                                <div className="text-[10px] flex flex-col gap-1 font-mono">
                                    <div className="flex items-center gap-2 text-blue-400 font-bold truncate max-w-[100px]" title={appUser ? appUser.username : ''}>
                                        <UserIcon size={12}/> {appUser ? appUser.username : 'User'}
                                    </div>
                                    <div className="opacity-60 uppercase text-green-500">Доступ дозволено</div>
                                </div>
                                <button onClick={()=>{
                                    window.localStorage.removeItem('osinter_app_token');
                                    setAppToken(''); 
                                    setAppUser(null);
                                }} className="text-red-400 hover:text-red-300 transition p-2 bg-slate-800 rounded-lg hover:bg-slate-700" title="Вийти">
                                    <LogIn size={16} className="rotate-180"/>
                                </button>
                            </div>
                        </div>
                    </div>

                    {/* MAIN CONTENT AREA */}
                    <main className="flex-1 bg-slate-950 min-h-screen md:ml-64 pt-14 md:pt-0 w-full transition-all flex flex-col overflow-x-hidden">
                        <div className="flex-1 relative w-full overflow-x-hidden">
                            {tab === 'accounts' ? renderAccounts() : null}
                            {tab === 'channels' ? renderChannels() : null}
                            {tab === 'live' ? renderLiveSearch() : null}
                            {tab === 'results' ? renderResults() : null}
                            {tab === 'archive' ? renderArchive() : null}
                            {tab === 'ai' ? renderAI() : null}
                            {tab === 'admin' && appUser && appUser.role === 'admin' ? renderAdmin() : null}
                            {tab === 'graph' ? (
                                <div className="p-4 md:p-6 w-full flex flex-col h-[calc(100vh-60px)] md:h-[calc(100vh-20px)] min-h-[500px]">
                                    <div className="flex flex-col lg:flex-row justify-between items-start lg:items-center mb-4 shrink-0 gap-4">
                                        <div className="flex flex-col">
                                            <h2 className="text-xl md:text-2xl font-bold flex items-center gap-2"><Share2 className="text-blue-400"/> Гео-Граф Мереж</h2>
                                            {graphModeStatus && <span className="text-xs opacity-60 mt-1">Режим: {graphModeStatus === 'shared' ? 'Спільний (Глобальний)' : 'Індивідуальний'}</span>}
                                        </div>
                                        
                                        <div className="flex items-center gap-2 w-full lg:w-auto bg-slate-800 p-1.5 rounded-lg border border-slate-700">
                                            <select value={graphPeriod} onChange={e=>setGraphPeriod(e.target.value)} disabled={graphLoading || (graphModeStatus === 'shared' && appUser?.role !== 'admin')} className="bg-slate-900 border border-slate-700 text-sm p-2 rounded outline-none flex-1 lg:flex-none cursor-pointer disabled:opacity-50 disabled:cursor-not-allowed">
                                                <option value="24h">Останні 24 години</option>
                                                <option value="7d">Останні 7 днів</option>
                                                <option value="30d">Останні 30 днів</option>
                                            </select>
                                            <button onClick={rebuildGraph} disabled={graphLoading || (graphModeStatus === 'shared' && appUser?.role !== 'admin')} className={`px-4 py-2 bg-blue-600 hover:bg-blue-500 rounded flex items-center justify-center gap-2 text-sm font-bold transition shadow-md ${graphLoading || (graphModeStatus === 'shared' && appUser?.role !== 'admin') ? 'opacity-50 cursor-not-allowed' : ''}`}>
                                                {graphLoading ? <Loader2 size={16} className="animate-spin"/> : <RefreshCw size={16}/>}
                                                {graphLoading ? 'Аналіз ШІ...' : 'Перебудувати'}
                                            </button>
                                        </div>
                                    </div>
                                    
                                    <div className="flex-1 relative flex bg-slate-900 rounded-2xl border border-white/5 shadow-2xl overflow-hidden flex-col">
                                        
                                        {/* Панель тематики від ШІ */}
                                        <div className="bg-slate-900/90 backdrop-blur border-b border-slate-700 p-3 shrink-0 z-10 flex items-start gap-3">
                                            <Brain className="text-purple-400 mt-0.5 shrink-0" size={18}/>
                                            <div>
                                                <div className="text-[10px] text-slate-400 font-bold uppercase tracking-wider mb-1">ШІ-аналіз тематики мережі</div>
                                                <div className="text-sm font-mono text-blue-300 leading-snug">{graphSummary || "Дані про тематику відсутні."}</div>
                                            </div>
                                        </div>

                                        <div className="flex-1 relative w-full h-full">
                                            {graphLoading && (
                                                <div className="absolute inset-0 z-50 bg-slate-900/80 backdrop-blur-sm flex flex-col items-center justify-center">
                                                    <div className="loader mb-4 border-t-blue-500 border-b-blue-500"></div>
                                                    <div className="text-blue-400 font-mono font-bold animate-pulse text-center leading-relaxed">
                                                        Відправка даних до Gemini...<br/>
                                                        Генерація тематики...<br/>
                                                        Побудова фізики зв'язків...
                                                    </div>
                                                </div>
                                            )}
                                            <div ref={cyRef} id="cy" className="absolute inset-0 w-full h-full z-0"></div>
                                            
                                            {/* Панель інформації про обраний вузол */}
                                            {graphSelectedNode && (
                                                <div className="absolute top-4 right-4 bg-slate-800/95 backdrop-blur border border-slate-700 p-4 rounded-xl shadow-2xl max-w-[250px] animate-in fade-in slide-in-from-right-4 z-10">
                                                    <div className="flex justify-between items-start mb-2">
                                                        <h3 className="font-bold text-blue-400 break-words pr-4 leading-tight">{graphSelectedNode.id}</h3>
                                                        <button onClick={()=>setGraphSelectedNode(null)} className="text-slate-500 hover:text-white shrink-0"><X size={16}/></button>
                                                    </div>
                                                    <div className="text-sm space-y-2">
                                                        <div className="flex justify-between border-b border-slate-700 pb-1">
                                                            <span className="opacity-60">Регіон:</span>
                                                            <span className={`font-bold ${graphSelectedNode.region==='UA'?'text-blue-400':graphSelectedNode.region==='RU'?'text-red-400':'text-slate-400'}`}>{graphSelectedNode.region}</span>
                                                        </div>
                                                        <div className="flex justify-between">
                                                            <span className="opacity-60">Зв'язків:</span>
                                                            <span className="font-mono font-bold text-yellow-400">{graphSelectedNode.degree}</span>
                                                        </div>
                                                    </div>
                                                </div>
                                            )}
                                        </div>
                                    </div>
                                    <div className="mt-4 p-3 bg-slate-800/30 rounded-xl border border-white/5 text-[10px] md:text-xs text-slate-400 flex flex-wrap gap-4 shrink-0">
                                        <div className="flex items-center gap-2"><div className="w-4 h-4 bg-blue-500 border-2 border-yellow-400 rounded-sm"></div> Проукраїнські канали (UA)</div>
                                        <div className="flex items-center gap-2"><div className="w-4 h-4 bg-red-500 border-2 border-white rounded-sm"></div> Ворожі канали (RU)</div>
                                        <div className="flex items-center gap-2"><div className="w-3 h-3 bg-slate-600 rounded-full"></div> Невідомо / Репостер</div>
                                        <div className="ml-auto italic opacity-50 flex items-center gap-1 text-right">
                                            Граф рендериться миттєво зі збереженої позиції. Натисніть "Перебудувати", щоб оновити дані.
                                        </div>
                                    </div>
                                </div>
                            ) : null}
                            {tab === 'logs' ? renderLogs() : null}
                        </div>
                        
                        {/* Footer (Desktop only) */}
                        <footer className="hidden md:flex h-8 bg-slate-900/50 border-t border-white/5 items-center px-6 justify-between text-[10px] text-slate-500 font-mono shrink-0 w-full">
                            <div>OSINTer Framework V2.1 | Stable Core Build</div>
                            <div className="flex gap-4">
                                <span className="text-blue-500/50">DB Mode: WAL/FTS5</span>
                                <span>Memory Cache: {(Array.isArray(results)?results:[]).length} msgs</span>
                            </div>
                        </footer>
                    </main>
                </div>
            );
        }
        createRoot(document.getElementById('root')).render(<App />);
    </script>
</body>
</html>
"""

@app.get("/")
async def root(): return HTMLResponse(content=REACT_HTML, status_code=200)

if __name__ == "__main__":
    import uvicorn
    module_name = os.path.splitext(os.path.basename(__file__))[0]
    uvicorn.run(f"{module_name}:app", host="0.0.0.0", port=8000, reload=True)
