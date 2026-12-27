#!/usr/bin/env python3
"""
Telegram-бот «КОРАН»
 - /start: приветствие + Бисмиллях (арабский)
 - Выбрать суру: список по 5 кнопок, «Назад / Далее»
 - Поиск суры: по номеру (1-114) или названию латиницей
 - PDF суры (арабский + английская транскрипция) с прогрессом в % и временем
 - Каждые 30 минут: дуа или аят (арабский, транскрипция, перевод)

Запуск:  BOT_TOKEN=... python bot.py
"""
import asyncio
import datetime as dt
import hashlib
import hmac
import json
import logging
import os
import random
import re
import threading
import time
import urllib.request
import uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qsl, quote
from zoneinfo import ZoneInfo

from fpdf import FPDF
from fpdf.enums import XPos, YPos
from telegram import InlineKeyboardButton as Btn
from telegram import (InlineKeyboardMarkup, KeyboardButton, MenuButtonWebApp,
                      ReplyKeyboardMarkup, Update, WebAppInfo)
from telegram.error import BadRequest, Forbidden, TelegramError
from telegram.ext import (Application, CallbackQueryHandler, CommandHandler,
                          ContextTypes, MessageHandler, filters)

logging.basicConfig(format="%(asctime)s %(levelname)s %(message)s", level=logging.INFO)
log = logging.getLogger("quran-bot")

BASE = Path(__file__).resolve().parent
# Папка данных. Если диск сервера временный, укажите путь к постоянному тому в DATA_DIR.
DATA_DIR = Path(os.environ["DATA_DIR"]) if os.environ.get("DATA_DIR") else BASE / "data"
FONT_DIR = BASE / "fonts"
PDF_DIR = BASE / "pdf_cache"
SUBS_FILE = DATA_DIR / "subscribers.json"
EXTRA_FILE = DATA_DIR / "extra_duas.json"
REGION_FILE = DATA_DIR / "regions.json"
USERS_FILE = DATA_DIR / "users.json"

API = "https://api.alquran.cloud/v1"
# Адрес мини-приложения: домен проекта на bothost (бот сам отдаёт index.html).
# Можно переопределить переменной окружения MINIAPP_URL.
MINIAPP_URL = os.environ.get("MINIAPP_URL", "https://syrprzi.site")
# арабский текст (Усмани), английская транскрипция, русский перевод (Кулиев)
EDITIONS = {"ar": "quran-uthmani", "tr": "en.transliteration", "ru": "ru.kuliev"}

FONT_URLS = {
    "amiri": "https://github.com/google/fonts/raw/main/ofl/amiri/Amiri-Regular.ttf",
    "amiri_b": "https://github.com/google/fonts/raw/main/ofl/amiri/Amiri-Bold.ttf",
    "amiri_q": "https://github.com/google/fonts/raw/main/ofl/amiriquran/AmiriQuran-Regular.ttf",
}

PER_PAGE = 5
BROADCAST_SECONDS = 30 * 60
BISMILLAH_AR = "بِسْمِ ٱللَّهِ ٱلرَّحْمَٰنِ ٱلرَّحِيمِ"

WELCOME = (
    "🕌 Добро пожаловать в КОРАН\n\n"
    "Во имя Аллаха, Милостивого, Милосердного, мы начинаем.\n\n"
    f"{BISMILLAH_AR}\n\n"
    "Каждые 30 минут я буду присылать дуа или аят: арабский текст, "
    "чтение и перевод. Остановить: /stop\n\n"
    "🕌 Нажмите «Регион», чтобы получать время намаза с дуа."
)

# Дуа из Корана: (сура, аят_от, аят_до). Тексты берутся из базы, не набираются вручную.
DUA_REFS = [
    (1, 6, 7), (2, 127, 128), (2, 201, 201), (2, 250, 250), (2, 286, 286),
    (3, 8, 8), (3, 16, 16), (3, 26, 27), (3, 38, 38), (3, 53, 53), (3, 147, 147),
    (3, 191, 194), (5, 114, 114), (7, 23, 23), (7, 89, 89), (7, 126, 126),
    (7, 151, 151), (9, 129, 129), (10, 85, 86), (11, 47, 47), (12, 101, 101),
    (14, 40, 41), (17, 24, 24), (17, 80, 80), (18, 10, 10), (20, 25, 28),
    (20, 114, 114), (21, 83, 83), (21, 87, 87), (21, 89, 89), (23, 97, 98),
    (23, 118, 118), (25, 65, 66), (25, 74, 74), (26, 83, 85), (27, 19, 19),
    (28, 16, 16), (28, 24, 24), (29, 30, 30), (37, 100, 100), (40, 7, 9),
    (46, 15, 15), (54, 10, 10), (59, 10, 10), (60, 4, 5), (66, 8, 8),
    (71, 28, 28), (113, 1, 5), (114, 1, 6),
]

# Чтецы (аудио берётся с mp3quran.net). match: список вариантов, в каждом
# все подстроки должны входить в арабское имя чтеца (пробелы не учитываются).
RECITERS = [
    {"key": "dosari", "label": "Ясир ад-Досари", "match": [["الدوسري"]]},
    {"key": "malik", "label": "Абдуллах аль-Малик",
     "match": [["عبدالله", "الملك"], ["عبدالله", "ملك"]]},
]
REC_API_URL = "https://www.mp3quran.net/api/v3/reciters?language=ar"
_REC_LOCK = threading.Lock()
_REC_DATA: list | None = None

# ----------------------------------------------------------------- данные
META: list[dict] = []
AR: dict[int, list[str]] = {}
TR: dict[int, list[str]] = {}
RU: dict[int, list[str]] = {}
EXTRA: list[dict] = []
AYAH_POOL: list[tuple[int, int]] = []

_MARKS = re.compile(r"[\u0640\u064B-\u065F\u0670\u06D6-\u06ED]")


def http_get(url: str, timeout: int = 180) -> bytes:
    req = urllib.request.Request(url, headers={"User-Agent": "quran-bot/1.0"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()


def _strip_bismillah(sura: int, ar: list[str], tr: list[str]) -> None:
    """В некоторых источниках бисмиллях приклеен к 1-му аяту суры. Убираем."""
    if sura in (1, 9):
        return
    w = ar[0].split()
    if len(w) > 4 and _MARKS.sub("", w[0]) == "بسم":
        ar[0] = " ".join(w[4:])
    w = tr[0].split()
    if len(w) > 4 and w[0].lower().startswith("bismi"):
        tr[0] = " ".join(w[4:])


def load_data() -> None:
    global META, AR, TR, RU, EXTRA, AYAH_POOL
    DATA_DIR.mkdir(exist_ok=True)
    cache = DATA_DIR / "quran_data.json"
    if not cache.exists():
        log.info("Скачиваю данные Корана (один раз)...")
        out = {"meta": [], "ar": {}, "tr": {}, "ru": {}}
        for key, edition in EDITIONS.items():
            payload = json.loads(http_get(f"{API}/quran/{edition}"))
            for s in payload["data"]["surahs"]:
                n = s["number"]
                out[key][str(n)] = [a["text"].strip() for a in s["ayahs"]]
                if key == "ar":
                    out["meta"].append({
                        "n": n, "ar": s["name"], "en": s["englishName"],
                        "tn": s["englishNameTranslation"],
                        "type": s["revelationType"], "count": len(s["ayahs"]),
                    })
        if len(out["meta"]) != 114:
            raise RuntimeError("Получено не 114 сур, проверьте доступ к api.alquran.cloud")
        cache.write_text(json.dumps(out, ensure_ascii=False), encoding="utf-8")

    data = json.loads(cache.read_text(encoding="utf-8"))
    META = sorted(data["meta"], key=lambda m: m["n"])
    AR = {int(k): v for k, v in data["ar"].items()}
    TR = {int(k): v for k, v in data["tr"].items()}
    RU = {int(k): v for k, v in data["ru"].items()}
    for n in AR:
        _strip_bismillah(n, AR[n], TR[n])

    AYAH_POOL = [
        (s, a) for s in AR for a in range(1, len(AR[s]) + 1)
        if len(AR[s][a - 1]) + len(TR[s][a - 1]) + len(RU[s][a - 1]) < 2800
    ]
    if EXTRA_FILE.exists():
        try:
            EXTRA = json.loads(EXTRA_FILE.read_text(encoding="utf-8"))
        except Exception:
            log.exception("extra_duas.json не читается")
    log.info("Данные загружены: %d сур, %d аятов в пуле, %d своих дуа",
             len(META), len(AYAH_POOL), len(EXTRA))


def ensure_fonts() -> dict[str, Path]:
    FONT_DIR.mkdir(exist_ok=True)
    paths = {}
    for key, url in FONT_URLS.items():
        p = FONT_DIR / url.rsplit("/", 1)[1]
        if not p.exists():
            try:
                log.info("Скачиваю шрифт %s", p.name)
                p.write_bytes(http_get(url))
            except Exception:
                log.warning("Не удалось скачать %s", p.name)
        paths[key] = p
    if not paths["amiri"].exists() or not paths["amiri_b"].exists():
        raise SystemExit("Положите Amiri-Regular.ttf и Amiri-Bold.ttf в папку fonts/")
    if not paths["amiri_q"].exists():
        paths["amiri_q"] = paths["amiri"]
    return paths


FONTS: dict[str, Path] = {}

# ----------------------------------------------------------------- PDF
CREAM, GOLD, GREEN = (253, 250, 242), (176, 141, 60), (24, 84, 64)
GOLD_LIGHT, INK, TRC, LINE = (240, 217, 150), (25, 25, 25), (55, 95, 80), (222, 212, 185)


class QuranPDF(FPDF):
    def __init__(self, title: str):
        super().__init__(format="A4")
        self.doc_title = title
        self.set_margins(22, 22, 22)
        self.set_auto_page_break(True, margin=22)
        self.add_font("Amiri", "", str(FONTS["amiri"]))
        self.add_font("Amiri", "B", str(FONTS["amiri_b"]))
        self.add_font("AmiriQ", "", str(FONTS["amiri_q"]))
        self.set_text_shaping(True)  # корректная арабская графика (HarfBuzz)

    def header(self):
        self.set_fill_color(*CREAM)
        self.rect(0, 0, 210, 297, style="F")
        self.set_draw_color(*GOLD)
        self.set_line_width(1.0)
        self.rect(8, 8, 194, 281)
        self.set_draw_color(*GREEN)
        self.set_line_width(0.3)
        self.rect(10.5, 10.5, 189, 276)
        self.set_fill_color(*GOLD)
        for cx, cy in ((8, 8), (202, 8), (8, 289), (202, 289)):
            self.polygon([(cx, cy - 3.5), (cx + 3.5, cy), (cx, cy + 3.5), (cx - 3.5, cy)], style="F")
        if self.page_no() > 1:
            self.set_font("Amiri", "", 9)
            self.set_text_color(*GOLD)
            self.set_xy(22, 13.5)
            self.cell(166, 5, self.doc_title, align="C")
        self.set_xy(self.l_margin, self.t_margin)

    def footer(self):
        self.set_y(-17)
        self.set_font("Amiri", "", 9)
        self.set_text_color(*GOLD)
        self.cell(0, 6, f"—  {self.page_no()}  —", align="C")


def pdf_path(n: int) -> Path:
    return PDF_DIR / f"surah_{n:03d}.pdf"


def pdf_filename(n: int) -> str:
    return f"Surah_{n:03d}_{re.sub(r'[^A-Za-z0-9]+', '_', META[n - 1]['en']).strip('_')}.pdf"


def build_pdf(n: int, progress) -> Path:
    """Собирает PDF суры n. progress(pct) вызывается из рабочего потока."""
    PDF_DIR.mkdir(exist_ok=True)
    out = pdf_path(n)
    if out.exists():
        progress(100)
        return out

    m = META[n - 1]
    ar_list, tr_list = AR[n], TR[n]
    total = len(ar_list)
    progress(3)

    pdf = QuranPDF(f"Surah {n} · {m['en']}")
    pdf.add_page()

    # --- баннер с названием суры
    pdf.set_fill_color(*GREEN)
    pdf.set_draw_color(*GOLD)
    pdf.set_line_width(0.8)
    pdf.rect(22, 24, 166, 46, style="DF", round_corners=True, corner_radius=5)
    pdf.set_text_color(*GOLD_LIGHT)
    pdf.set_font("AmiriQ", "", 34)
    pdf.set_xy(22, 27)
    pdf.cell(166, 20, m["ar"], align="C")
    pdf.set_font("Amiri", "B", 15)
    pdf.set_text_color(255, 255, 255)
    pdf.set_xy(22, 50)
    pdf.cell(166, 8, f"{m['en']}  ·  {m['tn']}", align="C")
    pdf.set_font("Amiri", "", 10)
    pdf.set_text_color(*GOLD_LIGHT)
    pdf.set_xy(22, 59)
    pdf.cell(166, 6, f"Surah {n}  ·  {m['type']}  ·  {total} ayahs", align="C")

    pdf.set_y(78)
    if n not in (1, 9):
        pdf.set_text_color(*INK)
        pdf.set_font("AmiriQ", "", 24)
        pdf.cell(0, 16, BISMILLAH_AR, align="C", new_x=XPos.LMARGIN, new_y=YPos.NEXT)
    y = pdf.get_y() + 3
    pdf.set_draw_color(*GOLD)
    pdf.set_line_width(0.4)
    pdf.line(40, y, 101, y)
    pdf.line(109, y, 170, y)
    pdf.set_fill_color(*GOLD)
    pdf.polygon([(105, y - 2.2), (107.2, y), (105, y + 2.2), (102.8, y)], style="F")
    pdf.set_y(y + 8)

    # --- аяты
    text_x, text_w = 35, 210 - 22 - 35
    for i, (ar, tr) in enumerate(zip(ar_list, tr_list), start=1):
        if pdf.get_y() > 297 - 22 - 55:
            pdf.add_page()
        y0 = pdf.get_y()
        pdf.set_draw_color(*GOLD)
        pdf.set_fill_color(*CREAM)
        pdf.set_line_width(0.5)
        pdf.ellipse(22, y0 + 2, 9, 9, style="DF")
        pdf.set_font("Amiri", "B", 8)
        pdf.set_text_color(*GREEN)
        pdf.set_xy(22, y0 + 2)
        pdf.cell(9, 9, str(i), align="C")

        pdf.set_font("AmiriQ", "", 21)
        pdf.set_text_color(*INK)
        pdf.set_x(text_x)
        pdf.multi_cell(text_w, 12, ar, align="R", new_x=XPos.LMARGIN, new_y=YPos.NEXT)

        pdf.set_font("Amiri", "", 10.5)
        pdf.set_text_color(*TRC)
        pdf.set_x(text_x)
        pdf.multi_cell(text_w, 5.6, tr, align="L", new_x=XPos.LMARGIN, new_y=YPos.NEXT)

        pdf.ln(2)
        pdf.set_draw_color(*LINE)
        pdf.set_line_width(0.2)
        yy = pdf.get_y()
        pdf.line(text_x, yy, 188, yy)
        pdf.ln(4)
        progress(5 + int(90 * i / total))

    progress(97)
    tmp = out.with_suffix(".tmp")
    pdf.output(str(tmp))
    os.replace(tmp, out)
    progress(100)
    return out


# ----------------------------------------------------------------- подписчики
SUBS: set[int] = set()


def load_subs() -> None:
    if SUBS_FILE.exists():
        try:
            SUBS.update(json.loads(SUBS_FILE.read_text()))
        except Exception:
            log.exception("subscribers.json не читается")


def save_subs() -> None:
    DATA_DIR.mkdir(exist_ok=True)
    SUBS_FILE.write_text(json.dumps(sorted(SUBS)))


# ----------------------------------------------------------------- дуа / аяты
def _range_text(s: int, a1: int, a2: int) -> tuple[str, str, str]:
    sl = slice(a1 - 1, a2)
    return " ".join(AR[s][sl]), " ".join(TR[s][sl]), " ".join(RU[s][sl])


def _format(header: str, place: str, ar: str, tr: str, ru: str) -> str:
    return (f"{header}\n{place}\n\n{ar}\n\n🔤 Чтение:\n{tr}\n\n🇷🇺 Перевод:\n{ru}")[:4000]


def random_message() -> str:
    kinds, weights = ["dua", "ayah"], [5, 4]
    if EXTRA:
        kinds.append("extra")
        weights.append(1)
    kind = random.choices(kinds, weights)[0]
    if kind == "extra":
        d = random.choice(EXTRA)
        return _format(f"🤲 {d.get('title', 'Дуа')}", d.get("source", ""),
                       d.get("ar", ""), d.get("tr", ""), d.get("ru", ""))
    if kind == "dua":
        s, a1, a2 = random.choice(DUA_REFS)
        header = "🤲 Дуа из Корана"
    else:
        s, a1 = random.choice(AYAH_POOL)
        a2 = a1
        header = "📖 Аят Корана"
    ref = f"{s}:{a1}" if a1 == a2 else f"{s}:{a1}-{a2}"
    ar, tr, ru = _range_text(s, a1, a2)
    return _format(header, f"📍 Сура {META[s - 1]['en']} ({ref})", ar, tr, ru)


async def broadcast(context: ContextTypes.DEFAULT_TYPE) -> None:
    if not SUBS:
        return
    text = random_message()
    for chat_id in list(SUBS):
        try:
            await context.bot.send_message(chat_id, text)
        except Forbidden:
            SUBS.discard(chat_id)
            save_subs()
        except TelegramError as e:
            log.warning("send to %s failed: %s", chat_id, e)
        await asyncio.sleep(0.05)


# ----------------------------------------------------------------- клавиатуры
BTN_LIST = "📖 Выбрать суру"
BTN_SEARCH = "🔎 Поиск суры"
BTN_CHECK = "🎙 Проверить себя"
BTN_REGION = "🕌 Регион / время намаза"
CHECK_TEXT = ("🎙 Проверьте себя в правильном чтении сур\n\n"
              "Нажмите «Проверить», выберите суру и читайте вслух: аяты проявятся на "
              "странице, ошибки подсветятся, а в конце вы увидите процент и совет.")


def bottom_markup() -> ReplyKeyboardMarkup:
    """Кнопки, закреплённые внизу экрана."""
    return ReplyKeyboardMarkup(
        [[KeyboardButton(BTN_LIST), KeyboardButton(BTN_SEARCH)],
         [KeyboardButton(BTN_CHECK, web_app=WebAppInfo(url=MINIAPP_URL))],
         [KeyboardButton(BTN_REGION)]],
        resize_keyboard=True, is_persistent=True,
        input_field_placeholder="Номер суры или название")


def check_markup() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([[Btn("✅ Проверить", web_app=WebAppInfo(url=MINIAPP_URL))],
                                 [Btn("🏠 Меню", callback_data="menu")]])


def main_markup() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [Btn("📖 Выбрать суру", callback_data="list:0"),
         Btn("🔎 Поиск суры", callback_data="search")],
        [Btn("🎙 Проверить себя", callback_data="check")],
        [Btn("🕌 Регион / время намаза", callback_data="reg")]])


def menu_only() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([[Btn("🏠 Меню", callback_data="menu")]])


def after_pdf_markup() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([[Btn("📖 Выбрать суру", callback_data="list:0"),
                                  Btn("🔎 Поиск", callback_data="search")],
                                 [Btn("🏠 Меню", callback_data="menu")]])


def list_markup(page: int) -> InlineKeyboardMarkup:
    pages = (len(META) + PER_PAGE - 1) // PER_PAGE
    rows = [[Btn(f"{m['n']}. {m['en']} — {m['count']}", callback_data=f"card:{m['n']}")]
            for m in META[page * PER_PAGE:(page + 1) * PER_PAGE]]
    nav = []
    if page > 0:
        nav.append(Btn("◀️ Назад", callback_data=f"list:{page - 1}"))
    nav.append(Btn(f"{page + 1}/{pages}", callback_data="noop"))
    if page < pages - 1:
        nav.append(Btn("Далее ▶️", callback_data=f"list:{page + 1}"))
    rows.append(nav)
    rows.append([Btn("🏠 Меню", callback_data="menu")])
    return InlineKeyboardMarkup(rows)


def card_text(n: int) -> str:
    m = META[n - 1]
    kind = "Мекканская" if m["type"] == "Meccan" else "Мединская"
    return (f"📖 Сура {n}: {m['en']}\n{m['ar']}\n«{m['tn']}»\n"
            f"{kind} · аятов: {m['count']}")


def card_markup(n: int) -> InlineKeyboardMarkup:
    rows = [[Btn("📄 Скачать PDF", callback_data=f"pdf:{n}")]]
    rows += [[Btn(f"🎧 {r['label']}", callback_data=f"aud:{r['key']}:{n}")] for r in RECITERS]
    rows.append([Btn("📖 Список сур", callback_data="list:0"), Btn("🏠 Меню", callback_data="menu")])
    return InlineKeyboardMarkup(rows)


async def show(q, text: str, markup: InlineKeyboardMarkup) -> None:
    """Редактирует сообщение; если оно с файлом (редактировать нельзя), шлёт новое."""
    try:
        await q.message.edit_text(text, reply_markup=markup)
    except BadRequest:
        await q.message.reply_text(text, reply_markup=markup)


# ----------------------------------------------------------------- обработчики
async def cmd_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    register_tg_user(update.effective_user)
    set_morning(update.effective_user.id, False)
    SUBS.add(update.effective_chat.id)
    save_subs()
    await update.message.reply_text(WELCOME, reply_markup=main_markup())
    await update.message.reply_text("👇 Кнопки меню всегда внизу, под рукой.",
                                    reply_markup=bottom_markup())


async def cmd_stop(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    SUBS.discard(update.effective_chat.id)
    save_subs()
    set_morning(update.effective_user.id, True)
    await update.message.reply_text("Рассылка остановлена. Чтобы включить снова: /start")


async def cmd_dua(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    await update.message.reply_text(random_message())


def fmt_time(sec: float) -> str:
    m, s = divmod(int(sec), 60)
    return f"{m:02d}:{s:02d}"


def progress_text(name: str, pct: int, started: float) -> str:
    filled = pct // 10
    return (f"⏳ Готовлю PDF: {name}\n\n{'█' * filled}{'░' * (10 - filled)} {pct}%\n"
            f"⏱ Прошло: {fmt_time(time.monotonic() - started)} (мин:сек)")


PDF_SEM = asyncio.Semaphore(2)  # не больше 2 сборок одновременно


async def make_pdf(q, ctx: ContextTypes.DEFAULT_TYPE, n: int) -> None:
    m = META[n - 1]
    chat_id = q.message.chat_id
    started = time.monotonic()
    state = {"pct": 0}
    msg = await ctx.bot.send_message(chat_id, progress_text(m["en"], 0, started))

    async def runner() -> Path:
        async with PDF_SEM:
            return await asyncio.to_thread(build_pdf, n, lambda p: state.update(pct=p))

    task = asyncio.create_task(runner())
    last = ""
    while not task.done():
        await asyncio.wait({task}, timeout=1.5)
        text = progress_text(m["en"], min(state["pct"], 99), started)
        if text != last and not task.done():
            try:
                await msg.edit_text(text)
                last = text
            except TelegramError:
                pass
    try:
        path = task.result()
    except Exception as e:
        log.exception("PDF error")
        await msg.edit_text(f"❌ Не удалось собрать PDF: {e}")
        return

    await msg.edit_text(f"✅ Готово! {m['en']} — 100%\n⏱ Время: {fmt_time(time.monotonic() - started)}")
    with open(path, "rb") as f:
        await ctx.bot.send_document(
            chat_id, document=f, filename=pdf_filename(n),
            caption=f"📖 Сура {n}: {m['en']}\n{m['ar']}\nАрабский текст + английская транскрипция",
            reply_markup=after_pdf_markup())


# ----------------------------------------------------------------- намаз
PRAYERS = [("Fajr", "Фаджр"), ("Dhuhr", "Зухр"), ("Asr", "Аср"),
           ("Maghrib", "Магриб"), ("Isha", "Иша")]

# (название по-русски, название для API[, мазхаб аср: 1 ханафитский, 0 остальные])
COUNTRIES = {
    "tj": {"name": "🇹🇯 Таджикистан", "country": "Tajikistan", "method": 3, "school": 1,
           "cities": [("Душанбе", "Dushanbe"), ("Худжанд", "Khujand"), ("Бохтар", "Bokhtar"),
                      ("Куляб", "Kulob"), ("Истаравшан", "Istaravshan"),
                      ("Пенджикент", "Panjakent"), ("Хорог", "Khorog"),
                      ("Турсунзода", "Tursunzoda")]},
    "uz": {"name": "🇺🇿 Узбекистан", "country": "Uzbekistan", "method": 3, "school": 1,
           "cities": [("Ташкент", "Tashkent"), ("Самарканд", "Samarkand"), ("Бухара", "Bukhara"),
                      ("Андижан", "Andijan"), ("Наманган", "Namangan"), ("Фергана", "Fergana"),
                      ("Коканд", "Kokand"), ("Нукус", "Nukus"), ("Карши", "Karshi"),
                      ("Термез", "Termez"), ("Ургенч", "Urgench"), ("Навои", "Navoiy")]},
    "ru": {"name": "🇷🇺 Россия", "country": "Russia", "method": 14, "school": 1,
           "cities": [("Москва", "Moscow"), ("Санкт-Петербург", "Saint Petersburg"),
                      ("Казань", "Kazan"), ("Уфа", "Ufa"), ("Нижний Новгород", "Nizhny Novgorod"),
                      ("Екатеринбург", "Yekaterinburg"), ("Новосибирск", "Novosibirsk"),
                      ("Самара", "Samara"), ("Челябинск", "Chelyabinsk"), ("Пермь", "Perm"),
                      ("Омск", "Omsk"), ("Тюмень", "Tyumen"), ("Краснодар", "Krasnodar"),
                      ("Набережные Челны", "Naberezhnye Chelny"),
                      ("Махачкала", "Makhachkala", 0), ("Грозный", "Grozny", 0)]},
}

USER_REG: dict[int, dict] = {}
_TIMES: dict[tuple, dict] = {}
_FAILED: dict[tuple, float] = {}
_SENT: set[tuple] = set()


def load_regions() -> None:
    if REGION_FILE.exists():
        try:
            USER_REG.update({int(k): v for k, v in json.loads(REGION_FILE.read_text()).items()})
        except Exception:
            log.exception("regions.json не читается")


def save_regions() -> None:
    DATA_DIR.mkdir(exist_ok=True)
    REGION_FILE.write_text(json.dumps(USER_REG, ensure_ascii=False))


def fetch_timings(city: str, country: str, method: int, school: int,
                  date: dt.date | None) -> tuple[dict, str]:
    """Время пяти намазов и часовой пояс через api.aladhan.com."""
    path = "timingsByCity" + (f"/{date:%d-%m-%Y}" if date else "")
    url = (f"https://api.aladhan.com/v1/{path}?city={quote(city)}"
           f"&country={quote(country)}&method={method}&school={school}")
    d = json.loads(http_get(url, timeout=30))
    if d.get("code") != 200:
        raise ValueError(f"Aladhan: {d}")
    out = {}
    for key, _ in PRAYERS:
        mt = re.search(r"(\d{1,2}):(\d{2})", d["data"]["timings"][key])
        out[key] = (int(mt.group(1)), int(mt.group(2)))
    return out, d["data"]["meta"]["timezone"]


def dua_block() -> str:
    s, a1, a2 = random.choice(DUA_REFS)
    ref = f"{s}:{a1}" if a1 == a2 else f"{s}:{a1}-{a2}"
    ar, tr, ru = _range_text(s, a1, a2)
    return _format("🤲 Дуа из Корана", f"📍 Сура {META[s - 1]['en']} ({ref})", ar, tr, ru)


async def apply_region(chat_id: int, label: str, city: str, country: str,
                       method: int, school: int) -> str | None:
    try:
        t, tz = await asyncio.to_thread(fetch_timings, city, country, method, school, None)
    except Exception:
        log.exception("Не удалось получить время намаза для %s, %s", city, country)
        return None
    USER_REG[chat_id] = {"label": label, "city": city, "country": country,
                         "method": method, "school": school, "tz": tz}
    save_regions()
    lines = "\n".join(f"• {ru}: {t[k][0]:02d}:{t[k][1]:02d}" for k, ru in PRAYERS)
    return (f"✅ Регион: {label}\n🕌 Время намаза сегодня (по времени региона):\n{lines}\n\n"
            "В каждое время намаза пришлю сообщение с дуа. "
            "Время расчётное и может отличаться на несколько минут от календаря вашей мечети.")


async def prayer_tick(context: ContextTypes.DEFAULT_TYPE) -> None:
    if not USER_REG:
        return
    now_utc = dt.datetime.now(dt.timezone.utc)
    for chat_id, reg in list(USER_REG.items()):
        try:
            now = now_utc.astimezone(ZoneInfo(reg["tz"]))
        except Exception:
            continue
        day = now.date().isoformat()
        key = (reg["city"], reg["country"], reg["method"], reg["school"], day)
        times = _TIMES.get(key)
        if times is None:
            if time.monotonic() - _FAILED.get(key, -999) < 600:
                continue
            try:
                times, _ = await asyncio.to_thread(
                    fetch_timings, reg["city"], reg["country"], reg["method"], reg["school"], now.date())
                _TIMES[key] = times
            except Exception:
                log.exception("Время намаза не получено: %s", key)
                _FAILED[key] = time.monotonic()
                continue
        for name, ru in PRAYERS:
            h, m = times[name]
            diff = (now - now.replace(hour=h, minute=m, second=0, microsecond=0)).total_seconds()
            sent_key = (chat_id, day, name)
            if 0 <= diff < 180 and sent_key not in _SENT:
                _SENT.add(sent_key)
                text = (f"🕌 Время намаза: {ru} — {h:02d}:{m:02d}\n📍 {reg['label']}\n\n"
                        + dua_block())[:4090]
                try:
                    await context.bot.send_message(chat_id, text)
                except Forbidden:
                    USER_REG.pop(chat_id, None)
                    save_regions()
                    break
                except TelegramError as e:
                    log.warning("prayer msg to %s failed: %s", chat_id, e)
    if len(_SENT) > 5000:
        _SENT.clear()
    if len(_TIMES) > 300:
        _TIMES.clear()


def region_text(chat_id: int) -> str:
    reg = USER_REG.get(chat_id)
    cur = f"Сейчас выбран: {reg['label']}" if reg else "Регион не выбран."
    return f"🌍 Выберите страну, затем город, чтобы получать время намаза с дуа.\n\n{cur}"


def countries_markup(chat_id: int) -> InlineKeyboardMarkup:
    rows = [[Btn(c["name"], callback_data=f"rc:{k}")] for k, c in COUNTRIES.items()]
    rows.append([Btn("✍️ Другой город", callback_data="rother")])
    if chat_id in USER_REG:
        rows.append([Btn("🔕 Отключить время намаза", callback_data="roff")])
    rows.append([Btn("🏠 Меню", callback_data="menu")])
    return InlineKeyboardMarkup(rows)


def cities_markup(ck: str) -> InlineKeyboardMarkup:
    cities = COUNTRIES[ck]["cities"]
    rows, row = [], []
    for i, c in enumerate(cities):
        row.append(Btn(c[0], callback_data=f"rcity:{ck}:{i}"))
        if len(row) == 2:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    rows.append([Btn("◀️ Страны", callback_data="reg"), Btn("🏠 Меню", callback_data="menu")])
    return InlineKeyboardMarkup(rows)


async def handle_region_button(q, ctx: ContextTypes.DEFAULT_TYPE, data: str) -> None:
    chat_id = q.message.chat_id
    if data == "reg":
        await show(q, region_text(chat_id), countries_markup(chat_id))
    elif data.startswith("rc:"):
        ck = data.split(":")[1]
        await show(q, f"{COUNTRIES[ck]['name']}: выберите город", cities_markup(ck))
    elif data == "rother":
        ctx.user_data["await_city"] = True
        await show(q, "✍️ Напишите город и страну латиницей через запятую.\n"
                      "Например: Osh, Kyrgyzstan", menu_only())
    elif data == "roff":
        USER_REG.pop(chat_id, None)
        save_regions()
        await show(q, "🔕 Время намаза отключено.", countries_markup(chat_id))
    elif data.startswith("rcity:"):
        _, ck, idx = data.split(":")
        c = COUNTRIES[ck]
        city = c["cities"][int(idx)]
        school = city[2] if len(city) > 2 else c["school"]
        country_ru = c["name"].split(" ", 1)[1]
        await show(q, f"⏳ Загружаю время намаза: {city[0]}...", menu_only())
        res = await apply_region(chat_id, f"{city[0]}, {country_ru}", city[1],
                                 c["country"], c["method"], school)
        await show(q, res or "❌ Не удалось получить время намаза для этого города. "
                             "Выберите другой или введите город вручную.",
                   countries_markup(chat_id) if not res else menu_only())


async def cmd_region(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    cid = update.effective_chat.id
    await update.message.reply_text(region_text(cid), reply_markup=countries_markup(cid))


# ----------------------------------------------------------------- аудио
def _arnorm(s: str) -> str:
    s = _MARKS.sub("", s)
    for a, b in (("أ", "ا"), ("إ", "ا"), ("آ", "ا"), ("ى", "ي"), ("ة", "ه")):
        s = s.replace(a, b)
    return re.sub(r"\s+", "", s)


def _load_rec_api() -> list:
    global _REC_DATA
    with _REC_LOCK:
        if _REC_DATA is None:
            cache = DATA_DIR / "reciters.json"
            if cache.exists():
                _REC_DATA = json.loads(cache.read_text(encoding="utf-8"))
            else:
                _REC_DATA = json.loads(http_get(REC_API_URL))["reciters"]
                DATA_DIR.mkdir(exist_ok=True)
                cache.write_text(json.dumps(_REC_DATA, ensure_ascii=False), encoding="utf-8")
        return _REC_DATA


def resolve_audio(key: str, n: int) -> tuple[str | None, str]:
    """Возвращает (ссылка на mp3, '') или (None, причина)."""
    rec = next(r for r in RECITERS if r["key"] == key)
    found = None
    for item in _load_rec_api():
        name = _arnorm(item["name"])
        if any(all(_arnorm(t) in name for t in alt) for alt in rec["match"]):
            found = item
            break
    if not found:
        return None, (f"Чтец «{rec['label']}» не найден в базе mp3quran.net. "
                      "Выберите другого чтеца.")
    cands = [m for m in found["moshaf"]
             if str(n) in str(m.get("surah_list", "")).split(",")]
    if not cands:
        return None, f"У чтеца «{rec['label']}» нет суры {n} в базе."
    cands.sort(key=lambda m: ("حفص" not in m["name"], "مرتل" not in m["name"]))
    server = cands[0]["server"]
    if not server.endswith("/"):
        server += "/"
    return f"{server}{n:03d}.mp3", ""


def head_size(url: str) -> int | None:
    try:
        req = urllib.request.Request(url, method="HEAD", headers={"User-Agent": "quran-bot/1.0"})
        with urllib.request.urlopen(req, timeout=20) as r:
            return int(r.headers.get("Content-Length", 0)) or None
    except Exception:
        return None


async def send_audio(q, ctx: ContextTypes.DEFAULT_TYPE, key: str, n: int) -> None:
    rec = next(r for r in RECITERS if r["key"] == key)
    m = META[n - 1]
    chat_id = q.message.chat_id
    msg = await ctx.bot.send_message(chat_id, f"🔎 Ищу суру {m['en']} в чтении {rec['label']}...")
    try:
        url, err = await asyncio.to_thread(resolve_audio, key, n)
    except Exception as e:
        log.exception("audio lookup")
        await msg.edit_text(f"❌ Не удалось связаться с mp3quran.net: {e}")
        return
    if not url:
        await msg.edit_text(f"❌ {err}", reply_markup=card_markup(n))
        return

    kb = InlineKeyboardMarkup([
        [Btn("▶️ Открыть / скачать MP3", url=url)],
        [Btn("📄 PDF", callback_data=f"pdf:{n}"), Btn("📖 Суры", callback_data="list:0")],
        [Btn("🏠 Меню", callback_data="menu")]])
    size = await asyncio.to_thread(head_size, url)
    if size and size <= 20 * 1024 * 1024:  # Telegram берёт файл по ссылке до 20 МБ
        try:
            await ctx.bot.send_audio(chat_id, audio=url, title=f"{n}. {m['en']}",
                                     performer=rec["label"],
                                     caption=f"🎧 {rec['label']}\nСура {n}: {m['en']} · {m['ar']}",
                                     reply_markup=kb)
            await msg.delete()
            return
        except TelegramError:
            log.exception("send_audio by url failed")
    await msg.edit_text(
        f"🎧 {rec['label']}: сура {n} — {m['en']}\n{m['ar']}\n\n"
        "Файл найден. Нажмите кнопку, чтобы слушать или скачать:", reply_markup=kb)


async def on_button(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    q = update.callback_query
    data = q.data
    await q.answer()
    if data == "noop":
        return
    if data != "rother":
        ctx.user_data.pop("await_city", None)
    if data in ("reg", "roff", "rother") or data.startswith(("rc:", "rcity:")):
        await handle_region_button(q, ctx, data)
        return
    if data == "menu":
        await show(q, WELCOME, main_markup())
    elif data == "check":
        await show(q, CHECK_TEXT, check_markup())
    elif data.startswith("list:"):
        page = int(data.split(":")[1])
        pages = (len(META) + PER_PAGE - 1) // PER_PAGE
        await show(q, f"📖 Выберите суру (страница {page + 1} из {pages}):", list_markup(page))
    elif data == "search":
        await show(q, "🔎 Введите номер суры (1–114) или название латиницей, например: 36 или Yasin",
                   menu_only())
    elif data.startswith("card:"):
        n = int(data.split(":")[1])
        await show(q, card_text(n), card_markup(n))
    elif data.startswith("aud:"):
        _, key, num = data.split(":")
        await send_audio(q, ctx, key, int(num))
    elif data.startswith("pdf:"):
        await make_pdf(q, ctx, int(data.split(":")[1]))


def _norm(s: str) -> str:
    return re.sub(r"[^a-z0-9]", "", s.lower())


def find_surahs(query: str) -> list[int]:
    query = query.strip()
    if query.isdigit():
        n = int(query)
        return [n] if 1 <= n <= len(META) else []
    nq = _norm(query)
    if len(nq) < 2:
        return []
    return [m["n"] for m in META if nq in _norm(m["en"]) or nq in _norm(m["tn"])][:8]


async def on_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    txt = (update.message.text or "").strip()
    if txt in (BTN_LIST, BTN_SEARCH, BTN_CHECK, BTN_REGION):
        ctx.user_data.pop("await_city", None)
        if txt == BTN_LIST:
            pages = (len(META) + PER_PAGE - 1) // PER_PAGE
            await update.message.reply_text(f"📖 Выберите суру (страница 1 из {pages}):",
                                            reply_markup=list_markup(0))
        elif txt == BTN_SEARCH:
            await update.message.reply_text(
                "🔎 Введите номер суры (1–114) или название латиницей, например: 36 или Yasin",
                reply_markup=menu_only())
        elif txt == BTN_CHECK:
            await update.message.reply_text(CHECK_TEXT, reply_markup=check_markup())
        else:
            cid = update.effective_chat.id
            await update.message.reply_text(region_text(cid), reply_markup=countries_markup(cid))
        return
    if ctx.user_data.get("await_city"):
        parts = [x.strip() for x in (update.message.text or "").split(",")]
        if len(parts) != 2 or not all(parts):
            await update.message.reply_text("Формат: Город, Страна (латиницей). Например: Osh, Kyrgyzstan",
                                            reply_markup=menu_only())
            return
        ctx.user_data.pop("await_city", None)
        cid = update.effective_chat.id
        res = await apply_region(cid, f"{parts[0]}, {parts[1]}", parts[0], parts[1], 3, 1)
        await update.message.reply_text(
            res or "❌ Не нашёл такой город. Проверьте написание (латиницей) и попробуйте снова.",
            reply_markup=menu_only() if res else countries_markup(cid))
        return
    found = find_surahs(update.message.text or "")
    if not found:
        await update.message.reply_text(
            "Не нашёл такую суру. Введите номер от 1 до 114 или название латиницей.",
            reply_markup=menu_only())
    elif len(found) == 1:
        await update.message.reply_text(card_text(found[0]), reply_markup=card_markup(found[0]))
    else:
        rows = [[Btn(f"{n}. {META[n - 1]['en']}", callback_data=f"card:{n}")] for n in found]
        rows.append([Btn("🏠 Меню", callback_data="menu")])
        await update.message.reply_text("Найдено несколько сур, выберите:",
                                        reply_markup=InlineKeyboardMarkup(rows))


async def on_error(update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    log.error("Ошибка обработчика", exc_info=ctx.error)


TOKEN = ""
_RATE: dict[int, list[float]] = {}
_RATE_SYNC: dict[int, list[float]] = {}

# ------------------------------------------------------- пользователи мини-приложения
USERS: dict[str, dict] = {}
_USERS_LOCK = threading.Lock()


def load_users() -> None:
    if USERS_FILE.exists():
        try:
            USERS.update(json.loads(USERS_FILE.read_text(encoding="utf-8")))
        except Exception:
            log.exception("users.json не читается")
            try:  # не затираем повреждённый файл, оставляем копию
                USERS_FILE.replace(USERS_FILE.with_suffix(".broken"))
            except OSError:
                pass


def _save_users_locked() -> None:
    """Атомарная запись: сначала во временный файл, потом замена, чтобы файл не побился при сбое."""
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    tmp = USERS_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(USERS, ensure_ascii=False), encoding="utf-8")
    os.replace(tmp, USERS_FILE)


def _clean_prog(raw) -> dict:
    out = {}
    if not isinstance(raw, dict):
        return out
    for k, v in raw.items():
        try:
            n = int(k)
            if not (1 <= n <= 114) or not isinstance(v, dict):
                continue
            out[str(n)] = {"learned": max(0, min(100, int(v.get("learned", 0)))),
                           "acc": max(0, min(100, int(v.get("acc", 0)))),
                           "ts": max(0, int(v.get("ts", 0)))}
        except (TypeError, ValueError):
            continue
    return out


def _clean_study(raw) -> dict:
    out = {}
    if not isinstance(raw, dict):
        return out
    for k, v in raw.items():
        try:
            n = int(k)
            if 1 <= n <= 114 and isinstance(v, dict):
                out[str(n)] = {"done": max(0, min(286, int(v.get("done", 0)))), "ts": max(0, int(v.get("ts", 0)))}
        except (TypeError, ValueError):
            continue
    return out


def _clean_region(raw) -> dict | None:
    try:
        if not isinstance(raw, dict):
            return None
        r = {"label": str(raw["label"])[:100], "city": str(raw["city"])[:80],
             "country": str(raw["country"])[:80], "method": int(raw["method"]), "school": int(raw["school"])}
        return r if r["city"] and r["country"] else None
    except (KeyError, TypeError, ValueError):
        return None


def sync_user(user: dict, incoming: dict | None) -> dict:
    """Создаёт/обновляет пользователя по Telegram ID, сливает присланные данные с сохранёнными
    (по каждой суре побеждает более свежая запись) и возвращает итоговое состояние."""
    uid = str(int(user["id"]))
    now = int(time.time())
    with _USERS_LOCK:
        rec = USERS.setdefault(uid, {"created": now, "state": {}})
        rec["profile"] = {k: user.get(k) for k in
                          ("id", "first_name", "last_name", "username", "language_code", "photo_url")
                          if user.get(k) is not None}
        rec["seen"] = now
        st = rec.setdefault("state", {})
        if incoming:
            prog = _clean_prog(st.get("qprog"))
            for n, v in _clean_prog(incoming.get("qprog")).items():
                old = prog.get(n)
                if old is None or v["ts"] >= old["ts"]:
                    prog[n] = {"learned": max(v["learned"], old["learned"] if old else 0),
                               "acc": max(v["acc"], old["acc"] if old else 0), "ts": v["ts"]}
            st["qprog"] = prog
            stu = _clean_study(st.get("qstudy"))
            for n, v in _clean_study(incoming.get("qstudy")).items():
                if n not in stu or v["ts"] >= stu[n]["ts"]:   # позже изменили - то и верно (можно начать заново)
                    stu[n] = v
            st["qstudy"] = stu
            reg, ts = _clean_region(incoming.get("region")), int(incoming.get("region_ts") or 0)
            if reg and ts >= int(st.get("region_ts") or 0):
                st["region"], st["region_ts"] = reg, ts
        _save_users_locked()
        return {"profile": rec["profile"], "state": dict(st)}


# ------------------------------------------------------- утренние азкары (каждый день в 5:00)
MORNING_HOUR = 5          # во сколько присылать (по времени региона пользователя)
MORNING_LATEST = 10       # если бот был недоступен, после этого часа сообщение за сегодня уже не шлём
DEFAULT_TZ = "Asia/Dushanbe"   # если регион не выбран (совпадает с регионом по умолчанию в приложении)


def user_tz(uid: int) -> ZoneInfo:
    """Часовой пояс пользователя: из региона мини-приложения, из региона бота или по умолчанию."""
    names = []
    rec = USERS.get(str(uid))
    if rec and rec.get("tz"):
        names.append(rec["tz"])
    reg = USER_REG.get(uid)
    if reg and reg.get("tz"):
        names.append(reg["tz"])
    names.append(DEFAULT_TZ)
    for name in names:
        try:
            return ZoneInfo(name)
        except Exception:
            continue
    return ZoneInfo("UTC")


def set_morning(uid: int, off: bool) -> None:
    with _USERS_LOCK:
        rec = USERS.setdefault(str(uid), {"created": int(time.time()), "state": {}})
        if bool(rec.get("morning_off")) != off:
            rec["morning_off"] = off
            _save_users_locked()


def morning_is_off(uid: int) -> bool:
    return bool((USERS.get(str(uid)) or {}).get("morning_off"))


def _morning_due(uid: int, now_utc: dt.datetime) -> bool:
    """True, если пора отправить сообщение сегодня; сразу отмечает день как отправленный."""
    local = now_utc.astimezone(user_tz(uid))
    today = local.date().isoformat()
    with _USERS_LOCK:
        rec = USERS.get(str(uid))
        if rec is None:
            rec = USERS[str(uid)] = {"created": int(time.time()), "state": {}}
        if rec.get("morning_off"):
            return False
        last = rec.get("morning_sent")
        if last is None:
            # новый получатель: если сегодня 5:00 уже прошло, начинаем со следующего дня
            rec["morning_sent"] = today if local.hour >= MORNING_HOUR else ""
            _save_users_locked()
            return False
        if last == today or not (MORNING_HOUR <= local.hour < MORNING_LATEST):
            return False
        rec["morning_sent"] = today
        _save_users_locked()
        return True


def _morning_unmark(uid: int) -> None:
    with _USERS_LOCK:
        rec = USERS.get(str(uid))
        if rec is not None:
            rec["morning_sent"] = ""
            _save_users_locked()


def morning_markup() -> InlineKeyboardMarkup:
    url = MINIAPP_URL.rstrip("/") + "/?m=adhkar"
    return InlineKeyboardMarkup([[Btn("🤲 Открыть дуа", web_app=WebAppInfo(url=url))]])


MORNING_TEXT = ("🌅 Ассаляму алейкум!\nВремя утренних дуа и азкаров.\n\n"
                "Нажмите кнопку: дуа откроются по одному, прочитайте и нажимайте «Далее».")


async def morning_tick(context: ContextTypes.DEFAULT_TYPE) -> None:
    now_utc = dt.datetime.now(dt.timezone.utc)
    ids = set(SUBS) | {int(u) for u in list(USERS)}
    for uid in ids:
        try:
            if not _morning_due(uid, now_utc):
                continue
        except Exception:
            log.exception("morning_due %s", uid)
            continue
        try:
            await context.bot.send_message(uid, MORNING_TEXT, reply_markup=morning_markup())
        except Forbidden:
            set_morning(uid, True)          # пользователь заблокировал бота
        except TelegramError as e:
            log.warning("morning msg to %s failed: %s", uid, e)
            _morning_unmark(uid)            # попробуем ещё раз на следующей минуте
        await asyncio.sleep(0.05)


async def cmd_morning(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> None:
    uid = update.effective_user.id
    off = not morning_is_off(uid)
    set_morning(uid, off)
    await update.message.reply_text(
        "Утренние азкары в 5:00 отключены. Включить снова: /morning" if off
        else "Утренние азкары включены: каждый день в 5:00 по времени вашего региона.",
        reply_markup=None if off else morning_markup())


def maybe_resolve_tz(uid: int, reg: dict) -> None:
    """Определяет часовой пояс региона мини-приложения (в фоне) для утренней рассылки."""
    key = f"{reg.get('city')}|{reg.get('country')}"
    with _USERS_LOCK:
        rec = USERS.get(str(uid))
        if not rec or (rec.get("tz_for") == key and rec.get("tz")) or time.time() - rec.get("tz_try", 0) < 600:
            return
        rec["tz_try"] = time.time()

    def work() -> None:
        try:
            _, tz = fetch_timings(reg["city"], reg["country"], int(reg["method"]), int(reg["school"]), None)
            ZoneInfo(tz)
        except Exception:
            log.exception("не удалось определить часовой пояс для %s", key)
            return
        with _USERS_LOCK:
            r = USERS.get(str(uid))
            if r is not None:
                r["tz"], r["tz_for"] = tz, key
                _save_users_locked()

    threading.Thread(target=work, daemon=True).start()


def register_tg_user(u) -> None:
    """Запоминает пользователя, который написал боту (Telegram ID, имя, username)."""
    if u is None or u.is_bot:
        return
    try:
        sync_user({"id": u.id, "first_name": u.first_name, "last_name": u.last_name,
                   "username": u.username, "language_code": u.language_code}, None)
    except Exception:
        log.exception("не удалось сохранить пользователя %s", u.id)




def parse_init_data(init: str, max_age: int = 86400) -> dict | None:
    """Проверка подписи Telegram WebApp initData. Возвращает данные пользователя или None."""
    try:
        pairs = dict(parse_qsl(init, keep_blank_values=True))
        got = pairs.pop("hash", "")
        check = "\n".join(f"{k}={v}" for k, v in sorted(pairs.items()))
        secret = hmac.new(b"WebAppData", TOKEN.encode(), hashlib.sha256).digest()
        calc = hmac.new(secret, check.encode(), hashlib.sha256).hexdigest()
        if not got or not hmac.compare_digest(calc, got):
            return None
        if time.time() - int(pairs.get("auth_date", "0")) > max_age:
            return None
        user = json.loads(pairs["user"])
        int(user["id"])
        return user
    except Exception:
        return None


def valid_init_data(init: str) -> int | None:
    user = parse_init_data(init)
    return int(user["id"]) if user else None


def transcribe(audio: bytes, ctype: str) -> str:
    """Распознавание арабской речи через OpenAI (нужен OPENAI_API_KEY)."""
    ctype = ctype.split(";")[0].strip() or "audio/webm"
    ext = next((k for k in ("mp4", "ogg", "wav", "mpeg", "webm") if k in ctype), "webm")
    boundary = "----quran" + uuid.uuid4().hex
    parts = []
    for name, val in (("model", os.environ.get("STT_MODEL", "whisper-1")), ("language", "ar"),
                      ("response_format", "json"), ("temperature", "0")):
        parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{name}"\r\n\r\n{val}\r\n'.encode())
    parts.append((f'--{boundary}\r\nContent-Disposition: form-data; name="file"; '
                  f'filename="a.{ext}"\r\nContent-Type: {ctype}\r\n\r\n').encode() + audio + b"\r\n")
    parts.append(f"--{boundary}--\r\n".encode())
    req = urllib.request.Request(
        "https://api.openai.com/v1/audio/transcriptions", data=b"".join(parts),
        headers={"Authorization": f"Bearer {os.environ['OPENAI_API_KEY']}",
                 "Content-Type": f"multipart/form-data; boundary={boundary}"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.loads(r.read()).get("text", "")


# ============ ВТОРОЙ БОТ: СЮРПРИЗ (SYRPRIZ.SITE) ============
_SURPRISE: dict = {}


class _Req:
    def __init__(self, data=None, match=None):
        self.data, self.match_info = data, match or {}

    async def json(self):
        return self.data


def surprise_service() -> None:
    """Всё внутри функции, чтобы имена не пересекались с первым ботом."""
    import base64, copy, html, secrets
    import aiohttp
    from aiohttp import web
    from aiogram import Bot, Dispatcher, F
    from aiogram.filters import Command, CommandStart
    from aiogram.types import (BufferedInputFile, CallbackQuery, InlineKeyboardButton as Btn,
                               InlineKeyboardMarkup as Kb, KeyboardButton, MenuButtonWebApp,
                               Message, ReplyKeyboardMarkup, ReplyKeyboardRemove, WebAppInfo)

    TOKEN = os.environ["SURPRISE_BOT_TOKEN"]
    ADMIN = int(os.environ["ADMIN_ID"])
    WEBAPP = os.environ["WEBAPP_URL"]
    PUBLIC = os.environ["PUBLIC_URL"].rstrip("/")
    REPO = os.environ["GH_REPO"]
    GH_TOKEN = os.environ["GH_TOKEN"]
    FREE_TEXT = os.getenv("FREE_TEXT", "🆓 Для получения бесплатного доступа напишите администратору.")
    MENU_BUTTON_TEXT = "SURPRIZ"  # надпись на кнопке слева от поля ввода
    SURPRISE_PRICE = 10  # сомони за один сюрприз
    FREE_BONUS = 10      # сомони за подписку на каналы (один раз на пользователя)
    RENEW_PRICE = 10     # сомони за возобновление истёкшей ссылки
    RENEW_DAYS = 0       # на сколько дней возобновлять (0 = без срока, «полный доступ»)
    admin_wait = {}      # ADMIN -> "channel" | "bot": ждём от админа канал/бота
    TARIFFS = {"1": "1 письмо", "2": "2 письма", "5": "5 писем", "10": "10 писем"}
    selected = {}  # uid -> {"n": "5", "msg": id сообщения с реквизитами}
    waiting = {}   # uid -> id сообщения «платёж в обработке»
    PRICES = {"1": 10, "3": 13, "5": 15, "0": 20}  # дни: сомони (0 = бессрочно)

    bot, dp, lock = Bot(TOKEN), Dispatcher(), asyncio.Lock()
    db = {"users": {}, "links": {}}
    http = None


    async def gh(method, path, raw=False, **kw):
        headers = {"Authorization": f"Bearer {GH_TOKEN}",
                   "Accept": "application/vnd.github.raw+json" if raw else "application/vnd.github+json"}
        url = f"https://api.github.com/repos/{REPO}/contents/{path}"
        async with http.request(method, url, headers=headers, **kw) as r:
            if r.status == 404 and method == "GET":
                return None
            r.raise_for_status()
            return await r.read() if raw else await r.json()


    async def gh_put(path, data: bytes):
        old = await gh("GET", path)
        body = {"message": f"update {path}", "content": base64.b64encode(data).decode()}
        if old:
            body["sha"] = old["sha"]
        await gh("PUT", path, json=body)


    async def gh_delete(path):
        old = await gh("GET", path)
        if old:
            await gh("DELETE", path, json={"message": f"delete {path}", "sha": old["sha"]})


    async def save(new):
        """Сначала пишем в GitHub, и только потом меняем память."""
        nonlocal db
        await gh_put("db.json", json.dumps(new, ensure_ascii=False).encode())
        db = new


    def menu():
        return Kb(inline_keyboard=[
            [Btn(text="🎁 Создать сюрприз", web_app=WebAppInfo(url=WEBAPP))],
            [Btn(text="👤 Мой профиль", callback_data="profile")],
            [Btn(text="💳 Пополнить баланс", callback_data="pay")],
            [Btn(text="🆓 Получить бесплатный доступ", callback_data="free")],
            [Btn(text="🎟 У меня есть промокод", callback_data="promo")]])


    def balance(uid):
        return db["users"].get(str(uid), 0)


    @dp.message(CommandStart())
    async def start(m: Message):
        promo_wait.pop(m.from_user.id, None)
        await m.answer("Привет! 💖 Создайте романтичный сюрприз.", reply_markup=menu())
        # тем, кто ещё не получил бонус, сразу показываем задания
        if m.from_user.id not in db.get("free_done", []) and sources():
            await m.answer(
                f"🎁 Подпишитесь на каналы и создайте свой сюрприз бесплатно!\n"
                f"Нажмите «Проверить», и на баланс придёт {FREE_BONUS} сомони.",
                reply_markup=offer_markup())
        await remember_starter(m.from_user)
        if not db.get("starters", {}).get(str(m.from_user.id), {}).get("phone"):
            await m.answer(
                "📱 Нажмите кнопку ниже, чтобы поделиться номером телефона (по желанию).",
                reply_markup=ReplyKeyboardMarkup(
                    keyboard=[[KeyboardButton(text="📱 Поделиться номером", request_contact=True)]],
                    resize_keyboard=True, one_time_keyboard=True))


    @dp.callback_query(F.data == "profile")
    async def profile(c: CallbackQuery):
        uid = c.from_user.id
        now = time.time()
        active, dead = [], []
        for i, l in db["links"].items():
            if l["user"] != uid:
                continue
            (dead if l["expires"] and l["expires"] <= now else active).append((i, l))
        text = (f"👤 {c.from_user.full_name}\nID: {uid}\nБаланс: {balance(uid)} сомони\n\n"
                "Активные ссылки:\n" + ("\n".join(f"{PUBLIC}/{i}" for i, _ in active[-10:]) or "пока нет"))
        rows = []
        if dead:
            text += "\n\n⌛ Истёкшие ссылки (не работают):\n" + "\n".join(f"{PUBLIC}/{i}" for i, _ in dead[-10:])
            text += f"\n\nМожно возобновить за {RENEW_PRICE} сомони."
            for n, (i, l) in enumerate(dead[-10:], 1):
                rows.append([Btn(text=f"♻️ Возобновить №{n} — {RENEW_PRICE} сомони",
                                 callback_data=f"rn:{l['rid']}")])
        await c.message.answer(text, reply_markup=Kb(inline_keyboard=rows + menu().inline_keyboard),
                               disable_web_page_preview=True)
        await c.answer()


    @dp.callback_query(F.data.startswith("rn:"))
    async def renew(c: CallbackQuery):
        uid, rid = c.from_user.id, c.data[3:]
        async with lock:
            sid = next((i for i, l in db["links"].items() if l["user"] == uid and l.get("rid") == rid), None)
            if not sid:
                return await c.answer("Ссылка не найдена (её могли удалить).", show_alert=True)
            link = db["links"][sid]
            if not link["expires"] or link["expires"] > time.time():
                return await c.answer("Эта ссылка ещё работает.", show_alert=True)
            if balance(uid) < RENEW_PRICE:
                await c.message.answer(f"Не хватает {RENEW_PRICE - balance(uid)} сомони. Пополните баланс.",
                                       reply_markup=menu())
                return await c.answer()
            new = copy.deepcopy(db)
            new["users"][str(uid)] = balance(uid) - RENEW_PRICE
            new["links"][sid]["expires"] = time.time() + RENEW_DAYS * 86400 if RENEW_DAYS else 0
            await save(new)
        await c.message.answer(f"♻️ Ссылка снова работает:\n{PUBLIC}/{sid}", reply_markup=menu())
        await c.answer()


    async def drop(msg):
        """Удалить сообщение, если получится."""
        try:
            await msg.delete()
        except Exception:
            pass


    def sources():
        return db.get("sources", [])


    @dp.callback_query(F.data == "free")
    async def free(c: CallbackQuery):
        if c.from_user.id in db.get("free_done", []):
            await c.message.answer("Вы уже получили бесплатный доступ 🎁", reply_markup=menu())
            return await c.answer()
        if not sources():
            await c.message.answer(FREE_TEXT, reply_markup=menu())
            return await c.answer()
        await c.message.answer(
            f"🆓 Подпишитесь на каналы и запустите ботов ниже, затем нажмите «Проверить».\n"
            f"Вы получите {FREE_BONUS} сомони и сможете создать одну ссылку-сюрприз (срок действия 1 день).",
            reply_markup=offer_markup(back=True))
        await c.answer()


    def offer_markup(back=False):
        rows = [[Btn(text=("📢 " if s["type"] == "channel" else "🤖 ") + s["title"], url=s["url"])]
                for s in sources()]
        rows.append([Btn(text="✅ Проверить", callback_data="chk")])
        if back:
            rows.append([Btn(text="◀️ Назад", callback_data="back")])
        return Kb(inline_keyboard=rows)


    async def is_member(chat, uid):
        m = await bot.get_chat_member(chat, uid)
        return m.status in ("member", "administrator", "creator") or (
            m.status == "restricted" and getattr(m, "is_member", False))


    @dp.callback_query(F.data == "chk")
    async def check_subs(c: CallbackQuery):
        uid = c.from_user.id
        if uid in db.get("free_done", []):
            return await c.answer("Бонус уже получен.", show_alert=True)
        missing = []
        for s in sources():
            if s["type"] != "channel":
                continue  # подписку на бота проверить нельзя
            try:
                if not await is_member(s["chat"], uid):
                    missing.append(s["title"])
            except Exception:
                logging.exception("проверка подписки")
                return await c.answer("Не удалось проверить подписку. Попробуйте позже.", show_alert=True)
        if missing:
            return await c.answer("Вы не подписаны: " + ", ".join(missing), show_alert=True)
        async with lock:
            if uid in db.get("free_done", []):
                return await c.answer("Бонус уже получен.", show_alert=True)
            new = copy.deepcopy(db)
            new.setdefault("free_done", []).append(uid)
            new["users"][str(uid)] = balance(uid) + FREE_BONUS
            await save(new)
        await drop(c.message)
        await c.message.answer(f"🎉 Начислено {FREE_BONUS} сомони. Баланс: {balance(uid)}.\n"
                               "Создайте ссылку-сюрприз на 1 день 💌", reply_markup=menu())
        await c.answer()


    # ---------- админ-панель ----------
    def expired_ids():
        now = time.time()
        return [i for i, l in db["links"].items() if l["expires"] and l["expires"] <= now]


    def admin_markup():
        rows = [[Btn(text="➕ Добавить канал", callback_data="adm:ch"),
                 Btn(text="➕ Добавить бота", callback_data="adm:bot")]]
        for s in sources():
            rows.append([Btn(text=f"🗑 {s['title']}", callback_data=f"adm:del:{s['id']}")])
        rows.append([Btn(text="🎟 Промокоды", callback_data="adm:promos")])
        rows.append([Btn(text=f"🧹 Удалить истёкшие ссылки ({len(expired_ids())})", callback_data="adm:purge")])
        return Kb(inline_keyboard=rows)


    ADMIN_TEXT = "⚙️ Админ-панель\nЗадания для бесплатного доступа (нажмите 🗑, чтобы убрать):"


    @dp.message(Command("admin"), F.from_user.id == ADMIN)
    async def admin_panel(m: Message):
        await m.answer(ADMIN_TEXT, reply_markup=admin_markup())


    @dp.callback_query(F.data.startswith("adm:"), F.from_user.id == ADMIN)
    async def admin_cb(c: CallbackQuery):
        act = c.data[4:]
        if act in ("ch", "bot"):
            admin_wait[c.from_user.id] = "channel" if act == "ch" else "bot"
            await c.message.answer(
                "Отправьте @username или ссылку канала. Бот должен быть администратором канала.\n"
                "Для закрытого канала: ID и ссылку-приглашение через пробел, например:\n"
                "-1001234567890 https://t.me/+abc" if act == "ch" else
                "Отправьте @username или ссылку бота.")
        elif act.startswith("del:"):
            async with lock:
                new = copy.deepcopy(db)
                new["sources"] = [s for s in sources() if s["id"] != act[4:]]
                await save(new)
            await c.message.edit_text(ADMIN_TEXT, reply_markup=admin_markup())
        elif act == "purge":
            n = len(expired_ids())
            if not n:
                return await c.answer("Истёкших ссылок нет.", show_alert=True)
            await c.message.answer(
                f"Удалить {n} истёкших ссылок навсегда? Пользователи больше не смогут их возобновить.",
                reply_markup=Kb(inline_keyboard=[[Btn(text="Да, удалить", callback_data="adm:purge_yes"),
                                                  Btn(text="Отмена", callback_data="adm:no")]]))
        elif act == "purge_yes":
            async with lock:
                ids = expired_ids()
                new = copy.deepcopy(db)
                for i in ids:
                    new["links"].pop(i, None)
                await save(new)
            failed = 0
            for i in ids:
                try:
                    await gh_delete(f"surprises/{i}/index.html")
                except Exception:
                    failed += 1
                    logging.exception("не удалось удалить файл ссылки")
            await c.message.edit_text(f"🧹 Удалено ссылок: {len(ids)}"
                                      + (f" (файлов не удалось убрать: {failed})" if failed else ""))
        elif act == "promos":
            await c.message.edit_text(promo_text(), reply_markup=promo_admin_markup())
        elif act == "home":
            await c.message.edit_text(ADMIN_TEXT, reply_markup=admin_markup())
        elif act == "pr:new":
            admin_wait[c.from_user.id] = "pcode"
            promo_draft.pop(c.from_user.id, None)
            await c.message.answer("Придумайте промокод: 3–24 символа, латинские буквы, цифры, _ или -.\n"
                                   "Например: LOVE10")
        elif act.startswith("pr:del:"):
            async with lock:
                new = copy.deepcopy(db)
                new.get("promos", {}).pop(act[7:], None)
                await save(new)
            await c.message.edit_text(promo_text(), reply_markup=promo_admin_markup())
        elif act == "no":
            await c.message.delete()
        await c.answer()


    @dp.message(F.text, ~F.text.startswith("/"), F.from_user.id == ADMIN)
    async def admin_input(m: Message):
        mode = admin_wait.get(m.from_user.id)
        if mode in ("pcode", "pamount", "pdays"):
            return await promo_admin_step(m, mode)
        if not mode:
            if m.from_user.id in promo_wait:
                await redeem(m)
            return
        parts = m.text.split()
        found = re.search(r"(?:t\.me/|@)([A-Za-z0-9_]{4,})", parts[0] if parts else "")
        if mode == "bot":
            if not found:
                return await m.answer("Не понял. Отправьте @username бота.")
            name = found.group(1)
            src_ = {"type": "bot", "title": "@" + name, "url": f"https://t.me/{name}"}
        else:
            try:
                if re.fullmatch(r"-?\d+", parts[0]) and len(parts) > 1:
                    chat, url = int(parts[0]), parts[1]
                elif found:
                    chat, url = "@" + found.group(1), f"https://t.me/{found.group(1)}"
                else:
                    return await m.answer("Не понял. Отправьте @username канала.")
                info = await bot.get_chat(chat)
                me = await bot.me()
                st = (await bot.get_chat_member(chat, me.id)).status
                if st not in ("administrator", "creator"):
                    return await m.answer("Сделайте бота администратором канала и отправьте ещё раз.")
            except Exception as e:
                return await m.answer(f"Не удалось получить канал: {html.escape(str(e))}")
            src_ = {"type": "channel", "chat": chat, "title": info.title or str(chat), "url": url}
        src_["id"] = secrets.token_hex(3)
        admin_wait.pop(m.from_user.id, None)
        async with lock:
            new = copy.deepcopy(db)
            new.setdefault("sources", []).append(src_)
            await save(new)
        await m.answer(f"✅ Добавлено: {html.escape(src_['title'])}", reply_markup=admin_markup())


    # ---------- список пользователей (/user) ----------
    USERS_PER_PAGE = 15


    async def remember_starter(u):
        """Записываем каждого, кто нажал /start (один раз)."""
        try:
            async with lock:
                if str(u.id) in db.get("starters", {}):
                    return
                new = copy.deepcopy(db)
                new.setdefault("starters", {})[str(u.id)] = {
                    "name": u.full_name, "username": u.username or "", "ts": time.time()}
                await save(new)
        except Exception:
            logging.exception("не удалось записать пользователя")


    def all_users():
        """Нажавшие /start + те, кто был раньше (по балансу и ссылкам). Новые сверху."""
        ids = dict(db.get("starters", {}))
        for k in db["users"]:
            ids.setdefault(k, {})
        for l in db["links"].values():
            ids.setdefault(str(l["user"]), {})
        return sorted(ids.items(), key=lambda kv: kv[1].get("ts", 0), reverse=True)


    def users_view(page):
        rows = all_users()
        pages = max(1, -(-len(rows) // USERS_PER_PAGE))
        page = min(max(page, 0), pages - 1)
        lines = [f"👥 Пользователей: {len(rows)}  (стр. {page + 1}/{pages})\n"]
        for n, (uid, v) in enumerate(rows[page * USERS_PER_PAGE:(page + 1) * USERS_PER_PAGE],
                                     page * USERS_PER_PAGE + 1):
            name = html.escape(v.get("name") or "—")
            un = f" @{html.escape(v['username'])}" if v.get("username") else ""
            when = (" · " + dt.datetime.fromtimestamp(v["ts"], ZoneInfo("Asia/Dushanbe")).strftime("%d.%m.%Y")
                    ) if v.get("ts") else ""
            phone = v.get("phone") or "—"
            lines.append(f"{n}. {name}{un}\n    ID <a href='tg://user?id={uid}'>{uid}</a> · 📱 {html.escape(phone)} · {db['users'].get(uid, 0)} сомони{when}")
        nav = []
        if page > 0:
            nav.append(Btn(text="◀️", callback_data=f"usr:{page - 1}"))
        if page < pages - 1:
            nav.append(Btn(text="▶️", callback_data=f"usr:{page + 1}"))
        return "\n".join(lines), Kb(inline_keyboard=[nav] if nav else [])


    async def publish_user_count():
        """Раз в час пишем число пользователей в описание бота (его видят все)."""
        last = None
        while True:
            try:
                n = len(all_users())
                if n != last:
                    await bot.set_my_short_description(short_description=f"👥 Нас уже {n} пользователей • SYRPRIZ.SITE")
                    await bot.set_my_description(
                        description=f"💖 Создайте романтичный сюрприз для любимого человека.\n\n👥 Пользователей: {n}")
                    last = n
            except Exception:
                logging.exception("не удалось обновить описание бота")
            await asyncio.sleep(3600)


    @dp.message(Command("user"), F.from_user.id == ADMIN)
    async def cmd_users(m: Message):
        text, kb = users_view(0)
        await m.answer(text, reply_markup=kb, parse_mode="HTML")


    @dp.message(F.contact)
    async def got_contact(m: Message):
        """Пользователь поделился номером кнопкой. Чужие контакты не принимаем."""
        c = m.contact
        if c.user_id != m.from_user.id:
            return await m.answer("Нажмите кнопку «📱 Поделиться номером», чтобы отправить свой номер.")
        phone = c.phone_number if c.phone_number.startswith("+") else "+" + c.phone_number
        try:
            async with lock:
                new = copy.deepcopy(db)
                u = m.from_user
                e = new.setdefault("starters", {}).setdefault(str(u.id), {
                    "name": u.full_name, "username": u.username or "", "ts": time.time()})
                e["phone"] = phone
                await save(new)
        except Exception:
            logging.exception("не удалось сохранить номер")
            return await m.answer("Не получилось сохранить номер, попробуйте позже.")
        await m.answer("✅ Спасибо!", reply_markup=ReplyKeyboardRemove())
        await m.answer("Главное меню:", reply_markup=menu())


    @dp.callback_query(F.data.startswith("usr:"), F.from_user.id == ADMIN)
    async def users_page(c: CallbackQuery):
        text, kb = users_view(int(c.data[4:]))
        await c.message.edit_text(text, reply_markup=kb, parse_mode="HTML")
        await c.answer()


    # ---------- промокоды ----------
    PROMO_TTL = 600   # сколько секунд бот ждёт промокод после нажатия кнопки
    promo_wait = {}   # uid -> время нажатия «У меня есть промокод»
    promo_draft = {}  # ADMIN -> {"code": ..., "amount": ...} пока создаётся промокод
    TZ = ZoneInfo("Asia/Dushanbe")


    def promo_until(p):
        if not p["expires"]:
            return "без срока"
        return "до " + dt.datetime.fromtimestamp(p["expires"], TZ).strftime("%d.%m.%Y %H:%M")


    def promo_text():
        ps = db.get("promos", {})
        if not ps:
            return "🎟 Промокодов пока нет."
        now = time.time()
        lines = []
        for code, p in ps.items():
            dead = p["expires"] and p["expires"] <= now
            lines.append(f"{'⌛' if dead else '✅'} {code} — {p['amount']} сомони, {promo_until(p)}"
                         f"{' (истёк)' if dead else ''}, активаций: {len(p.get('used', []))}")
        return "🎟 Промокоды:\n" + "\n".join(lines)


    def promo_admin_markup():
        rows = [[Btn(text="➕ Создать промокод", callback_data="adm:pr:new")]]
        for code in db.get("promos", {}):
            rows.append([Btn(text=f"🗑 {code}", callback_data=f"adm:pr:del:{code}")])
        rows.append([Btn(text="◀️ В админ-панель", callback_data="adm:home")])
        return Kb(inline_keyboard=rows)


    async def promo_admin_step(m, mode):
        """Админ создаёт промокод: код → сумма → срок в днях."""
        uid, text = m.from_user.id, m.text.strip()
        if mode == "pcode":
            code = text.upper()
            if not re.fullmatch(r"[A-Z0-9_\-]{3,24}", code):
                return await m.answer("Промокод: 3–24 символа, латинские буквы, цифры, _ или -. Отправьте ещё раз.")
            if code in db.get("promos", {}):
                return await m.answer("Такой промокод уже есть. Придумайте другой.")
            promo_draft[uid] = {"code": code}
            admin_wait[uid] = "pamount"
            return await m.answer(f"Промокод: {code}\nСколько сомони начислять? Отправьте число, например 10.")
        if mode == "pamount":
            if not re.fullmatch(r"\d{1,6}", text) or int(text) <= 0:
                return await m.answer("Отправьте целое число больше 0, например 10.")
            if uid not in promo_draft:
                admin_wait.pop(uid, None)
                return await m.answer("Начните заново: /admin")
            promo_draft[uid]["amount"] = int(text)
            admin_wait[uid] = "pdays"
            return await m.answer("На сколько дней промокод действует?\nОтправьте число дней (0 — без срока).")
        if not re.fullmatch(r"\d{1,4}", text):
            return await m.answer("Отправьте число дней, например 7 (0 — без срока).")
        d = promo_draft.pop(uid, None)
        admin_wait.pop(uid, None)
        if not d or "amount" not in d:
            return await m.answer("Начните заново: /admin")
        days = int(text)
        async with lock:
            if d["code"] in db.get("promos", {}):
                return await m.answer("Такой промокод уже есть.")
            new = copy.deepcopy(db)
            new.setdefault("promos", {})[d["code"]] = {
                "amount": d["amount"], "created": time.time(), "used": [],
                "expires": time.time() + days * 86400 if days else 0}
            await save(new)
        await m.answer(f"✅ Промокод создан: {d['code']}\nСумма: {d['amount']} сомони\n"
                       f"Действует: {promo_until(db['promos'][d['code']])}", reply_markup=promo_admin_markup())


    @dp.callback_query(F.data == "promo")
    async def promo_ask(c: CallbackQuery):
        promo_wait[c.from_user.id] = time.time()
        await drop(c.message)
        await c.message.answer("🎟 Отправьте промокод.",
                               reply_markup=Kb(inline_keyboard=[[Btn(text="◀️ Отмена", callback_data="back")]]))
        await c.answer()


    async def redeem(m):
        uid = m.from_user.id
        started = promo_wait.get(uid)
        if not started or time.time() - started > PROMO_TTL:
            promo_wait.pop(uid, None)
            return
        code = (m.text or "").strip().upper()
        async with lock:
            p = db.get("promos", {}).get(code)
            if not p:
                return await m.answer("❌ Такого промокода нет. Проверьте и отправьте ещё раз.",
                                      reply_markup=Kb(inline_keyboard=[[Btn(text="◀️ Отмена", callback_data="back")]]))
            if p["expires"] and p["expires"] <= time.time():
                promo_wait.pop(uid, None)
                return await m.answer("⌛ Срок действия этого промокода истёк.", reply_markup=menu())
            if uid in p.get("used", []):
                promo_wait.pop(uid, None)
                return await m.answer("Вы уже использовали этот промокод.", reply_markup=menu())
            amount = p["amount"]
            new = copy.deepcopy(db)
            new["users"][str(uid)] = balance(uid) + amount
            new["promos"][code].setdefault("used", []).append(uid)
            await save(new)
        promo_wait.pop(uid, None)
        await m.answer(f"🎉 Промокод активирован! Начислено {amount} сомони.\nБаланс: {balance(uid)} сомони.",
                       reply_markup=menu())


    @dp.message(F.text, ~F.text.startswith("/"))
    async def user_text(m: Message):
        if m.from_user.id in promo_wait:
            await redeem(m)


    def tariffs_markup():
        rows = [[Btn(text=name, callback_data=f"tar:{n}")] for n, name in TARIFFS.items()]
        rows.append([Btn(text="◀️ Назад", callback_data="back")])
        return Kb(inline_keyboard=rows)


    @dp.callback_query(F.data == "pay")
    async def pay(c: CallbackQuery):
        await drop(c.message)
        await c.message.answer(f"Выберите тарифы.\nОдин сюрприз = {SURPRISE_PRICE} сомони.",
                               reply_markup=tariffs_markup())
        await c.answer()


    @dp.callback_query(F.data == "back")
    async def back(c: CallbackQuery):
        selected.pop(c.from_user.id, None)
        promo_wait.pop(c.from_user.id, None)
        await drop(c.message)
        await c.message.answer("Привет! 💖 Создайте романтичный сюрприз.", reply_markup=menu())
        await c.answer()


    @dp.callback_query(F.data.startswith("tar:"))
    async def tariff(c: CallbackQuery):
        n = c.data.split(":")[1]
        if n not in TARIFFS:
            return await c.answer()
        await drop(c.message)  # сообщение с тарифами удаляется
        total = int(n) * SURPRISE_PRICE
        sent = await c.message.answer(
            "💳 <b>Пополнение баланса</b>\n\n"
            f"Итого по выбранному тарифу: <b>{TARIFFS[n]} — {total} сомони</b>\n\n"
            "Перевод по карте:\n<code>4444 8888 1227 1025</code>\n\n"
            "Перевод по номеру телефона:\n"
            "<code>+992978117811</code> Alif mobi\n"
            "<code>+992978117811</code> DC\n\n"
            "После оплаты, пожалуйста, отправьте чек.",
            parse_mode="HTML",
            reply_markup=Kb(inline_keyboard=[[Btn(text="◀️ Отмена", callback_data="back")]]))
        selected[c.from_user.id] = {"n": n, "msg": sent.message_id}
        await c.answer()


    @dp.message(F.photo | F.document)
    async def receipt(m: Message):
        uid = m.from_user.id
        sel = selected.get(uid)
        if not sel:
            return await m.answer("Сначала выберите тариф: 💳 Пополнить баланс.", reply_markup=menu())
        n = sel["n"]
        total = int(n) * SURPRISE_PRICE
        pid = secrets.token_hex(4)
        user = m.from_user
        uname = f"@{html.escape(user.username)}" if user.username else "нет username"
        caption = (f"💳 <b>Новый платёж</b>\n\n"
                   f"Пользователь: {html.escape(user.full_name)}\n"
                   f"Telegram: {uname}\n"
                   f"ID: <code>{uid}</code>\n"
                   f"Тариф: {TARIFFS[n]} ({total} сомони)")
        kb = Kb(inline_keyboard=[[Btn(text="✅ Принять", callback_data=f"ok:{pid}"),
                                  Btn(text="❌ Отмена", callback_data=f"no:{pid}")]])
        async with lock:
            new = copy.deepcopy(db)
            new.setdefault("pay", {})[pid] = {"user": uid, "sum": total, "status": "wait",
                                              "created": time.time()}
            await save(new)
        if m.photo:
            await bot.send_photo(ADMIN, m.photo[-1].file_id, caption=caption,
                                 parse_mode="HTML", reply_markup=kb)
        else:
            await bot.send_document(ADMIN, m.document.file_id, caption=caption,
                                    parse_mode="HTML", reply_markup=kb)
        # сообщение с реквизитами и сообщение с чеком удаляются
        try:
            await bot.delete_message(m.chat.id, sel["msg"])
        except Exception:
            pass
        await drop(m)
        selected.pop(uid, None)
        info = await bot.send_message(uid, "⏳ Ваш платёж в обработке.")
        waiting[pid] = info.message_id


    async def resolve(c: CallbackQuery, ok: bool):
        pid = c.data.split(":")[1]
        async with lock:
            p = db.get("pay", {}).get(pid)
            if not p or p["status"] != "wait":
                return await c.answer("Уже обработан", show_alert=True)
            new = copy.deepcopy(db)
            new["pay"][pid]["status"] = "ok" if ok else "no"
            if ok:
                new["users"][str(p["user"])] = balance(p["user"]) + p["sum"]
            await save(new)
        uid = p["user"]
        mark = "✅ Принято" if ok else "❌ Отменено"
        await c.message.edit_caption(caption=(c.message.caption or "") + f"\n\n{mark}", reply_markup=None)
        if pid in waiting:
            try:
                await bot.delete_message(uid, waiting.pop(pid))
            except Exception:
                pass
        if ok:
            await bot.send_message(uid, f"✅ Баланс пополнен на {p['sum']} сомони.\n"
                                        f"Сейчас: {balance(uid)} сомони.\nМожете создать сюрприз 💌",
                                   reply_markup=menu())
        else:
            await bot.send_message(uid, "❌ Платёж отклонён. Если это ошибка, напишите администратору.",
                                   reply_markup=menu())
        await c.answer(mark)


    @dp.callback_query(F.data.startswith("ok:"), F.from_user.id == ADMIN)
    async def pay_ok(c: CallbackQuery):
        await resolve(c, True)


    @dp.callback_query(F.data.startswith("no:"), F.from_user.id == ADMIN)
    async def pay_no(c: CallbackQuery):
        await resolve(c, False)


    @dp.message(Command("add"), F.from_user.id == ADMIN)
    async def add(m: Message):
        try:
            _, uid, amount = m.text.split()
            uid, amount = int(uid), int(amount)
        except ValueError:
            return await m.answer("Формат: /add ID СУММА")
        async with lock:
            new = copy.deepcopy(db)
            new["users"][str(uid)] = balance(uid) + amount
            await save(new)
        await m.answer(f"Готово. Баланс: {balance(uid)}")
        await bot.send_message(uid, f"✅ Баланс пополнен. Сейчас: {balance(uid)} сомони")


    def check_user(init_data):
        """Проверка подписи Telegram: чужой ID подставить нельзя."""
        data = dict(parse_qsl(init_data))
        sign = data.pop("hash", "")
        text = "\n".join(f"{k}={v}" for k, v in sorted(data.items()))
        key = hmac.new(b"WebAppData", TOKEN.encode(), hashlib.sha256).digest()
        if not hmac.compare_digest(hmac.new(key, text.encode(), hashlib.sha256).hexdigest(), sign):
            raise web.HTTPForbidden()
        if time.time() - int(data["auth_date"]) > 86400:
            raise web.HTTPForbidden()
        return json.loads(data["user"])["id"]


    CORS = {"Access-Control-Allow-Origin": "*", "Access-Control-Allow-Headers": "Content-Type"}


    async def options(_):
        return web.Response(headers=CORS)


    TR = dict(zip("абвгдеёжзийклмнопрстуфхцчшщъыьэюяғӣқӯҳҷ",
        "a b v g d e yo zh z i y k l m n o p r s t u f kh ts ch sh sch _ y _ e yu ya gh i q u h j".split()))


    def slug(name):
        text = "".join(TR.get(ch, ch) for ch in str(name).lower()).replace("_", "")
        return re.sub(r"[^a-z0-9]+", "-", text).strip("-")[:30] or "love"


    def free_path(sender, to):
        """idiev/aysha-k7m2qx: случайный код, чтобы ссылку нельзя было угадать"""
        a = slug(sender)
        if a in ("api", "s"):
            a += "-1"
        while True:
            code = "".join(secrets.choice("abcdefghjkmnpqrstuvwxyz23456789") for _ in range(6))
            sid = f"{a}/{slug(to)}-{code}"
            if sid not in db["links"]:
                return sid


    async def create(request):
        d = await request.json()
        uid = check_user(d.get("initData", ""))
        days, page = str(d.get("days")), d.get("html", "")
        rid = str(d.get("rid", ""))
        if days not in PRICES or not page or not re.fullmatch(r"[a-f0-9]{32}", rid):
            raise web.HTTPBadRequest()
        async with lock:
            sid = next((i for i, l in db["links"].items()
                        if l["user"] == uid and l.get("rid") == rid), None)
            if not sid:  # повторное нажатие не списывает деньги дважды
                sid = free_path(d.get("from", ""), d.get("to", ""))
                price = PRICES[days]
                if balance(uid) < price:
                    return web.json_response({"need": price - balance(uid)}, status=402, headers=CORS)
                await gh_put(f"surprises/{sid}/index.html", page.encode())
                new = copy.deepcopy(db)
                new["users"][str(uid)] = balance(uid) - price
                new["links"][sid] = {"user": uid, "rid": rid, "created": time.time(),
                                     "expires": time.time() + int(days) * 86400 if int(days) else 0,
                                     "to": str(d.get("to", ""))[:30], "kind": str(d.get("kind", ""))[:12]}
                await save(new)
        url = f"{PUBLIC}/{sid}"
        try:
            await bot.send_message(uid, f"💌 Ваша ссылка-сюрприз:\n{url}")
        except Exception:
            logging.exception("не удалось отправить ссылку")
        return web.json_response({"url": url}, headers=CORS)


    names = {}  # uid -> (имя, username), кэш на время работы бота


    async def user_name(uid):
        if uid not in names:
            try:
                ch = await bot.get_chat(uid)
                names[uid] = (ch.full_name or "", ch.username or "")
            except Exception:
                return "", ""
        return names[uid]


    async def admin_users():
        """Все пользователи, у которых есть ссылки (только для админа)."""
        now = time.time()
        by = {}
        for sid, l in list(db["links"].items()):
            exp = l.get("expires", 0)
            by.setdefault(l["user"], []).append({
                "url": f"{PUBLIC}/{sid}",
                "to": l.get("to") or sid.split("/")[-1].rsplit("-", 1)[0],
                "created": l.get("created", 0), "expired": bool(exp and exp <= now)})
        order = sorted(by, key=lambda u: max(x["created"] for x in by[u]), reverse=True)
        sem = asyncio.Semaphore(10)

        async def one(u):
            async with sem:
                name, username = await user_name(u)
            return {"id": u, "name": name, "username": username, "balance": balance(u),
                    "links": sorted(by[u], key=lambda x: x["created"], reverse=True)}

        return await asyncio.gather(*(one(u) for u in order))


    async def api_profile(request):
        """Баланс и проекты (ссылки) владельца для вкладки «Профиль» в мини-приложении."""
        d = await request.json()
        uid = check_user(d.get("initData", ""))
        now = time.time()
        items = []
        for sid, l in db["links"].items():
            if l["user"] != uid:
                continue
            exp = l.get("expires", 0)
            items.append({"sid": sid, "url": f"{PUBLIC}/{sid}",
                          "to": l.get("to") or sid.split("/")[-1].rsplit("-", 1)[0],
                          "kind": l.get("kind", ""), "created": l.get("created", 0),
                          "expires": exp, "expired": bool(exp and exp <= now)})
        items.sort(key=lambda x: x["created"], reverse=True)
        res = {"balance": balance(uid), "links": items[:100]}
        if uid == ADMIN:  # uid берётся из проверенной подписи Telegram
            res["users"] = await admin_users()
        return web.json_response(res, headers=CORS)


    async def api_delete(request):
        """Владелец удаляет свою ссылку: страница перестаёт открываться, файл стирается."""
        d = await request.json()
        uid = check_user(d.get("initData", ""))
        sid = str(d.get("sid", "")).removeprefix(PUBLIC + "/")
        async with lock:
            if db["links"].get(sid, {}).get("user") != uid:
                raise web.HTTPNotFound(text="not found")
            new = copy.deepcopy(db)
            del new["links"][sid]
            await save(new)
        try:
            await gh_delete(f"surprises/{sid}/index.html")
        except Exception:
            logging.exception("не удалось стереть файл сюрприза")
        return web.json_response({"ok": True}, headers=CORS)


    async def send_file(request):
        d = await request.json()
        uid = check_user(d.get("initData", ""))
        sid = str(d.get("url", "")).removeprefix(PUBLIC + "/")
        if db["links"].get(sid, {}).get("user") != uid:
            raise web.HTTPForbidden()
        data = await gh("GET", f"surprises/{sid}/index.html", raw=True)
        await bot.send_document(uid, BufferedInputFile(data, "syrpriz.html"))
        return web.json_response({"ok": True}, headers=CORS)


    async def view(request):
        sid = f"{request.match_info['sender']}/{request.match_info['to']}"
        link = db["links"].get(sid)
        if not link:
            raise web.HTTPNotFound(text="Ссылка не найдена")
        if link["expires"] and time.time() >= link["expires"]:
            raise web.HTTPGone(text="Срок действия ссылки закончился 💔")
        data = await gh("GET", f"surprises/{sid}/index.html", raw=True)
        return web.Response(body=data, content_type="text/html", charset="utf-8", headers={
            "Cache-Control": "no-store",
            "Content-Security-Policy": "sandbox allow-scripts allow-downloads allow-popups allow-modals"})


    _ans_hits = {}

    def link_for(d):
        """Ссылка по sid из страницы-сюрприза + защита от спама."""
        sid = str(d.get("sid", ""))
        link = db["links"].get(sid)
        if not link:
            raise web.HTTPNotFound(text="not found")
        if link["expires"] and time.time() >= link["expires"]:
            raise web.HTTPGone(text="expired")
        now = time.time()
        hits = [t for t in _ans_hits.get(sid, []) if now - t < 3600]
        if len(hits) >= 12:
            raise web.HTTPTooManyRequests(text="slow down")
        _ans_hits[sid] = hits + [now]
        return link

    def times(n):
        return "раза" if n % 10 in (2, 3, 4) and n % 100 not in (12, 13, 14) else "раз"


    async def answer(request):
        """Страница-сюрприз сообщает владельцу ответ: куда и когда, сколько раз убегало «Нет»."""
        d = await request.json()
        link = link_for(d)
        try:
            nos = max(0, min(999, int(d.get("nos") or 0)))
        except (TypeError, ValueError):
            nos = 0
        to = str(d.get("to", ""))[:30] or "Она"
        where = str(d.get("where", ""))[:30]
        when = str(d.get("when", ""))[:60]
        tail = (f"Кнопка «Нет» убегала {nos} {times(nos)} 😄" if nos else "«Нет» даже не трогала 😍")
        await bot.send_message(link["user"],
                               f"💌 Ответ на твой сюрприз!\n\n{to} согласилась: {where}\n🗓 {when}\n\n{tail}")
        return web.json_response({"ok": True}, headers=CORS)


    async def ticket(request):
        """Билет-приглашение приходит владельцу в бот (PNG документом, без потери качества)."""
        d = await request.json()
        link = link_for(d)
        raw = str(d.get("png", ""))
        if not raw.startswith("data:image/png;base64,") or len(raw) > 12_000_000:
            raise web.HTTPBadRequest(text="bad png")
        data = base64.b64decode(raw.split(",", 1)[1])
        to = str(d.get("to", ""))[:30]
        await bot.send_document(link["user"], BufferedInputFile(data, "invitation.png"),
                                caption=f"🎟 Билет-приглашение{' для ' + to if to else ''}. Можно переслать ей 💖")
        return web.json_response({"ok": True}, headers=CORS)


    async def main():
        nonlocal http, db
        http = aiohttp.ClientSession()
        raw = await gh("GET", "db.json", raw=True)
        if raw:
            db = json.loads(raw)
        try:  # вместо синей кнопки «Меню» — кнопка, открывающая мини-апп
            await bot.set_chat_menu_button(menu_button=MenuButtonWebApp(
                text=MENU_BUTTON_TEXT, web_app=WebAppInfo(url=WEBAPP)))
        except Exception:
            logging.exception("не удалось поставить кнопку мини-аппа")
        _SURPRISE.update(loop=asyncio.get_running_loop(), create=create, file=send_file, view=view,
                         answer=answer, ticket=ticket, profile=api_profile, delete=api_delete)
        asyncio.create_task(publish_user_count())
        await dp.start_polling(bot, handle_signals=False)


    asyncio.run(main())


def start_surprise() -> None:
    if not os.environ.get("SURPRISE_BOT_TOKEN"):
        log.warning("SURPRISE_BOT_TOKEN не задан, сюрприз-бот выключен")
        return

    def run():
        try:
            surprise_service()
        except Exception:
            log.exception("Сюрприз-бот остановился")
        finally:
            _SURPRISE.clear()

    threading.Thread(target=run, daemon=True).start()


def make_receipt(zal: str, num: int, items: list, total: int) -> bytes:
    """Чек фазо в формате 80 мм. items: [(название, количество, цена за порцию)]."""
    pdf = FPDF(format=(80, 85 + 7 * len(items)))
    pdf.set_margins(4, 5, 4)
    pdf.set_auto_page_break(False)
    pdf.add_font("Amiri", "", str(FONTS["amiri"]))
    pdf.add_font("Amiri", "B", str(FONTS["amiri_b"]))
    pdf.add_page()
    nl = {"new_x": XPos.LMARGIN, "new_y": YPos.NEXT}
    now = dt.datetime.now(ZoneInfo("Asia/Dushanbe")).strftime("%d.%m.%Y %H:%M")
    pdf.set_font("Amiri", "B", 15)
    pdf.cell(72, 8, "ФАЗО РЕСТОРАН", align="C", **nl)
    pdf.set_font("Amiri", "", 10)
    pdf.cell(72, 6, "Чек", align="C", **nl)
    pdf.cell(72, 6, f"Зал: {zal}   Стол номер №{num}", align="C", **nl)
    pdf.cell(72, 6, now, align="C", **nl)
    pdf.ln(1)
    pdf.set_draw_color(*GOLD)
    y = pdf.get_y()
    pdf.line(4, y, 76, y)
    pdf.ln(2)
    for name, q, price in items:
        pdf.cell(38, 6, name[:28])
        pdf.cell(18, 6, f"{q} × {price}", align="R")
        pdf.cell(16, 6, f"{q * price}", align="R", **nl)
    pdf.ln(1)
    y = pdf.get_y()
    pdf.line(4, y, 76, y)
    pdf.set_font("Amiri", "B", 13)
    pdf.cell(72, 9, f"ИТОГО: {total} ₽", align="R", **nl)
    pdf.set_font("Amiri", "", 10)
    pdf.cell(72, 6, "Спасибо за визит!", align="C", **nl)
    return bytes(pdf.output())


_FAZO: dict = {}


def fazo_seed() -> dict:
    """Начальное меню чайханы, если в репозитории ещё нет menu.json."""
    groups = [
        [("Плов таджикский", 55), ("Оши софи", 60), ("Кабули плов", 65), ("Манту", 45)],
        [("Шашлык из баранины", 75), ("Шашлык из говядины", 70), ("Шашлык из курицы", 55), ("Люля-кебаб", 60)],
        [("Шурпа", 45), ("Мастоба", 35), ("Оши палов", 40)],
        [("Салат «Ачичук»", 20), ("Салат «Шакараоб»", 18), ("Салат овощной", 22), ("Салат «Фазо»", 28)]]
    halves = {"0-0", "0-1", "0-2", "2-0", "2-1", "2-2"}
    dishes = [{"id": f"{i}-{j}", "cat": str(i), "name": n, "price": p,
               "half": (p + 1) // 2 if f"{i}-{j}" in halves else 0}
              for i, g in enumerate(groups) for j, (n, p) in enumerate(g)]
    return {"cats": [], "tables": [], "dishes": dishes}


def fazo_service() -> None:
    """Третий бот: меню чайханы «Фазо», заказы, официанты, счета, столы и статистика."""
    import base64
    import io
    import secrets

    import aiohttp
    import qrcode
    from aiohttp import web
    from aiogram import Bot, Dispatcher, F
    from aiogram.filters import Command, CommandStart
    from aiogram.types import (BufferedInputFile, CallbackQuery, InlineKeyboardButton,
                               InlineKeyboardMarkup, MenuButtonWebApp, Message, WebAppInfo)

    TOKEN = os.getenv("FAZO_TOKEN") or os.environ["FAZO_BOT_TOKEN"]
    ADMINS = {int(x) for x in (os.getenv("FAZO_ADMIN_IDS") or os.environ["ADMIN_ID"]).split(",")}
    REPO, GH = os.getenv("FAZO_REPO") or os.environ["GH_REPO"], os.getenv("FAZO_GH_TOKEN") or os.environ["GH_TOKEN"]     # закрытый репозиторий данных
    URL = (os.getenv("FAZO_URL") or os.getenv("PUBLIC_URL") or MINIAPP_URL).rstrip("/") + "/fazo"                             # https://домен-bothost
    bot, dp, lock, images = Bot(TOKEN), Dispatcher(), asyncio.Lock(), {}
    cache = {"data": None, "sha": None}
    # Всё, что должно пережить перезапуск бота, лежит в staff.json репозитория.
    staff = {"users": {}, "waiters": [], "sales": [], "orders": {}, "table_waiter": {},
             "table_waiter_name": {}, "table_epoch": {}, "bill_msgs": {}, "open_items": {}}
    staff_sha = {"sha": None}
    staff_lock = asyncio.Lock()
    # Ссылки на разделы staff: при загрузке из файла содержимое обновляется на месте, ссылки не меняются.
    orders, table_waiter, table_waiter_name = staff["orders"], staff["table_waiter"], staff["table_waiter_name"]
    table_epoch, bill_msgs, open_items = staff["table_epoch"], staff["bill_msgs"], staff["open_items"]
    last, last_call, last_bill = {}, {}, {}   # временные лимиты, в файл не пишутся
    WELCOME_TEXT = "Добро пожаловать в Фазо Ресторан!\n\nОткройте наше меню и заказывайте с кнопкой «Меню» внизу экрана."
    WAITER_TEXT = "Добро пожаловать в Фазо!\n\nТеперь вы работаете официантом. Следите за заказами. Удачи вам!"
    CLOSED_TEXT = "Счёт по этому столу закрыт. Отсканируйте QR-код заново, чтобы сделать новый заказ"
    STATUS_LABEL = {"accepted": "принят", "cooking": "готовится", "served": "подан"}
    TZ = ZoneInfo("Asia/Dushanbe")

    async def gh(method, path, raw=False, **kw):
        h = {"Authorization": f"Bearer {GH}", "Accept": "application/vnd.github.raw+json" if raw else "application/vnd.github+json"}
        async with aiohttp.ClientSession(headers=h) as s:
            async with s.request(method, f"https://api.github.com/repos/{REPO}/contents/{path}", **kw) as r:
                r.raise_for_status()
                return await (r.read() if raw else r.json())

    async def put(path, content, sha=None):
        body = {"message": f"bot: {path}", "content": base64.b64encode(content).decode()}
        if sha: body["sha"] = sha
        return await gh("PUT", path, json=body)

    def dump(d):
        return json.dumps(d, ensure_ascii=False, indent=1).encode()

    def staff_ids():
        return ADMINS | set(staff["waiters"])

    async def init():
        try:
            f = await gh("GET", "menu.json")
            cache.update(data=json.loads(base64.b64decode(f["content"])), sha=f["sha"])
        except aiohttp.ClientResponseError as e:
            if e.status != 404: raise
            data = fazo_seed()
            r = await put("menu.json", dump(data))
            cache.update(data=data, sha=r["content"]["sha"])

    async def load_staff():
        try:
            f = await gh("GET", "staff.json")
        except aiohttp.ClientResponseError as e:
            if e.status != 404: raise
            return
        data = json.loads(base64.b64decode(f["content"]))
        for k, v in data.items():
            if isinstance(staff.get(k), dict):
                staff[k].clear(); staff[k].update(v)
            else:
                staff[k] = v
        staff_sha["sha"] = f["sha"]

    async def save_staff():
        r = await put("staff.json", dump(staff), staff_sha["sha"])
        staff_sha["sha"] = r["content"]["sha"]

    async def persist():
        try:
            async with staff_lock:
                await save_staff()
        except Exception:
            logging.exception("staff.json: не удалось сохранить данные")

    async def register(u):
        uid, name = str(u.id), (u.full_name or u.username or str(u.id))[:60]
        info = staff["users"].get(uid)
        if info and info.get("name") == name and info.get("username") == (u.username or ""):
            return
        try:
            async with staff_lock:
                staff["users"][uid] = {"name": name, "username": u.username or "",
                                       "joined": info["joined"] if info else int(time.time())}
                await save_staff()
        except Exception:
            logging.exception("staff.json: не удалось сохранить пользователя %s", uid)

    def users_markup():
        items = sorted(staff["users"].items(), key=lambda kv: kv[1].get("joined", 0), reverse=True)[:50]
        rows = []
        for uid, info in items:
            mark = " ✅ официант" if int(uid) in staff["waiters"] else ""
            rows.append([InlineKeyboardButton(text=f"{info['name']} ({uid}){mark}"[:64],
                                              callback_data=f"wt:{uid}")])
        return InlineKeyboardMarkup(inline_keyboard=rows or [[InlineKeyboardButton(text="Пока нет пользователей", callback_data="noop")]])

    async def change(fn):
        async with lock:
            data = json.loads(json.dumps(cache["data"]))
            fn(data)
            r = await put("menu.json", dump(data), cache["sha"])
            cache.update(data=data, sha=r["content"]["sha"])

    def check_admin(init_data):
        d = dict(parse_qsl(init_data))
        got = d.pop("hash", "")
        key = hmac.new(b"WebAppData", TOKEN.encode(), hashlib.sha256).digest()
        s = "\n".join(f"{k}={v}" for k, v in sorted(d.items()))
        if not hmac.compare_digest(hmac.new(key, s.encode(), hashlib.sha256).hexdigest(), got): return 0
        if time.time() - int(d.get("auth_date", 0)) > 86400: return 0
        uid = json.loads(d.get("user", "{}")).get("id")
        return uid if uid in ADMINS else 0

    async def menu(r):
        return web.json_response({"cats": cache["data"]["cats"], "dishes": cache["data"]["dishes"],
                                  "catimg": cache["data"].get("catimg", {})})

    async def image(r):
        name = r.match_info["name"]
        if not re.fullmatch(r"(?:x\d+|k[0-4c][\w-]*)\.jpg", name): raise web.HTTPNotFound()
        if name not in images:
            images[name] = await gh("GET", f"img/{name}", raw=True)
        return web.Response(body=images[name], content_type="image/jpeg")

    # ---- заказы: текст, статус и кнопки
    def order_text(o):
        text = o["text"]
        if o["waiter"]:
            text += f"\n\n✅ Заказ принял: {o['waiter']}\nСтатус: {STATUS_LABEL[o['status']]}"
        return text

    def order_kb(o):
        if o["status"] == "accepted":
            return InlineKeyboardMarkup(inline_keyboard=[[
                InlineKeyboardButton(text="🍳 Готовится", callback_data=f"st:{o['oid']}:c"),
                InlineKeyboardButton(text="🍽 Подано", callback_data=f"st:{o['oid']}:s")]])
        if o["status"] == "cooking":
            return InlineKeyboardMarkup(inline_keyboard=[[
                InlineKeyboardButton(text="🍽 Подано", callback_data=f"st:{o['oid']}:s")]])
        if o["status"] == "new":
            return InlineKeyboardMarkup(inline_keyboard=[[
                InlineKeyboardButton(text="✅ Принять", callback_data=f"ok:{o['oid']}")]])
        return None

    async def refresh_order(o):
        for chat_id, mid in o["sent"]:
            try:
                await bot.edit_message_text(chat_id=chat_id, message_id=mid, text=order_text(o), reply_markup=order_kb(o))
            except Exception:
                logging.exception("не удалось обновить заказ у %s", chat_id)

    async def order(r):
        o, data = await r.json(), cache["data"]
        t = next((t for t in data["tables"] if t["id"] == o.get("t")), None)
        if not t: return web.json_response({"error": "Стол не найден"}, status=400)
        if o.get("e") != table_epoch.get(t["id"], 0): return web.json_response({"error": CLOSED_TEXT}, status=409)
        dishes = {d["id"]: d for d in data["dishes"]}
        lines, items, total, unknown = [], [], 0, []
        for key, q in (o.get("i") or {}).items():
            half = key.endswith("-h")
            base = key[:-2] if half else key
            # клиент шлёт "<категория>-<id>" (например 2-x1798...), в меню id без префикса категории
            d = dishes.get(base) or dishes.get(base.split("-", 1)[-1])
            price = d and (d.get("half") if half else d["price"])
            if price and type(q) is int and 0 < q <= 50:
                total += price * q
                lines.append(f'{d["name"]}{" (пол порции)" if half else ""} × {q} = {price*q} ₽')
                items.append((d["name"] + (" (пол)" if half else ""), q, price))
            elif q:
                unknown.append(key)   # блюда нет в меню сервера или у него нет такой порции
        if unknown:
            log.warning("fazo: блюда не найдены в меню: %s", unknown)
            return web.json_response({"error": "Некоторых блюд уже нет в меню. Обновите страницу и выберите заново"}, status=400)
        if not lines: return web.json_response({"error": "Заказ пуст"}, status=400)
        note = str(o.get("n") or "").strip()[:200]
        text = (f'🔔 Зал: {t["hall"]}\nСтол номер №{t["num"]}\n\nЗаказ:\n' + "\n".join(lines)
                + f"\n\nИтого: {total} ₽" + (f"\n\n💬 Комментарий: {note}" if note else ""))
        oid = secrets.token_hex(4)
        rec = {"oid": oid, "text": text, "sent": [], "waiter": None, "waiter_id": None, "status": "new",
               "table": t["id"], "label": f'{t["hall"]}, стол №{t["num"]}', "time": time.time()}
        for a in staff_ids():
            try:
                msg = await bot.send_message(a, text, reply_markup=order_kb(rec))
                rec["sent"].append((a, msg.message_id))
            except Exception:
                logging.exception("admin/waiter %s", a)
        if not rec["sent"]: return web.json_response({"error": "Позовите официанта"}, status=502)
        now = time.time()
        for k in [k for k, v in orders.items() if now - v["time"] > 86400]:
            del orders[k]
        orders[oid] = rec
        open_items.setdefault(t["id"], []).extend(items)
        await persist()
        return web.json_response({"ok": True, "id": oid})

    async def bill(r):
        o = await r.json()
        t = next((t for t in cache["data"]["tables"] if t["id"] == o.get("t")), None)
        if not t: return web.json_response({"error": "Стол не найден"}, status=400)
        if o.get("e") != table_epoch.get(t["id"], 0): return web.json_response({"error": CLOSED_TEXT}, status=409)
        items = open_items.get(t["id"])
        if not items: return web.json_response({"error": "Заказов пока нет"}, status=400)
        now = time.time()
        if now - last_bill.get(t["id"], 0) < 30:
            return web.json_response({"error": "Счёт уже запрошен, подождите немного"}, status=429)
        wid = table_waiter.get(t["id"])
        # Просьбу получает официант, принявший заказ этого стола; иначе — все официанты и админы.
        targets = ({wid} if wid in staff_ids() else staff_ids()) | ADMINS
        total = sum(q * p for _, q, p in items)
        pdf = make_receipt(t["hall"], t["num"], items, total)
        text = f'🧾 Клиент, стол номер №{t["num"]}, просит счёт\nЗал: {t["hall"]}'
        sent, sent_msgs = 0, []
        close_kb = InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(
            text="✅ Закрыть счёт", callback_data=f"cb:{t['id']}")]])
        for a in targets:
            try:
                if a in ADMINS:   # админ получает чек и печатает его
                    m = await bot.send_document(a, BufferedInputFile(pdf, f'chek-stol-{t["num"]}.pdf'),
                                                caption=f"{text}\nИтого: {total} ₽", reply_markup=close_kb)
                else:
                    m = await bot.send_message(a, text, reply_markup=close_kb)
                sent_msgs.append((a, m.message_id))
                sent += 1
            except Exception:
                logging.exception("bill to %s", a)
        if not sent: return web.json_response({"error": "Позовите официанта"}, status=502)
        bill_msgs[t["id"]] = sent_msgs
        staff["sales"].append({"t": now, "table": t["id"], "total": total, "items": items})
        open_items.pop(t["id"], None)   # следующие заказы этого стола пойдут в новый счёт
        last_bill[t["id"]] = now
        await persist()
        # Клиент получает чек сразу и видит, какой официант сейчас подойдёт.
        return web.json_response({"ok": True, "num": t["num"], "waiter": table_waiter_name.get(t["id"], ""),
                                  "pdf": base64.b64encode(pdf).decode()})

    async def call(r):
        o = await r.json()
        t = next((t for t in cache["data"]["tables"] if t["id"] == o.get("t")), None)
        if not t: return web.json_response({"error": "Стол не найден"}, status=400)
        now = time.time()
        if o.get("e") != table_epoch.get(t["id"], 0): return web.json_response({"error": CLOSED_TEXT}, status=409)
        if now - last_call.get(t["id"], 0) < 30:
            return web.json_response({"error": "Официант уже вызван, подождите немного"}, status=429)
        wid = table_waiter.get(t["id"])
        # Если по этому столу уже принял заказ официант, зовём его; иначе — всех официантов и админов.
        targets = {wid} if wid in staff_ids() else staff_ids()
        text = f'🛎 Клиент, стол номер №{t["num"]}, вызывает вас\nЗал: {t["hall"]}'
        sent = 0
        for a in targets:
            try:
                await bot.send_message(a, text); sent += 1
            except Exception:
                logging.exception("call to %s", a)
        if not sent: return web.json_response({"error": "Позовите официанта"}, status=502)
        last_call[t["id"]] = now
        return web.json_response({"ok": True})

    async def epoch(r):
        tid = (await r.json()).get("t")
        if not any(t["id"] == tid for t in cache["data"]["tables"]): return web.json_response({"error": "Стол не найден"}, status=400)
        return web.json_response({"epoch": table_epoch.get(tid, 0)})

    async def status(r):
        o = orders.get(r.match_info["id"])
        if not o: return web.json_response({"error": "Заказ не найден"}, status=404)
        return web.json_response({"accepted": bool(o["waiter"]), "waiter": o["waiter"] or "", "status": o["status"]})

    async def api(r):
        b = await r.json()
        uid = check_admin(b.get("auth", ""))
        if not uid: return web.json_response({"error": "Нет доступа"}, status=403)
        act, i = b.get("act"), b.get("id")
        price, half = int(b.get("price") or 0), int(b.get("half") or 0)
        name = str(b.get("name", "")).strip()[:60]
        if act in ("add", "price") and (price <= 0 or half < 0):
            return web.json_response({"error": "Неверная цена"}, status=400)
        if act in ("add", "newcat", "newtable") and not name:
            return web.json_response({"error": "Заполните название"}, status=400)
        if act == "add":
            new = f"x{int(time.time()*1000)}"
            img = base64.b64decode(b["photo"].split(",")[-1])
            await put(f"img/{new}.jpg", img)
            d = {"id": new, "cat": str(b["cat"]), "name": name, "desc": str(b.get("desc", ""))[:300],
                 "price": price, "half": half, "img": f"img/{new}.jpg"}
            await change(lambda m: m["dishes"].append(d))
        elif act == "price":
            def upd(m):
                for x in m["dishes"]:
                    if x["id"] == i: x.update(price=price, half=half)
            await change(upd)
        elif act == "del":
            await change(lambda m: m.update(dishes=[x for x in m["dishes"] if x["id"] != i]))
        elif act == "newcat":
            await change(lambda m: m["cats"].append({"id": f"c{int(time.time())}", "name": name}))
        elif act == "newtable":
            num = int(b.get("num") or 0)
            await change(lambda m: m["tables"].append({"id": secrets.token_hex(6), "hall": name, "num": num}))
        elif act == "deltable":
            await change(lambda m: m.update(tables=[x for x in m["tables"] if x["id"] != i]))
        elif act == "catphoto":
            key = str(i or "")
            if not re.fullmatch(r"[0-4]|c\d+", key) or not b.get("photo"):
                return web.json_response({"error": "Выберите каталог и фото"}, status=400)
            # новое имя файла при каждой загрузке: GitHub не перезаписывает без sha
            path = f"img/k{key}-{int(time.time()*1000)}.jpg"
            await put(path, base64.b64decode(b["photo"].split(",")[-1]))
            def upd(m):
                m.setdefault("catimg", {})[key] = path
            await change(upd)
        elif act == "qr":
            t = next(x for x in cache["data"]["tables"] if x["id"] == i)
            buf = io.BytesIO()
            qrcode.make(f"{URL}?table={i}").save(buf, "PNG")
            await bot.send_document(uid, BufferedInputFile(buf.getvalue(), f'stol-{t["num"]}.png'),
                                    caption=f'{t["hall"]}, стол {t["num"]}')
        return web.json_response({**cache["data"], "url": URL})

    # ---- команды и кнопки бота
    def table_status(tid):
        if tid in bill_msgs: return "🧾 просит счёт"
        if open_items.get(tid): return "🔔 есть заказ"
        return "✅ свободен"

    def tables_markup():
        rows = []
        for t in cache["data"]["tables"][:60]:
            w = table_waiter_name.get(t["id"])
            text = f'{t["hall"]} №{t["num"]} · {table_status(t["id"])}' + (f' · {w}' if w else '')
            rows.append([InlineKeyboardButton(text=text[:64], callback_data=f"tb:{t['id']}")])
        rows.append([InlineKeyboardButton(text="🔄 Обновить", callback_data="tbl")])
        return InlineKeyboardMarkup(inline_keyboard=rows)

    @dp.message(CommandStart())
    async def start(m: Message):
        await register(m.from_user)
        if m.from_user.id in ADMINS:
            btn = InlineKeyboardButton(text="⚙️ Админ-панель", web_app=WebAppInfo(url=f"{URL}/admin"))
            return await m.answer("Панель администратора.\nКоманды: /users — пользователи и официанты, "
                                  "/tables — столы, /stats — статистика, /closeall — закрыть все счета",
                                  reply_markup=InlineKeyboardMarkup(inline_keyboard=[[btn]]))
        btn = InlineKeyboardButton(text="🍽 Открыть меню", web_app=WebAppInfo(url=URL))
        await m.answer(WELCOME_TEXT, reply_markup=InlineKeyboardMarkup(inline_keyboard=[[btn]]))

    @dp.message(Command("users"))
    async def users_cmd(m: Message):
        if m.from_user.id not in ADMINS:
            return
        await m.answer("👥 Пользователи. Нажмите на имя, чтобы назначить или снять официанта:",
                       reply_markup=users_markup())

    @dp.message(Command("tables"))
    async def tables_cmd(m: Message):
        if m.from_user.id not in staff_ids():
            return
        await m.answer("🪑 Столы. Нажмите на стол, чтобы увидеть заказ и счёт:", reply_markup=tables_markup())

    @dp.callback_query(F.data == "tbl")
    async def tables_refresh(c: CallbackQuery):
        if c.from_user.id not in staff_ids():
            return await c.answer("Нет доступа", show_alert=True)
        await c.message.edit_reply_markup(reply_markup=tables_markup())
        await c.answer()

    @dp.callback_query(F.data.startswith("tb:"))
    async def table_detail(c: CallbackQuery):
        if c.from_user.id not in staff_ids():
            return await c.answer("Нет доступа", show_alert=True)
        tid = c.data.split(":", 1)[1]
        t = next((t for t in cache["data"]["tables"] if t["id"] == tid), None)
        if not t:
            return await c.answer("Стол не найден", show_alert=True)
        items = open_items.get(tid) or []
        total = sum(q * p for _, q, p in items)
        body = "\n".join(f"• {n} × {q} = {q * p} ₽" for n, q, p in items) + f"\n\nИтого: {total} ₽" if items else "Заказов нет"
        text = (f"🪑 {t['hall']}, стол №{t['num']}\nСтатус: {table_status(tid)}\n"
                f"Официант: {table_waiter_name.get(tid) or 'не назначен'}\n\n{body}")
        rows = []
        if items:
            rows.append([InlineKeyboardButton(text="🧾 Чек (PDF)", callback_data=f"tpdf:{tid}")])
        rows.append([InlineKeyboardButton(text="✅ Закрыть счёт", callback_data=f"cb:{tid}")])
        rows.append([InlineKeyboardButton(text="⬅️ К столам", callback_data="tbl")])
        await c.message.answer(text, reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))
        await c.answer()

    @dp.callback_query(F.data.startswith("tpdf:"))
    async def table_pdf(c: CallbackQuery):
        if c.from_user.id not in staff_ids():
            return await c.answer("Нет доступа", show_alert=True)
        tid = c.data.split(":", 1)[1]
        items = open_items.get(tid)
        t = next((t for t in cache["data"]["tables"] if t["id"] == tid), None)
        if not items or not t:
            return await c.answer("Заказов нет", show_alert=True)
        total = sum(q * p for _, q, p in items)
        pdf = make_receipt(t["hall"], t["num"], items, total)
        await bot.send_document(c.from_user.id, BufferedInputFile(pdf, f'chek-stol-{t["num"]}.pdf'),
                                caption=f'Чек стола №{t["num"]}, итого {total} ₽')
        await c.answer()

    @dp.message(Command("stats"))
    async def stats_cmd(m: Message):
        if m.from_user.id not in ADMINS:
            return
        def day(ts):
            return dt.datetime.fromtimestamp(ts, TZ).date()
        def summary(ss):
            total = sum(s["total"] for s in ss)
            return total, len(ss), (total // len(ss) if ss else 0)
        today = dt.datetime.now(TZ).date()
        today_sales = [s for s in staff["sales"] if day(s["t"]) == today]
        tot, n, avg = summary(today_sales)
        atot, an, aavg = summary(staff["sales"])
        counts = {}
        for s in today_sales:
            for name, q, _ in s["items"]:
                counts[name] = counts.get(name, 0) + q
        top = sorted(counts.items(), key=lambda kv: -kv[1])[:5]
        top_txt = "\n".join(f"{i}. {name} — {q} шт." for i, (name, q) in enumerate(top, 1)) or "нет продаж"
        await m.answer(f"📊 Статистика\n\nСегодня: {n} счетов, выручка {tot} ₽, средний чек {avg} ₽\n"
                       f"За всё время: {an} счетов, выручка {atot} ₽, средний чек {aavg} ₽\n\n"
                       f"Топ блюд сегодня:\n{top_txt}")

    @dp.callback_query(F.data.startswith("wt:"))
    async def toggle_waiter(c: CallbackQuery):
        if c.from_user.id not in ADMINS:
            return await c.answer("Нет доступа", show_alert=True)
        uid = int(c.data.split(":", 1)[1])
        try:
            async with staff_lock:
                if uid in staff["waiters"]:
                    staff["waiters"].remove(uid)
                    on = False
                else:
                    staff["waiters"].append(uid)
                    on = True
                await save_staff()
        except Exception:
            logging.exception("staff.json: не удалось сохранить официантов")
            return await c.answer("Не удалось сохранить, попробуйте ещё раз", show_alert=True)
        if on:
            try:
                await bot.send_message(uid, WAITER_TEXT)
            except Exception:
                logging.exception("не удалось написать официанту %s", uid)
        await c.message.edit_reply_markup(reply_markup=users_markup())
        await c.answer("Назначен официантом" if on else "Снят с должности официанта")

    async def close_table(tid):
        msgs = bill_msgs.pop(tid, [])
        table_epoch[tid] = table_epoch.get(tid, 0) + 1   # старые запросы стола теперь отклоняются
        open_items.pop(tid, None)
        table_waiter.pop(tid, None)
        table_waiter_name.pop(tid, None)
        last_bill.pop(tid, None)
        for chat_id, mid in msgs:
            try:
                await bot.edit_message_reply_markup(chat_id=chat_id, message_id=mid, reply_markup=None)
            except Exception:
                logging.exception("не удалось убрать кнопку у %s", chat_id)

    def open_tables():
        return sorted(set(open_items) | set(bill_msgs))

    @dp.message(Command("closeall"))
    async def closeall_cmd(m: Message):
        if m.from_user.id not in ADMINS:
            return
        tids = open_tables()
        if not tids:
            return await m.answer("Открытых счетов нет.")
        kb = InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text=f"✅ Да, закрыть {len(tids)} счетов", callback_data="cz:yes")],
            [InlineKeyboardButton(text="Отмена", callback_data="cz:no")]])
        await m.answer(f"Закрыть все открытые счета ({len(tids)} столов)? Гости смогут сделать новый заказ, отсканировав QR.",
                       reply_markup=kb)

    @dp.callback_query(F.data.startswith("cz:"))
    async def closeall_cb(c: CallbackQuery):
        if c.from_user.id not in ADMINS:
            return await c.answer("Нет доступа", show_alert=True)
        if c.data == "cz:no":
            return await c.message.edit_text("Отменено.")
        tids = open_tables()
        for tid in tids:
            await close_table(tid)
        await persist()
        await c.message.edit_text(f"✅ Закрыто счетов: {len(tids)}. Столы свободны.")
        await c.answer()

    @dp.callback_query(F.data.startswith("cb:"))
    async def close_bill(c: CallbackQuery):
        if c.from_user.id not in staff_ids():
            return await c.answer("Нет доступа", show_alert=True)
        await close_table(c.data.split(":", 1)[1])
        await persist()
        await c.answer("Счёт закрыт, стол свободен")

    @dp.callback_query(F.data.startswith("ok:"))
    async def accept_order(c: CallbackQuery):
        if c.from_user.id not in staff_ids():
            return await c.answer("Нет доступа", show_alert=True)
        o = orders.get(c.data.split(":", 1)[1])
        if not o:
            return await c.answer("Заказ не найден", show_alert=True)
        if o["waiter"]:
            return await c.answer(f"Уже принял: {o['waiter']}", show_alert=True)
        name = c.from_user.full_name or c.from_user.username or str(c.from_user.id)
        # Проверка и запись без await между ними: второй нажавший получит «Уже принял».
        o["waiter"], o["waiter_id"], o["status"] = name, c.from_user.id, "accepted"
        table_waiter[o["table"]] = c.from_user.id
        table_waiter_name[o["table"]] = name
        await refresh_order(o)
        await persist()
        await c.answer("Заказ принят")

    @dp.callback_query(F.data.startswith("st:"))
    async def order_status(c: CallbackQuery):
        if c.from_user.id not in staff_ids():
            return await c.answer("Нет доступа", show_alert=True)
        _, oid, act = c.data.split(":")
        o = orders.get(oid)
        if not o or not o["waiter"]:
            return await c.answer("Заказ не найден", show_alert=True)
        o["status"] = "cooking" if act == "c" else "served"
        await refresh_order(o)
        await persist()
        await c.answer("Статус обновлён")

    async def remind_loop():
        # Если заказ не принят 4 минуты, админ получает напоминание (один раз на заказ).
        while True:
            await asyncio.sleep(60)
            try:
                now = time.time()
                for o in list(orders.values()):
                    if o["waiter"] or o.get("reminded") or now - o["time"] < 240:
                        continue
                    o["reminded"] = True
                    for a in ADMINS:
                        try:
                            await bot.send_message(a, f"⏰ Заказ стола {o['label']} не принят уже 4 минуты. Проверьте официантов.")
                        except Exception:
                            logging.exception("напоминание админу %s", a)
            except Exception:
                logging.exception("remind_loop")

    async def main():
        await init()
        await load_staff()
        # Кнопка «Меню» рядом с полем ввода открывает мини-приложение с выбором блюд.
        try:
            await bot.set_chat_menu_button(menu_button=MenuButtonWebApp(text="Меню", web_app=WebAppInfo(url=URL)))
        except Exception:
            logging.exception("Не удалось задать кнопку «Меню» для фазо-бота")
        handlers = {"menu": menu, "image": image, "order": order, "status": status, "call": call, "bill": bill, "epoch": epoch, "api": api}
        _FAZO.update(loop=asyncio.get_running_loop(), **handlers)
        asyncio.create_task(remind_loop())
        await dp.start_polling(bot, handle_signals=False)

    asyncio.run(main())


def start_fazo() -> None:
    if not (os.getenv("FAZO_TOKEN") or os.getenv("FAZO_BOT_TOKEN")):
        log.warning("FAZO_TOKEN не задан, бот «Фазо» выключен")
        return

    def run():
        try:
            fazo_service()
        except Exception:
            log.exception("Бот «Фазо» остановился")
        finally:
            _FAZO.clear()

    threading.Thread(target=run, daemon=True).start()


def fazo_web(h, path: str) -> None:
    """Все адреса /fazo: страницы, меню, фото и API."""
    sub = path[len("/fazo"):].strip("/")
    if h.command == "GET" and sub in ("", "admin"):
        page = BASE / ("fazo_admin.html" if sub else "fazo.html")
        return h._send(200, page.read_bytes(), "text/html; charset=utf-8")
    name, req = None, _Req()
    if h.command == "GET" and sub == "menu.json":
        name = "menu"
    elif h.command == "GET" and sub.startswith("api/order/"):
        name, req = "status", _Req(match={"id": sub[len("api/order/"):]})
    elif h.command == "GET" and sub.startswith("img/"):
        name, req = "image", _Req(match={"name": sub[4:]})
    elif h.command == "POST" and sub in ("api/order", "api/admin", "api/call", "api/bill", "api/epoch"):
        size = int(h.headers.get("Content-Length", "0") or 0)
        if not 0 < size <= 6_000_000:
            return h._send(413, b"bad size", "text/plain")
        try:
            name = {"api/order": "order", "api/admin": "api", "api/call": "call", "api/bill": "bill", "api/epoch": "epoch"}[sub]
            req = _Req(json.loads(h.rfile.read(size)))
        except ValueError:
            return h._send(400, b"bad json", "text/plain")
    if not name:
        return h._send(404, b"not found", "text/plain")
    if not _FAZO:
        return h._send(503, b'{"error":"bot is off"}', "application/json")
    try:
        res = asyncio.run_coroutine_threadsafe(_FAZO[name](req), _FAZO["loop"]).result(timeout=60)
        h._send(res.status, res.body, res.headers.get("Content-Type", "application/json"))
    except Exception as e:
        code = getattr(e, "status", 500)
        code = code if code in (400, 403, 404) else 500
        if code == 500:
            log.exception("fazo request")
        h._send(code, b'{"error":"server error"}', "application/json")


class _PageHandler(BaseHTTPRequestHandler):
    """Отдаёт index.html мини-приложения (порт PORT, по умолчанию 3000) и API распознавания."""

    def _send(self, code: int, body: bytes, ctype: str) -> None:
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-cache")
        self.end_headers()
        self.wfile.write(body)

    def _surprise(self, name: str, req: _Req) -> None:
        if not _SURPRISE:
            return self._send(503, b"surprise bot is off", "text/plain")
        try:
            res = asyncio.run_coroutine_threadsafe(
                _SURPRISE[name](req), _SURPRISE["loop"]).result(timeout=120)
            code, body, headers = res.status, res.body, dict(res.headers)
        except Exception as e:
            code = getattr(e, "status", 500)
            if code == 500:
                log.exception("surprise request")
            body = (getattr(e, "text", None) or "error").encode()
            headers = {"Content-Type": "text/plain; charset=utf-8",
                       "Access-Control-Allow-Origin": "*"}
        headers.pop("Content-Length", None)
        self.send_response(code)
        for k, v in headers.items():
            self.send_header(k, v)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        path = self.path.split("?")[0]
        if path == "/fazo" or path.startswith("/fazo/"):
            return fazo_web(self, path)
        host = self.headers.get("Host", "").split(":")[0].lower()
        if path.rstrip("/") == "/surprise" or (path == "/" and host == "syrpriz.site"):
            return self._send(200, (BASE / "surprise.html").read_bytes(), "text/html; charset=utf-8")
        link = re.fullmatch(r"/([a-z0-9-]+)/([a-z0-9-]+)", path)
        if link and link[1] != "api":
            return self._surprise("view", _Req(match={"sender": link[1], "to": link[2]}))
        if path in ("/", "/index.html"):
            self._send(200, (BASE / "index.html").read_bytes(), "text/html; charset=utf-8")
        elif path == "/health":
            self._send(200, b"ok", "text/plain")
        elif path == "/api/stt":
            body = json.dumps({"enabled": bool(os.environ.get("OPENAI_API_KEY"))}).encode()
            self._send(200, body, "application/json")
        else:
            self._send(404, b"not found", "text/plain")

    def do_OPTIONS(self):
        self.send_response(204)
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.send_header("Access-Control-Allow-Methods", "POST, OPTIONS")
        self.send_header("Content-Length", "0")
        self.end_headers()

    def _sync(self) -> None:
        user = parse_init_data(self.headers.get("X-Init-Data", ""), max_age=7 * 86400)
        if user is None:
            return self._send(403, b'{"error":"forbidden"}', "application/json")
        uid = int(user["id"])
        now = time.time()
        hits = [t for t in _RATE_SYNC.get(uid, []) if now - t < 60]
        if len(hits) >= 60:
            return self._send(429, b'{"error":"too many requests"}', "application/json")
        _RATE_SYNC[uid] = hits + [now]
        length = int(self.headers.get("Content-Length", "0") or 0)
        if length < 0 or length > 300_000:
            return self._send(413, b'{"error":"bad size"}', "application/json")
        try:
            incoming = json.loads(self.rfile.read(length) or b"{}")
            if not isinstance(incoming, dict):
                incoming = {}
        except ValueError:
            return self._send(400, b'{"error":"bad json"}', "application/json")
        try:
            res = sync_user(user, incoming)
        except Exception:
            log.exception("sync failed")
            return self._send(500, b'{"error":"save failed"}', "application/json")
        reg = res.get("state", {}).get("region")
        if reg:
            try:
                maybe_resolve_tz(uid, reg)
            except Exception:
                log.exception("tz resolve")
        self._send(200, json.dumps(res, ensure_ascii=False).encode(), "application/json")

    def do_POST(self):
        route = self.path.split("?")[0]
        if route.startswith("/fazo/"):
            return fazo_web(self, route)
        if route in ("/api/create", "/api/file", "/api/answer", "/api/ticket", "/api/profile", "/api/delete"):
            size = int(self.headers.get("Content-Length", "0") or 0)
            if not 0 < size <= 30_000_000:
                return self._send(413, b"bad size", "text/plain")
            try:
                data = json.loads(self.rfile.read(size))
            except ValueError:
                return self._send(400, b"bad json", "text/plain")
            return self._surprise(route.rsplit("/", 1)[-1], _Req(data))
        if route == "/api/sync":
            return self._sync()
        if route != "/api/transcribe":
            return self._send(404, b"not found", "text/plain")
        if not os.environ.get("OPENAI_API_KEY"):
            return self._send(503, b'{"error":"disabled"}', "application/json")
        uid = valid_init_data(self.headers.get("X-Init-Data", ""))
        if uid is None:
            return self._send(403, b'{"error":"forbidden"}', "application/json")
        now = time.time()
        hits = [t for t in _RATE.get(uid, []) if now - t < 60]
        if len(hits) >= 20:
            return self._send(429, b'{"error":"too many requests"}', "application/json")
        _RATE[uid] = hits + [now]
        length = int(self.headers.get("Content-Length", "0") or 0)
        if length <= 0 or length > 8_000_000:
            return self._send(413, b'{"error":"bad size"}', "application/json")
        audio = self.rfile.read(length)
        try:
            text = transcribe(audio, self.headers.get("Content-Type", "audio/webm"))
        except Exception:
            log.exception("transcribe failed")
            return self._send(502, b'{"error":"stt failed"}', "application/json")
        self._send(200, json.dumps({"text": text}, ensure_ascii=False).encode(), "application/json")

    def log_message(self, *args):
        pass


def start_web() -> None:
    if not (BASE / "index.html").exists() and not (BASE / "fazo.html").exists():
        log.warning("index.html не найден, мини-приложение отдаваться не будет")
        return
    port = int(os.environ.get("PORT", "3000"))
    server = ThreadingHTTPServer(("0.0.0.0", port), _PageHandler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    log.info("Мини-приложение доступно на порту %d", port)


async def post_init(app: Application) -> None:
    """Кнопка мини-приложения рядом с полем ввода (меню бота)."""
    try:
        await app.bot.set_chat_menu_button(menu_button=MenuButtonWebApp(
            text="🎙 Проверить", web_app=WebAppInfo(url=MINIAPP_URL)))
    except TelegramError:
        log.exception("Не удалось задать кнопку меню")


def main() -> None:
    token = os.environ.get("BOT_TOKEN")
    if not token:
        raise SystemExit("Задайте переменную окружения BOT_TOKEN (токен от @BotFather)")
    global TOKEN
    TOKEN = token
    global FONTS
    FONTS = ensure_fonts()
    load_data()
    load_subs()
    load_regions()
    load_users()
    start_web()
    start_surprise()
    start_fazo()

    app = Application.builder().token(token).post_init(post_init).build()
    app.add_handler(CommandHandler("start", cmd_start))
    app.add_handler(CommandHandler("menu", cmd_start))
    app.add_handler(CommandHandler("stop", cmd_stop))
    app.add_handler(CommandHandler("dua", cmd_dua))
    app.add_handler(CommandHandler("region", cmd_region))
    app.add_handler(CommandHandler("morning", cmd_morning))
    app.add_handler(CallbackQueryHandler(on_button))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, on_text))
    app.add_error_handler(on_error)
    app.job_queue.run_repeating(broadcast, interval=BROADCAST_SECONDS, first=BROADCAST_SECONDS)
    app.job_queue.run_repeating(prayer_tick, interval=30, first=15)
    app.job_queue.run_repeating(morning_tick, interval=60, first=20)
    log.info("Бот запущен")
    app.run_polling(allowed_updates=Update.ALL_TYPES)


if __name__ == "__main__":
    main()
