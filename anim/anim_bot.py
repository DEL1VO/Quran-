"""Telegram-бот: сценарий -> 3D-анимация (стиль «Он уже за спиной») -> MP4 со звуком.

Пайплайн: разбор сценария правилами -> giggy.ai (озвучка)
-> Chromium (рендер three.js-сцены кадр за кадром) -> numpy (звуковые эффекты)
-> ffmpeg (MP4).  Нейросети НЕ нужны: сценарий разбирается правилами, голос — giggy.ai (GIGGY_API_KEY).
"""
import sys, asyncio, io, json, logging, os, re, subprocess, tempfile, time, uuid, wave
from pathlib import Path
from xml.sax.saxutils import escape

try:      # тяжёлые библиотеки рендера: если не установились, бот всё равно отвечает и объясняет причину
    import numpy as np, imageio_ffmpeg
    from scipy.signal import butter, sosfilt, fftconvolve
    from playwright.async_api import async_playwright
    DEPS_ERR = None
except Exception as _e:
    DEPS_ERR = repr(_e)
from telegram import Update
from telegram.ext import Application, CommandHandler, MessageHandler, ContextTypes, filters

log = logging.getLogger("anim-bot")
GIGGY_KEY = os.getenv("GIGGY_API_KEY", "")                  # <- ключ с giggy.ai
W, H, FPS = int(os.getenv("VIDEO_W", 1280)), int(os.getenv("VIDEO_H", 720)), int(os.getenv("FPS", 24))
GIGGY_VOICES = {"hero": os.getenv("GIGGY_VOICE_HERO") or os.getenv("GIGGY_VOICE_ID", ""), "unknown": os.getenv("GIGGY_VOICE_UNKNOWN") or os.getenv("GIGGY_VOICE_HERO") or os.getenv("GIGGY_VOICE_ID", "")}
SCENES = {"street": Path(__file__).parent / "scene.html", "office": Path(__file__).parent / "office.html", "world": Path(__file__).parent / "world.html"}
SR = 44100
MAX_TOTAL = 20.0
CAMS = {"follow_back", "close_face", "side_wide", "low_ground", "over_shoulder", "wide_front", "rear_car", "wide", "side"}
EVENTS = {"silhouette_appear", "silhouette_gone", "car_hit", "hand_on_shoulder", "lightning", "headlight_glare", "light_off", "light_on", "phone_ring"}
STYLES = {"normal": ("medium", "medium"), "scared": ("fast", "high"), "whisper": ("slow", "low"), "deep": ("slow", "x-low")}



# ---------- 1. сценарий -> раскадровка ----------
def _pt(v):
    try: return [max(-2.8, min(2.8, float(v[0]))), max(-2.8, min(2.8, float(v[1])))] if v else None
    except Exception: return None
def _num(v):
    try: return float(v) if v is not None else None
    except Exception: return None

def clean(raw):
    shots = []
    for s in (raw.get("shots") or [])[:8]:
        say = s.get("say") if isinstance(s.get("say"), dict) and s["say"].get("text") else None
        if say:
            say = {"who": "unknown" if say.get("who") == "unknown" else "hero", "text": str(say["text"])[:120],
                   "style": say.get("style") if say.get("style") in STYLES else "normal"}
        shots.append({"dur": min(6, max(2, float(s.get("dur", 3)))), "cam": s.get("cam") if s.get("cam") in CAMS else "follow_back",
                      "act": s.get("act") if s.get("act") in ("walk", "run", "stand", "phone") else "stand",
                      "turn": max(-6.3, min(6.3, float(s.get("turn", 0)))), "fear": max(0, min(1, float(s.get("fear", 0)))),
                      "push": max(0, min(1, float(s.get("push", 0)))), "say": say,
                      "events": [e for e in s.get("events", []) if e in EVENTS],
                      "to": _pt(s.get("to")), "pose": "sit" if s.get("pose") == "sit" else "stand", "face": _num(s.get("face"))})
    if not shots: raise ValueError("пустая раскадровка")
    k = min(1, MAX_TOTAL / sum(s["dur"] for s in shots))
    for s in shots: s["dur"] = max(1.5, s["dur"] * k)
    hero = raw.get("hero") or {}
    hx = lambda v, d: v if isinstance(v, str) and re.fullmatch(r"#[0-9a-fA-F]{6}", v) else d
    e = raw.get("ending") or {}
    return {"hero": {"jacket": hx(hero.get("jacket"), "#171a20"), "hair": hx(hero.get("hair"), "#14100d")}, "shots": shots,
            "ending": {"who": "unknown", "line": str(e.get("line", ""))[:100], "style": e.get("style") if e.get("style") in STYLES else "deep",
                       "title": str(e.get("title") or "ПРОДОЛЖЕНИЕ СЛЕДУЕТ…")[:40]}}

# ---------- 2. озвучка ----------
def add_voices(spec):
    """Синтезирует реплики, подгоняет длительности кадров, возвращает [(start, audio)]."""
    cache = {}
    for s in spec["shots"]:
        if s["say"]:
            a = tts(s["say"]["text"], s["say"]["who"], s["say"]["style"]); cache[id(s)] = a
            s["say"]["at"], s["say"]["len"] = 0.4, len(a) / SR
            s["dur"] = max(s["dur"], 0.4 + len(a) / SR + 0.4)
    e, out, t = spec["ending"], [], 0.0
    for s in spec["shots"]:
        if s["say"]: out.append((t + s["say"]["at"], cache[id(s)]))
        t += s["dur"]
    spec["total_shots"] = t
    if e["line"]:
        a = tts(e["line"], "unknown", e["style"]); out.append((t + 0.3, a)); e["title_at"] = 0.3 + len(a) / SR + 0.6
    else: e["title_at"] = 0.8
    e["dur"] = e["title_at"] + 1.8
    return out


# ---------- 3. звук ----------
rng = np.random.default_rng(7) if DEPS_ERR is None else None
def noise(n): return rng.standard_normal(n).astype(np.float32)
def flt(x, kind, f):
    f = [f * .7, f * 1.4] if kind == "bandpass" else f
    return sosfilt(butter(2, f, kind, fs=SR, output="sos"), x).astype(np.float32)
def burst(dur, f, kind="lowpass", decay=30):
    n = int(dur * SR); return flt(noise(n), kind, f) * np.exp(-np.arange(n) / SR * decay)
def tone(dur, f0, f1, decay):
    n = int(dur * SR); t = np.arange(n) / SR; f = f0 + (f1 - f0) * (1 - np.exp(-t * 3))
    return np.sin(2 * np.pi * np.cumsum(f) / SR).astype(np.float32) * np.exp(-t * decay)
def add(buf, x, at, g=1.0):
    i = int(at * SR)
    if i < 0: x, i = x[-i:], 0
    j = min(len(buf), i + len(x))
    if j > i: buf[i:j] += x[:j - i] * g

def build_audio(spec, voices, path):
    shots, e = spec["shots"], spec["ending"]; T = spec["total_shots"]; total = T + e["dur"]
    buf = np.zeros(int((total + .5) * SR), np.float32)
    rm = (spec.get("room") or {}) if spec.get("scene") == "world" else {}
    if rm and rm.get("type") != "street" and rm.get("weather") != "rain": buf += flt(noise(len(buf)), "lowpass", 400) * .05
    else:
        rain = flt(noise(len(buf)), "bandpass", 1800) * .12; rain[int((T + .1) * SR):] *= .2; buf += rain
    t, car_t, sil_t = 0.0, None, None
    for s in shots:
        ev = s["events"]
        if s["act"] in ("walk", "run") and not car_t:
            step = .56 if s["act"] == "walk" else .34
            for k in np.arange(t + .15 * s["dur"], t + s["dur"], step): add(buf, burst(.14, 200, decay=35), k, .6)
        if "car_hit" in ev and car_t is None: car_t = t + s["dur"] * .5
        if "silhouette_appear" in ev and sil_t is None: sil_t = t
        if s["fear"] >= .6:
            for k in np.arange(t, t + s["dur"], .9): add(buf, tone(.18, 60, 45, 25), k, .8); add(buf, tone(.14, 55, 42, 25), k + .16, .6)
        if "phone_ring" in ev: ring_sfx(buf, t + .2, s["dur"] - .2)
        if "light_off" in ev: add(buf, burst(.06, 1500, decay=50), t + s["dur"] * .4, .8); add(buf, tone(.5, 60, 40, 8), t + s["dur"] * .4, .5)
        if "lightning" in ev: add(buf, burst(2.2, 90, decay=1.6), t + s["dur"] * .1, .9); add(buf, burst(.3, 1200, "bandpass", 12), t + s["dur"] * .1, .4)
        t += s["dur"]
    if sil_t is not None:
        n = int((T - sil_t) * SR); tt = np.arange(n) / SR
        add(buf, flt(2 * ((np.cumsum(np.linspace(48, 62, n)) / SR) % 1) - 1, "lowpass", 300).astype(np.float32) * np.linspace(0, .09, n), sil_t)
    if car_t is not None:
        n = int(6.5 * SR); tt = np.arange(n) / SR
        fr = np.where(tt < 3.93, 50 + 210 * (tt / 3.93) ** 1.5, 260 - 200 * np.minimum(1, (tt - 3.93) / 1.5))
        eng = flt(2 * ((np.cumsum(fr) / SR) % 1) - 1, "lowpass", 900).astype(np.float32)
        add(buf, eng * np.where(tt < 3.93, tt / 3.93 * .22, .22 * np.exp(-(tt - 3.93) * 1.6)), car_t - 3.93)
        add(buf, burst(1.6, 2600, "bandpass", 1.5), car_t - .3, .5)
        add(buf, tone(1.5, 110, 30, 3), car_t, 1.0); add(buf, burst(.5, 120, decay=8), car_t, 1.0); add(buf, burst(.15, 3000, "bandpass", 25), car_t, .7)
        add(buf, burst(2.2, 90, decay=1.6), car_t + .1, .8)
    add(buf, tone(1.8, 90, 30, 2.2), T, .8); add(buf, burst(1.2, 400, decay=4), T, .5)
    for st, a in voices: add(buf, a, st, 1.0)
    buf /= max(1, np.abs(buf).max() * 1.05)
    with wave.open(str(path), "wb") as w:
        w.setnchannels(1); w.setsampwidth(2); w.setframerate(SR); w.writeframes((buf * 32767).astype(np.int16).tobytes())


# ---------- 4. рендер ----------
async def launch_browser(pw):
    """Запускает Chromium; если браузер не скачан на сервере — один раз ставит его сам и повторяет."""
    args = ["--no-sandbox", "--use-gl=angle", "--use-angle=swiftshader", "--enable-unsafe-swiftshader", "--ignore-gpu-blocklist"]
    try:
        return await pw.chromium.launch(args=args)
    except Exception as e:
        if "install" not in str(e) and "Executable doesn't exist" not in str(e): raise
        log.info("Скачиваю Chromium (один раз)…")
        await asyncio.to_thread(subprocess.run, [sys.executable, "-m", "playwright", "install", "chromium"], check=True)
        return await pw.chromium.launch(args=args)

async def render(spec, wav, out, progress):
    async with async_playwright() as pw:
        br = await launch_browser(pw)
        office = spec.get("scene") == "office"
        pg = await br.new_page(viewport={"width": H, "height": W} if office else {"width": W, "height": H})
        await pg.goto(SCENES[spec.get("scene", "street")].resolve().as_uri(), wait_until="networkidle")
        await pg.evaluate("document.getElementById('b').style.display='none'")
        await pg.evaluate("s=>window.setSpec(s)", spec)
        n = int(await pg.evaluate("window.totalDur()") * FPS)
        ff = subprocess.Popen([imageio_ffmpeg.get_ffmpeg_exe(), "-y", "-loglevel", "error", "-f", "image2pipe", "-framerate", str(FPS),
                               "-c:v", "mjpeg", "-i", "-", "-i", str(wav), "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "20",
                               "-preset", "veryfast", "-c:a", "aac", "-b:a", "160k", "-shortest", "-movflags", "+faststart", str(out)],
                              stdin=subprocess.PIPE)
        for i in range(n):
            await pg.evaluate("t=>window.renderAt(t)", i / FPS)
            await asyncio.to_thread(ff.stdin.write, await pg.screenshot(type="jpeg", quality=92))
            if i % max(1, n // 5) == 0: await progress(i / n)
        ff.stdin.close(); await asyncio.to_thread(ff.wait); await br.close()



# ---------- OFFICE-сцена: герой за столом, звонит телефон ----------
def _hx(v, d): return v if isinstance(v, str) and re.fullmatch(r"#[0-9a-fA-F]{6}", v) else d
def _line(v, n): return [str(x)[:n] for x in (list(v) + ["", ""])[:2]] if isinstance(v, (list, tuple)) else [str(v)[:n], ""]
def _say(d):
    if not isinstance(d, dict) or not d.get("text"): return None
    return {"text": str(d["text"])[:100], "style": d.get("style") if d.get("style") in STYLES else "normal"}

def clean_office(raw):
    h = raw.get("hero") or {}
    return {"scene": "office", "hero": {"jacket": _hx(h.get("jacket"), "#7d8794"), "cap": _hx(h.get("cap"), "#8f949b")},
            "caller": _line(raw.get("caller") or ["Неизвестный", "номер"], 11), "monitor": str(raw.get("monitor") or "Вы заблокированы")[:22],
            "note": _line(raw.get("note") or ["НЕ БРАТЬ", "ТРУБКУ!!"], 9),
            "pickup": min(6, max(3.5, float(raw.get("pickup", 4.4)))), "hero_line": _say(raw.get("hero_line")),
            "caller_lines": [x for x in (_say(d) for d in (raw.get("caller_lines") or [])[:3]) if x]}

def add_voices_office(spec):
    a, out, lines, t = spec["pickup"], [], [], spec["pickup"] + 0.5
    def put(who, d):
        nonlocal t
        x = tts(d["text"], who, d["style"]); out.append((t, x))
        lines.append({"who": who, "text": d["text"], "at": t, "len": len(x) / SR}); t += len(x) / SR + 0.5
    if spec["hero_line"]: put("hero", spec["hero_line"])
    t = max(t, a + 2.4)
    for d in spec["caller_lines"]: put("unknown", d)
    spec["lines"], spec["total"] = lines, max(10.0, a + 5.2, t + 1.0)
    return out

def build_audio_office(spec, voices, path):
    D, a = spec["total"], spec["pickup"]
    buf = np.zeros(int((D + .5) * SR), np.float32)
    buf += flt(noise(len(buf)), "lowpass", 500) * .05
    for k in np.arange(.1, max(.2, min(2.4, a - 1)), .3): add(buf, burst(.05, 3000, "bandpass", 60), k + rng.random() * .1, .35)
    mel = [988, 988, 0, 1175, 988, 0, 1319, 1175]
    for r in np.arange(.25, a - .6, 1.4):
        for i, f in enumerate(mel):
            n = int(.08 * SR); tt = np.arange(n) / SR
            if f: add(buf, np.sign(np.sin(2 * np.pi * f * tt)).astype(np.float32) * .05, r + i * .1)
            saw = (2 * ((95 * np.arange(int(.06 * SR)) / SR) % 1) - 1).astype(np.float32); add(buf, saw * .035, r + i * .1)
    add(buf, burst(.08, 2000, decay=40), a + .05, .9)
    add(buf, np.sin(2 * np.pi * 1400 * np.arange(int(.1 * SR)) / SR).astype(np.float32) * .05, a + .5)
    s0 = int((a + .5) * SR); buf[s0:] += flt(noise(len(buf) - s0), "highpass", 3500) * .012
    c2 = a + 2.2; n = int((D - c2) * SR)
    if n > 0:
        buf[int(c2 * SR):int(c2 * SR) + n] += (flt(2 * ((np.cumsum(np.full(n, 48.0)) / SR) % 1) - 1, "lowpass", 220) * np.linspace(0, .09, n)).astype(np.float32)[:len(buf) - int(c2 * SR)]
    b = int(.9 * SR); add(buf, flt(noise(b), "bandpass", 700) * np.hanning(b).astype(np.float32), D - 1.0, .12)
    for st, x in voices: add(buf, x, st, 1.0)
    buf /= max(1, np.abs(buf).max() * 1.05)
    with wave.open(str(path), "wb") as w:
        w.setnchannels(1); w.setsampwidth(2); w.setframerate(SR); w.writeframes((buf * 32767).astype(np.int16).tobytes())


# ---------- WORLD: любая комната по сценарию (кухня, дом, офис, кафе, коридор, улица) ----------
ROOMS = {"kitchen", "living", "bedroom", "office", "cafe", "corridor", "street"}
PROPS = {"table", "chair", "sofa", "bed", "fridge", "counter", "stove", "lamp", "tv", "shelf", "plant", "rug", "desk", "door"}

def ring_sfx(buf, at, dur):
    for r in np.arange(0, max(0.1, dur - .6), 1.4):
        for i, f in enumerate([988, 988, 0, 1175, 988, 0, 1319, 1175]):
            if f: add(buf, np.sign(np.sin(2 * np.pi * f * np.arange(int(.08 * SR)) / SR)).astype(np.float32) * .05, at + r + i * .1)

def clean_world(raw):
    spec = clean(raw); r = raw.get("room") or {}
    props = []
    for p in (raw.get("props") or [])[:16]:
        try:
            if isinstance(p, dict) and p.get("t") in PROPS:
                props.append({"t": p["t"], "x": max(-2.8, min(2.8, float(p.get("x", 0)))), "z": max(-2.8, min(2.8, float(p.get("z", 0)))),
                              "r": float(p.get("r", 0)), "c": _hx(p.get("c"), None)})
        except Exception: pass
    spec.update(scene="world", props=props, room={"type": r.get("type") if r.get("type") in ROOMS else "living",
                "time": r.get("time") if r.get("time") in ("day", "evening", "night") else "day",
                "weather": "rain" if r.get("weather") == "rain" else "none", "wall": _hx(r.get("wall"), "#cdbfa8"), "floor": _hx(r.get("floor"), "#8a6f55")})
    return spec


# ---------- автоподбор голосов персонажей из каталога giggy.ai ----------
CURRENT_VOICES = dict(GIGGY_VOICES)
_CATALOG = {"t": 0.0, "v": []}
PROFILES = {   # gender, ключевые слова в описании голоса
    "hero_m": ("m", ("young", "молод", "youth", "energetic", "casual", "friendly")),
    "hero_f": ("f", ("young", "молод", "soft", "gentle", "bright")),
    "unknown": ("m", ("deep", "низк", "глубок", "bass", "baritone", "narrator", "dark", "gravel", "хрип", "cinematic")),
    "unknown_f": ("f", ("calm", "low", "soft", "warm", "mature", "низк")),
}

def fetch_voices():
    """Каталог голосов аккаунта giggy.ai (GET /v1/voices), кэш на час."""
    if _CATALOG["v"] and time.time() - _CATALOG["t"] < 3600: return _CATALOG["v"]
    import urllib.request
    req = urllib.request.Request("https://api.giggy.ai/v1/voices", headers={"Authorization": "Bearer " + GIGGY_KEY})
    data = json.loads(urllib.request.urlopen(req, timeout=30).read())
    items = data if isinstance(data, list) else next((data[k] for k in ("voices", "items", "data", "results") if isinstance(data.get(k), list)), [])
    _CATALOG.update(t=time.time(), v=[x for x in items if isinstance(x, dict) and (x.get("voice_id") or x.get("id"))])
    return _CATALOG["v"]

def _gender(t):
    f = bool(re.search(r"\bfemale\b|\bwoman\b|\bgirl\b|жен", t)); m = bool(re.search(r"\bmale\b|\bman\b|\bboy\b|муж", t))
    return "f" if f else "m" if m else None

def _pick(cat, prof, text, skip=()):
    g, words = PROFILES[prof]; ru_any = any(re.search(r"\bru\b|russian|рус", json.dumps(v, ensure_ascii=False).lower()) for v in cat)
    best, rnd = [], __import__("random").Random(hash((text, prof)) & 0xffffffff)
    for v in cat:
        vid = v.get("voice_id") or v.get("id")
        if vid in skip: continue
        t = json.dumps(v, ensure_ascii=False).lower()
        s = (6 if ru_any and re.search(r"\bru\b|russian|рус", t) else 0) + (2 if "multilingual" in t else 0) + (10 if _gender(t) == g else 0) + sum(2 for w in words if w in t)
        best.append((s, rnd.random(), vid, v.get("name") or vid))
    best.sort(reverse=True)
    return (best[0][2], best[0][3]) if best else (None, None)

def choose_voices(text, spec):
    """Бот сам выбирает голоса: пол героя — по тексту сценария, «неизвестный» — глубокий; GIGGY_VOICE_* в окружении, если заданы, главнее."""
    l = text.lower(); ids, names = dict(GIGGY_VOICES), {}
    she = len(re.findall(r"\bона\b|\bей\b|\bеё\b|девушк|женщин|девочк", l)); he = len(re.findall(r"\bон\b|\bему\b|\bего\b|парень|мужчин|мальчик", l))
    caller_f = spec.get("scene") == "office" and bool(re.search(r"звонит\s+(мам|сестр|жен|подруг)|\bмама\b", l))
    try:
        cat = fetch_voices() if GIGGY_KEY else []
        if cat:
            if not (os.getenv("GIGGY_VOICE_HERO") or os.getenv("GIGGY_VOICE_ID")):
                ids["hero"], names["hero"] = _pick(cat, "hero_f" if she > he else "hero_m", text)
            if not (os.getenv("GIGGY_VOICE_UNKNOWN") or os.getenv("GIGGY_VOICE_ID")):
                ids["unknown"], names["unknown"] = _pick(cat, "unknown_f" if caller_f else "unknown", text, skip=(ids.get("hero"),))
    except Exception as e:
        log.warning("каталог голосов giggy.ai недоступен (%s) — берём голос из окружения", e)
    for k in ("hero", "unknown"): ids[k] = ids.get(k) or ids.get("hero") or ids.get("unknown") or ""
    CURRENT_VOICES.update(ids); spec["voice_names"] = names
    log.info("голоса: %s", names or ids)

def _vn(spec):
    n = spec.get("voice_names") or {}
    return ("\nГолоса: " + " / ".join(str(v) for v in n.values())) if n else ""


# ---------- озвучка через giggy.ai ----------
def resamp(x, f): return np.interp(np.arange(0, len(x) - 1, f), np.arange(len(x)), x).astype(np.float32)

def tts(text, who, style):
    """giggy.ai (официальный SDK) + «акценты» обработкой звука: scared — выше, deep — ниже, whisper — шёпот."""
    try:
        from giggy import Giggy
        mp3 = Giggy(api_key=GIGGY_KEY).speech.create(text=text, voice_id=CURRENT_VOICES["unknown" if who == "unknown" else "hero"])
        p = subprocess.run([imageio_ffmpeg.get_ffmpeg_exe(), "-loglevel", "error", "-i", "pipe:0", "-f", "s16le", "-ar", str(SR), "-ac", "1", "pipe:1"],
                           input=bytes(mp3), capture_output=True, check=True)
        x = np.frombuffer(p.stdout, np.int16).astype(np.float32) / 32768
    except Exception as e:
        log.warning("giggy.ai недоступен (%s) — тишина, останутся субтитры", e)
        return np.zeros(int(SR * max(1.2, len(text) * 0.07)), np.float32)
    if style == "scared": x = resamp(x, 1.07)
    if style == "deep" or who == "unknown": x = resamp(x, 0.9)
    if style == "whisper":
        env = sosfilt(butter(2, 30, fs=SR, output="sos"), np.abs(x))
        x = 0.8 * sosfilt(butter(2, 1500, "highpass", fs=SR, output="sos"), np.random.randn(len(x)).astype(np.float32)) * env * 4 + 0.2 * x
    if who == "unknown":
        t = np.arange(int(SR * .4)) / SR
        ir = (np.random.randn(len(t)) * np.exp(-t * 9)).astype(np.float32); ir[0] = 1
        x = (0.75 * x + 0.35 * fftconvolve(x, ir * 0.25)[:len(x)]).astype(np.float32)
    return (x / max(1, np.abs(x).max() * 1.1)).astype(np.float32)


# ---------- РАЗБОР СЦЕНАРИЯ БЕЗ ИИ (правила по ключевым словам) ----------
def _has(l, ws): return any(w in l for w in ws)
OFFICE_WORDS = ("офис", "телефон", "звонок", "звонит", "трубк", "монитор", "компьютер", "кабинет", "стол")
STREET_WORDS = ("улиц", "дорог", "дожд", "ferrari", "феррари", "машин", "фонар", "переход", "тротуар")
ROOM_KW = {"kitchen": ("кухн", "плит", "холодильник", "готов"), "bedroom": ("спальн", "кроват", "постел"),
           "living": ("гостин", "диван", "телевизор", "квартир", "дома", "комнат"), "office": ("офис", "кабинет", "монитор", "компьютер"),
           "cafe": ("кафе", "ресторан", "бар "), "corridor": ("коридор", "подъезд", "лестниц"), "street": ("улиц", "дорог", "двор", "переход", "тротуар")}
PROP_KW = {"table": ("стол",), "chair": ("стул", "кресл"), "sofa": ("диван",), "bed": ("кроват",), "fridge": ("холодильник",), "stove": ("плит",),
           "lamp": ("лампа", "торшер"), "tv": ("телевизор",), "shelf": ("полк", "шкаф"), "plant": ("цветок", "растени"), "rug": ("ковёр", "ковер")}
DEST = {"двер": (-2.4, -1.0), "окн": (1.4, -2.0), "стол": (0.0, 1.0), "холодильник": (-2.4, -1.8), "плит": (1.4, -1.9),
        "диван": (0.0, 0.2), "кроват": (1.3, -0.5), "лампа": (2.2, 1.2), "полк": (-2.2, -1.0)}
WAYPOINTS = [(0, -.5), (-1.5, -1.0), (1.5, -1.0), (0, 0), (0, -1.5)]
SEAT = {"living": ((0, 1.0), 180), "kitchen": ((.5, 1.1), 180), "bedroom": ((1.3, -1.0), 0), "office": ((0, -1.4), 180), "cafe": ((-1.6, .7), 180)}
EXTRA_SPOTS = [(-2.2, 2.2), (2.2, 2.2), (-2.5, .5), (2.5, .5), (1.5, 2.3)]
COLORS = {"чёрн": "#14161a", "черн": "#14161a", "красн": "#8a1c1c", "син": "#1f3a6b", "зелён": "#2d5a3a", "зелен": "#2d5a3a",
          "сер": "#7d8794", "бел": "#d8d8d8", "коричн": "#5a3b28", "жёлт": "#c9a227", "желт": "#c9a227"}
HAIR = {"тёмн": "#14100d", "темн": "#14100d", "чёрн": "#0c0a09", "черн": "#0c0a09", "светл": "#8a6a3a", "русы": "#6b4e2a", "рыж": "#9a4a1a", "сед": "#b0b0b0", "каштан": "#4a2e1a"}
QUOTE = re.compile(r"[«\"“]([^»\"”]{1,120})[»\"”]|^\s*[—–-]\s*(.{1,120})$")
AUTHOR = re.compile(r"^\s*[—–-]\s*(сказал|сказала|прошепт|произн|ответил|ответила|спросил|выдохнул|крикнул|пробормотал)")

def pick_scene(text):
    l = text.lower()
    for k, v in (("сцена: улица", "street"), ("сцена: офис", "office"), ("сцена: комната", "world")):
        if k in l: return v
    if sum(w in l for w in OFFICE_WORDS) >= 2 and ("телефон" in l or "звон" in l): return "office"
    if _has(l, STREET_WORDS) and not _has(l, ("кухн", "спальн", "гостин", "квартир", "комнат")): return "street"
    return "world"

def _style(l, who):
    if _has(l, ("шёпот", "шепч", "шепн", "прошепт", "тихо")): return "whisper"
    if _has(l, ("испуг", "дрож", "страх", "ужас", "в панике")): return "scared"
    if who == "unknown" or _has(l, ("глубок", "низк", "хрип")): return "deep"
    return "normal"

def _who(l): return "unknown" if _has(l, ("голос", "неизвестн", "незнаком", "силуэт", "звонящ", "в трубке", "тень", "кто-то")) else "hero"

def _hero(text):
    l, h = text.lower(), {}
    m = re.search(r"([а-яё]+)\s+(?:куртк|пальто|худи|свитер|пиджак)", l)
    if m:
        for k, v in COLORS.items():
            if m.group(1).startswith(k): h["jacket"] = v; break
    m = re.search(r"([а-яё]+)\s+волос", l)
    if m:
        for k, v in HAIR.items():
            if m.group(1).startswith(k): h["hair"] = v; break
    return h

def _dialogs(s, sil_on=False):
    """Реплики в предложении: кто говорит определяем по словам рядом («голос», «шёпот»…), после силуэта/руки тире-реплика — неизвестный."""
    out, ms, prev = [], list(QUOTE.finditer(s)), 0
    for i, m in enumerate(ms):
        before = s[prev:m.start()].lower(); after = s[m.end():(ms[i + 1].start() if i + 1 < len(ms) else len(s))].lower()
        ctx = before + (" " + after if AUTHOR.match(after) else "")
        who = "unknown" if _who(ctx) == "unknown" or (sil_on and m.group(2) and not before.strip() and not AUTHOR.match(after)) else "hero"
        out.append({"who": who, "text": (m.group(1) or m.group(2)).strip(), "style": _style(ctx, who)}); prev = m.end()
    return out

def _sents(text): return [s.strip() for s in re.split(r"(?<=[.!?…])\s+|\n+", text) if len(s.strip()) > 1]

def parse_world(text, rt):
    l_all, street = text.lower(), rt == "street"
    shots, seated, wp, sil_on = [], False, 0, False
    for s in _sents(text)[:24]:
        l = re.sub(r"[«\"“][^»\"”]*[»\"”]", " ", s).lower()
        if AUTHOR.match(l) and shots and shots[-1].get("say"):
            shots[-1]["say"]["style"] = _style(l, shots[-1]["say"]["who"]); continue
        sh = {"dur": 3, "cam": "follow_back", "act": "stand", "events": [], "fear": 0.0, "push": 0.0}
        ev, qs = sh["events"], _dialogs(s, sil_on)
        if qs: sh.update(say=qs[0], cam="close_face", push=.4, dur=3.5)
        if _has(l, ("бежит", "бежал", "мчит", "побежал", "несётся", "бросился")): sh["act"] = "run"
        elif _has(l, ("идёт", "идет", "шагает", "шёл", "шел", "пошёл", "пошел", "вошёл", "вошел", "вышел", "подошёл", "подошел", "ходит", "бредёт", "гуляет")): sh["act"] = "walk"
        if _has(l, ("по телефону", "берёт трубку", "берет трубку", "взял трубку", "говорит в трубку")): sh["act"] = "phone"
        if _has(l, ("встаёт", "встал", "вскочил", "поднялся", "вышел")): seated = False
        if _has(l, ("садится", "сел ", "сидит", "присел", "уселся")) and rt in SEAT:
            seated = True; sh.update(to=list(SEAT[rt][0]), face=SEAT[rt][1], act="walk")
        elif sh["act"] in ("walk", "run") and not street:
            d = next((v for k, v in DEST.items() if k in l), None)
            if d is None: d = WAYPOINTS[wp % len(WAYPOINTS)]; wp += 1
            sh["to"] = list(d)
        if seated: sh["pose"] = "sit"
        if _has(l, ("оборач", "поворачив", "развернул", "обернул")): sh["turn"] = 3.14
        if _has(l, ("пуга", "страх", "ужас", "дрож", "замер", "в панике")): sh["fear"] = .85
        elif _has(l, ("слышит", "шаги", "шорох", "тревог", "странн", "почувствовал")): sh["fear"] = .4
        if _has(l, ("молни", "гром", "гроз")): ev.append("lightning")
        if _has(l, ("свет гаснет", "гаснет", "погас", "выключ", "темнота", "стало темно")): ev.append("light_off")
        if _has(l, ("включил свет", "загорел", "включается свет")): ev.append("light_on")
        if _has(l, ("исчез", "никого нет", "пусто", "никого")): ev.append("silhouette_gone")
        elif _has(l, ("силуэт", "тень", "незнаком", "кто-то стоит", "фигур")): ev.append("silhouette_appear")
        if _has(l, ("рука", "коснул", "прикосн", "на плеч", "хватает")): ev.append("hand_on_shoulder"); sh.update(cam="close_face", push=.5)
        if _has(l, ("зазвонил", "звонит телефон", "звонок", "звонит")): ev.append("phone_ring")
        if street and _has(l, ("сбива", "сбил", "ferrari", "феррари", "врезал", "наезжа")):
            ev.append("car_hit"); sh.update(cam="side_wide", act="stand", dur=5.0)
            if shots and "car_hit" not in shots[-1]["events"]:
                shots[-1].update(cam="close_face", push=.4); shots[-1]["events"].append("headlight_glare"); shots[-1]["fear"] = max(shots[-1]["fear"], .8)
        if sh["fear"] >= .7 and sh["cam"] == "follow_back": sh.update(cam="close_face", push=.5)
        if ("lightning" in ev or "light_off" in ev) and sh["cam"] == "follow_back" and not street: sh["cam"] = "wide"
        if not shots and not street and sh["cam"] == "follow_back": sh["cam"] = "wide"
        if any("car_hit" in x["events"] for x in shots) and sh["cam"] == "follow_back": sh["cam"] = "rear_car"
        if "silhouette_appear" in ev or "hand_on_shoulder" in ev: sil_on = True
        if "silhouette_gone" in ev: sil_on = False
        if shots and not (qs or ev or sh["fear"] or sh.get("turn") or sh["act"] != "stand" or sh.get("to")): continue   # пустое описание — пропускаем
        shots.append(sh)
        for q2 in qs[1:]:
            shots.append({"dur": 3.5, "cam": "close_face", "act": "stand", "events": [], "fear": sh["fear"], "push": .4, "say": q2, **({"pose": "sit"} if seated else {})})
    if not shots: shots = [{"dur": 3, "cam": "wide", "act": "walk", "to": [0, -.5], "events": []}, {"dur": 3, "cam": "close_face", "fear": .6, "events": []}]
    while len(shots) > 8:          # склеиваем самые короткие соседние кадры
        i = min(range(len(shots) - 1), key=lambda k: (bool(shots[k].get("say")) + bool(shots[k + 1].get("say")), shots[k]["dur"]))
        a, c = shots[i], shots.pop(i + 1)
        a["events"] += c["events"]; a["fear"] = max(a.get("fear", 0), c.get("fear", 0)); a["dur"] = min(6, a["dur"] + 1); a["say"] = a.get("say") or c.get("say")
        for k in ("to", "pose", "face", "turn"): a[k] = a.get(k) if a.get(k) is not None else c.get(k)
    ending = {"line": "", "style": "deep", "title": "КОНЕЦ" if "конец" in l_all else "ПРОДОЛЖЕНИЕ СЛЕДУЕТ…"}
    if shots[-1].get("say") and shots[-1]["say"]["who"] == "unknown": ending["line"] = shots[-1].pop("say")["text"]
    return {"shots": shots, "ending": ending, "hero": _hero(text)}

def parse_office(text):
    q = []
    for s in _sents(text):
        if AUTHOR.match(s.lower()) and q: q[-1]["style"] = _style(s.lower(), q[-1]["who"]); continue
        q += _dialogs(s)
    name = re.search(r"звонит\s+([А-ЯЁ][а-яё-]{2,10})", text) or re.search(r"\b(Мама|Папа|Шеф|Начальник)\b", text, re.I)
    raw = {"hero": _hero(text), "caller": [name.group(1).capitalize(), ""] if name else ["Неизвестный", "номер"]}
    hero = next((x for x in q if x["who"] == "hero"), None)
    raw["hero_line"] = {"text": hero["text"], "style": hero["style"]} if hero else {"text": "Алло?", "style": "scared"}
    raw["caller_lines"] = [{"text": x["text"], "style": x["style"] if x["style"] != "normal" else "deep"} for x in q if x is not hero][:3]
    return raw

def make_spec(text, scene="street"):
    l = text.lower()
    if scene == "office": return clean_office(parse_office(text))
    rt = "street" if scene == "street" else max(ROOM_KW, key=lambda k: sum(l.count(w) for w in ROOM_KW[k]) + (0.5 if k == "living" else 0))
    raw = parse_world(text, rt)
    if scene == "street": return clean(raw)
    skip = {"kitchen": {"fridge", "stove", "table"}, "living": {"sofa", "tv"}, "bedroom": {"bed"}}.get(rt, set())
    extra, spots = [], iter(EXTRA_SPOTS)
    for t, ws in PROP_KW.items():
        if _has(l, ws) and t not in skip:
            sp = next(spots, None)
            if sp: extra.append({"t": t, "x": sp[0], "z": sp[1], "r": 0})
    raw["room"] = {"type": rt, "time": "night" if _has(l, ("ночь", "ночн", "темн")) else "evening" if _has(l, ("вечер", "закат", "сумерк")) else "day",
                   "weather": "rain" if _has(l, ("дожд", "ливень", "гроз")) else "none"}
    raw["props"] = extra
    return clean_world(raw)

# ---------- 5. Telegram ----------
LOCK, WAITING = asyncio.Semaphore(1), 0

async def start(u: Update, c: ContextTypes.DEFAULT_TYPE):
    await u.message.reply_text("Пришли сценарий (до 1500 символов) — я нарисую героя, соберу 3D-сцену со звуком и пришлю MP4.\n"
                               "Я без нейросетей сам нарисую место действия по сценарию: кухня, гостиная, спальня, офис, кафе, коридор, ночная улица (дождь, Ferrari), "
                               "а также сцену «офис + звонящий телефон» (вертикальное видео). Герой ходит, садится, говорит по телефону, пугается. "
                               "Реплики пиши в кавычках или после тире.")

async def on_text(u: Update, c: ContextTypes.DEFAULT_TYPE):
    global WAITING
    text = (u.message.text or "").strip()
    if len(text) < 20: return await u.message.reply_text("Нужен сценарий подлиннее (хотя бы 1–2 предложения).")
    if len(text) > 1500: return await u.message.reply_text("Слишком длинно, уложись в 1500 символов.")
    if DEPS_ERR: return await u.message.reply_text("Не установлены библиотеки для рендера: " + DEPS_ERR + "\nПроверьте requirements.txt и лог установки.")
    WAITING += 1
    st = await u.message.reply_text(f"⏳ В очереди: {WAITING}. Рендер займёт несколько минут.")
    try:
        async with LOCK:
            await st.edit_text("🧠 Раскадровка и озвучка…")
            scene = pick_scene(text)
            spec = await asyncio.to_thread(make_spec, text, scene)
            await asyncio.to_thread(choose_voices, text, spec)
            voices = await asyncio.to_thread(add_voices_office if scene == "office" else add_voices, spec)
            with tempfile.TemporaryDirectory() as d:
                wav, mp4 = Path(d) / "a.wav", Path(d) / "out.mp4"
                await asyncio.to_thread(build_audio_office if scene == "office" else build_audio, spec, voices, wav)
                async def prog(p): await st.edit_text(f"🎬 Рендер: {int(p * 100)}%")
                await render(spec, wav, mp4, prog)
                await st.edit_text("📤 Отправляю…")
                with open(mp4, "rb") as f:
                    await u.message.reply_video(f, width=H if scene == "office" else W, height=W if scene == "office" else H, supports_streaming=True, caption="Готово 🎬" + _vn(spec))
                if mp4.stat().st_size <= 49 * 1024 * 1024:      # ещё и файлом .mp4 — без сжатия Telegram, можно скачать
                    with open(mp4, "rb") as f2:
                        await u.message.reply_document(f2, filename="animation.mp4", caption="MP4-файл 📁")
        await st.delete()
    except Exception as e:
        log.exception("ошибка"); await st.edit_text(f"Не получилось: {e}")
    finally: WAITING -= 1

def build_app(token):
    """Собирает второго бота (анимация). Запускается из основного bot.py, если задана ANIM_BOT_TOKEN."""
    app = Application.builder().token(token).read_timeout(300).write_timeout(300).build()
    async def ping(u, c): await u.message.reply_text("Бот анимации работает ✅" + (" (но библиотеки рендера не установлены: " + DEPS_ERR + ")" if DEPS_ERR else ""))
    app.add_handler(CommandHandler("ping", ping))
    app.add_handler(CommandHandler("start", start))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, on_text))
    return app

def main():
    build_app(os.environ["ANIM_BOT_TOKEN"]).run_polling()

if __name__ == "__main__": main()
