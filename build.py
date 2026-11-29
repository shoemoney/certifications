#!/usr/bin/env python3
# Update: run `python3 /data/Projects/resume/tools/badge-wall/merge_credentials.py`, then `python3 build.py`, then commit and push.
# Reads /var/tmp/shoemoney-home-badges/credentials.json plus the PDF certificates in the resume repo (elastic, paloalto).
# Rewrites README.md, assets/, badges/ and certificates/ as a pure function of that data (rerunning changes nothing).
import argparse
import difflib
import hashlib
import html
import io
import json
import math
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime
from pathlib import Path
from urllib.parse import urlparse

from PIL import Image, ImageDraw

HERE = Path(__file__).resolve().parent
CREDS = Path("/var/tmp/shoemoney-home-badges/credentials.json")
RES = Path("/data/Projects/resume/data/certificates")
MS_BUILD = Path("/var/tmp/shoemoney-home-badges/build")
LIVE_WALL = "https://shoemoney.com/#certificates"
OWNER = 'Jeremy “ShoeMoney” Schoemaker'

NAMES = {
    "anthropic": "Anthropic Academy", "openai": "OpenAI Academy", "huggingface": "Hugging Face",
    "langchain": "LangChain Academy", "databricks": "Databricks Academy", "microsoft": "Microsoft Learn",
    "linuxfoundation": "Linux Foundation", "snowflake": "Snowflake", "neo4j": "Neo4j GraphAcademy",
    "datadog": "Datadog Learning Center", "amd": "AMD AI Academy", "ibm": "IBM SkillsBuild",
    "sap": "SAP Learning", "trailhead": "Salesforce Trailhead", "analyticsvidhya": "Analytics Vidhya",
    "hplife": "HP LIFE", "bluedot": "BlueDot Impact", "udemy": "Udemy",
    "elastic": "Elastic", "paloalto": "Palo Alto Networks",
}
SITES = {
    "anthropic": "https://anthropic.skilljar.com", "openai": "https://academy.openai.com",
    "huggingface": "https://huggingface.co/learn", "langchain": "https://academy.langchain.com",
    "databricks": "https://customer-academy.databricks.com", "microsoft": "https://learn.microsoft.com/training",
    "linuxfoundation": "https://training.linuxfoundation.org", "snowflake": "https://training.snowflake.com",
    "neo4j": "https://graphacademy.neo4j.com", "datadog": "https://learn.datadoghq.com",
    "amd": "https://academy.amd.com", "ibm": "https://skillsbuild.org", "sap": "https://learning.sap.com",
    "trailhead": "https://trailhead.salesforce.com", "analyticsvidhya": "https://courses.analyticsvidhya.com",
    "hplife": "https://www.life-global.org", "bluedot": "https://bluedot.org",
    "elastic": "https://learn.elastic.co", "paloalto": "https://learn.paloaltonetworks.com",
}
MONO = {"anthropic": "A", "openai": "O", "huggingface": "HF", "langchain": "LC", "databricks": "DB",
        "microsoft": "MS", "linuxfoundation": "LF", "snowflake": "SF", "neo4j": "N4", "datadog": "DD",
        "amd": "AMD", "ibm": "IBM", "sap": "SAP", "trailhead": "TH", "analyticsvidhya": "AV",
        "hplife": "HP", "bluedot": "BD", "elastic": "ES", "paloalto": "PAN"}
# Most impressive first. Issuers not listed follow alphabetically.
ORDER = ["anthropic", "openai", "huggingface", "langchain", "databricks", "microsoft", "linuxfoundation",
         "snowflake", "neo4j", "datadog", "amd", "ibm", "sap", "trailhead", "analyticsvidhya", "hplife", "bluedot"]
PDF_ISSUERS = ["elastic", "paloalto"]
SKIP_WITHOUT_IMAGE = {"udemy"}
COMPACT = {"microsoft"}            # small icons, two per row
PREVIEW = 9                        # credentials shown before the collapsible
COLS = 3
BADGE_CANVAS = (288, 192)          # shown at half size
PDF_CANVAS = (360, 240)
ICON_CANVAS = (96, 96)
SHOW = {"badge": 144, "pdf": 180, "icon": 44}

LIGHT = dict(bg="#F4F2FB", bg2="#E9E6F7", ink="#17163F", sub="#5A5880", line="#B9B4E2", main="#3D3BC4",
             accent="#E8A317", eyebrow="#3D3BC4", disc="#FFFFFF")
DARK = dict(bg="#0D0C24", bg2="#15143A", ink="#EDEBFF", sub="#A5A2D0", line="#34318A", main="#8E8CFF",
            accent="#FFC247", eyebrow="#FFC247", disc="#0D0C24")
TILES = [("#3D3BC4", "#17163F"), ("#5B3FD1", "#1E1650"), ("#1F6FB8", "#10224F"), ("#0E8A8C", "#0E2E4A"),
         ("#8B3FB5", "#2A1450"), ("#2F55D4", "#141A57")]
SERIF = "Georgia, 'Iowan Old Style', 'Palatino Linotype', 'Times New Roman', serif"
MONOF = "ui-monospace, 'SF Mono', Menlo, Consolas, 'Liberation Mono', monospace"


# ------------------------------------------------------------------ helpers
def esc(s):
    return html.escape(str(s), quote=True)


def slug(s, n=44):
    return re.sub(r"[^a-z0-9]+", "-", s.lower().replace("&", " and ")).strip("-")[:n] or "item"


def norm(s):
    return re.sub(r"[^a-z0-9]+", " ", s.lower().replace("&", " and ")).strip()


def name_of(p):
    return NAMES.get(p) or p.replace("-", " ").replace("_", " ").title()


def anchor(name):
    return re.sub(r"\s+", "-", re.sub(r"[^\w\s-]", "", name.lower()).strip())


def month(d):
    return d.strftime("%b %Y")


def day(d):
    return f"{d.day} {d.strftime('%b %Y')}"


def parse_date(v):
    for fmt in ("%B %d, %Y", "%b %d, %Y"):
        try:
            return datetime.strptime(str(v).strip(), fmt).date()
        except ValueError:
            pass
    m = re.match(r"\s*(\d{4})-(\d{2})-(\d{2})", str(v or ""))
    if not m:
        return None
    try:
        return date(int(m[1]), int(m[2]), int(m[3]))
    except ValueError:
        return None


def write_bytes(path, data, kept):
    path = Path(path)
    kept.add(path.resolve())
    if path.exists() and path.read_bytes() == data:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def write_text(path, text, kept):
    write_bytes(path, text.encode("utf-8"), kept)


def copy_file(src, dst, kept):
    dst = Path(dst)
    kept.add(dst.resolve())
    if dst.exists() and dst.stat().st_size == Path(src).stat().st_size and dst.read_bytes() == Path(src).read_bytes():
        return
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dst)


# ------------------------------------------------------------------ SVG art
def f(x):
    return f"{x:.1f}".rstrip("0").rstrip(".")


def rosette(cx, cy, R, n, ratio, color, op, sw=0.8):
    out = []
    for i in range(n):
        a = 180 * i / n
        out.append(f'<ellipse cx="{f(cx)}" cy="{f(cy)}" rx="{f(R)}" ry="{f(R * ratio)}" '
                   f'transform="rotate({f(a)} {f(cx)} {f(cy)})"/>')
    return f'<g fill="none" stroke="{color}" stroke-opacity="{op}" stroke-width="{sw}">{"".join(out)}</g>'


def lace(cx, cy, R, r, d, color, op, sw=0.7):
    """Hypotrochoid, the looping thread of a banknote rosette."""
    g = math.gcd(R, r)
    turns = r // g
    steps = 90 * turns
    pts = []
    for i in range(steps + 1):
        t = 2 * math.pi * turns * i / steps
        x = (R - r) * math.cos(t) + d * math.cos((R - r) / r * t)
        y = (R - r) * math.sin(t) - d * math.sin((R - r) / r * t)
        pts.append(f"{f(cx + x)},{f(cy + y)}")
    return (f'<polyline points="{" ".join(pts)}" fill="none" stroke="{color}" '
            f'stroke-opacity="{op}" stroke-width="{sw}" stroke-linejoin="round"/>')


def waves(x0, x1, y, amp, period, color, op, sw=0.9, count=3):
    out = []
    for k in range(count):
        ph = 2 * math.pi * k / count
        pts, x = [], x0
        while x <= x1:
            pts.append(f"{f(x)},{f(y + amp * math.sin(2 * math.pi * (x - x0) / period + ph))}")
            x += 8
        out.append(f'<polyline points="{" ".join(pts)}" fill="none" stroke="{color}" stroke-opacity="{op}" '
                   f'stroke-width="{sw}"/>')
    return "".join(out)


def header_svg(p, total, issuers):
    W, H = 1280, 300
    cx, cy = 1030, 150
    return f'''<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" viewBox="0 0 {W} {H}" width="{W}" height="{H}" role="img" aria-label="Certifications of {esc(OWNER)}">
<defs>
<clipPath id="c"><rect width="{W}" height="{H}" rx="22"/></clipPath>
<linearGradient id="g" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="{p['bg']}"/><stop offset="1" stop-color="{p['bg2']}"/></linearGradient>
<path id="ring" d="M {cx - 90} {cy} a 90 90 0 1 1 180 0 a 90 90 0 1 1 -180 0"/>
</defs>
<g clip-path="url(#c)">
<rect width="{W}" height="{H}" fill="url(#g)"/>
{rosette(1150, 170, 250, 54, 0.42, p['line'], 0.55)}
{lace(1150, 170, 170, 63, 90, p['line'], 0.5)}
{rosette(cx, cy, 138, 36, 0.4, p['main'], 0.5)}
{lace(cx, cy, 101, 37, 66, p['accent'], 0.7)}
<circle cx="{cx}" cy="{cy}" r="108" fill="{p['bg']}" stroke="{p['main']}" stroke-width="1.5"/>
<circle cx="{cx}" cy="{cy}" r="72" fill="{p['disc']}" fill-opacity="0.55" stroke="{p['accent']}" stroke-width="2"/>
<text font-family="{MONOF}" font-size="12.5" letter-spacing="3.6" fill="{p['sub']}"><textPath href="#ring" xlink:href="#ring" startOffset="0">VERIFIED AT THE ISSUER • PUBLIC RECORD • VERIFIED AT THE ISSUER •</textPath></text>
<text x="{cx}" y="{cy + 18}" text-anchor="middle" font-family="{SERIF}" font-size="58" font-weight="700" fill="{p['ink']}">{total}</text>
<text x="{cx}" y="{cy + 42}" text-anchor="middle" font-family="{MONOF}" font-size="11.5" letter-spacing="3" fill="{p['sub']}">VERIFIED</text>
<text x="64" y="66" font-family="{MONOF}" font-size="15" letter-spacing="6" fill="{p['eyebrow']}">CERTIFICATIONS  \u00b7  {issuers} ISSUERS</text>
<rect x="64" y="82" width="56" height="3" fill="{p['accent']}"/>
<text x="62" y="158" font-family="{SERIF}" font-size="66" fill="{p['ink']}">Jeremy “ShoeMoney”</text>
<text x="62" y="236" font-family="{SERIF}" font-size="84" font-style="italic" font-weight="700" fill="{p['ink']}">Schoemaker</text>
{waves(0, W, 278, 5, 160, p['main'], 0.55)}
</g>
</svg>
'''


def banner_svg(p, title, sub, count):
    W, H = 1280, 110
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" role="img" aria-label="{esc(title)}, {esc(count)}">
<defs><clipPath id="c"><rect width="{W}" height="{H}" rx="18"/></clipPath>
<linearGradient id="g" x1="0" y1="0" x2="1" y2="0"><stop offset="0" stop-color="{p['bg2']}"/><stop offset="1" stop-color="{p['bg']}"/></linearGradient></defs>
<g clip-path="url(#c)">
<rect width="{W}" height="{H}" fill="url(#g)"/>
{rosette(1190, 55, 160, 40, 0.3, p['line'], 0.6)}
{lace(1190, 55, 101, 37, 50, p['accent'], 0.55)}
{waves(0, W, 96, 4, 120, p['main'], 0.5, 0.8, 2)}
<rect x="48" y="26" width="5" height="46" fill="{p['accent']}"/>
<text x="72" y="52" font-family="{SERIF}" font-size="36" font-weight="700" fill="{p['ink']}">{esc(title)}</text>
<text x="72" y="74" font-family="{MONOF}" font-size="13" letter-spacing="3" fill="{p['sub']}">{esc(sub.upper())}</text>
<text x="1120" y="64" text-anchor="end" font-family="{SERIF}" font-size="38" font-style="italic" fill="{p['main']}">{esc(count)}</text>
</g>
</svg>
'''


def rule_svg(p):
    W, H = 1280, 28
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" aria-hidden="true">'
            f'{waves(0, W, 14, 6, 140, p["main"], 0.55, 0.9, 3)}'
            f'<rect x="{W // 2 - 4}" y="10" width="8" height="8" transform="rotate(45 {W // 2} 14)" fill="{p["accent"]}"/>'
            f'</svg>\n')


def tile_svg(idx, mono):
    a, b = TILES[idx % len(TILES)]
    size = 38 if len(mono) <= 2 else 30
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 112 112" width="112" height="112" aria-hidden="true">
<defs><linearGradient id="t" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="{a}"/><stop offset="1" stop-color="{b}"/></linearGradient>
<clipPath id="k"><rect width="112" height="112" rx="26"/></clipPath></defs>
<g clip-path="url(#k)"><rect width="112" height="112" fill="url(#t)"/>
{rosette(56, 56, 66, 22, 0.4, "#FFFFFF", 0.16, 0.7)}
<text x="56" y="{66 if size == 38 else 64}" text-anchor="middle" font-family="{SERIF}" font-size="{size}" font-weight="700" fill="#FFFFFF">{esc(mono)}</text>
<rect x="44" y="80" width="24" height="3" fill="#FFC247"/></g></svg>
'''


# ------------------------------------------------------------------ images
def run(cmd):
    return subprocess.run(cmd, capture_output=True, check=True).stdout


_IMG_CACHE = {}


def load_image(src):
    src = str(src)
    if src.lower().endswith(".svg"):
        if src not in _IMG_CACHE:
            _IMG_CACHE[src] = _load_image(src)
        return _IMG_CACHE[src].copy()
    return _load_image(src)


def _load_image(src):
    low = src.lower()
    if low.endswith(".svg"):
        return Image.open(io.BytesIO(run(["rsvg-convert", "-w", "576", src]))).convert("RGBA")
    if low.endswith(".pdf"):
        tmp = tempfile.mkdtemp(prefix="certpdf")
        try:
            run(["pdftoppm", "-png", "-r", "110", "-f", "1", "-l", "1", "-singlefile", src, tmp + "/p"])
            with Image.open(tmp + "/p.png") as im:
                return im.convert("RGBA")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
    with Image.open(src) as im:
        return im.convert("RGBA")


def fit(im, size, frame=True):
    W, H = size
    pad = 8
    im = im.copy()
    im.thumbnail((W - 2 * pad, H - 2 * pad), Image.LANCZOS)
    if frame and im.getchannel("A").getextrema()[0] >= 250:
        r = max(8, im.width // 28)
        mask = Image.new("L", im.size, 0)
        ImageDraw.Draw(mask).rounded_rectangle((0, 0, im.width - 1, im.height - 1), r, fill=255)
        im.putalpha(mask)
        edge = Image.new("RGBA", im.size, (0, 0, 0, 0))
        ImageDraw.Draw(edge).rounded_rectangle((0, 0, im.width - 1, im.height - 1), r, outline=(120, 118, 170, 150), width=2)
        im = Image.alpha_composite(im, edge)
    canvas = Image.new("RGBA", size, (0, 0, 0, 0))
    canvas.paste(im, ((W - im.width) // 2, (H - im.height) // 2), im)
    return canvas


def save(im, path, fmt, kept):
    buf = io.BytesIO()
    if fmt == "png":
        im.quantize(colors=160, method=Image.FASTOCTREE, dither=Image.NONE).save(buf, "PNG", optimize=True) \
            if im.getchannel("A").getextrema()[0] == 255 else im.save(buf, "PNG", optimize=True)
    else:
        im.save(buf, "WEBP", quality=82, method=6)
    write_bytes(path, buf.getvalue(), kept)


def tail_id(url):
    return urlparse(url).path.rstrip("/").rsplit("/", 1)[-1]


class MsIcons:
    """Matches Microsoft Learn rows to the public catalog art, when the catalog cache is around."""

    def __init__(self):
        self.idx = {}
        cat = MS_BUILD / "ms-catalog.json"
        self.cache = MS_BUILD / "ms-svg-cache"
        if cat.exists() and self.cache.exists():
            data = json.loads(cat.read_text(encoding="utf-8"))
            for kind in ("modules", "learningPaths"):
                for x in data.get(kind, []):
                    self.idx.setdefault(norm(x["title"]), {}).setdefault(kind, x)

    def find(self, row):
        if not self.idx:
            return None
        key = norm(row["title"])
        if key not in self.idx:
            close = difflib.get_close_matches(key, self.idx.keys(), n=1, cutoff=0.93)
            if not close:
                return None
            key = close[0]
        kinds = self.idx[key]
        trophy = str(row.get("image_file") or "").endswith("trophy.svg")
        item = (kinds.get("learningPaths") if trophy else kinds.get("modules")) or next(iter(kinds.values()))
        url = item.get("icon_url")
        svg = self.cache / Path(urlparse(url or "").path).name if url else None
        return svg if svg and svg.exists() else None


def source_for(row, ms):
    plat = row["platform"]
    cands = []
    if plat == "microsoft":
        cands.append(ms.find(row))
        im = row.get("image_file") or ""
        if im.endswith(".svg"):
            cands.append(Path(im))
        cands.append(RES / "microsoft" / "generic-badge.svg")
    else:
        cands.append(Path(row["image_file"]) if row.get("image_file") else None)
        tid = tail_id(row["url"])
        cands.append(RES / plat / f"{tid}.pdf")
        cands.append(MS_BUILD / "legacy" / f"cert-{tid}.webp")
    for c in cands:
        if c and Path(c).is_file():
            return Path(c)
    return None


# ------------------------------------------------------------------ data
def source_dates(plat, cache={}):
    """url -> date from the platform's own certs.json, for rows the merged file left undated."""
    if plat not in cache:
        found = {}
        try:
            data = json.loads((RES / plat / "certs.json").read_text(encoding="utf-8"))
            for x in data if isinstance(data, list) else []:
                for k in ("issued", "date", "completed"):
                    d = parse_date(x.get(k))
                    if d and x.get("url"):
                        found[x["url"]] = d
                        break
        except (OSError, ValueError):
            pass
        cache[plat] = found
    return cache[plat]


def load_verified():
    rows = json.loads(CREDS.read_text(encoding="utf-8"))
    out = []
    for r in rows:
        d = parse_date(r.get("issued")) or source_dates(r["platform"]).get(r.get("url"))
        if not r.get("title") or not str(r.get("url", "")).startswith("http"):
            print("skip (incomplete row):", r.get("title"), file=sys.stderr)
            continue
        out.append(dict(r, _date=d))
    return out


def load_pdfs():
    out = []
    for plat in PDF_ISSUERS:
        cf = RES / plat / "certs.json"
        if not cf.exists():
            continue
        for r in json.loads(cf.read_text(encoding="utf-8")):
            if r.get("status") not in (None, "complete"):
                continue
            name = r.get("pdf") or (r.get("image") if str(r.get("image", "")).lower().endswith(".pdf") else None)
            src = RES / plat / name if name else None
            d = parse_date(r.get("issued"))
            if not src or not src.is_file() or not r.get("course") or d is None:
                continue
            out.append(dict(platform=plat, title=r["course"], pdf=src, _date=d))
    return out


def sort_rows(rows):
    return sorted(rows, key=lambda r: (-(r["_date"].toordinal() if r["_date"] else 0), r["title"].casefold()))


def order_issuers(slugs, preferred):
    rank = {s: i for i, s in enumerate(preferred)}
    return sorted(slugs, key=lambda s: (rank.get(s, 999), name_of(s).casefold()))


# ------------------------------------------------------------------ markdown
SPACER = '<img src="assets/spacer.svg" width="400" height="1" alt="">'


def img_tag(src, width, alt):
    return f'<img src="{esc(src)}" width="{width}" alt="{esc(alt)}">'


def grid_cells(rows, kind):
    cells = []
    for r in rows:
        href = esc(r["href"])
        alt = f'{r["title"]}, {name_of(r["platform"])}'
        cells.append(
            f'<td align="center" valign="top" width="{100 // COLS}%">'
            f'<a href="{href}">{img_tag(r["thumb"], SHOW[kind], alt)}</a><br>'
            f'<a href="{href}"><b>{esc(r["title"])}</b></a><br><sub>{day(r["_date"]) if r["_date"] else "&nbsp;"}</sub>{SPACER}</td>')
    while len(cells) % COLS:
        cells.append(f'<td width="{100 // COLS}%"></td>')
    lines = ["<table width=\"100%\">"]
    for i in range(0, len(cells), COLS):
        lines.append("<tr>" + "".join(cells[i:i + COLS]) + "</tr>")
    lines.append("</table>")
    return "\n".join(lines)


def compact_cells(rows):
    cells = []
    for r in rows:
        href = esc(r["href"])
        cells.append(
            f'<td valign="middle" width="48">{img_tag(r["thumb"], SHOW["icon"], r["title"])}</td>'
            f'<td valign="middle"><a href="{href}">{esc(r["title"])}</a><br><sub>{day(r["_date"]) if r["_date"] else "&nbsp;"}</sub></td>')
    if len(cells) % 2:
        cells.append('<td width="48"></td><td></td>')
    lines = ["<table width=\"100%\">"]
    for i in range(0, len(cells), 2):
        lines.append("<tr>" + "".join(cells[i:i + 2]) + "</tr>")
    lines.append("</table>")
    return "\n".join(lines)


def picture(name, alt, width="100%"):
    return (f'<picture>\n<source media="(prefers-color-scheme: dark)" srcset="assets/{name}-dark.svg">\n'
            f'<img src="assets/{name}-light.svg" alt="{esc(alt)}" width="{width}">\n</picture>')


def section(plat, rows, kind, verify_note):
    name = name_of(plat)
    n = len(rows)
    dated = [r["_date"] for r in rows if r["_date"]]
    span = ""
    if dated:
        first, last = min(dated), max(dated)
        span = month(last) if month(first) == month(last) else f"{month(first)} to {month(last)}"
    site = SITES.get(plat)
    meta = f'{n} credential{"s" if n != 1 else ""}' + (f'&nbsp;·&nbsp;{esc(span)}' if span else "")
    if site:
        meta += f'&nbsp;·&nbsp;<a href="{esc(site)}">{esc(urlparse(site).netloc)}</a>'
    out = [f"## {name}", "", f"<sub>{meta}</sub>", ""]
    if verify_note:
        out += [f"<sub>{verify_note}</sub>", ""]
    render = (lambda rs: compact_cells(rs)) if plat in COMPACT else (lambda rs: grid_cells(rs, kind))
    if plat in COMPACT:
        head, rest = [], rows
    else:
        head, rest = rows[:PREVIEW], rows[PREVIEW:]
        if len(rest) <= 2:
            head, rest = rows, []
    if head:
        out += [render(head), ""]
    if rest:
        label = f"Show all {n} credentials" if not head else f"Show the other {len(rest)} credentials"
        out += ["<details>", f"<summary><b>{label}</b></summary>", "<br>", render(rest), "</details>", ""]
    return "\n".join(out)


def index_table(items, label):
    """items: list of (plat, count). Mosaic of tiles linking to each section."""
    cells = []
    for plat, cnt in items:
        a = "#" + anchor(name_of(plat))
        cells.append(
            f'<td align="center" valign="top" width="{100 // COLS}%">'
            f'<a href="{a}"><img src="assets/issuers/{plat}.svg" width="52" alt=""></a><br>'
            f'<a href="{a}"><b>{esc(name_of(plat))}</b></a><br><sub>{cnt} {label if cnt != 1 else label[:-1]}</sub>{SPACER}</td>')
    while len(cells) % COLS:
        cells.append(f'<td width="{100 // COLS}%"></td>')
    lines = ['<table width="100%">']
    for i in range(0, len(cells), COLS):
        lines.append("<tr>" + "".join(cells[i:i + COLS]) + "</tr>")
    lines.append("</table>")
    return "\n".join(lines)


def shield(label, value, color):
    lab = label.replace(" ", "%20").replace("-", "--")
    val = str(value).replace(" ", "%20").replace("-", "--")
    return (f'<img alt="{esc(value)} {esc(label)}" '
            f'src="https://img.shields.io/badge/{lab}-{val}-{color}?style=for-the-badge&labelColor=17163F">')


# ------------------------------------------------------------------ main
def build(out):
    kept = set()
    ms = MsIcons()
    verified = load_verified()
    pdfs = load_pdfs()

    # --- thumbnails
    def do_row(r):
        plat = r["platform"]
        kind = "icon" if plat in COMPACT else "badge"
        key = r["title"] if plat in COMPACT else r["url"]
        name = f'{slug(r["title"])}-{hashlib.sha1((key + r["title"]).encode()).hexdigest()[:6]}.webp'
        rel = f"badges/{plat}/{name}"
        dst = out / rel
        src = source_for(r, ms)
        size = ICON_CANVAS if kind == "icon" else BADGE_CANVAS
        if src is not None:
            try:
                save(fit(load_image(src), size, frame=kind != "icon"), dst, "webp", kept)
            except Exception as exc:  # unreadable source falls through to an existing copy or the placeholder
                print(f"warn: {src}: {exc}", file=sys.stderr)
                src = None
        if src is None and dst.exists():
            kept.add(dst.resolve())
        elif src is None:
            if plat in SKIP_WITHOUT_IMAGE:
                print("skip (no image):", plat, r["title"], file=sys.stderr)
                return None
            tile = load_image_from_svg(tile_svg(ORDER.index(plat) if plat in ORDER else 0, MONO.get(plat, name_of(plat)[:2].upper())))
            save(fit(tile, size, frame=False), dst, "webp", kept)
            print("note: placeholder badge for", plat, r["title"], file=sys.stderr)
        return dict(r, href=r["url"], thumb=rel, kind=kind)

    by_plat = {}
    with ThreadPoolExecutor(8) as pool:
        for row in pool.map(do_row, verified):
            if row:
                by_plat.setdefault(row["platform"], []).append(row)

    pdf_by = {}
    for r in pdfs:
        plat = r["platform"]
        base = r["pdf"].stem
        copy_file(r["pdf"], out / "certificates" / plat / r["pdf"].name, kept)
        rel = f"badges/{plat}/{base}.png"
        save(fit(load_image(r["pdf"]), PDF_CANVAS), out / rel, "png", kept)
        pdf_by.setdefault(plat, []).append(
            dict(r, href=f"certificates/{plat}/{r['pdf'].name}", thumb=rel, kind="pdf"))

    v_plats = order_issuers(by_plat, ORDER)
    p_plats = order_issuers(pdf_by, PDF_ISSUERS)
    total = sum(len(v) for v in by_plat.values())
    npdf = sum(len(v) for v in pdf_by.values())
    latest = max(r["_date"] for v in by_plat.values() for r in v if r["_date"])

    # --- art
    for tag, pal in (("light", LIGHT), ("dark", DARK)):
        write_text(out / f"assets/header-{tag}.svg", header_svg(pal, total, len(v_plats) + len(p_plats)), kept)
        write_text(out / f"assets/rule-{tag}.svg", rule_svg(pal), kept)
        write_text(out / f"assets/verified-{tag}.svg",
                   banner_svg(pal, "Verified at the issuer", "Each one opens its public verification page", f"{total} credentials"), kept)
        write_text(out / f"assets/completion-{tag}.svg",
                   banner_svg(pal, "Certificates of completion", "The certificate PDF itself, no public page", f"{npdf} certificates"), kept)
    for i, plat in enumerate(v_plats + p_plats):
        mono = MONO.get(plat) or "".join(w[0] for w in name_of(plat).split())[:3].upper()
        write_text(out / f"assets/issuers/{plat}.svg", tile_svg(i, mono), kept)

    # --- README
    md = [picture("header", f"Certifications of {OWNER}"), "", "# Certifications", "",
          f'Every credential I have earned, each with a link to verify it at the issuer. '
          f'The same record lives on my <a href="{LIVE_WALL}">live badge wall</a>.', "",
          '<p align="center">',
          shield("verified credentials", total, "3D3BC4"),
          shield("issuers", len(v_plats) + len(p_plats), "5B3FD1"),
          shield("certificate PDFs", npdf, "E8A317"),
          shield("latest credential", month(latest), "0E8A8C"),
          "</p>", "",
          f'<p align="center"><a href="{LIVE_WALL}"><b>Open the live badge wall</b></a></p>', "",
          picture("verified", f"Verified at the issuer, {total} credentials"), "",
          index_table([(p, len(by_plat[p])) for p in v_plats], "credentials"), ""]
    if pdf_by:
        md += [picture("completion", f"Certificates of completion, {npdf} certificates"), "",
               index_table([(p, len(pdf_by[p])) for p in p_plats], "certificates"), ""]
    md += [picture("rule", "", "100%"), ""]
    for p in v_plats:
        note = None
        if p == "microsoft":
            note = ("Microsoft lists every achievement on one public profile, so each link below opens "
                    f'<a href="{esc(by_plat[p][0]["url"])}">that profile</a>.')
        md += [section(p, sort_rows(by_plat[p]), "badge", note), ""]
    if pdf_by:
        md += [picture("completion", f"Certificates of completion, {npdf} certificates"), "",
               "These issuers do not publish a verification page, so each card opens the certificate PDF.", ""]
        for p in p_plats:
            md += [section(p, sort_rows(pdf_by[p]), "pdf", None), ""]
    md += [picture("rule", "", "100%"), "",
           f'<p align="center"><sub>{esc(OWNER)}&nbsp;·&nbsp;latest credential {month(latest)}&nbsp;·&nbsp;'
           f'<a href="{LIVE_WALL}">shoemoney.com</a></sub></p>', ""]
    write_text(out / "assets/spacer.svg", '<svg xmlns="http://www.w3.org/2000/svg" width="1" height="1"/>\n', kept)
    write_text(out / "README.md", "\n".join(md), kept)

    # --- remove files we no longer produce
    for sub in ("assets", "badges", "certificates"):
        base = out / sub
        if base.exists():
            for p in sorted(base.rglob("*"), reverse=True):
                if p.is_file() and p.resolve() not in kept:
                    p.unlink()
                elif p.is_dir() and not any(p.iterdir()):
                    p.rmdir()
    print(f"{total} verified credentials, {len(v_plats)} issuers, {npdf} PDFs, latest {month(latest)}")


def load_image_from_svg(svg):
    p = Path(tempfile.mkdtemp(prefix="tile")) / "t.svg"
    p.write_text(svg, encoding="utf-8")
    try:
        return load_image(p)
    finally:
        shutil.rmtree(p.parent, ignore_errors=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(HERE))
    build(Path(ap.parse_args().out).resolve())
