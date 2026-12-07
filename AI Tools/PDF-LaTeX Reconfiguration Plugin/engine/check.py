#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""check.py — PDF -> Chinese LaTeX book reconstruction: mechanical enforcement engine.

This single-file engine implements the machine-checkable part of the
``PDF_LaTeX重构提示词`` specifications (v13 faithful / v14 complete):

  * deterministic PDF source access (page inventory, page text, search, render, crop)
  * quote verification against the real extracted page text (anti-hallucination)
  * append-only audit ledgers with schema, foreign-key and provenance validation
  * a LaTeX/label/xref/ledger/PDF linter producing audit/check-report.json
  * input sealing (SHA-256 manifest) and a completion gate

It is designed to be copied to a book project's root as ``check.py`` and to be
driven by the DSH ``texbook_*`` tools.  Only the Python standard library is
required; Pillow is used for page-ink statistics when available.

Commands (all print one JSON object on stdout, exit 0 on success):
  init | status | source index|page|search|render|crop | links |
  audit record|query|verify|waive | check | seal | gate
"""

from __future__ import annotations

import argparse
import csv
import difflib
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unicodedata
import zlib
from pathlib import Path

ENGINE_VERSION = "1.4.1"
CONFIG_NAME = "texbook.json"
LEDGER_DIR = "audit"
SOURCE_DIR = "audit/source"
PAGES_DIR = "audit/source/pages"
EVIDENCE_DIR = "audit/evidence"
REPORT_PATH = "audit/check-report.json"
MANIFEST_PATH = "manifest.json"
SEAL_PATH = "audit/seal.json"
LINKS_PATH = "audit/links.json"
AUX_PATH = "main.aux"

STATUSES = ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A", "OPEN", "CLOSED")

DEFAULT_CONFIG = {
    "schema": 1,
    "engine_version": ENGINE_VERSION,
    "mode": "complete",           # complete = v14, faithful = v13
    "source_pdf": "source.pdf",
    "main_tex": "main.tex",
    "final_pdf": "main.pdf",
    "template_profile": "",
    "template_dir": "",
    "styles_dir": "",
    "output_dir": "",
    "build": {
        "engine": "xelatex",
        "bibliography": "biber",
        "passes": 3,
        "timeout": 900,
    },
    "require_quote_verification": True,
    "min_quote_chars": 8,
    "min_quote_score": 0.92,
    "dpi_page": 200,
    "dpi_figure": 300,
    "language": "zh",
}

FORBIDDEN_LABEL_PREFIXES = (
    "thm:", "prop:", "lem:", "cor:", "def:", "exa:", "exas:", "exe:",
    "eq:", "fig:", "tab:", "chap:", "sec:", "subsec:",
)

ENV_PREFIX = {
    "chapter": "chapter:", "section": "section:",
    "subsection": "subsection:", "subsubsection": "subsubsection:",
    "theorem": "theorem:", "proposition": "proposition:", "lemma": "lemma:",
    "corollary": "corollary:", "definition": "definition:", "axiom": "axiom:",
    "postulate": "postulate:", "remark": "remark:", "example": "example:",
    "examples": "examples:", "exercise": "exercise:", "proof": "proof:",
    "solution": "solution:", "figure": "figure:", "table": "table:",
    "align": "align:", "enumerate": "item:",
    "note": "note:", "assumption": "assumption:",
    "conclusion": "conclusion:", "property": "property:",
}

NUMBERED_OBJECT_ENVS = (
    "theorem", "proposition", "lemma", "corollary", "definition", "axiom",
    "postulate", "remark", "example", "examples", "exercise",
)

UNNUMBERED_ANCHOR_ENVS = (
    "proof", "solution", "remark", "note", "assumption", "conclusion", "property",
)

# Starred theorem-like environments are unnumbered: same prefix, real anchor required.
for _env in NUMBERED_OBJECT_ENVS:
    ENV_PREFIX.setdefault(_env + "*", ENV_PREFIX.get(_env, _env + ":"))
UNNUMBERED_ANCHOR_ENVS = UNNUMBERED_ANCHOR_ENVS + tuple(
    _env + "*" for _env in NUMBERED_OBJECT_ENVS
)


# ---------------------------------------------------------------------------
# errors / small utilities
# ---------------------------------------------------------------------------

class EngineError(Exception):
    """A structured, user-facing failure (never a silent guess)."""

    def __init__(self, code, message, details=None):
        super().__init__(message)
        self.code = code
        self.message = message
        self.details = details or {}


def fail(code, message, **details):
    raise EngineError(code, message, details)


def iso_now():
    return time.strftime("%Y-%m-%dT%H:%M:%S%z")


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256_file(path, chunk=1 << 20):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            block = fh.read(chunk)
            if not block:
                break
            h.update(block)
    return h.hexdigest()


def sha256_text(text):
    return sha256_bytes(text.encode("utf-8"))


def read_json(path, default=None):
    try:
        with open(path, "r", encoding="utf-8") as fh:
            return json.load(fh)
    except FileNotFoundError:
        return default
    except json.JSONDecodeError as exc:
        fail("BAD_JSON", "无法解析 JSON 文件: %s (%s)" % (path, exc))


def write_json(path, obj):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with open(tmp, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(obj, fh, ensure_ascii=False, indent=2)
        fh.write("\n")
    os.replace(tmp, path)


def write_text(path, text):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with open(tmp, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    os.replace(tmp, path)


def read_text(path):
    with open(path, "r", encoding="utf-8-sig", errors="replace") as fh:
        return fh.read()


def resolve_root(value):
    root = Path(value or os.getcwd()).expanduser().resolve()
    if not root.is_dir():
        fail("ROOT_NOT_FOUND", "工程根目录不存在: %s" % root)
    return root


def ensure_inside(root, target, what="写入"):
    """All engine writes must stay under the project root."""
    root = Path(root).resolve()
    target = Path(target).resolve()
    try:
        common = os.path.commonpath([str(root), str(target)])
    except ValueError:
        common = ""
    if common != str(root):
        fail("OUTSIDE_ROOT", "%s目标越出工程根目录: %s" % (what, target))
    return target


def rel(root, path):
    try:
        return str(Path(path).resolve().relative_to(Path(root).resolve())).replace("\\", "/")
    except ValueError:
        return str(path)


def ensure_dir(path):
    Path(path).mkdir(parents=True, exist_ok=True)
    return Path(path)


def is_ascii(text):
    try:
        str(text).encode("ascii")
        return True
    except UnicodeEncodeError:
        return False


def short_path(path):
    """Windows 8.3 short path, when the volume provides one."""
    if os.name != "nt":
        return None
    try:
        import ctypes
        from ctypes import wintypes

        get_short = ctypes.windll.kernel32.GetShortPathNameW
        get_short.argtypes = [wintypes.LPCWSTR, wintypes.LPWSTR, wintypes.DWORD]
        get_short.restype = wintypes.DWORD
        buf = ctypes.create_unicode_buffer(32768)
        got = get_short(str(path), buf, 32768)
        if got and is_ascii(buf.value) and os.path.exists(buf.value):
            return buf.value
    except Exception:
        return None
    return None


def ascii_path(path):
    """Return a path the Poppler CLI (ANSI argv on Windows) can open.

    Order: unchanged ASCII path -> 8.3 short path -> ASCII mirror in the temp dir.
    On non-Windows hosts Poppler handles UTF-8 paths natively, so no mirroring.
    """
    path = Path(path).resolve()
    if os.name != "nt":
        return str(path)
    if is_ascii(str(path)):
        return str(path)
    sp = short_path(path)
    if sp:
        return sp
    digest = sha256_text(str(path))[:12]
    mirror_dir = Path(tempfile.gettempdir()) / ("pdfbook-mirror-" + digest)
    mirror_dir.mkdir(parents=True, exist_ok=True)
    target = mirror_dir / ("src" + path.suffix.lower())
    if not target.exists() or target.stat().st_size != path.stat().st_size:
        shutil.copyfile(path, target)
    return str(target)


def run_cmd(args, cwd=None, timeout=600, binary=False):
    try:
        proc = subprocess.run(
            args, cwd=str(cwd) if cwd else None,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=timeout, check=False,
        )
    except FileNotFoundError:
        fail("TOOL_MISSING", "找不到外部程序: %s" % args[0])
    except subprocess.TimeoutExpired:
        fail("TOOL_TIMEOUT", "外部程序超时: %s" % " ".join(str(a) for a in args[:3]))
    if binary:
        return proc.returncode, proc.stdout, proc.stderr
    return (
        proc.returncode,
        proc.stdout.decode("utf-8", "replace"),
        proc.stderr.decode("utf-8", "replace"),
    )


def which_tool(name):
    found = shutil.which(name)
    if found:
        return found
    # TeX Live installs the Poppler tools next to xelatex; PATH normally has them.
    for base in (r"D:\Software\texlive\2026\bin\windows",):
        candidate = Path(base) / (name + ".exe")
        if candidate.exists():
            return str(candidate)
    return None


def require_tool(name):
    found = which_tool(name)
    if not found:
        fail("TOOL_MISSING",
             "缺少 %s（Poppler 工具）。请安装 Poppler 或 TeX Live 并将其 bin 目录加入 PATH；"
             "该检查无法进行，按规范应记为 BLOCKED，不能猜测结果。" % name)
    return found


def tool_version(name):
    exe = which_tool(name)
    if not exe:
        return None
    rc, out, err = run_cmd([exe, "-v"], timeout=30)
    text = (out + err).strip().splitlines()
    return {"path": exe, "version": text[0] if text else ""}


# ---------------------------------------------------------------------------
# project config
# ---------------------------------------------------------------------------

def config_path(root):
    return Path(root) / CONFIG_NAME


def load_config(root):
    cfg = read_json(config_path(root))
    if cfg is None:
        fail("CONFIG_MISSING",
             "未找到 %s。请先运行 `check.py init` 初始化工程，不能凭目录猜测工程配置。" % CONFIG_NAME)
    merged = dict(DEFAULT_CONFIG)
    merged.update(cfg)
    return merged


def save_config(root, cfg):
    write_json(config_path(root), cfg)


def source_pdf_path(root, cfg=None, index=None):
    cfg = cfg or load_config(root)
    value = (index or {}).get("pdf", {}).get("path") or cfg.get("source_pdf") or "source.pdf"
    p = Path(value)
    if not p.is_absolute():
        p = Path(root) / p
    p = p.resolve()
    if not p.is_file():
        fail("SOURCE_PDF_MISSING", "原书 PDF 不存在: %s" % p)
    return p


def final_pdf_path(root, cfg=None):
    cfg = cfg or load_config(root)
    p = Path(cfg.get("final_pdf") or "main.pdf")
    if not p.is_absolute():
        p = Path(root) / p
    return p.resolve()


# ---------------------------------------------------------------------------
# source index
# ---------------------------------------------------------------------------

def index_path(root):
    return Path(root) / SOURCE_DIR / "index.json"


def parse_pdfinfo(text):
    info = {}
    for line in text.splitlines():
        if ":" not in line:
            continue
        key, value = line.split(":", 1)
        key = key.strip()
        value = value.strip()
        if not key or key.startswith("Page ") or key.startswith("Tagged") and False:
            pass
        info[key] = value
    return info


def build_source_index(root, force=False):
    root = Path(root)
    cfg = load_config(root)
    pdf = source_pdf_path(root, cfg)
    pdf_sha = sha256_file(pdf)
    existing = read_json(index_path(root), None)
    if existing and not force and existing.get("pdf", {}).get("sha256") == pdf_sha:
        return existing

    pdfinfo = require_tool("pdfinfo")
    pdftotext = require_tool("pdftotext")
    ascii_pdf = ascii_path(pdf)
    rc, out, err = run_cmd([pdfinfo, "-enc", "UTF-8", ascii_pdf], timeout=180)
    if rc != 0:
        fail("PDFINFO_FAILED", "pdfinfo 读取失败: %s" % (err.strip() or out.strip()))
    info = parse_pdfinfo(out)
    pages_raw = info.get("Pages", "")
    try:
        page_count = int(pages_raw)
    except ValueError:
        fail("PDFINFO_FAILED", "pdfinfo 未报告有效页数: %r" % pages_raw)
    if page_count <= 0:
        fail("PDF_EMPTY", "原书 PDF 页数为 0")

    page_size = info.get("Page size", "")
    m = re.match(r"([\d.]+)\s*x\s*([\d.]+)", page_size)
    base_w, base_h = (float(m.group(1)), float(m.group(2))) if m else (0.0, 0.0)

    # Per-page size/rotation overrides (Poppler prints them with -f/-l).
    per_page = {}
    rc2, out2, _ = run_cmd([pdfinfo, "-enc", "UTF-8", "-f", "1", "-l", str(page_count), ascii_pdf], timeout=300)
    if rc2 == 0:
        for line in out2.splitlines():
            pm = re.match(r"Page\s+(\d+)\s+size:\s*([\d.]+)\s*x\s*([\d.]+)", line)
            if pm:
                per_page.setdefault(int(pm.group(1)), {})["size"] = (float(pm.group(2)), float(pm.group(3)))
            pm = re.match(r"Page\s+(\d+)\s+rot:\s*(-?\d+)", line)
            if pm:
                per_page.setdefault(int(pm.group(1)), {})["rot"] = int(pm.group(2))

    # One extraction pass; form feed separates pages.
    rc, raw_text, err = run_cmd(
        [pdftotext, "-layout", "-enc", "UTF-8", ascii_pdf, "-"], timeout=900
    )
    if rc != 0:
        fail("PDFTOTEXT_FAILED", "pdftotext 提取失败: %s" % (err.strip() or raw_text.strip()))
    chunks = raw_text.split("\f")
    if len(chunks) > page_count and not chunks[-1].strip():
        chunks = chunks[:page_count]
    if len(chunks) < page_count:
        # Fall back to per-page extraction rather than guessing.
        chunks = []
        for pno in range(1, page_count + 1):
            rc, txt, err = run_cmd(
                [pdftotext, "-layout", "-enc", "UTF-8", "-f", str(pno), "-l", str(pno), ascii_pdf, "-"],
                timeout=120,
            )
            if rc != 0:
                fail("PDFTOTEXT_FAILED", "第 %d 页提取失败: %s" % (pno, err.strip()))
            chunks.append(txt)

    pages_dir = ensure_dir(root / PAGES_DIR)
    # Remove stale page files so coverage cannot silently mix two PDFs.
    for old in pages_dir.glob("page-*.txt"):
        old.unlink()

    pages = []
    for idx in range(page_count):
        pno = idx + 1
        text = chunks[idx] if idx < len(chunks) else ""
        # Poppler on Windows emits CRLF; store one canonical LF form so the
        # page-text hash is stable across read/write round trips.
        text = text.replace("\r\n", "\n").replace("\r", "\n")
        if not text.endswith("\n"):
            text += "\n"
        page_file = pages_dir / ("page-%04d.txt" % pno)
        write_text(page_file, text)
        override = per_page.get(pno, {})
        w, h = override.get("size", (base_w, base_h))
        pages.append({
            "page": pno,
            "size_pt": [round(w, 3), round(h, 3)],
            "rotation": override.get("rot", 0),
            "text_sha256": sha256_text(text),
            "text_chars": len(text),
            "text_nonspace": len(re.sub(r"\s", "", text)),
            "has_text": bool(re.search(r"\S", text)),
            "text_file": rel(root, page_file),
        })

    index = {
        "schema": 1,
        "engine_version": ENGINE_VERSION,
        "created_at": iso_now(),
        "pdf": {
            "path": str(pdf),
            "relative_path": rel(root, pdf) if str(pdf).startswith(str(root)) else str(pdf),
            "sha256": pdf_sha,
            "bytes": pdf.stat().st_size,
            "pages": page_count,
            "info": info,
        },
        "pages": pages,
        "tools": {
            "pdfinfo": tool_version("pdfinfo"),
            "pdftotext": tool_version("pdftotext"),
        },
        "warnings": [],
    }
    empty = [p["page"] for p in pages if not p["has_text"]]
    if empty:
        index["warnings"].append({
            "code": "NO_TEXT_LAYER",
            "pages": empty,
            "message": ("以下页面没有可提取文本层（可能是扫描页）。引用这些页时必须渲染页面图像并人工核对；"
                        "本引擎无法自动验证其引文，会标记 UNVERIFIED_NO_TEXT。"),
        })
    if not all(is_ascii(str(pdf)) for _ in [0]):
        index["warnings"].append({
            "code": "NON_ASCII_PATH",
            "message": "原书 PDF 路径含非 ASCII 字符，Poppler 通过 8.3 短路径或临时镜像访问。",
        })
    write_json(index_path(root), index)
    return index


def load_index(root, build_if_missing=True):
    idx = read_json(index_path(root), None)
    if idx is None and build_if_missing:
        return build_source_index(root)
    if idx is None:
        fail("INDEX_MISSING", "缺少 audit/source/index.json，请先运行 source index。")
    return idx


def check_index_fresh(root, index):
    cfg = load_config(root)
    pdf = source_pdf_path(root, cfg, index)
    current = sha256_file(pdf)
    if current != index.get("pdf", {}).get("sha256"):
        fail("STALE_INDEX",
             "原书 PDF 的 SHA-256 与索引不一致（索引已过期）。请重新运行 source index；"
             "过期索引不能用于验证引文或证据。",
             expected=index.get("pdf", {}).get("sha256"), actual=current)
    return pdf


def page_text(root, index, page):
    pages = index.get("pages", [])
    if not pages:
        fail("INDEX_EMPTY", "索引没有页面。")
    if page < 1 or page > len(pages):
        fail("PAGE_OUT_OF_RANGE", "物理页码越界: %d（有效范围 1..%d）" % (page, len(pages)))
    rec = pages[page - 1]
    path = Path(root) / rec["text_file"]
    if not path.is_file():
        fail("PAGE_TEXT_MISSING", "页面文本文件缺失: %s" % path)
    text = read_text(path)
    if sha256_text(text) != rec.get("text_sha256"):
        fail("PAGE_TEXT_TAMPERED",
             "第 %d 页文本与索引哈希不一致，索引可能被外部修改；请重建索引。" % page)
    return text


# ---------------------------------------------------------------------------
# quote normalisation and verification
# ---------------------------------------------------------------------------

def normalize_quote(text):
    if not text:
        return ""
    s = unicodedata.normalize("NFKC", text)
    s = (s.replace("\u2013", "-").replace("\u2014", "-").replace("\u2212", "-")
           .replace("\u2018", "'").replace("\u2019", "'")
           .replace("\u201c", '"').replace("\u201d", '"')
           .replace("\u00ad", ""))
    # join hyphenated line breaks from layout-preserving extraction
    s = re.sub(r"([A-Za-z0-9])-\s*\n\s*([A-Za-z0-9])", r"\1\2", s)
    s = re.sub(r"\s+", " ", s)
    # Poppler inserts spaces around inline math punctuation: "f (k)" / "[0, 1]".
    # Removing them is formatting normalisation, not paraphrase tolerance.
    s = re.sub(r"\s+([,.;:!?%\)\]\}])", r"\1", s)
    s = re.sub(r"([\(\[\{])\s+", r"\1", s)
    s = re.sub(r"\s+([\(\[\{])", r"\1", s)
    s = re.sub(r"\s*,\s*", ",", s)
    s = re.sub(r"-{2,}", "-", s)
    return s.strip().casefold()


def _fuzzy_score(quote, page_norm):
    """Best local similarity using a few k-gram probes (no blind guessing)."""
    if not quote or not page_norm:
        return 0.0, ""
    qlen = len(quote)
    if qlen < 8:
        return 0.0, ""
    probes = {quote[:12], quote[qlen // 3:qlen // 3 + 12],
              quote[(2 * qlen) // 3:(2 * qlen) // 3 + 12], quote[-12:]}
    best = 0.0
    best_window = ""
    span = max(40, int(qlen * 1.4))
    for probe in probes:
        if len(probe) < 6:
            continue
        pos = page_norm.find(probe)
        while pos >= 0:
            start = max(0, pos - (span - len(probe)) // 2)
            window = page_norm[start:start + span]
            score = difflib.SequenceMatcher(None, quote, window, autojunk=False).ratio()
            if score > best:
                best = score
                best_window = window
                if score >= 0.995:
                    return best, best_window
            pos = page_norm.find(probe, pos + 1)
    return best, best_window


def verify_quote(root, quote, page=None, min_score=None, index=None):
    """Verify a quote against the extracted source text.

    Returns a verdict dict.  ``verified`` is True only on a real match; on a
    scanned page without a text layer it is None (UNVERIFIED_NO_TEXT), never a
    silent pass.  Callers must treat a non-True verdict as unusable evidence.
    """
    cfg = load_config(root)
    index = index or load_index(root)
    check_index_fresh(root, index)
    min_score = cfg.get("min_quote_score", 0.92) if min_score is None else min_score
    min_chars = int(cfg.get("min_quote_chars", 8))
    q = normalize_quote(quote)
    result = {
        "ok": True,
        "quote": quote,
        "normalized_chars": len(q),
        "min_chars": min_chars,
        "min_score": min_score,
        "verified": False,
        "method": None,
        "page": page,
        "score": 0.0,
        "snippet": "",
    }
    if len(q) < min_chars:
        result.update({
            "ok": False,
            "code": "QUOTE_TOO_SHORT",
            "message": "引文过短（规范化后 %d 字符 < %d），无法作为来源证据。" % (len(q), min_chars),
        })
        return result

    pages = index["pages"]
    candidates = [page] if page else list(range(1, len(pages) + 1))
    for pno in candidates:
        if pno < 1 or pno > len(pages):
            fail("PAGE_OUT_OF_RANGE", "物理页码越界: %d（有效范围 1..%d）" % (pno, len(pages)))
    has_text = [p for p in candidates if pages[p - 1].get("has_text")]

    # Exact / whitespace-insensitive match first.
    for pno in has_text:
        pnorm = normalize_quote(page_text(root, index, pno))
        if q in pnorm:
            pos = pnorm.find(q)
            result.update({
                "verified": True, "method": "exact", "page": pno, "score": 1.0,
                "snippet": pnorm[max(0, pos - 60):pos + len(q) + 60],
                "page_text_sha256": pages[pno - 1]["text_sha256"],
            })
            return result
    # Then local fuzzy similarity on the same pages.
    best = (0.0, "", None)
    for pno in has_text:
        pnorm = normalize_quote(page_text(root, index, pno))
        score, window = _fuzzy_score(q, pnorm)
        if score > best[0]:
            best = (score, window, pno)
    if best[2] is not None:
        result.update({
            "method": "fuzzy",
            "page": best[2],
            "score": round(best[0], 4),
            "snippet": best[1][:300],
            "page_text_sha256": pages[best[2] - 1]["text_sha256"],
        })
        result["verified"] = best[0] >= min_score
        if not result["verified"]:
            result["message"] = ("未在源页找到该引文（最佳相似度 %.3f < 阈值 %.2f）。"
                                 "禁止用近似文字冒充原书原文；请重新核对页码与逐字引文。"
                                 % (best[0], min_score))
        return result

    if not has_text:
        result.update({
            "verified": None,
            "method": "no_text_layer",
            "message": ("该页没有文本层，无法自动验证引文。必须渲染页面图像并在 evidence 中记录图像路径，"
                        "由人工（模型）核对后标记 UNVERIFIED_NO_TEXT。"),
        })
        return result

    result.update({
        "verified": False,
        "method": "not_found",
        "message": "所有候选页均未找到该引文（含模糊匹配）。禁止编造引文或页码。",
    })
    return result


# ---------------------------------------------------------------------------
# page rendering / figure cropping / PNG facts
# ---------------------------------------------------------------------------

def png_facts(path):
    """Width/height/ink ratio.  Pillow optional; header parsing is stdlib."""
    facts = {"width": None, "height": None, "ink_ratio": None, "bytes": None}
    try:
        facts["bytes"] = Path(path).stat().st_size
        with open(path, "rb") as fh:
            head = fh.read(33)
        if head[:8] != b"\x89PNG\r\n\x1a\n" or head[12:16] != b"IHDR":
            return facts
        facts["width"] = int.from_bytes(head[16:20], "big")
        facts["height"] = int.from_bytes(head[20:24], "big")
    except OSError:
        return facts
    try:
        from PIL import Image  # optional dependency
        with Image.open(path) as img:
            gray = img.convert("L")
            gray.thumbnail((320, 320))
            histogram = gray.histogram()
            total = sum(histogram)
            if total:
                facts["ink_ratio"] = round(sum(histogram[:245]) / total, 6)
    except Exception:
        pass
    return facts


def render_page(root, page, dpi=None, out_rel=None):
    root = Path(root)
    cfg = load_config(root)
    index = load_index(root)
    check_index_fresh(root, index)
    dpi = int(dpi or cfg.get("dpi_page", 200))
    if dpi < 72 or dpi > 1200:
        fail("BAD_DPI", "DPI 必须在 72..1200 之间")
    pages = index["pages"]
    if page < 1 or page > len(pages):
        fail("PAGE_OUT_OF_RANGE", "物理页码越界: %d（1..%d）" % (page, len(pages)))
    pdf = source_pdf_path(root, cfg, index)
    if out_rel:
        out = ensure_inside(root, (root / out_rel) if not Path(out_rel).is_absolute() else Path(out_rel))
    else:
        out = ensure_inside(root, root / EVIDENCE_DIR / ("page-%04d-%ddpi.png" % (page, dpi)))
    pdftoppm = require_tool("pdftoppm")
    tmpdir = Path(tempfile.mkdtemp(prefix="pdfbook-render-"))
    stem = tmpdir / "page"
    try:
        rc, stdout, stderr = run_cmd(
            [pdftoppm, "-png", "-r", str(dpi), "-f", str(page), "-l", str(page),
             "-singlefile", ascii_path(pdf), str(stem)], timeout=600
        )
        produced = Path(str(stem) + ".png")
        if rc != 0 or not produced.is_file():
            fail("RENDER_FAILED", "页面渲染失败: %s" % (stderr.strip() or stdout.strip()))
        ensure_dir(out.parent)
        shutil.move(str(produced), str(out))
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)
    facts = png_facts(out)
    rec = pages[page - 1]
    blank = facts["ink_ratio"] is not None and facts["ink_ratio"] < 0.0015
    return {
        "ok": True,
        "page": page,
        "dpi": dpi,
        "path": str(out),
        "relative_path": rel(root, out),
        "sha256": sha256_file(out),
        "width": facts["width"],
        "height": facts["height"],
        "ink_ratio": facts["ink_ratio"],
        "blank": blank,
        "text_chars": rec.get("text_chars", 0),
        "has_text_layer": rec.get("has_text", False),
        "page_text_sha256": rec.get("text_sha256"),
        "instruction": ("请用 read_image 打开该 PNG，对照原页核对；observed 结论必须与 ink_ratio/blank 等客观事实一致。"),
    }


def render_final_page(root, page, dpi=200, out_rel=None):
    """Render one page of the FINAL reconstructed PDF for visual acceptance."""
    root = Path(root)
    cfg = load_config(root)
    pdf = final_pdf_path(root, cfg)
    if not pdf.is_file():
        fail("FINAL_PDF_MISSING", "最终 PDF 不存在，无法渲染逐页证据: %s" % pdf)
    pdfinfo = require_tool("pdfinfo")
    rc, out, err = run_cmd([pdfinfo, "-enc", "UTF-8", ascii_path(pdf)], timeout=120)
    if rc != 0:
        fail("PDFINFO_FAILED", "无法读取最终 PDF: %s" % (err.strip() or out.strip()))
    pages_total = 0
    for line in out.splitlines():
        if line.startswith("Pages:"):
            pages_total = int(line.split(":", 1)[1].strip())
    if page < 1 or page > pages_total:
        fail("PAGE_OUT_OF_RANGE", "最终 PDF 页码越界: %d（1..%d）" % (page, pages_total))
    dpi = int(dpi or cfg.get("dpi_page", 200))
    if dpi < 72 or dpi > 1200:
        fail("BAD_DPI", "DPI 必须在 72..1200 之间")
    if out_rel:
        out = ensure_inside(root, (root / out_rel) if not Path(out_rel).is_absolute() else Path(out_rel))
    else:
        out = ensure_inside(root, root / EVIDENCE_DIR / ("final-page-%04d-%ddpi.png" % (page, dpi)))
    pdftoppm = require_tool("pdftoppm")
    tmpdir = Path(tempfile.mkdtemp(prefix="pdfbook-final-render-"))
    stem = tmpdir / "page"
    try:
        rc, stdout, stderr = run_cmd(
            [pdftoppm, "-png", "-r", str(dpi), "-f", str(page), "-l", str(page),
             "-singlefile", ascii_path(pdf), str(stem)], timeout=600
        )
        produced = Path(str(stem) + ".png")
        if rc != 0 or not produced.is_file():
            fail("RENDER_FAILED", "最终 PDF 页面渲染失败: %s" % (stderr.strip() or stdout.strip()))
        ensure_dir(out.parent)
        shutil.move(str(produced), str(out))
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)
    facts = png_facts(out)
    return {
        "ok": True,
        "page": page,
        "pages_total": pages_total,
        "dpi": dpi,
        "path": str(out),
        "relative_path": rel(root, out),
        "sha256": sha256_file(out),
        "pdf_sha256": sha256_file(pdf),
        "width": facts["width"],
        "height": facts["height"],
        "ink_ratio": facts["ink_ratio"],
        "blank": facts["ink_ratio"] is not None and facts["ink_ratio"] < 0.0015,
        "instruction": ("必须用 read_image 打开该 PNG 逐页目视检查：页眉页脚、字体、混排、公式、"
                        "环境编号、分页、图表、脚注、习题与文献；结论写入 pdf-pages.csv。"),
    }


def crop_figure(root, page, bbox, dpi=None, out_rel=None, padding_pt=2.0):
    """Crop a figure by fractional bbox (x0,y0,x1,y1) of the page.

    Fractions are top-left based over the page's visible box, so callers do not
    need to know DPI conventions.  The engine converts to pixels, crops with
    Poppler, and verifies the produced pixel size.
    """
    root = Path(root)
    cfg = load_config(root)
    index = load_index(root)
    check_index_fresh(root, index)
    pages = index["pages"]
    if page < 1 or page > len(pages):
        fail("PAGE_OUT_OF_RANGE", "物理页码越界: %d（1..%d）" % (page, len(pages)))
    if not isinstance(bbox, (list, tuple)) or len(bbox) != 4:
        fail("BAD_BBOX", "bbox 必须是 [x0,y0,x1,y1] 四个 0..1 之间的分数")
    try:
        x0, y0, x1, y1 = [float(v) for v in bbox]
    except (TypeError, ValueError):
        fail("BAD_BBOX", "bbox 数值无效")
    if not (0 <= x0 < x1 <= 1 and 0 <= y0 < y1 <= 1):
        fail("BAD_BBOX", "bbox 必须满足 0<=x0<x1<=1 且 0<=y0<y1<=1；不得越出页面")
    if (x1 - x0) * (y1 - y0) < 0.0005:
        fail("BAD_BBOX", "裁剪区域过小，可能是误操作")
    dpi = int(dpi or cfg.get("dpi_figure", 300))
    if dpi < 72 or dpi > 1200:
        fail("BAD_DPI", "DPI 必须在 72..1200 之间")
    w_pt, h_pt = pages[page - 1]["size_pt"]
    if not w_pt or not h_pt:
        fail("PAGE_SIZE_UNKNOWN", "无法确定页面尺寸，不能裁图")
    pad = padding_pt
    x = max(0.0, x0 * w_pt - pad)
    y = max(0.0, y0 * h_pt - pad)
    xr = min(w_pt, x1 * w_pt + pad)
    yb = min(h_pt, y1 * h_pt + pad)
    px = int(round(x / 72.0 * dpi))
    py = int(round(y / 72.0 * dpi))
    pw = max(1, int(round((xr - x) / 72.0 * dpi)))
    ph = max(1, int(round((yb - y) / 72.0 * dpi)))
    if out_rel:
        out = ensure_inside(root, (root / out_rel) if not Path(out_rel).is_absolute() else Path(out_rel))
    else:
        out = ensure_inside(root, root / "image" / ("fig-p%04d-%s.png" % (page, sha256_text(str(bbox))[:8])))
    pdftoppm = require_tool("pdftoppm")
    pdf = source_pdf_path(root, cfg, index)
    tmpdir = Path(tempfile.mkdtemp(prefix="pdfbook-crop-"))
    stem = tmpdir / "crop"
    try:
        rc, stdout, stderr = run_cmd(
            [pdftoppm, "-png", "-r", str(dpi), "-f", str(page), "-l", str(page),
             "-x", str(px), "-y", str(py), "-W", str(pw), "-H", str(ph),
             "-singlefile", ascii_path(pdf), str(stem)], timeout=600
        )
        produced = Path(str(stem) + ".png")
        if rc != 0 or not produced.is_file():
            fail("CROP_FAILED", "页面裁剪失败: %s" % (stderr.strip() or stdout.strip()))
        ensure_dir(out.parent)
        shutil.move(str(produced), str(out))
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)
    facts = png_facts(out)
    if facts["width"] and abs(facts["width"] - pw) > 2:
        fail("CROP_SIZE_MISMATCH",
             "裁剪输出宽度 %s 与请求 %s 不符，不能当作已核图。" % (facts["width"], pw))
    return {
        "ok": True,
        "page": page,
        "bbox": [x0, y0, x1, y1],
        "bbox_pixels": [px, py, pw, ph],
        "dpi": dpi,
        "path": str(out),
        "relative_path": rel(root, out),
        "sha256": sha256_file(out),
        "width": facts["width"],
        "height": facts["height"],
        "ink_ratio": facts["ink_ratio"],
        "instruction": ("必须用 read_image 打开 PNG 对照原页：检查箭头/坐标/图例/分图标记完整、"
                        "无正文或页眉页脚残片、无变形；通过后再写入 figures.csv。"),
    }


def page_search(root, query, max_results=30, context=70):
    root = Path(root)
    index = load_index(root)
    check_index_fresh(root, index)
    q = normalize_quote(query)
    if len(q) < 2:
        fail("QUERY_TOO_SHORT", "检索词过短（规范化后至少 2 字符）")
    hits = []
    total = 0
    matched_pages = 0
    for rec in index["pages"]:
        if not rec.get("has_text"):
            continue
        pnorm = normalize_quote(page_text(root, index, rec["page"]))
        pos = pnorm.find(q)
        count = 0
        first = None
        while pos >= 0:
            count += 1
            if first is None:
                first = pos
            pos = pnorm.find(q, pos + max(1, len(q)))
        if count:
            total += count
            matched_pages += 1
            if len(hits) < max_results:
                snippet = pnorm[max(0, first - context):first + len(q) + context]
                hits.append({
                    "page": rec["page"],
                    "count": count,
                    "snippet": snippet,
                    "page_text_sha256": rec["text_sha256"],
                })
    return {
        "ok": True,
        "query": query,
        "normalized_query_chars": len(q),
        "total_hits": total,
        "matched_pages": matched_pages,
        "pages_scanned": len(index["pages"]),
        "truncated": matched_pages > len(hits),
        "hits": hits,
        "note": ("只返回实际匹配页。零命中就是零命中，禁止据此改写引文或猜测页码。"
                 "snippet 为规范化文本，逐字引用请用 source page 读取原页文本。"),
    }


# ---------------------------------------------------------------------------
# audit ledgers
# ---------------------------------------------------------------------------

LEDGERS = {
    "requirements": {
        "file": "audit/requirements.csv",
        "key": "req_id",
        "columns": ["req_id", "section", "requirement", "applies_when", "method",
                    "pass_criteria", "evidence_path", "status", "note"],
        "required": ["req_id", "section", "requirement", "method", "pass_criteria", "status"],
        "statuses": ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"),
        "quote": None,
    },
    "coverage": {
        "file": "audit/source-coverage.csv",
        "key": "page",
        "columns": ["page", "printed_page", "page_type", "content_summary",
                    "object_ids", "target_file", "final_pdf_page", "evidence",
                    "status", "note"],
        "required": ["page", "page_type", "content_summary", "status"],
        "statuses": ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"),
        "quote": None,
    },
    "objects": {
        "file": "audit/objects.csv",
        "key": "object_id",
        "columns": ["object_id", "physical_page", "printed_page", "region", "chapter",
                    "section", "orig_type", "orig_number", "orig_name", "excerpt",
                    "parent_id", "target_file", "target_env", "label", "status", "evidence"],
        "required": ["object_id", "physical_page", "chapter", "orig_type", "excerpt",
                     "target_file", "target_env", "label", "status"],
        "statuses": ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"),
        "quote": {"field": "excerpt", "page_field": "physical_page"},
    },
    "semantic": {
        "file": "audit/semantic-structure.csv",
        "key": "segment_id",
        "columns": ["segment_id", "source_object_id", "physical_page", "region",
                    "src_excerpt", "semantic_role", "basis", "target_object_ids",
                    "target_env", "parent_object", "invented_title", "orig_number",
                    "translated_number", "label", "status", "evidence"],
        "required": ["segment_id", "physical_page", "src_excerpt", "semantic_role",
                     "basis", "target_env", "status"],
        "statuses": ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"),
        "quote": {"field": "src_excerpt", "page_field": "physical_page"},
    },
    "xrefs": {
        "file": "audit/xrefs.csv",
        "key": "xref_id",
        "columns": ["xref_id", "source_file", "source_line", "physical_page", "region",
                    "source_excerpt", "target_object_id", "target_label", "command",
                    "display_text", "pdf_page", "pdf_region", "expected_anchor",
                    "check_source", "check_definition", "check_display", "check_jump",
                    "status", "evidence"],
        "required": ["xref_id", "source_file", "source_line", "source_excerpt",
                     "target_object_id", "target_label", "command", "check_source",
                     "check_definition", "check_display", "check_jump", "status"],
        "statuses": ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"),
        "quote": {"field": "source_excerpt", "page_field": "physical_page"},
    },
    "figures": {
        "file": "audit/figures.csv",
        "key": "figure_id",
        "columns": ["figure_id", "physical_page", "orig_number", "page_size", "cropbox",
                    "rotation", "coord_convention", "bbox", "dpi", "keep_elements",
                    "exclude_elements", "orig_caption", "zh_caption", "png_path",
                    "png_sha256", "final_pdf_page", "visual_check", "status", "evidence"],
        "required": ["figure_id", "physical_page", "bbox", "dpi", "png_path",
                     "png_sha256", "visual_check", "status"],
        "statuses": ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"),
        "quote": None,
    },
    "pdf_pages": {
        "file": "audit/pdf-pages.csv",
        "key": "page",
        "columns": ["page", "pdf_sha256", "render_path", "source_objects",
                    "observation", "issues", "status", "evidence"],
        "required": ["page", "pdf_sha256", "render_path", "observation", "status"],
        "statuses": ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"),
        "quote": None,
    },
    "issues": {
        "file": "audit/issues.csv",
        "key": "issue_id",
        "columns": ["issue_id", "physical_page", "region", "kind", "description",
                    "attempts", "evidence", "status", "resolution"],
        "required": ["issue_id", "kind", "description", "attempts", "status"],
        "statuses": ("OPEN", "CLOSED", "BLOCKED", "N/A"),
        "quote": None,
    },
    "proofs": {
        "file": "audit/proof-completion.csv",
        "key": "task_id",
        "columns": ["task_id", "parent_object", "physical_page", "orig_state", "goal",
                    "target_env", "target_location", "dependencies", "complete",
                    "round1", "round2", "round3", "findings", "fixes", "status", "evidence"],
        "required": ["task_id", "parent_object", "orig_state", "goal", "target_env",
                     "target_location", "complete", "round1", "round2", "round3", "status"],
        "statuses": ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"),
        "quote": None,
    },
    "conditions": {
        "file": "audit/condition-analysis.csv",
        "key": "condition_id",
        "columns": ["condition_id", "parent_object", "physical_page", "orig_text",
                    "zh_text", "explicit_or_inherited", "category", "motivation", "role",
                    "used_in", "necessity", "counterexample", "remark_location",
                    "status", "evidence"],
        "required": ["condition_id", "parent_object", "orig_text", "zh_text",
                     "explicit_or_inherited", "category", "motivation", "role",
                     "necessity", "remark_location", "status"],
        "statuses": ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"),
        "quote": {"field": "orig_text", "page_field": "physical_page"},
    },
    "supplements": {
        "file": "audit/supplements.csv",
        "key": "supplement_id",
        "columns": ["supplement_id", "parent_object", "location", "kind", "basis",
                    "external_source", "history", "status"],
        "required": ["supplement_id", "parent_object", "location", "kind", "basis", "status"],
        "statuses": ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"),
        "quote": None,
    },
    "dependencies": {
        "file": "audit/proof-dependencies.csv",
        "key": "edge_id",
        "columns": ["edge_id", "from_id", "to_id", "kind", "acyclic", "evidence", "status"],
        "required": ["edge_id", "from_id", "to_id", "kind", "acyclic", "status"],
        "statuses": ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"),
        "quote": None,
    },
    "hardcoded": {
        "file": "audit/hardcoded-refs.csv",
        "key": "hit_id",
        "columns": ["hit_id", "source_file", "source_line", "text", "classification",
                    "target_object_id", "evidence", "status"],
        "required": ["hit_id", "source_file", "source_line", "text", "classification",
                     "status"],
        "statuses": ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"),
        "quote": None,
    },
    "waivers": {
        "file": "audit/waivers.csv",
        "key": "rule_id",
        "columns": ["rule_id", "file", "line", "reason", "status", "recorded_at"],
        "required": ["rule_id", "reason", "status"],
        "statuses": ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"),
        "quote": None,
    },
}

QUOTE_AUTO_COLUMNS = ["quote_status", "quote_score", "page_text_sha256", "source_sha256", "recorded_at"]
PLAIN_AUTO_COLUMNS = ["source_sha256", "recorded_at"]

REQUIREMENT_SEED = [
    # id, section, requirement, applies_when, method, pass_criteria
    ("R0-01", "0", "从 PDF 第一页到最后一页处理全部应处理内容，不摘要、不跳段、不凭常识补写",
     "always", "source-coverage 逐页登记 + objects/semantic 映射", "1..N 每页有 PASS 记录且对象映射完整"),
    ("R0-02", "0", "仅允许在工程目录内增删改，外部 PDF/Template/Styles 只读",
     "always", "实际写入路径清单 + manifest 只读输入哈希", "工程外无写入；只读输入哈希入 manifest"),
    ("R0-03", "0", "完成状态必须有当前冻结版本的证据，FAIL/BLOCKED/NOT_CHECKED 不得冒充 PASS",
     "always", "requirements.csv + check-report.json + seal", "无 FAIL/BLOCKED/NOT_CHECKED/OPEN"),
    ("R0-04", "0", "遇到冲突或不确定时登记并求解，不删内容、不降标准、不随意 N/A",
     "always", "issues.csv + requirements 的 N/A 理由", "N/A 均有真实理由与证据；issues 全部关闭"),
    ("R1-01", "1", "区分 PDF 物理页与印刷页码，建立章/节/对象/原页映射",
     "always", "source index 的 page 与 coverage 的 printed_page", "覆盖表两列齐全且与 objects 一致"),
    ("R1-02", "1", "段落、条件、证明步骤、公式上下标、图内文字、习题小问、文献均有原页依据",
     "always", "audit 记录的 excerpt 经引擎逐条回验", "全部引文 quote_status=PASS（或扫描页有图像证据）"),
    ("R1-03", "1", "易混字符（0/O、1/l、v/ν、φ/ϕ、包含、负号、上下标）逐项核对并记录",
     "存在疑点", "issues.csv", "疑点关闭或有结论；未解决即阻塞"),
    ("R1-04", "1", "开始正文前建立 glossary-terms.md（术语、环境名、人名）",
     "always", "检查文件存在与条目覆盖", "术语表存在且新增术语先登记"),
    ("R1-05", "1", "翻译准确自然，保留数学内容、逻辑顺序与细节，不增删条件/量词",
     "always", "逐段 semantic 映射 + 人工复核", "semantic 台账无漏段、无摘要化"),
    ("R1-06", "1", "数学家及相关术语人名保留拉丁字母原文，禁止纯中文音译",
     "always", "check 的 NAME 规则 + glossary 例外", "无未登记的纯中文音译"),
    ("R2-01", "2", "工程含 main.tex/main.pdf/reference.bib/glossary-terms.md/DELIVERY-NOTES.md/check.py/contents/figure/image/audit",
     "always", "文件存在性检查", "全部必需路径存在且非占位"),
    ("R2-02", "2", "main -> contents/chapter-XX -> Chapter-XX/section-YY 的 subfile 结构，不虚构层级",
     "always", "递归构建追踪", "引用文件全部存在、无重复、无占位"),
    ("R2-03", "2", "排除前言与索引：不得引入 preface/index/frontmatter，不得 printindex/makeindex",
     "always", "STR 规则", "无相关引用与命令"),
    ("R2-04", "2", "模板/样式路径经核实；不复制外部 Template/Styles；资产不伪造",
     "always", "main.tex 路径检查 + 资产存在性", "路径可解析、无伪造资产"),
    ("R2-05", "2", "有编号章/节标题后紧跟同类型 label",
     "always", "LABEL 规则", "标题 label 前缀与类型一致且紧随标题"),
    ("R3-01", "3", "定义（含无标题、一句话、局部定义）必须进入 definition/definition*，拼写正确",
     "always", "TEX 环境检查 + semantic 台账", "定义候选全部有对应环境或经核实非定义"),
    ("R3-02", "3", "定理/命题/引理/推论/公理/公设使用正确环境，散文结果按语义重组",
     "always", "TEX 环境检查", "结果环境完整、条件结论未拆散"),
    ("R3-03", "3", "原书证明/解答用 proof/solution，结果先闭合再开证明",
     "always", "环境嵌套与配对检查", "无 proof 嵌在 theorem 内；每个证明有结束"),
    ("R3-04", "3", "实例用 example，成组例子用 examples，计算过程不改变原任务",
     "always", "TEX 规则", "原例区别保留、无重复抄写"),
    ("R3-05", "3", "补充说明用 remark；背景/导语留正文，不滥造定理",
     "always", "TEX 规则 + semantic 台账", "普通叙述未被误装为数学对象"),
    ("R3-06", "3", "每道习题及小问用 exercise + 正确层级 enumerate",
     "always", "TEX 规则", "无 problem 环境；小问为 item"),
    ("R3-07", "3", "环境边界与内容顺序：不跨节重排、不漏跨页延续/脚注/导语",
     "always", "semantic 台账", "每对象记录来源句段与父对象，顺序一致"),
    ("R3-08", "3", "名称与编号策略：名称进 []；新增编号建完整 label 并登记",
     "always", "TEX 规则 + objects 表", "名称不在正文手写；编号/标签登记完整"),
    ("R3-09", "3", "先核实模板真实环境/计数器/星号变体，缺失时工程内最小兼容并实编",
     "always", "模板读取记录 + 编译日志", "未使用模板中不存在的命令"),
    ("R3-10", "3", "双向语义验收：应入环境而未入、普通叙述误分类均为 FAIL",
     "always", "semantic-structure.csv + 人工复核", "两类错误均为零"),
    ("R3-11", "3", "环境名称必须用可选参数 \\begin{theorem}[名称] 表达",
     "存在具名环境", "TEX 规则", "无环境体内手写 (名称)"),
    ("R3-12", "3", "习题一律 exercise，problem 仅用于正文独立问题",
     "always", "TEX 规则", "无 problem 误用"),
    ("R3-13", "3", "只用 $...$、align/align*；禁用 \\(\\)、\\[\\]、$$、equation*、displaymath、\\tag",
     "always", "TEX 规则", "禁项零命中"),
    ("R3-14", "3", "长公式不溢出：align 拆行或 resizebox/字号缩放，并在 PDF 中复核",
     "存在长公式", "PDF 逐页目视 + 源码", "无溢出、无截断"),
    ("R3-15", "3", "虚数单位用 \\mathrm{i}，变量 i 保持斜体",
     "always", "MATH 规则", "无未核实的斜体虚数 i"),
    ("R3-16", "3", "微分算子 d 用 \\mathrm{d}；数集差 \\setminus；\\notin；定义关系用 :=",
     "always", "MATH 规则", "记号规范化有原页依据"),
    ("R3-6A", "3.6", "建立全部证明/例题/习题的待办清单并标记原书证明状态",
     "complete", "proof-completion.csv", "每个证明义务均有 task 行；每道习题题面登记"),
    ("R3-6B", "3.6", "习题只保留题面：题设条件完整清楚，不要求给出解答",
     "complete", "proof-completion + TEX 配对", "每道习题题面完整；无 solution、无解答性推导"),
    ("R3-6C", "3.6", "原书未完成证明与例题推导全部补全，实质省略展开",
     "complete", "proof-completion.csv 的 round1..3", "补写证明有完整论证与复核证据"),
    ("R3-6D", "3.6", "证明依赖无循环，优先前文已证结果；前向依赖显式标注",
     "complete", "proof-dependencies.csv + 无环检查", "依赖图无环且无未完成依赖"),
    ("R3-6E", "3.6", "定义中的良定义性/存在性断言必须证明，不得循环定义",
     "complete", "conditions/supplements + 人工复核", "非平凡定义断言均有证明"),
    ("R3-6F", "3.6", "原题按字面为假时保留译文并给出反例与最小修正，不伪造证明",
     "complete 且发现错误", "issues + supplements", "错误处理有依据；未解决问题不得宣称已证"),
    ("R3-6G", "3.6", "补写内容与原对象逐一对应，原有与补写论证可区分",
     "complete", "supplements.csv + 源码 SUPPLEMENT", "每项补写有 parent/kind/位置；PDF 无可见重构标记"),
    ("R3-7A", "3.7", "每个 definition 与定理类结果都有关联的 remark 动机/条件说明",
     "complete", "TEX SUPPLEMENT 标记 + conditions 表", "覆盖率为 100%"),
    ("R3-7B", "3.7", "动机具体（问题、来源、联系、直观含义、用途），不写空话",
     "complete", "人工复核 remark 内容", "无“很重要/广泛应用”式空话"),
    ("R3-7C", "3.7", "逐项解释每个显式与继承条件的意义、作用、使用位置",
     "complete", "condition-analysis.csv", "每个条件一条记录且 remark 定位齐全"),
    ("R3-7D", "3.7", "区分逻辑必要/本证明使用/方便表述/可削弱；反例逐项验证",
     "complete", "condition-analysis 的 necessity/counterexample", "必要性断言有反例或弱化依据"),
    ("R3-7E", "3.7", "必要的例子/边界/反例须验证并在源码/审计登记身份",
     "complete", "supplements.csv", "新增例子有身份记录与验证；PDF 无可见标记"),
    ("R3-7F", "3.7", "不同结果分别说明，不用统一空泛段落批量填充",
     "complete", "人工复核", "每对象说明具体、非模板化"),
    ("R3-8A", "3.8", "明确量词顺序、范围与边界（空集/零/端点/退化/无穷）",
     "always", "proof-completion round1 + 人工复核", "边界情形有检查记录"),
    ("R3-8B", "3.8", "极限/求和/积分/微分交换、取子列、可测可积均有满足假设的理由",
     "always", "proof-completion round1", "每次交换有依据"),
    ("R3-8C", "3.8", "证明覆盖题目全范围，不强化假设、不弱化结论、不遗留分支",
     "always", "proof-completion round2", "无特例化或遗漏分支"),
    ("R3-8D", "3.8", "每个证明/例题解答至少三轮实质检查（构造、反向、定稿复核）并记录",
     "complete", "proof-completion round1..3", "三轮字段完整且对应最终哈希"),
    ("R3-8E", "3.8", "发现错误后修复并重做受影响轮次，回查依赖结果",
     "complete", "proof-completion findings/fixes", "修复轨迹完整；受影响项重新复核"),
    ("R3-9A", "3.9", "新增对象在源码写 SUPPLEMENT 身份标记并登记 supplements；PDF 不出现“重构新增”",
     "complete", "TEX 标记检查 + RIG-001", "补写 proof/remark 均有标记；可见标记零残留"),
    ("R3-9B", "3.9", "补写证明用 proof、例题解答用 solution、动机用 remark；习题不写 solution",
     "complete", "TEX 环境检查", "环境选择正确、父对象紧随；习题无解答"),
    ("R3-9C", "3.9", "辅助引理完整陈述并证明，使用独立补充编号策略",
     "complete 且需要", "supplements.csv + TEX", "新增对象不混用原书编号"),
    ("R3-9D", "3.9", "新增交叉引用逐次登记并核显示与 PDF 落点；无编号锚点不冒用编号",
     "complete", "xrefs.csv + links.json", "新增引用 A/B/C/D 四项齐全"),
    ("R3-9E", "3.9", "外部依据须一手来源、版本与用途，不冒充原书书目",
     "complete 且使用外部", "supplements.external_source", "来源可核、用途记录"),
    ("R3-10A", "3.10", "proof-completion.csv 逐证明任务与逐习题题面登记完整",
     "complete", "台账完整性检查", "无缺行；三轮证据与最终哈希一致"),
    ("R3-10B", "3.10", "condition-analysis.csv 逐条件登记动机/作用/必要性/remark",
     "complete", "台账完整性检查", "每个定义/结果的条件全覆盖"),
    ("R3-10C", "3.10", "supplements.csv 与 proof-dependencies.csv 记录身份与无环依赖",
     "complete", "台账 + 图检查", "覆盖全部补写；依赖无环"),
    ("R3-10D", "3.10", "全书验收门槛：无漏题漏问、缺证明、循环依赖、无据必要性断言",
     "complete", "gate 汇总", "gate passed=true"),
    ("R14-01", "3.11", "每个定义/定理/命题/引理/推论的环境体自足：对象类型、维数/形状、定义域、量词、非退化条件完整",
     "always", "RIG-004/005/006/007 + 人工逐条核对", "RIG 相关 WARN 全部处理；每个符号有类型与条件"),
    ("R14-02", "3.11", "环境体内无口语、课堂语气、元叙述与重构痕迹",
     "always", "RIG-002/003/011", "RIG-002/011 零 ERROR；RIG-003 全部处理"),
    ("R14-03", "3.11", "每个显式/继承/为良定义补充的假设都写进环境体，并在 conditions/remark 登记",
     "complete", "condition-analysis.csv + 人工复核", "假设清单逐项可追溯；无静默假设"),
    ("R14-04", "3.11", "可见文本与注释不含“（重构新增）”；身份只在 SUPPLEMENT 注释与 supplements 台账",
     "always", "RIG-001", "零命中"),
    ("R14-05", "3.11", "习题只保留题面，不含 solution/解答/解答性提示",
     "always", "RIG-010 + 人工复核", "零命中；题面条件完整"),
    ("R14-06", "3.11", "公式中每个符号有类型/形状说明；矩阵乘法阶数相容；概率/优化对象写清",
     "always", "RIG-006 + 人工复核", "矩阵、向量、分布、目标函数均有类型说明"),
    ("R14-07", "3.11", "证明不用“显然/类似地/容易验证/读者可证”掩盖步骤",
     "complete", "RIG-009 + 人工复核", "零 ERROR；每步有定义/已证结果/标准定理依据"),
    ("R14-08", "3.11", "定义可判定；良定义性/存在性/唯一性断言已证明或引用",
     "complete", "RIG-008 + conditions + 人工复核", "定义条件可检验；良定义性断言有证明"),
    ("R15-01", "15", "定义/定理/命题/引理/推论/证明的条件、结论、量词与符号均可在原书对应页找到依据，不得虚构原书没有的形式对象或改变命题强弱",
     "always", "objects/semantic 台账 + 原页核对", "每个对象有来源句段；无原书没有的结论"),
    ("R15-02", "15", "对定义/定理/命题/引理/结论的解释性文字一律放入 remark；形式环境体内只保留陈述",
     "always", "RIG-011 + 人工复核", "形式环境体内无解释句；remark 简短且与对象对应"),
    ("R4-01", "4", "全部 label 使用完整英文类型前缀 + 英文冒号，禁用旧缩写",
     "always", "LABEL 规则", "前缀与类型逐一匹配；旧缩写零命中"),
    ("R4-02", "4", "label 唯一、位置正确（begin 后/标题后/caption 后/编号行/item 后）",
     "always", "LABEL 规则", "无重复、无错位、无裸 label 冒用计数"),
    ("R5-01", "5", "记号只在有原页依据且不改变语义时规范化",
     "always", "MATH 规则 + 人工复核", "无机械全局替换；每次转换有依据"),
    ("R5-02", "5", "清除 \\epsilon 等残留，\\ge/\\le 规范为 \\geqslant/\\leqslant",
     "always", "MATH 规则", "残留为零或有 waiver"),
    ("R6-01", "6", "建立 objects.csv：身份、页、类型、摘录、父对象、label 唯一",
     "always", "台账 + 引文回验", "每个对象可追溯且 label 唯一"),
    ("R6-02", "6", "建立 xrefs.csv：每次引用一行，记录来源、目标、命令、显示",
     "always", "台账 + 源码引用计数", "源码每次引用均有行"),
    ("R6-03", "6", "引用按对象身份生成，写引用前核原目标页；找不到记 BLOCKED 不猜",
     "always", "xrefs.target_object_id + objects", "目标身份可核"),
    ("R6-04", "6", "按类型选择 cref/eqref/hyperref/subcref；\\cref 前中文不留空格",
     "always", "XREF 规则", "命令/间距/重复类型名零错误"),
    ("R6-05", "6", "禁止手写固定编号、裸 \\ref、\\tag 伪造编号",
     "always", "XREF 规则 + hardcoded 台账", "候选逐条分类，无未分类命中"),
    ("R6-06", "6", "三份清单双向差异：原书↔源码↔PDF，A/B/C/D 四项证据",
     "always", "xrefs 检查列 + links.json", "每次引用四项 PASS"),
    ("R6-07", "6", "外部引用按真实 externaldocument/aux/PDF 核对，缺 aux 记告警",
     "存在外部引用", "日志与 aux 检查", "外部引用可核；缺失即 BLOCKED"),
    ("R7-01", "7", "正文图只从原 PDF 裁取，不补画、不擦字、不拉伸、不 TikZ 重绘",
     "存在图", "figures.csv + 裁剪来源", "每个 PNG 有原页与 bbox"),
    ("R7-02", "7", "figures.csv 记录页面尺寸/CropBox/旋转/坐标/bbox/DPI/保留与排除元素",
     "存在图", "台账完整性检查", "字段完整、来源可复现"),
    ("R7-03", "7", "每张 PNG 实际打开对照原页，检查残片、缺失标注、变形与清晰度",
     "存在图", "figures.visual_check + 引擎客观统计", "visual_check=PASS 且哈希一致"),
    ("R7-04", "7", "最终 PDF 中图像无二次裁断、图题不重复、编号与链接正确",
     "存在图", "pdf-pages 目视 + links", "逐处 PASS"),
    ("R7-05", "7", "表格用 LaTeX 表格逐单元格重排，不截图替代；label 在 caption 后",
     "存在表", "TEX 规则 + 人工复核", "行列/合并/数值/注释一致"),
    ("R8-01", "8", "文献条目以原书书目/原页为据，不凭记忆补全字段",
     "存在文献", "reference.bib + 原页", "逐条可追溯；缺失记 BLOCKED"),
    ("R8-02", "8", "正文 \\cite key 与 reference.bib 一一对应",
     "always", "BIB 规则", "无未定义 cite，无孤立条目（或登记）"),
    ("R8-03", "8", "按模板实际后端编译并核验文献显示与链接",
     "存在文献", "build-summary + PDF 目视", "编译稳定、显示正确"),
    ("R9-01", "9", "建立全部审计台账（requirements/coverage/objects/semantic/xrefs/figures/pdf-pages/issues 等）",
     "always", "文件与表头检查", "全部存在且字段完整"),
    ("R9-02", "9", "根目录提供可运行 check.py，覆盖结构/语法/引用/图像/PDF/语义/证明检查",
     "always", "运行 check + check-report.json", "脚本可运行、非零退出有意义、报告有证据"),
    ("R9-03", "9", "记录真实引擎/命令/工作目录/退出码，干净构建",
     "always", "build-summary.txt", "命令与版本可复现、无陈旧 aux"),
    ("R9-04", "9", "第一轮逐节逐对象核内容、环境、公式、图表、引用并修复",
     "always", "check-report + issues", "第一轮问题关闭"),
    ("R9-05", "9", "第二轮冻结输入后约 200DPI 逐页打开目视，并在 pdf-pages.csv 记录",
     "always", "pdf-pages + 渲染文件", "最终 PDF 每页有 PASS 记录"),
    ("R9-06", "9", "冻结审计版本：原书/最终 PDF/全部构建输入哈希一致",
     "always", "manifest.json + seal.json", "gate 重新计算哈希一致"),
    ("R9-07", "9", "改变构建输入后受影响证据失效并重做；只改说明不重编",
     "always", "seal 差异 + 台账哈希", "旧证据未冒用"),
    ("R10-01", "10", "节约上下文但不抽样跳过任何原页/对象/引用/图/PDF 页",
     "always", "覆盖台账与 gate", "覆盖完整、无缺页/缺项"),
    ("R11-01", "11", "DELIVERY-NOTES.md 记录范围、映射、修复、编译与统计，统计来自台账",
     "always", "文件内容 + 台账计数", "统计与台账一致，不手填零错误"),
    ("R11-02", "11", "manifest.json 记录原书/最终 PDF/全部构建输入（含只读模板与字体）路径与 SHA-256",
     "always", "manifest 检查", "路径与哈希完整、不自哈希"),
    ("R11-03", "11", "交付前保存证据、清理可重建中间文件，保留 audit 与 check.py",
     "always", "文件清单", "清理不影响复核"),
    ("R11-04", "11", "全部条件通过才宣布完成，否则报告准确阻塞与所需材料",
     "always", "gate", "gate passed=true 或明确 BLOCKED"),
]


def ledger_spec(kind):
    spec = LEDGERS.get(kind)
    if spec is None:
        fail("UNKNOWN_LEDGER", "未知台账类型: %s（可选: %s）" % (kind, ", ".join(sorted(LEDGERS))))
    return spec


def ledger_path(root, kind):
    return Path(root) / ledger_spec(kind)["file"]


def ledger_header(kind):
    spec = ledger_spec(kind)
    auto = QUOTE_AUTO_COLUMNS if spec["quote"] else PLAIN_AUTO_COLUMNS
    return list(spec["columns"]) + [c for c in auto if c not in spec["columns"]]


def ensure_ledger(root, kind):
    path = ledger_path(root, kind)
    header = ledger_header(kind)
    if not path.exists():
        ensure_dir(path.parent)
        write_csv(path, header, [])
        return path
    rows = read_csv(path)
    if rows:
        missing = [c for c in header if c not in rows[0]]
        if missing:
            for row in rows:
                for c in missing:
                    row.setdefault(c, "")
            write_csv(path, header, rows)
    else:
        # A header row alone does not prove the schema is current.
        with open(path, "r", encoding="utf-8-sig", newline="") as fh:
            reader = csv.reader(fh)
            existing_header = next(reader, [])
        if existing_header != header:
            write_csv(path, header, [])
    return path


def read_csv(path):
    if not Path(path).exists():
        return []
    with open(path, "r", encoding="utf-8-sig", newline="") as fh:
        reader = csv.DictReader(fh)
        return [dict(row) for row in reader]


def write_csv(path, header, rows):
    path = Path(path)
    ensure_dir(path.parent)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with open(tmp, "w", encoding="utf-8-sig", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=header, extrasaction="ignore")
        writer.writeheader()
        for row in rows:
            writer.writerow({k: row.get(k, "") for k in header})
    os.replace(tmp, path)


def record_rows(root, kind, rows, replace=False):
    root = Path(root)
    spec = ledger_spec(kind)
    if not isinstance(rows, list) or not rows:
        fail("NO_ROWS", "record 需要至少 1 行数据")
    cfg = load_config(root)
    index = load_index(root) if spec["quote"] else None
    if spec["quote"]:
        check_index_fresh(root, index)
    source_sha = index["pdf"]["sha256"] if index else ""
    path = ensure_ledger(root, kind)
    existing = read_csv(path)
    key = spec["key"]
    by_key = {str(r.get(key, "")): i for i, r in enumerate(existing)}
    header = ledger_header(kind)
    prepared = []
    problems = []
    for pos, raw in enumerate(rows):
        if not isinstance(raw, dict):
            problems.append({"index": pos, "code": "BAD_ROW", "message": "行必须是 JSON 对象"})
            continue
        row = {k: ("" if v is None else str(v).strip() if not isinstance(v, list) else ";".join(str(x) for x in v))
               for k, v in raw.items()}
        unknown = [k for k in row if k not in header]
        if unknown:
            problems.append({"index": pos, "code": "UNKNOWN_COLUMN",
                             "message": "未知列: %s（先查 LEDGERS 表头）" % ", ".join(unknown)})
            continue
        missing = [c for c in spec["required"] if not row.get(c)]
        if missing:
            problems.append({"index": pos, "code": "MISSING_FIELD",
                             "message": "缺少必填字段: %s" % ", ".join(missing)})
            continue
        status = row.get("status")
        if status and status not in spec["statuses"]:
            problems.append({"index": pos, "code": "BAD_STATUS",
                             "message": "状态 %r 不在允许集合 %s" % (status, spec["statuses"])})
            continue
        for col in ("check_source", "check_definition", "check_display", "check_jump", "visual_check", "acyclic"):
            if row.get(col) and row[col] not in ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A"):
                problems.append({"index": pos, "code": "BAD_STATUS",
                                 "message": "%s=%r 非法" % (col, row[col])})
        if any(p["index"] == pos for p in problems):
            continue

        quote_info = None
        if spec["quote"]:
            qfield = spec["quote"]["field"]
            pfield = spec["quote"]["page_field"]
            quote = row.get(qfield, "")
            page_raw = row.get(pfield, "")
            if not quote:
                problems.append({"index": pos, "code": "MISSING_QUOTE",
                                 "message": "该台账必须以 %s 记录原书逐字引文（防幻觉）" % qfield})
                continue
            if not page_raw:
                problems.append({"index": pos, "code": "MISSING_PAGE",
                                 "message": "缺少物理页码 %s，无法验证引文" % pfield})
                continue
            try:
                page_no = int(float(page_raw))
            except ValueError:
                problems.append({"index": pos, "code": "BAD_PAGE", "message": "物理页码必须是整数"})
                continue
            quote_info = verify_quote(root, quote, page=page_no, index=index)
            if quote_info.get("verified") is True:
                row["quote_status"] = "PASS"
            elif quote_info.get("verified") is None:
                row["quote_status"] = "UNVERIFIED_NO_TEXT"
                if not row.get("evidence"):
                    problems.append({
                        "index": pos, "code": "UNVERIFIED_NO_TEXT_NO_EVIDENCE",
                        "message": ("第 %d 页没有文本层，引文无法自动验证；必须在 evidence 记录页面图像路径，"
                                    "不能直接入库。" % page_no),
                    })
                    continue
            else:
                problems.append({
                    "index": pos, "code": "QUOTE_NOT_FOUND",
                    "message": ("引文未在物理页 %d 找到（最佳相似度 %.3f）。禁止编造或改写引文。"
                                % (page_no, quote_info.get("score", 0))),
                    "verification": {k: quote_info.get(k) for k in
                                     ("method", "score", "page", "snippet", "message")},
                })
                continue
            row["quote_score"] = str(quote_info.get("score", ""))
            row["page_text_sha256"] = index["pages"][page_no - 1]["text_sha256"]
        row["source_sha256"] = source_sha
        row["recorded_at"] = iso_now()
        if row.get(key) in by_key:
            if not replace:
                problems.append({"index": pos, "code": "DUPLICATE_KEY",
                                 "message": "%s=%s 已存在；修改请显式传 replace=true（保留审计轨迹）"
                                            % (key, row.get(key))})
                continue
        prepared.append((row, quote_info))

    if problems:
        fail("RECORD_REJECTED",
             "拒绝写入 %d 行中的 %d 行；未写入任何数据。" % (len(rows), len(problems)),
             problems=problems)

    for row, _ in prepared:
        if row.get(key) in by_key:
            existing[by_key[row[key]]] = row
        else:
            by_key[row.get(key, "")] = len(existing)
            existing.append(row)
    write_csv(path, header, existing)
    # foreign keys after write
    fk_errors = check_foreign_keys(root)
    return {
        "ok": True,
        "kind": kind,
        "written": len(prepared),
        "path": rel(root, path),
        "rows_total": len(existing),
        "key_field": key,
        "foreign_key_errors": fk_errors,
    }


def check_foreign_keys(root):
    """Validate cross-ledger references; returns list of problems (does not raise)."""
    root = Path(root)
    objects = read_csv(ledger_path(root, "objects"))
    object_ids = {r.get("object_id") for r in objects if r.get("object_id")}
    labels = {r.get("label") for r in objects if r.get("label")}
    proofs = read_csv(ledger_path(root, "proofs"))
    task_ids = {r.get("task_id") for r in proofs if r.get("task_id")}
    problems = []

    def need(rows, field, pool, label):
        for row in rows:
            value = row.get(field, "")
            if value and value not in pool:
                problems.append({
                    "kind": label, "key": row.get(LEDGERS[label]["key"], ""),
                    "field": field, "value": value,
                    "message": "%s=%s 在对应台账中不存在" % (field, value),
                })

    need(objects, "parent_id", object_ids, "objects")
    need(read_csv(ledger_path(root, "xrefs")), "target_object_id", object_ids, "xrefs")
    need(read_csv(ledger_path(root, "xrefs")), "target_label", labels, "xrefs")
    need(read_csv(ledger_path(root, "conditions")), "parent_object", object_ids | labels, "conditions")
    need(read_csv(ledger_path(root, "proofs")), "parent_object", object_ids | labels, "proofs")
    need(read_csv(ledger_path(root, "supplements")), "parent_object", object_ids | labels, "supplements")
    deps = read_csv(ledger_path(root, "dependencies"))
    pool = object_ids | labels | task_ids
    need(deps, "from_id", pool, "dependencies")
    need(deps, "to_id", pool, "dependencies")
    return problems


def query_rows(root, kind, filters=None, limit=200, statuses=None):
    rows = read_csv(ledger_path(root, kind))
    for key, value in (filters or {}).items():
        rows = [r for r in rows if value.lower() in str(r.get(key, "")).lower()]
    if statuses:
        wanted = set(statuses)
        rows = [r for r in rows if r.get("status", "") in wanted]
    total = len(rows)
    return {"ok": True, "kind": kind, "total": total,
            "rows": rows[:max(1, min(int(limit), 1000))],
            "truncated": total > limit}


def waive_finding(root, rule_id, file, line, reason):
    root = Path(root)
    if not rule_id or not str(rule_id).strip():
        fail("BAD_WAIVER", "必须给出 rule_id")
    if not reason or len(str(reason).strip()) < 12:
        fail("BAD_WAIVER", "豁免必须写明具体理由（至少 12 字符），不能空白或敷衍")
    path = ensure_ledger(root, "waivers")
    rows = read_csv(path)
    row = {
        "rule_id": str(rule_id).strip(),
        "file": str(file or "").strip(),
        "line": str(line or "").strip(),
        "reason": str(reason).strip(),
        "status": "PASS",
        "recorded_at": iso_now(),
    }
    rows.append(row)
    write_csv(path, ledger_header("waivers"), rows)
    return {"ok": True, "waiver": row, "total": len(rows)}


# ---------------------------------------------------------------------------
# requirements seeding and project status
# ---------------------------------------------------------------------------

def seed_requirements(root, mode="complete"):
    root = Path(root)
    rows = []
    for rid, section, requirement, applies, method, criteria in REQUIREMENT_SEED:
        row = {
            "req_id": rid, "section": section, "requirement": requirement,
            "applies_when": applies, "method": method, "pass_criteria": criteria,
            "evidence_path": "", "status": "NOT_CHECKED", "note": "",
            "source_sha256": "", "recorded_at": "",
        }
        if mode == "faithful" and (rid.startswith("R3-6") or rid.startswith("R3-7")
                                   or rid.startswith("R3-8D") or rid.startswith("R3-8E")
                                   or rid.startswith("R3-9") or rid.startswith("R3-10")):
            row["status"] = "N/A"
            row["note"] = "faithful 模式（v13）不要求补写证明/教学注解；如实际提供了补写，请改回 NOT_CHECKED 并按 v14 验收。"
        rows.append(row)
    write_csv(ledger_path(root, "requirements"), ledger_header("requirements"), rows)
    return {"ok": True, "count": len(rows), "mode": mode}


def project_status(root):
    root = Path(root)
    cfg = load_config(root)
    index = read_json(index_path(root), None)
    out = {
        "ok": True,
        "root": str(root),
        "engine_version": ENGINE_VERSION,
        "config": cfg,
        "source_index": None,
        "ledgers": {},
        "seal": read_json(Path(root) / SEAL_PATH, None),
        "report": None,
        "next_actions": [],
    }
    if index:
        out["source_index"] = {
            "pdf": index["pdf"].get("relative_path") or index["pdf"].get("path"),
            "sha256": index["pdf"].get("sha256"),
            "pages": index["pdf"].get("pages"),
            "text_pages": sum(1 for p in index["pages"] if p.get("has_text")),
            "no_text_pages": [p["page"] for p in index["pages"] if not p.get("has_text")][:50],
            "created_at": index.get("created_at"),
            "warnings": index.get("warnings", []),
        }
    else:
        out["next_actions"].append("运行 source index 建立原书页码与文本索引（所有引文验证的前提）。")
    for kind in LEDGERS:
        rows = read_csv(ledger_path(root, kind))
        counts = {}
        for row in rows:
            st = row.get("status", "") or "(empty)"
            counts[st] = counts.get(st, 0) + 1
        out["ledgers"][kind] = {"file": LEDGERS[kind]["file"], "rows": len(rows),
                                "status_counts": counts}
    report = read_json(Path(root) / REPORT_PATH, None)
    if report:
        out["report"] = {
            "generated_at": report.get("generated_at"),
            "errors": report.get("summary", {}).get("errors"),
            "warnings": report.get("summary", {}).get("warnings"),
            "report_sha256": sha256_file(Path(root) / REPORT_PATH),
        }
    if not Path(root, "main.tex").exists() and not Path(root, cfg.get("main_tex", "main.tex")).exists():
        out["next_actions"].append("缺少 main.tex：先按模板建立主文件。")
    if not out["seal"]:
        out["next_actions"].append("完成内容后运行 seal 冻结输入哈希，再运行 check/gate。")
    return out


# ---------------------------------------------------------------------------
# LaTeX project scanner
# ---------------------------------------------------------------------------

EXCLUDE_DIRS = {"audit", "work", "tests", ".git", "node_modules", "releases",
                "build", "tmp", "dist", "__pycache__", ".dsh"}

CJK_RE = re.compile(r"[\u3400-\u9fff]")
NAME_TRANSLITERATIONS = (
    "勒贝格", "傅里叶", "傅立叶", "柯西", "黎曼", "拉普拉斯", "高斯", "斯托克斯",
    "哈密顿", "庞加莱", "索伯列夫", "希尔伯特", "巴拿赫", "泊松", "格林", "雅可比",
    "欧拉", "拉格朗日", "赫尔德", "马尔可夫", "维纳", "柯尔莫哥洛夫", "莱布尼茨",
    "牛顿", "泰勒", "麦克劳林", "阿基米德", "康托尔", "戴德金", "诺特", "阿贝尔",
    "伽罗瓦", "闵可夫斯基", "施瓦茨", "弗雷歇", "乌雷松", "策梅洛", "弗兰克尔",
    "哥德尔", "图灵", "纳维", "贝塞尔", "勒让德", "埃尔米特", "西尔维斯特",
    "克莱姆", "范德蒙", "伯努利", "切比雪夫", "车比雪夫", "李雅普诺夫",
    "庞特里亚金", "马尔钦凯维奇", "蒙日", "费马", "沃利斯", "斯特林", "笛卡尔",
    "帕斯卡", "拉格朗日", "洛必达", "达朗贝尔", "柯朗", "弗里德里希斯",
)

FORBIDDEN_MATH = {
    "$$": "禁用 $$ 陈列公式，改用 align/align*",
}
HARDCODED_PATTERNS = [
    (re.compile(r"(定理|命题|引理|推论|定义|注记|例|例题|习题|练习|图|表|式|公式|方程|附录)\s*[（(]?\s*(?:[A-Z]|[0-9]|[一二三四五六七八九十]+)[0-9A-Za-z.．\-－–—]*\s*[)）]?"), "typed-number"),
    (re.compile(r"第\s*[0-9一二三四五六七八九十]+\s*[章节]"), "chapter-number"),
    (re.compile(r"§\s*[0-9A-Z][0-9A-Z.]*"), "section-symbol"),
    (re.compile(r"(?:式|公式)\s*[（(]\s*[0-9][0-9.]*\s*[)）]"), "equation-number"),
]


def strip_comment(line):
    """Strip a TeX comment, respecting escaped percent signs."""
    out = []
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if ch == "%":
            backslashes = 0
            j = i - 1
            while j >= 0 and line[j] == "\\":
                backslashes += 1
                j -= 1
            if backslashes % 2 == 0:
                break
        out.append(ch)
        i += 1
    return "".join(out)


def command_iter(text, name):
    """Yield match positions of ``\\name`` followed by optional star."""
    pattern = re.compile(r"\\" + re.escape(name) + r"\*?")
    for m in pattern.finditer(text):
        yield m


def read_group(text, pos, open_ch="{", close_ch="}"):
    """Return the content of a balanced group starting at ``pos`` (text[pos] == open)."""
    if pos >= len(text) or text[pos] != open_ch:
        return None, pos
    depth = 0
    i = pos
    while i < len(text):
        ch = text[i]
        if ch == "\\":
            i += 2
            continue
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return text[pos + 1:i], i + 1
        i += 1
    return None, pos


def skip_space(text, pos):
    while pos < len(text) and text[pos] in " \t\r\n":
        pos += 1
    return pos


REF_COMMANDS = ("cref", "Cref", "crefrange", "Crefrange", "subcref", "subsubcref",
                "eqref", "pageref", "ref")


def scan_ref_commands(line, file, line_no):
    """Parse every reference command with all of its brace arguments."""
    out = []
    pattern = re.compile(r"\\(" + "|".join(REF_COMMANDS) + r")\*?")
    for m in pattern.finditer(line):
        cmd = m.group(1)
        pos = skip_space(line, m.end())
        if pos < len(line) and line[pos] == "[":
            _, pos = read_group(line, pos, "[", "]")
            pos = skip_space(line, pos or m.end())
        groups = []
        while pos is not None and pos < len(line) and line[pos] == "{":
            group, nxt = read_group(line, pos)
            if group is None:
                break
            groups.append(group)
            pos = skip_space(line, nxt)
        if not groups:
            continue
        for group in groups:
            for part in group.split(","):
                part = part.strip()
                if part:
                    out.append({"cmd": cmd, "arg": part, "file": file, "line": line_no,
                                "col": m.start(), "line_text": line})
        # \crefrange/\subcref carry more than one target; every target is recorded.
    return out


def iter_tex_files(root):
    root = Path(root)
    for path in sorted(root.rglob("*.tex")):
        rel_parts = path.relative_to(root).parts
        if any(part in EXCLUDE_DIRS for part in rel_parts[:-1]):
            continue
        yield path


class TexFile:
    def __init__(self, root, path):
        self.path = Path(path)
        self.rel = rel(root, path)
        self.text = read_text(path)
        self.raw_lines = self.text.splitlines()
        self.lines = [strip_comment(line) for line in self.raw_lines]
        self.comments = [self.raw_lines[i][len(self.lines[i]):] if len(self.raw_lines[i]) > len(self.lines[i]) else ""
                         for i in range(len(self.raw_lines))]


class ScanResult(dict):
    pass


def scan_project(root, cfg):
    root = Path(root)
    main_rel = cfg.get("main_tex") or "main.tex"
    main_path = root / main_rel
    files = {}
    order = []
    missing_includes = []
    duplicate_includes = []
    frontmatter_refs = []
    index_commands = []
    placeholders = []
    envs = []
    labels = []
    refs = []
    headings = []
    graphics = []
    cites = []
    markers = []
    hardcoded = []
    findings = []
    env_errors = []
    math_issues = []
    include_edges = []

    def add_finding(rule, severity, message, file=None, line=None, evidence=None):
        findings.append({
            "rule": rule, "severity": severity, "message": message,
            "file": file or "", "line": line or 0,
            "evidence": evidence or "",
        })

    if not main_path.is_file():
        add_finding("STRUCT-000", "ERROR", "缺少主文件 %s" % main_rel, main_rel, 0)
        return ScanResult(files={}, order=[], findings=findings, labels=[], refs=[], envs=[],
                          headings=[], graphics=[], cites=[], markers=[], hardcoded=[],
                          env_errors=[], math_issues=[], missing_includes=[], duplicate_includes=[],
                          frontmatter_refs=[], index_commands=[], placeholders=[])

    # Resolve the include graph breadth-first from main.tex.
    queue = [main_path]
    seen = set()
    while queue:
        path = queue.pop(0)
        path = path.resolve()
        try:
            path.relative_to(root)
        except ValueError:
            add_finding("STRUCT-004", "ERROR", "被包含文件越出工程目录: %s" % path, rel(root, path))
            continue
        if path in seen:
            duplicate_includes.append(rel(root, path))
            add_finding("STRUCT-005", "ERROR", "同一文件被重复包含: %s" % rel(root, path), rel(root, path))
            continue
        seen.add(path)
        try:
            tf = TexFile(root, path)
        except OSError as exc:
            add_finding("STRUCT-006", "ERROR", "无法读取 %s: %s" % (rel(root, path), exc))
            continue
        files[tf.rel] = tf
        order.append(tf.rel)
        for idx, line in enumerate(tf.lines, start=1):
            for m in re.finditer(r"\\(subfile|input|include)\s*\{([^}]+)\}", line):
                kind, target = m.group(1), m.group(2).strip()
                base = target if target.endswith(".tex") else target + ".tex"
                candidate = (path.parent / base).resolve()
                if not candidate.exists():
                    # Try relative to the root as a second, documented convention.
                    alt = (root / base).resolve()
                    if alt.exists():
                        candidate = alt
                if not candidate.exists():
                    missing_includes.append({"file": tf.rel, "line": idx, "target": target, "kind": kind})
                    add_finding("STRUCT-001", "ERROR",
                                "\\%s 的目标文件不存在: %s" % (kind, target), tf.rel, idx)
                    continue
                include_edges.append({"from": tf.rel, "to": rel(root, candidate), "line": idx, "kind": kind})
                if candidate.suffix.lower() == ".tex":
                    base_name = candidate.stem.lower()
                    if base_name in ("preface", "index", "frontmatter"):
                        frontmatter_refs.append({"file": tf.rel, "line": idx, "target": target})
                        add_finding("STRUCT-002", "ERROR",
                                    "工程不得包含前言/索引文件: %s（v13/v14 第 2.1 节）" % target,
                                    tf.rel, idx)
                if not any(candidate == p for p in queue) and candidate not in seen:
                    queue.append(candidate)
            if re.search(r"\\(printindex|makeindex)\b", line):
                index_commands.append({"file": tf.rel, "line": idx})
                add_finding("STRUCT-003", "ERROR", "不得调用 \\printindex/\\makeindex（索引已排除）", tf.rel, idx)
            if re.search(r"(TODO|FIXME|PLACEHOLDER|待补|占位|XXX)", line):
                placeholders.append({"file": tf.rel, "line": idx, "text": line.strip()[:120]})
                add_finding("STRUCT-007", "ERROR", "构建文件含占位标记: %s" % line.strip()[:80], tf.rel, idx)

    # Text-level checks per file.
    for tf in files.values():
        add_finding_ = lambda *a, **k: add_finding(*a, file=tf.rel, **k)
        for idx, line in enumerate(tf.lines, start=1):
            if not line.strip():
                continue
            if "$$" in line:
                add_finding("MATH-001", "ERROR", "禁用 $$ 陈列公式", tf.rel, idx)
            for m in re.finditer(r"(?<!\\)\\[\[\]()]", line):
                add_finding("MATH-002", "ERROR", "禁用 \\( \\) / \\[ \\] 公式定界符: %s" % m.group(0), tf.rel, idx)
            if re.search(r"\\tag\b", line):
                add_finding("MATH-003", "ERROR", "禁止用 \\tag 伪造公式编号", tf.rel, idx)
            if re.search(r"\\begin\s*\{(equation\*|displaymath|eqnarray)\}", line):
                add_finding("MATH-004", "ERROR", "禁用 equation*/displaymath/eqnarray", tf.rel, idx)
            if re.search(r"\\begin\s*\{definiation\}", line):
                add_finding("ENV-001", "ERROR", "definition 拼写错误：definiation", tf.rel, idx)
            if re.search(r"\\begin\s*\{problem\}", line):
                add_finding("ENV-002", "ERROR", "习题必须用 exercise，禁止 problem 环境", tf.rel, idx)
            for m in re.finditer(
                    r"\\begin\s*\{(theorem|proposition|lemma|corollary|definition|axiom|postulate|remark)\}"
                    r"\s*(?:\[[^\]]*\])?\s*\{", line):
                add_finding("ENV-010", "ERROR",
                            "定理类环境的名称必须写在 [] 中、label 用 \\label{}；不得使用 {名称}{标签} 形式",
                            tf.rel, idx)
            if re.search(r"\\epsilon\b", line):
                add_finding("MATH-005", "ERROR", "\\epsilon 残留：除非原书区分变量，应统一为 \\varepsilon", tf.rel, idx)
            for m in re.finditer(r"\\(ge|geq|le|leq)(?![A-Za-z])", line):
                add_finding("MATH-006", "WARN",
                            "关系符 %s 应规范为 \\%s（原书有区分时需 waiver）" % (m.group(0), "geqslant" if "ge" in m.group(1) else "leqslant"),
                            tf.rel, idx)
            if re.search(r"\\mathbf\b", line):
                add_finding("MATH-007", "WARN", "数学对象通常用 \\bm；\\mathbf 仅用于正体矩阵（需原页依据）", tf.rel, idx)
            if re.search(r"\\mathcal\b", line):
                add_finding("MATH-008", "INFO", "\\mathcal 若目标字体为花体应改 \\mathscr（需原页依据）", tf.rel, idx)
            if re.search(r"\\ref\s*\{", line):
                add_finding("XREF-004", "ERROR", "禁止 \\ref{} 引用有编号对象，必须用 \\cref{} 系列", tf.rel, idx)
            for m in re.finditer(r"(?<!\\)\\(cref|Cref|crefrange|Crefrange|subcref|subsubcref|eqref)\b", line):
                before = line[:m.start()]
                stripped = before.rstrip()
                if stripped and CJK_RE.search(stripped[-1]) and len(stripped) != len(before):
                    add_finding("XREF-003", "ERROR",
                                "\\cref 前不得有空格（中文需紧接前文汉字）", tf.rel, idx)
                tail = stripped[-6:]
                if re.search(r"(定理|命题|引理|推论|定义|注记|例题|练习|图|表|公式|附录)$", tail):
                    add_finding("XREF-005", "WARN",
                                "\\cref 会自动显示类型名，前面不要手写“定理/图/表”等，避免“定理定理”",
                                tf.rel, idx)
            for name in NAME_TRANSLITERATIONS:
                if name in line:
                    add_finding("NAME-001", "ERROR",
                                "数学家/术语人名应保留拉丁字母原文，检测到中文音译“%s”" % name, tf.rel, idx)
            if re.search(r"e\s*\^\s*\{\s*[-+]?\s*i(?![A-Za-z])", line) and r"\mathrm{i}" not in line:
                add_finding("MATH-009", "WARN", "疑似虚数单位 i 未用 \\mathrm{i}", tf.rel, idx)
            if "\\int" in line and re.search(r"d\s*[a-zA-Z]", line) and "\\mathrm{d}" not in line:
                add_finding("MATH-010", "WARN", "积分微分 d 可能应写 \\mathrm{d}", tf.rel, idx)
            if re.search(r"\\begin\s*\{align", line) and "\\par" in "".join(tf.lines[max(0, idx - 3):idx]):
                add_finding("MATH-011", "ERROR", "\\begin{align} 前禁止 \\par", tf.rel, idx)

        # Environment stack per file.
        stack = []
        for idx, line in enumerate(tf.lines, start=1):
            for m in re.finditer(r"\\(begin|end)\s*\{([^}]+)\}", line):
                kind, env = m.group(1), m.group(2).strip()
                if kind == "begin":
                    stack.append({"env": env, "file": tf.rel, "line": idx})
                else:
                    if not stack:
                        env_errors.append({"type": "unmatched-end", "env": env, "file": tf.rel, "line": idx})
                        add_finding("ENV-003", "ERROR", "\\end{%s} 没有对应的 \\begin" % env, tf.rel, idx)
                        continue
                    top = stack.pop()
                    if top["env"] != env:
                        env_errors.append({"type": "mismatch", "begin": top, "end": {"env": env, "file": tf.rel, "line": idx}})
                        add_finding("ENV-004", "ERROR",
                                    "环境嵌套不匹配：\\begin{%s}(行 %d) 与 \\end{%s}(行 %d)"
                                    % (top["env"], top["line"], env, idx), tf.rel, idx)
        for top in stack:
            env_errors.append({"type": "unclosed", **top})
            if top["file"] == tf.rel:
                add_finding("ENV-005", "ERROR", "环境 \\begin{%s} 未闭合" % top["env"], tf.rel, top["line"])

    # Second pass: objects, labels, refs, headings with env context.
    for tf in files.values():
        stack = []
        last_heading = None
        for idx, line in enumerate(tf.lines, start=1):
            for m in re.finditer(r"\\(chapter|section|subsection|subsubsection)\s*\*?\s*(?:\[[^\]]*\])?\s*\{", line):
                htype = m.group(1)
                brace = line.find("{", m.end() - 1)
                title, _ = read_group(line, brace)
                headings.append({"type": htype, "title": title or "", "file": tf.rel, "line": idx,
                                 "starred": bool(re.search(r"\\(chapter|section|subsection|subsubsection)\*", line))})
                last_heading = {"type": htype, "line": idx, "file": tf.rel}
            # begin environments before labels on the same line
            for m in re.finditer(r"\\begin\s*\{([^}]+)\}", line):
                stack.append({"env": m.group(1).strip(), "file": tf.rel, "line": idx})
            for m in re.finditer(r"\\label\s*\{([^}]*)\}", line):
                label = m.group(1).strip()
                effective = next((entry for entry in reversed(stack)
                                  if entry["env"] not in ("document",)), None)
                env = effective["env"] if effective else None
                env_begin_line = effective["line"] if effective else None
                item_before = bool(re.search(r"\\item\b[^\\]*$", line[:m.start()]))
                context = "env" if env else ("heading" if last_heading and idx - last_heading["line"] <= 2 else "none")
                labels.append({
                    "label": label, "file": tf.rel, "line": idx, "col": m.start(), "env": env,
                    "env_begin_line": env_begin_line, "item_before": item_before,
                    "context": context, "heading_type": last_heading["type"] if context == "heading" else None,
                    "heading_line": last_heading["line"] if context == "heading" else None,
                    "line_text": line,
                })
            for m in re.finditer(r"\\includegraphics\s*(?:\[[^\]]*\])?\s*\{([^}]*)\}", line):
                graphics.append({"path": m.group(1).strip(), "file": tf.rel, "line": idx})
            for m in re.finditer(r"\\(?:cite|citep|citet|parencite|textcite|autocite)\*?\s*(?:\[[^\]]*\])*\s*\{([^}]*)\}", line):
                for key in m.group(1).split(","):
                    if key.strip():
                        cites.append({"key": key.strip(), "file": tf.rel, "line": idx})
            refs.extend(scan_ref_commands(line, tf.rel, idx))
            for m in re.finditer(r"\\hyperref\s*\[([^\]]+)\]", line):
                refs.append({"cmd": "hyperref", "arg": m.group(1).strip(), "file": tf.rel,
                             "line": idx, "col": m.start(), "line_text": line})
            # end environments after all same-line objects are recorded
            for m in re.finditer(r"\\end\s*\{([^}]+)\}", line):
                env = m.group(1).strip()
                if stack and stack[-1]["env"] == env:
                    stack.pop()
        # supplement markers in comments (whole file, before stripping)
        for idx, raw in enumerate(tf.raw_lines, start=1):
            for m in re.finditer(r"SUPPLEMENT\s*:\s*parent\s*=\s*([^;\s]+)\s*;\s*kind\s*=\s*([A-Za-z-]+)", raw):
                markers.append({"parent": m.group(1), "kind": m.group(2).lower(),
                                "file": tf.rel, "line": idx})

    # Associate markers with the nearest begin environment within 3 lines.
    for marker in markers:
        tf = files.get(marker["file"])
        marker["env"] = None
        if not tf:
            continue
        for offset in range(0, 4):
            ln = marker["line"] + offset
            if 1 <= ln <= len(tf.lines):
                m = re.search(r"\\begin\s*\{([^}]+)\}", tf.lines[ln - 1])
                if m:
                    marker["env"] = m.group(1)
                    marker["env_line"] = ln
                    break

    scan = ScanResult({
        "files": files, "order": order, "findings": findings, "labels": labels,
        "refs": refs, "envs": [], "headings": headings, "graphics": graphics,
        "cites": cites, "markers": markers, "hardcoded": [],
        "env_errors": env_errors, "math_issues": math_issues,
        "missing_includes": missing_includes, "duplicate_includes": duplicate_includes,
        "frontmatter_refs": frontmatter_refs, "index_commands": index_commands,
        "placeholders": placeholders, "include_edges": include_edges,
    })
    return scan


# ---------------------------------------------------------------------------
# structural / semantic checks on the scan
# ---------------------------------------------------------------------------

def check_labels(scan, findings):
    labels = scan["labels"]
    seen = {}
    label_set = set()
    for item in labels:
        name = item["label"]
        if not name:
            findings.append({"rule": "LABEL-001", "severity": "ERROR", "message": "空 label",
                             "file": item["file"], "line": item["line"], "evidence": item["line_text"]})
            continue
        if name in seen:
            findings.append({"rule": "LABEL-002", "severity": "ERROR",
                             "message": "重复 label: %s（另一处 %s:%d）" % (name, seen[name]["file"], seen[name]["line"]),
                             "file": item["file"], "line": item["line"], "evidence": item["line_text"]})
        else:
            seen[name] = item
            label_set.add(name)
        prefix = name.split(":", 1)[0] + ":" if ":" in name else ""
        if not prefix:
            findings.append({"rule": "LABEL-003", "severity": "ERROR",
                             "message": "label 必须使用“完整英文类型:”前缀: %s" % name,
                             "file": item["file"], "line": item["line"]})
            continue
        if prefix in FORBIDDEN_LABEL_PREFIXES:
            findings.append({"rule": "LABEL-004", "severity": "ERROR",
                             "message": "禁用旧缩写前缀 %s；应使用完整环境名前缀" % prefix,
                             "file": item["file"], "line": item["line"]})
            continue
        expected = None
        env = item["env"]
        if item["item_before"]:
            expected = "item:"
        elif env == "align":
            expected = "align:"
        elif env in ENV_PREFIX:
            expected = ENV_PREFIX[env]
        elif item["context"] == "heading":
            expected = {"chapter": "chapter:", "section": "section:",
                        "subsection": "subsection:", "subsubsection": "subsubsection:"}[item["heading_type"]]
        if expected is None:
            findings.append({"rule": "LABEL-005", "severity": "ERROR",
                             "message": "label 不在任何可识别环境/标题内，可能冒用前一计数器: %s" % name,
                             "file": item["file"], "line": item["line"]})
        elif prefix != expected:
            findings.append({"rule": "LABEL-006", "severity": "ERROR",
                             "message": "label 前缀 %s 与环境类型不符，应为 %s: %s" % (prefix, expected, name),
                             "file": item["file"], "line": item["line"]})
        if env in UNNUMBERED_ANCHOR_ENVS and "\\phantomsection" not in item["line_text"] and "\\hypertarget" not in item["line_text"]:
            findings.append({"rule": "LABEL-007", "severity": "ERROR",
                             "message": "%s 无对象计数器，裸 \\label 会捕获上一编号；需 \\phantomsection/\\hypertarget 真实锚点" % env,
                             "file": item["file"], "line": item["line"]})
        if env in ("figure", "table"):
            # label must follow the caption within the same environment
            caption_line = None
            caption_col = -1
            env_begin = item["env_begin_line"] or 0
            tf = scan["files"].get(item["file"])
            if tf:
                for ln in range(env_begin, min(len(tf.lines), env_begin + 60)):
                    cm = re.search(r"\\caption\s*(?:\[[^\]]*\])?\s*\{", tf.lines[ln - 1])
                    if cm:
                        caption_line = ln
                        caption_col = cm.start()
                        break
            if caption_line is None:
                findings.append({"rule": "LABEL-009", "severity": "ERROR",
                                 "message": "%s 环境没有 \\caption，label 无对象可绑定" % env,
                                 "file": item["file"], "line": item["line"]})
            elif item["line"] < caption_line or (item["line"] == caption_line and item.get("col", 0) <= caption_col):
                findings.append({"rule": "LABEL-010", "severity": "ERROR",
                                 "message": "图表 label 必须放在 \\caption 之后",
                                 "file": item["file"], "line": item["line"]})
        elif env in NUMBERED_OBJECT_ENVS and not item["item_before"]:
            if item["env_begin_line"] and item["line"] - item["env_begin_line"] > 3:
                findings.append({"rule": "LABEL-011", "severity": "WARN",
                                 "message": "有编号环境的 label 应在 \\begin 后立即给出（当前距 %d 行）"
                                            % (item["line"] - item["env_begin_line"]),
                                 "file": item["file"], "line": item["line"]})
        if item["context"] == "heading":
            if abs(item["line"] - (item["heading_line"] or item["line"])) > 2:
                findings.append({"rule": "LABEL-012", "severity": "ERROR",
                                 "message": "章/节 label 必须紧跟在标题之后",
                                 "file": item["file"], "line": item["line"]})
    scan["label_set"] = label_set
    return label_set


def check_refs(scan, findings):
    labels = {item["label"]: item for item in scan["labels"]}
    for ref in scan["refs"]:
        label = ref["arg"]
        if label not in labels:
            if label.startswith("ext-"):
                continue
            findings.append({"rule": "XREF-001", "severity": "ERROR",
                             "message": "\\%s 引用了不存在的 label: %s" % (ref["cmd"], label),
                             "file": ref["file"], "line": ref["line"]})
            continue
        target = labels[label]
        prefix = label.split(":", 1)[0] + ":" if ":" in label else ""
        if ref["cmd"] == "eqref" and prefix != "align:":
            findings.append({"rule": "XREF-002", "severity": "ERROR",
                             "message": "\\eqref 只能引用有编号公式（align:），实际目标 %s" % label,
                             "file": ref["file"], "line": ref["line"]})
        if ref["cmd"] in ("subcref", "subsubcref"):
            if prefix != "item:":
                findings.append({"rule": "XREF-006", "severity": "ERROR",
                                 "message": "\\%s 的第一个参数应是主对象 label，分款用 item:" % ref["cmd"],
                                 "file": ref["file"], "line": ref["line"]})


def check_graphics(scan, findings, root, figures_rows):
    root = Path(root)
    known = {row.get("png_path", "").replace("\\", "/") for row in figures_rows}
    for g in scan["graphics"]:
        value = g["path"].strip()
        if value.startswith("http://") or value.startswith("https://"):
            findings.append({"rule": "FIG-002", "severity": "ERROR",
                             "message": "正文图不得直接引用网络图片: %s" % value, "file": g["file"], "line": g["line"]})
            continue
        tf = scan["files"].get(g["file"])
        bases = [root, root / "image", root / "figure", root / "figures"]
        if tf:
            bases.insert(0, tf.path.parent)
        candidate = None
        for base in bases:
            p = (base / value)
            if not p.suffix:
                for ext in (".png", ".jpg", ".jpeg", ".pdf", ".eps"):
                    if p.with_suffix(ext).exists():
                        candidate = p.with_suffix(ext)
                        break
            elif p.exists():
                candidate = p
            if candidate:
                break
        if candidate is None:
            findings.append({"rule": "FIG-001", "severity": "ERROR",
                             "message": "图片文件不存在: %s" % value, "file": g["file"], "line": g["line"]})
            continue
        sha = sha256_file(candidate)
        rel_path = rel(root, candidate)
        if rel_path not in known:
            findings.append({"rule": "FIG-003", "severity": "WARN",
                             "message": "图片未在 figures.csv 登记: %s" % rel_path,
                             "file": g["file"], "line": g["line"], "evidence": sha})
        g["resolved"] = rel_path
        g["sha256"] = sha


def check_cites(scan, findings, root):
    bib = Path(root) / "reference.bib"
    keys = set()
    if bib.exists():
        text = read_text(bib)
        for m in re.finditer(r"@\w+\s*\{\s*([^,\s]+)\s*,", text):
            keys.add(m.group(1))
    for cite in scan["cites"]:
        if cite["key"] not in keys:
            findings.append({"rule": "BIB-001", "severity": "ERROR",
                             "message": "\\cite 的 key 不在 reference.bib: %s" % cite["key"],
                             "file": cite["file"], "line": cite["line"]})


def check_supplements(scan, findings, cfg, objects_rows):
    mode = cfg.get("mode", "complete")
    labels = {item["label"]: item for item in scan["labels"]}
    markers = scan["markers"]
    marker_by_parent = {}
    for mark in markers:
        marker_by_parent.setdefault(mark["parent"], []).append(mark)
        if mark["parent"] not in labels and not any(r.get("object_id") == mark["parent"] for r in objects_rows):
            findings.append({"rule": "SUP-000", "severity": "ERROR",
                             "message": "SUPPLEMENT 的 parent 不存在: %s" % mark["parent"],
                             "file": mark["file"], "line": mark["line"]})
    if mode != "complete":
        return
    required_parents = []
    for item in scan["labels"]:
        base_env = (item["env"] or "").rstrip("*")
        if base_env in ("definition", "theorem", "proposition", "lemma", "corollary", "axiom", "postulate"):
            required_parents.append((item, ("motivation", "hypotheses")))
        # 2026-11 用户口径：习题只保留题面（条件完整清楚），不要求解答，
        # 因此 exercise 不再要求 solution 类的 SUPPLEMENT 标记。
    for item, kinds in required_parents:
        marks = marker_by_parent.get(item["label"], [])
        if not any(m["kind"] in kinds for m in marks):
            findings.append({
                "rule": "SUP-001", "severity": "ERROR",
                "message": ("%s %s 缺少 %s 类的 SUPPLEMENT 标记（v14 要求每个定义/定理有动机与条件说明）"
                            % (item["env"], item["label"], "/".join(kinds))),
                "file": item["file"], "line": item["line"],
            })
    # 2026-11 用户口径：新增内容不得在正文或 PDF 中可见地标注“重构新增”；
    # 身份只写在 SUPPLEMENT 注释与 audit/supplements.csv 中。RIG-001 负责检查残留。


RIGOR_STATEMENT_ENVS = ("definition", "theorem", "proposition", "lemma",
                        "corollary", "axiom", "postulate")
RIGOR_HARD_COLLOQUIAL = ("我们", "其实", "显然", "这就", "也就是说", "换句话说",
                         "不过", "当然", "直观上", "容易看出", "值得一提的是",
                         "来看", "想想", "有趣的是")
RIGOR_SOFT_COLLOQUIAL = ("可以", "例如", "不妨", "容易")
RIGOR_META = ("重构新增", "补写", "原书", "译文", "本工程", "笔者")
RIGOR_PROOF_HANDWAVE = ("显然", "类似地", "容易验证", "易证", "读者可证",
                        "由标准论证", "同理可证")


def _iter_env_blocks(tf, env_names):
    """Yield (env, begin_line, body) for non-nested top-level environment blocks."""
    text = "\n".join(tf.lines)
    pattern = re.compile(
        r"\\begin\{(%s)\}(?:\[[^\]]*\])?(.*?)\\end\{\1\}"
        % "|".join(re.escape(name) for name in env_names), re.S)
    for m in pattern.finditer(text):
        yield m.group(1), text.count("\n", 0, m.start()) + 1, m.group(2)


def check_rigor(scan, findings):
    """2026-11 strictness policy: statements must be self-contained and formal.

    RIG-001 visible/commented reconstruction markers (ERROR)
    RIG-002 hard colloquial / classroom tone in statements (ERROR)
    RIG-003 soft colloquial words in statements (WARN)
    RIG-004 statement does not open with an explicit hypothesis/definition cue (WARN)
    RIG-005 statement body is too short to carry assumptions (WARN)
    RIG-006 matrix mentioned without shape/type/shape cue (WARN)
    RIG-007 model/formula statement lacks objects or conditions (WARN)
    RIG-008 definition lacks a defining phrase (WARN)
    RIG-009 proof uses an unjustified hand-wave phrase (ERROR)
    RIG-010 exercise contains a solution or answer (ERROR)
    RIG-011 meta/reconstruction narration inside a formal environment (ERROR)
    RIG-012 statement body contains a bare formula with no Chinese explanation (WARN)
    """
    # Visible or commented reconstruction markers anywhere in the sources.
    for tf in scan["files"].values():
        for idx, raw in enumerate(tf.raw_lines, start=1):
            if "重构新增" in raw:
                findings.append({
                    "rule": "RIG-001", "severity": "ERROR",
                    "message": "源码中仍有“重构新增”标记；该标记不得出现在正文、注释或 PDF 中",
                    "file": tf.rel, "line": idx,
                })

    for tf in scan["files"].values():
        for env, line, body in _iter_env_blocks(tf, RIGOR_STATEMENT_ENVS):
            plain = re.sub(r"\\label\{[^}]*\}", "", body)
            plain = re.sub(r"\$[^$]*\$", "", plain)
            plain = re.sub(r"\\begin\{align\*?\}.*?\\end\{align\*?\}", "", plain, flags=re.S)
            plain = re.sub(r"\s+", " ", plain).strip()
            chars = len(plain)

            hard = [w for w in RIGOR_HARD_COLLOQUIAL if w in plain]
            if hard:
                findings.append({
                    "rule": "RIG-002", "severity": "ERROR",
                    "message": "环境体内有口语/课堂语气：%s；请改为数学陈述或移入 remark" % "、".join(hard),
                    "file": tf.rel, "line": line,
                })
            soft = [w for w in RIGOR_SOFT_COLLOQUIAL if w in plain]
            if re.search(r"注意(?!力)", plain):
                soft.append("注意")
            if soft:
                findings.append({
                    "rule": "RIG-003", "severity": "WARN",
                    "message": "环境体内有口语候选词：%s；请核对能否改为形式化表述" % "、".join(soft),
                    "file": tf.rel, "line": line,
                })
            meta = [w for w in RIGOR_META if w in plain]
            if meta:
                findings.append({
                    "rule": "RIG-011", "severity": "ERROR",
                    "message": "形式环境内出现重构/元叙述用语：%s；请删除并只保留数学内容" % "、".join(meta),
                    "file": tf.rel, "line": line,
                })

            cue_ok = re.match(r"^(设|若|如果|对任意|对每个|对一切|给定|令|称|定义|存在|假设|考虑|在)", plain)
            if not cue_ok and "称为" not in plain and "定义" not in plain:
                findings.append({
                    "rule": "RIG-004", "severity": "WARN",
                    "message": "陈述未以“设/若/对任意/给定/令”等假设句开头，可能缺少对象与条件",
                    "file": tf.rel, "line": line,
                })

            if chars < 80:
                findings.append({
                    "rule": "RIG-005", "severity": "WARN",
                    "message": "陈述正文只有 %d 个汉字/字符，通常不足以写全对象、假设与结论" % chars,
                    "file": tf.rel, "line": line,
                })

            if "矩阵" in plain and not re.search(
                    r"\\times|方阵|阶|维|对称|正定|半正定|可逆|奇异|实矩阵|复矩阵|"
                    r"单位矩阵|正交矩阵|置换矩阵|协方差矩阵|设计矩阵|邻接矩阵|"
                    r"Jacobi|Hessian|Gram", body):
                findings.append({
                    "rule": "RIG-006", "severity": "WARN",
                    "message": "陈述提到矩阵，但未写明行数×列数、方阵性、实/复、对称/正定/可逆等类型",
                    "file": tf.rel, "line": line,
                })

            if env == "definition" and not re.search(r"称为|定义为|是指|记为|记作|称作|叫做", plain):
                findings.append({
                    "rule": "RIG-008", "severity": "WARN",
                    "message": "定义环境没有“称为/定义为/是指/记为”等定义句式",
                    "file": tf.rel, "line": line,
                })

            if "模型" in plain and "$" in body and chars < 140 and not re.search(
                    r"设|若|其中|称|定义|映射|函数|输入|输出", plain):
                findings.append({
                    "rule": "RIG-007", "severity": "WARN",
                    "message": "“模型”条目只有一个公式，未说明对象、输入输出、参数空间或成立条件",
                    "file": tf.rel, "line": line,
                })

            if chars == 0 and "$" in body:
                findings.append({
                    "rule": "RIG-012", "severity": "WARN",
                    "message": "陈述正文只有公式，没有文字说明对象、条件与结论",
                    "file": tf.rel, "line": line,
                })

        for env, line, body in _iter_env_blocks(tf, ("proof", "solution")):
            hits = [w for w in RIGOR_PROOF_HANDWAVE if w in body]
            if hits:
                findings.append({
                    "rule": "RIG-009", "severity": "ERROR",
                    "message": "证明/解答使用未展开的“%s”；请补出具体推导或引用可核验的结果" % "、".join(hits),
                    "file": tf.rel, "line": line,
                })
            meta = [w for w in RIGOR_META if w in body]
            if meta:
                findings.append({
                    "rule": "RIG-011", "severity": "ERROR",
                    "message": "证明/解答内出现重构/元叙述用语：%s；请删去，直接给数学论证" % "、".join(meta),
                    "file": tf.rel, "line": line,
                })
            hard = [w for w in RIGOR_HARD_COLLOQUIAL if w in body]
            if hard:
                findings.append({
                    "rule": "RIG-002", "severity": "ERROR",
                    "message": "证明/解答内有口语/课堂语气：%s；请改为数学语言" % "、".join(hard),
                    "file": tf.rel, "line": line,
                })

        # Exercise must not contain a solution or an answer paragraph.
        # “证明：……”是合法的题目要求，不是解答；只拦“解：/解答：”。
        for env, line, body in _iter_env_blocks(tf, ("exercise",)):
            if "\\begin{solution}" in body or re.search(r"(^|\n)\s*(解|解答)\s*[：:]", body):
                findings.append({
                    "rule": "RIG-010", "severity": "ERROR",
                    "message": "习题环境内含解答；用户口径要求习题只保留题面",
                    "file": tf.rel, "line": line,
                })


def classify_hardcoded(hits, rows):
    classified = {(r.get("source_file", ""), int(float(r.get("source_line", "0") or 0)))
                  for r in rows if r.get("status") == "PASS"}
    out = []
    for hit in hits:
        key = (hit["file"], hit["line"])
        hit["classified"] = key in classified
        out.append(hit)
    return out


def check_ledger_coverage(root, scan, findings, cfg):
    root = Path(root)
    objects = read_csv(ledger_path(root, "objects"))
    xrefs = read_csv(ledger_path(root, "xrefs"))
    coverage_rows = read_csv(ledger_path(root, "coverage"))
    object_labels = {r.get("label") for r in objects if r.get("label")}
    object_ids = {r.get("object_id") for r in objects if r.get("object_id")}

    # Every numbered object environment label must be registered in objects.csv.
    for item in scan["labels"]:
        if item["env"] in NUMBERED_OBJECT_ENVS and item["label"] not in object_labels:
            findings.append({
                "rule": "LEDGER-001", "severity": "ERROR",
                "message": "对象 label 未登记到 objects.csv: %s" % item["label"],
                "file": item["file"], "line": item["line"],
            })
        if item["env"] in ("chapter", "section") or item["context"] == "heading":
            pass

    # Every source reference occurrence must have an xrefs row.
    xref_index = {}
    for row in xrefs:
        key = (row.get("source_file", ""), str(row.get("source_line", "")),
               row.get("target_label", ""))
        xref_index.setdefault(key, []).append(row)
    for ref in scan["refs"]:
        key = (ref["file"], str(ref["line"]), ref["arg"])
        if key not in xref_index:
            findings.append({
                "rule": "LEDGER-002", "severity": "ERROR",
                "message": "源码引用未在 xrefs.csv 登记: %s:%d \\%s{%s}"
                           % (ref["file"], ref["line"], ref["cmd"], ref["arg"]),
                "file": ref["file"], "line": ref["line"],
            })

    # Coverage completeness against the real page count.
    index = read_json(index_path(root), None)
    if index:
        pages = {int(float(r.get("page", "0") or 0)): r for r in coverage_rows if r.get("page")}
        for pno in range(1, index["pdf"]["pages"] + 1):
            if pno not in pages:
                findings.append({
                    "rule": "LEDGER-003", "severity": "ERROR",
                    "message": "source-coverage.csv 缺少物理页 %d" % pno,
                })
        for row in coverage_rows:
            try:
                page_no = int(float(row.get("page")))
            except (TypeError, ValueError):
                findings.append({"rule": "LEDGER-004", "severity": "ERROR",
                                 "message": "coverage 的 page 不是整数: %r" % row.get("page")})
                continue
            if page_no not in pages and page_no > index["pdf"]["pages"]:
                findings.append({"rule": "LEDGER-005", "severity": "ERROR",
                                 "message": "coverage 含越界页 %d" % page_no})
            rec = index["pages"][page_no - 1] if 1 <= page_no <= len(index["pages"]) else None
            if rec and not rec.get("has_text") and row.get("page_type") != "blank" and not row.get("evidence"):
                findings.append({"rule": "LEDGER-006", "severity": "WARN",
                                 "message": "第 %d 页无文本层，coverage 需附页面图像证据" % page_no})

    # objects referenced by xrefs must exist
    for row in xrefs:
        if row.get("target_object_id") and row["target_object_id"] not in object_ids:
            findings.append({"rule": "LEDGER-007", "severity": "ERROR",
                             "message": "xrefs 指向不存在的 object_id: %s" % row["target_object_id"]})
    return {"objects": objects, "xrefs": xrefs, "coverage": coverage_rows}


# ---------------------------------------------------------------------------
# final-PDF text/log checks
# ---------------------------------------------------------------------------

def final_pdf_report(root, cfg):
    root = Path(root)
    pdf = final_pdf_path(root, cfg)
    out = {"exists": pdf.is_file(), "path": str(pdf), "pages": None, "sha256": None,
           "placeholders": [], "text_pages": 0, "log": None}
    if not out["exists"]:
        return out
    out["sha256"] = sha256_file(pdf)
    try:
        pdfinfo = require_tool("pdfinfo")
        rc, text, err = run_cmd([pdfinfo, "-enc", "UTF-8", ascii_path(pdf)], timeout=180)
        if rc == 0:
            for line in text.splitlines():
                if line.startswith("Pages:"):
                    out["pages"] = int(line.split(":", 1)[1].strip())
        pdftotext = require_tool("pdftotext")
        rc, raw, err = run_cmd([pdftotext, "-layout", "-enc", "UTF-8", ascii_path(pdf), "-"], timeout=600)
        if rc == 0:
            chunks = raw.split("\f")
            out["text_pages"] = len([c for c in chunks if c.strip()])
            for idx, chunk in enumerate(chunks, start=1):
                for m in re.finditer(r"\?\?|\[\?\]|TODO|PLACEHOLDER|占位|未定义", chunk):
                    ctx = chunk[max(0, m.start() - 50):m.end() + 50].replace("\n", " ")
                    out["placeholders"].append({"page": idx, "text": m.group(0), "context": ctx})
        else:
            out["text_error"] = (err or raw)[:500]
    except EngineError as exc:
        out["tool_error"] = exc.message
    log_path = pdf.with_suffix(".log")
    if not log_path.exists():
        log_path = root / "main.log"
    if log_path.exists():
        log = read_text(log_path)
        log_info = {"path": rel(root, log_path), "errors": [], "warnings": []}
        for line in log.splitlines():
            if re.search(r"^\s*!|Undefined control sequence|There were undefined references|"
                         r"Reference .* undefined|Citation .* undefined|multiply defined|"
                         r"Missing character|Emergency stop", line):
                log_info["errors"].append(line.strip()[:300])
            elif re.search(r"Font shape .* undefined|Overfull \\[hv]box|Rerun to get", line):
                log_info["warnings"].append(line.strip()[:300])
        log_info["error_count"] = len(log_info["errors"])
        log_info["warning_count"] = len(log_info["warnings"])
        log_info["errors"] = log_info["errors"][:100]
        log_info["warnings"] = log_info["warnings"][:100]
        out["log"] = log_info
    return out


# ---------------------------------------------------------------------------
# minimal PDF object / link-destination reader
# ---------------------------------------------------------------------------

def _pdf_unescape(raw):
    out = bytearray()
    i = 0
    while i < len(raw):
        ch = raw[i]
        if ch == 0x5C and i + 1 < len(raw):
            nxt = raw[i + 1]
            mapping = {0x6E: 10, 0x72: 13, 0x74: 9, 0x62: 8, 0x66: 12,
                       0x28: 0x28, 0x29: 0x29, 0x5C: 0x5C}
            if nxt in mapping:
                out.append(mapping[nxt])
                i += 2
                continue
            if 0x30 <= nxt <= 0x37:
                octal = bytes([nxt])
                i += 2
                while i < len(raw) and len(octal) < 3 and 0x30 <= raw[i] <= 0x37:
                    octal += bytes([raw[i]])
                    i += 1
                out.append(int(octal, 8) & 0xFF)
                continue
            i += 2
            continue
        out.append(ch)
        i += 1
    try:
        return out.decode("utf-8")
    except UnicodeDecodeError:
        return out.decode("latin-1", "replace")


def _inflate(data):
    try:
        return zlib.decompress(data)
    except Exception:
        try:
            return zlib.decompressobj().decompress(data)
        except Exception:
            return None


def pdf_objects(data):
    """Collect object-number -> bytes from raw objects and Flate object streams."""
    objects = {}
    for m in re.finditer(rb"(?<![0-9])(\d+)\s+(\d+)\s+obj\b", data):
        objnum = int(m.group(1))
        end = data.find(b"endobj", m.end())
        if end < 0:
            continue
        objects.setdefault(objnum, data[m.end():end])

    pos = 0
    while True:
        s = data.find(b"stream", pos)
        if s < 0:
            break
        if s >= 3 and data[s - 3:s] == b"end":
            pos = s + 6
            continue
        j = s + 6
        if data[j:j + 2] == b"\r\n":
            j += 2
        elif data[j:j + 1] in (b"\n", b"\r"):
            j += 1
        e = data.find(b"endstream", j)
        if e < 0:
            break
        pos = e + 9
        # The /ObjStm marker lives in the stream dictionary, not in its payload.
        header_start = data.rfind(b"<<", max(0, s - 4000), s)
        header = data[header_start:s] if header_start >= 0 else data[max(0, s - 4000):s]
        if b"/ObjStm" not in header:
            continue
        inflated = _inflate(data[j:e])
        if not inflated:
            continue
        first = re.search(rb"/First\s+(\d+)", header)
        count = re.search(rb"/N\s+(\d+)", header)
        if not first or not count:
            continue
        first_off = int(first.group(1))
        n = int(count.group(1))
        header_pairs = inflated[:first_off]
        numbers = [int(x) for x in re.findall(rb"\d+", header_pairs)]
        pairs = [(numbers[i], numbers[i + 1]) for i in range(0, min(len(numbers), 2 * n) - 1, 2)]
        body = inflated[first_off:]
        for k, (objnum, off) in enumerate(pairs):
            end = pairs[k + 1][1] if k + 1 < len(pairs) else len(body)
            objects.setdefault(objnum, body[off:end])
    return objects


def _parse_refs(value):
    return [int(x) for x in re.findall(rb"(\d+)\s+\d+\s+R", value)]


def _page_order(objects):
    pages = []

    def expand(objnum, depth=0):
        body = objects.get(objnum, b"")
        if re.search(rb"/Type\s*/Page\b", body) and not re.search(rb"/Type\s*/Pages\b", body):
            pages.append(objnum)
            return
        kids = re.search(rb"/Kids\s*\[(.*?)\]", body, re.S)
        if kids and depth < 8:
            for kid in _parse_refs(kids.group(1)):
                expand(kid, depth + 1)

    roots = [num for num, body in objects.items()
             if re.search(rb"/Type\s*/Pages\b", body) and not re.search(rb"/Parent\s", body)]
    roots.sort()
    for root in roots:
        expand(root)
        if pages:
            break
    if not pages:
        pages = [num for num, body in sorted(objects.items())
                 if re.search(rb"/Type\s*/Page\b", body) and not re.search(rb"/Type\s*/Pages\b", body)]
    return pages


def pdf_links(data):
    """Return (links, supported). links: page_index, rect, dest, target_page."""
    objects = pdf_objects(data)
    if not objects:
        return [], False
    order = _page_order(objects)
    if not order:
        return [], False
    page_index = {objnum: idx + 1 for idx, objnum in enumerate(order)}

    names = {}
    for body in objects.values():
        m = re.search(rb"/Names\s*\[(.*?)\]", body, re.S)
        if not m:
            continue
        blob = m.group(1)
        for pair in re.finditer(rb"\(((?:\\.|[^\\)])*)\)\s*(\d+)\s+\d+\s+R", blob):
            name = _pdf_unescape(pair.group(1))
            names[name] = int(pair.group(2))
    for body in objects.values():
        m = re.search(rb"/Dests\s*<<(.*?)>>", body, re.S)
        if m:
            for pair in re.finditer(rb"\(((?:\\.|[^\\)])*)\)\s*(\d+)\s+\d+\s+R", m.group(1)):
                names.setdefault(_pdf_unescape(pair.group(1)), int(pair.group(2)))

    def dest_page(value):
        value = value.strip()
        if value.startswith(b"("):
            name = _pdf_unescape(value[1:value.rfind(b")")])
            objnum = names.get(name)
            body = objects.get(objnum, b"")
            ref = re.match(rb"\s*\[\s*(\d+)\s+\d+\s+R", body) or re.search(rb"\[\s*(\d+)\s+\d+\s+R", body)
            return page_index.get(int(ref.group(1))) if ref else None, name
        m = re.match(rb"\s*\[\s*(\d+)\s+\d+\s+R", value)
        if m:
            return page_index.get(int(m.group(1))), None
        return None, None

    def array_refs(value):
        value = value.strip()
        if value.startswith(b"["):
            return _parse_refs(value)
        m = re.match(rb"(\d+)\s+\d+\s+R", value)
        if m:
            return _parse_refs(objects.get(int(m.group(1)), b""))
        return []

    links = []
    for idx, page_obj in enumerate(order, start=1):
        body = objects.get(page_obj, b"")
        am = re.search(rb"/Annots\s*(\[[^\]]*\]|\d+\s+\d+\s+R)", body, re.S)
        if not am:
            continue
        for annot_ref in array_refs(am.group(1)):
            annot = objects.get(annot_ref, b"")
            if not re.search(rb"/Subtype\s*/Link", annot):
                continue
            rect = None
            rm = re.search(rb"/Rect\s*\[([^\]]*)\]", annot)
            if rm:
                try:
                    rect = [round(float(x), 2) for x in re.findall(rb"-?\d+\.?\d*", rm.group(1))]
                except ValueError:
                    rect = None
            dest = None
            target = None
            dm = re.search(rb"/D\s*(\((?:\\.|[^\\)])*\)|\[[^\]]*\])", annot)
            if dm:
                target, dest = dest_page(dm.group(1))
            else:
                dm = re.search(rb"/Dest\s*(\((?:\\.|[^\\)])*\)|\[[^\]]*\])", annot)
                if dm:
                    target, dest = dest_page(dm.group(1))
            links.append({"page": idx, "rect": rect, "dest": dest, "target_page": target})
    return links, True


def analyze_links(root, cfg=None):
    root = Path(root)
    cfg = cfg or load_config(root)
    pdf = final_pdf_path(root, cfg)
    if not pdf.is_file():
        fail("FINAL_PDF_MISSING", "最终 PDF 不存在，无法核对链接: %s" % pdf)
    links, supported = pdf_links(pdf.read_bytes())
    aux = parse_aux(root)
    by_dest = {}
    for link in links:
        if link["dest"]:
            by_dest[link["dest"]] = by_dest.get(link["dest"], 0) + 1
    labels = {}
    for label, info in aux.items():
        anchor = info.get("anchor") or ""
        if not anchor:
            continue
        labels[label] = {
            "anchor": anchor,
            "link_count": by_dest.get(anchor, 0),
            "aux_page": info.get("page"),
            "target_pages": sorted({l["target_page"] for l in links if l["dest"] == anchor}),
            "resolved": by_dest.get(anchor, 0) > 0,
        }
    unresolved = [l for l in links if l["target_page"] is None]
    result = {
        "ok": True,
        "pdf": rel(root, pdf),
        "pdf_sha256": sha256_file(pdf),
        "supported": supported,
        "pages": max([l["page"] for l in links], default=0),
        "link_count": len(links),
        "unresolved_count": len(unresolved),
        "labels": labels,
        "by_dest": by_dest,
        "unresolved": unresolved[:100],
        "note": ("链接目的地名称取自 PDF 注释；若 supported=false，说明该 PDF 结构无法解析，"
                 "跳转检查应记 BLOCKED，不能仅凭 label 存在判 PASS。"),
    }
    write_json(root / LINKS_PATH, result)
    return result


def parse_aux(root):
    root = Path(root)
    candidates = [root / "main.aux"] + sorted(root.glob("*/main.aux")) + sorted(root.glob("build/main.aux"))
    aux_path = next((p for p in candidates if p.is_file()), None)
    if aux_path is None:
        return {}
    text = read_text(aux_path)
    labels = {}
    for m in re.finditer(r"\\newlabel\s*\{", text):
        brace = text.find("{", m.end() - 1)
        name, pos = read_group(text, brace)
        if name is None:
            continue
        pos = skip_space(text, pos)
        body, pos = read_group(text, pos)
        if body is None:
            continue
        inner = body
        fields = []
        while inner.startswith("{"):
            field, nxt = read_group(inner, 0)
            if field is None:
                break
            fields.append(field)
            inner = inner[skip_space(inner, nxt):]
        if len(fields) >= 2:
            labels[name] = {
                "number": fields[0], "page": fields[1],
                "title": fields[2] if len(fields) > 2 else "",
                "anchor": fields[3] if len(fields) > 3 else "",
            }
    return labels


# ---------------------------------------------------------------------------
# template introspection and build/export
# ---------------------------------------------------------------------------

TEMPLATE_REQUIRED_ENVS = (
    "theorem", "definition", "proposition", "lemma", "corollary", "axiom",
    "postulate", "proof", "solution", "example", "exercise", "remark",
)
TEMPLATE_CREF_ENVS = (
    "theorem", "definition", "proposition", "lemma", "corollary", "axiom",
    "example", "exercise", "figure", "table", "section",
)


def _template_paths(root, cfg):
    root = Path(root)
    raw_t = str(cfg.get("template_dir") or "").strip()
    raw_s = str(cfg.get("styles_dir") or "").strip()
    tdir = Path(raw_t).expanduser() if raw_t else (root.parent.parent / "Template")
    sdir = Path(raw_s).expanduser() if raw_s else (root.parent.parent / "Styles")
    tdir = tdir.resolve() if tdir.is_absolute() else (root / tdir).resolve()
    sdir = sdir.resolve() if sdir.is_absolute() else (root / sdir).resolve()
    return tdir, sdir


def template_profile(root, cfg, findings=None, write=True):
    """Read the REAL class/style files and record their environments/counters.

    The specification forbids guessing template capabilities; this profile is the
    evidence for v13/v14 section 3.0 I / 3.9 C.  It never edits the read-only
    template files.
    """
    root = Path(root)
    findings = findings if findings is not None else []
    profile_name = cfg.get("template_profile") or "elegantbook"
    if profile_name != "elegantbook":
        profile = {
            "schema": 1, "generated_at": iso_now(), "engine_version": ENGINE_VERSION,
            "template_profile": profile_name, "valid": True, "skipped": True,
            "reason": "非 elegantbook 模板：未做类/样式环境内省；仍由 STRUCT 规则核对显式路径。",
        }
        if write:
            write_json(root / "audit" / "template-profile.json", profile)
        return profile
    tdir, sdir = _template_paths(root, cfg)
    class_path = tdir / "elegantbook.cls"
    style_path = sdir / "mystyle-elegantbook.sty"
    class_text = read_text(class_path) if class_path.is_file() else ""
    style_text = read_text(style_path) if style_path.is_file() else ""
    main_path = root / (cfg.get("main_tex") or "main.tex")
    main_text = read_text(main_path) if main_path.is_file() else ""

    envs = {}
    for m in re.finditer(r"\\ELEGANT@newtheorem\{([^}]*)\}\{([^}]*)\}\{([^}]+)\}", class_text):
        name = m.group(1).strip()
        if re.fullmatch(r"[A-Za-z][A-Za-z0-9*@._-]*", name):
            envs[name] = {"definition": "tcolorbox", "prefix": m.group(2).strip(),
                          "style": m.group(3).strip()}
    for m in re.finditer(r"\\(?:new|renew)environment\{([^}]+)\}", class_text + "\n" + style_text):
        name = m.group(1).strip()
        if re.fullmatch(r"[A-Za-z][A-Za-z0-9*@._-]*", name):
            envs.setdefault(name, {"definition": "newenvironment"})
    for m in re.finditer(r"\\elegantnewtheorem\{([^}]+)\}\{([^}]*)\}\{([^}]+)\}", class_text):
        name = m.group(1).strip()
        if re.fullmatch(r"[A-Za-z][A-Za-z0-9*@._-]*", name):
            envs.setdefault(name, {"definition": "tcolorbox", "prefix": m.group(3).strip(),
                                   "style": m.group(2).strip()})

    counters = {}
    for m in re.finditer(r"\\newcounter\{([^}]+)\}(?:\[([^\]]+)\])?", class_text + "\n" + style_text):
        counters[m.group(1).strip()] = {"within": (m.group(2) or "").strip()}

    crefnames = {}
    for m in re.finditer(r"\\crefname\{([^}]+)\}\{([^}]*)\}\{([^}]*)\}", style_text):
        crefnames[m.group(1).strip()] = {"singular": m.group(2), "plural": m.group(3)}

    options = {}
    for m in re.finditer(r"\\DeclareStringOption(?:\[([^\]]*)\])?\{([^}]+)\}", class_text):
        options[m.group(2).strip()] = m.group(1) if m.group(1) is not None else ""
    for m in re.finditer(r"\\DeclareVoidOption\{([^}]+)\}", class_text):
        options[m.group(1).strip()] = True

    version = ""
    m = re.search(r"\\ProvidesClass\{[^}]+\}\[([^\]]*)\]", class_text)
    if m:
        version = m.group(1)

    graphicspaths = []
    m = re.search(r"\\graphicspath\{((?:\{[^}]*\})+)\}", class_text)
    if m:
        graphicspaths = re.findall(r"\{([^}]*)\}", m.group(1))

    bibliography = [x for x in re.findall(r"\\addbibresource(?:\[[^\]]*\])?\{([^}]+)\}", style_text)]
    main_clean = "\n".join(strip_comment(line) for line in main_text.splitlines())
    hide = None
    if re.search(r"\\HideEnvContenttrue\b", main_clean):
        hide = True
    elif re.search(r"\\HideEnvContentfalse\b", main_clean):
        hide = False
    main_has_newif = bool(re.search(r"\\newif\s*\\ifHideEnvContent", main_clean))
    style_uses_hide = "ifHideEnvContent" in style_text

    missing_required = [env for env in TEMPLATE_REQUIRED_ENVS if env not in envs]
    missing_cref = [env for env in TEMPLATE_CREF_ENVS if env not in crefnames]
    if not class_path.is_file():
        _add(findings, "TPL-001", "ERROR", "模板类文件不存在: %s（先修正 template_dir）" % class_path)
    if not style_path.is_file():
        _add(findings, "TPL-001", "ERROR", "样式文件不存在: %s（先修正 styles_dir）" % style_path)
    for env in missing_required:
        _add(findings, "TPL-010", "ERROR",
             "真实模板缺少规范要求的 %s 环境；不得凭空使用" % env,
             str(class_path), 0)
    for env in missing_cref:
        _add(findings, "TPL-011", "WARN", "模板未定义 \\crefname{%s}，引用显示需人工核对" % env)
    if hide is True:
        _add(findings, "TPL-003", "ERROR",
             "main.tex 设置了 \\HideEnvContenttrue：证明/解答/注记被隐藏，无法完成可见性验收")
    if style_uses_hide and not main_has_newif:
        _add(findings, "TPL-004", "ERROR",
             "样式使用 \\ifHideEnvContent，但 main.tex 未定义 \\newif\\ifHideEnvContent")

    profile = {
        "schema": 1,
        "generated_at": iso_now(),
        "engine_version": ENGINE_VERSION,
        "template_profile": cfg.get("template_profile") or "",
        "class": {
            "path": str(class_path),
            "sha256": sha256_file(class_path) if class_path.is_file() else None,
            "version": version,
            "options": options,
        },
        "style": {
            "path": str(style_path),
            "sha256": sha256_file(style_path) if style_path.is_file() else None,
        },
        "main_tex": {
            "path": str(main_path),
            "sha256": sha256_file(main_path) if main_path.is_file() else None,
            "hide_env_content": hide,
            "has_newif_hide_env_content": main_has_newif,
            "frontmatter": bool(re.search(r"\\frontmatter\b", main_clean)),
            "mainmatter": bool(re.search(r"\\mainmatter\b", main_clean)),
            "print_bibliography": bool(re.search(r"\\printbibliography\b", main_clean)),
        },
        "environments": envs,
        "counters": counters,
        "crefnames": crefnames,
        "graphicspath": graphicspaths,
        "bibliography": bibliography,
        "subcref_defined": bool(re.search(r"\\newcommand\{\\subcref\}", style_text)),
        "subsubcref_defined": bool(re.search(r"\\newcommand\{\\subsubcref\}", style_text)),
        "missing_required": missing_required,
        "missing_crefnames": missing_cref,
        "valid": (class_path.is_file() and style_path.is_file()
                  and not missing_required and hide is not True
                  and (not style_uses_hide or main_has_newif)),
    }
    if write:
        write_json(root / "audit" / "template-profile.json", profile)
    return profile


def check_template_paths(root, cfg, findings):
    root = Path(root)
    main = root / (cfg.get("main_tex") or "main.tex")
    if not main.is_file():
        return
    for idx, raw in enumerate(main.read_text(encoding="utf-8-sig").splitlines(), start=1):
        line = strip_comment(raw)
        for m in re.finditer(r"\\documentclass\s*(?:\[[^\]]*\])?\s*\{([^}]+)\}", line):
            value = m.group(1).strip()
            if ("/" not in value) and ("\\" not in value):
                continue
            candidate = Path(value)
            if not candidate.is_absolute():
                candidate = (root / value).resolve()
            if candidate.suffix == "":
                candidate = candidate.with_suffix(".cls")
            if not candidate.is_file():
                _add(findings, "STRUCT-011", "ERROR",
                     "\\documentclass 指向的类文件不存在: %s" % value, rel(root, main), idx)
        for m in re.finditer(r"\\usepackage\s*(?:\[[^\]]*\])?\s*\{([^}]+)\}", line):
            for value in m.group(1).split(","):
                value = value.strip()
                if not value or ("/" not in value and "\\" not in value):
                    continue
                candidate = Path(value)
                if not candidate.is_absolute():
                    candidate = (root / value).resolve()
                if candidate.suffix == "":
                    candidate = candidate.with_suffix(".sty")
                if not candidate.is_file():
                    _add(findings, "STRUCT-012", "ERROR",
                         "\\usepackage 指向的样式文件不存在: %s" % value, rel(root, main), idx)
        for m in re.finditer(r"\\(logo|cover)\s*\{([^}]+)\}", line):
            name = m.group(2).strip()
            candidates = [root / "figure" / name, root / name, root / "image" / name]
            if not any(p.is_file() for p in candidates):
                _add(findings, "TPL-002", "ERROR",
                     "模板资源 \\%s{%s} 不存在（不得伪造）" % (m.group(1), name),
                     rel(root, main), idx)
        if re.search(r"\\HideEnvContenttrue\b", line):
            _add(findings, "TPL-003", "ERROR",
                 "main.tex 启用了隐藏模式：补写证明/解答不可见，不能验收", rel(root, main), idx)
        for m in re.finditer(r"\\externaldocument\s*(?:\[[^\]]*\])?\s*\{([^}]+)\}", line):
            value = m.group(1).strip()
            aux = Path(value)
            if not aux.is_absolute():
                aux = (root / value)
            if aux.suffix != ".aux":
                aux = aux.with_suffix(".aux")
            if not aux.is_file():
                severity = "WARN" if "IfFileExists" in line else "WARN"
                _add(findings, "XREF-020", severity,
                     "externaldocument 的 aux 不存在（确认未实际使用外部引用）: %s" % value,
                     rel(root, main), idx)


def count_bib_entries(root):
    bib = Path(root) / "reference.bib"
    if not bib.is_file():
        return 0
    return len(re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", read_text(bib)))


def build_project(root, clean=False, passes=None):
    """Run the real XeLaTeX/Biber build and write audit/build-summary.txt."""
    root = Path(root)
    cfg = load_config(root)
    build = cfg.get("build") or {}
    engine_name = build.get("engine") or "xelatex"
    backend = build.get("bibliography") or "biber"
    main_rel = cfg.get("main_tex") or "main.tex"
    main_path = root / main_rel
    if not main_path.is_file():
        fail("MAIN_TEX_MISSING", "主文件不存在: %s" % main_path)
    passes = int(passes or build.get("passes") or 3)
    timeout = int(build.get("timeout") or 900)
    engine = require_tool(engine_name)
    artifacts = (".aux", ".bbl", ".bcf", ".run.xml", ".toc", ".out", ".lof", ".lot",
                 ".log", ".fls", ".fdb_latexmk", ".synctex.gz", ".xdv", ".idx", ".ind", ".ilg")
    stem = main_path.stem
    if clean:
        for suffix in artifacts:
            candidate = root / (stem + suffix)
            if candidate.exists():
                candidate.unlink()
        final = final_pdf_path(root, cfg)
        if final.exists():
            final.unlink()
    lines = [
        "tool=pdfbook-engine %s" % ENGINE_VERSION,
        "cwd=%s" % root,
        "engine=%s %s" % (engine_name, (tool_version(engine_name) or {}).get("version", "")),
        "clean=%s passes=%d" % (clean, passes),
        "started_at=%s" % iso_now(),
    ]

    def step(command, required=True):
        rc, out, err = run_cmd(command, cwd=root, timeout=timeout)
        lines.append("$ %s" % " ".join(command))
        lines.append("exit=%d" % rc)
        if rc != 0:
            tail = (err or out).splitlines()[-80:]
            lines.extend(tail)
            write_text(root / "audit" / "build-summary.txt", "\n".join(lines) + "\n")
            fail("BUILD_FAILED", "%s 失败（exit %d）；完整尾部见 audit/build-summary.txt"
                 % (command[0], rc), tail=tail[-20:])
        return rc

    xelatex_cmd = [engine, "-synctex=1", "-interaction=nonstopmode", "-halt-on-error", main_rel]
    step(xelatex_cmd)
    bcf = root / (stem + ".bcf")
    if bcf.is_file():
        biber = require_tool(backend)
        step([biber, stem])
    for _ in range(max(1, passes - 1)):
        step(xelatex_cmd)

    pdf = final_pdf_path(root, cfg)
    if not pdf.is_file():
        write_text(root / "audit" / "build-summary.txt", "\n".join(lines) + "\n")
        fail("BUILD_NO_PDF", "构建结束但没有生成 %s" % pdf)
    synctex = root / (stem + ".synctex.gz")
    lines.append("synctex=%s" % synctex)
    if not synctex.is_file():
        write_text(root / "audit" / "build-summary.txt", "\n".join(lines) + "\n")
        fail("BUILD_NO_SYNCTEX", "构建结束但没有生成 SyncTeX 文件 %s；请用 -synctex=1 重新构建" % synctex)
    info = final_pdf_report(root, cfg)
    lines.extend([
        "pdf=%s" % pdf,
        "pdf_sha256=%s" % sha256_file(pdf),
        "pages=%s" % info.get("pages"),
        "log_errors=%s" % ((info.get("log") or {}).get("error_count", 0)),
        "log_warnings=%s" % ((info.get("log") or {}).get("warning_count", 0)),
        "finished_at=%s" % iso_now(),
    ])
    write_text(root / "audit" / "build-summary.txt", "\n".join(lines) + "\n")
    return {
        "ok": True,
        "pdf": str(pdf),
        "pdf_sha256": sha256_file(pdf),
        "pages": info.get("pages"),
        "log_errors": (info.get("log") or {}).get("error_count", 0),
        "log_warnings": (info.get("log") or {}).get("warning_count", 0),
        "passes": passes,
        "clean": bool(clean),
        "summary": rel(root, root / "audit" / "build-summary.txt"),
        "note": "构建记录已写入 audit/build-summary.txt；随后应重跑 check、逐页渲染、seal、gate。",
    }


def _pdf_title(root, main_rel):
    path = Path(root) / main_rel
    if not path.is_file():
        return ""
    text = read_text(path)
    m = re.search(r"\\title\s*\{", text)
    if not m:
        return ""
    value, _ = read_group(text, m.end() - 1)
    if not value:
        return ""
    value = re.sub(r"\\\\|\\[a-zA-Z]+\s*", " ", value)
    value = re.sub(r"[{}]", "", value).strip()
    return value[:80]


def export_pdf(root, dest=None, name=None, overwrite=False):
    """Copy the gated final PDF to the folder the user chose."""
    root = Path(root)
    cfg = load_config(root)
    gate = read_json(root / "audit" / "gate.json", None)
    if not gate or gate.get("passed") is not True:
        fail("EXPORT_BLOCKED", "gate 尚未通过，禁止导出未验收的 PDF。先运行 gate 并修复 blockers。")
    seal = verify_seal(root)
    if not seal.get("ok"):
        fail("EXPORT_STALE", "封存校验失败，当前 PDF 不是已验收版本：%s"
             % "；".join(seal.get("problems", [])[:5]))
    pdf = final_pdf_path(root, cfg)
    if not pdf.is_file():
        fail("FINAL_PDF_MISSING", "最终 PDF 不存在: %s" % pdf)
    destination = dest or cfg.get("output_dir") or ""
    if not str(destination).strip():
        fail("EXPORT_NO_DEST",
             "必须由用户选择输出文件夹（init 的 output_dir，或 export 的 dest 参数）。"
             "不要替用户默认到某个目录。")
    out_dir = Path(str(destination)).expanduser()
    if not out_dir.is_absolute():
        out_dir = (root / out_dir).resolve()
    ensure_dir(out_dir)
    filename = (name or _pdf_title(root, cfg.get("main_tex") or "main.tex") or "main").strip()
    filename = re.sub(r'[\\/:*?"<>|]+', "_", filename).strip(". ") or "main"
    if not filename.lower().endswith(".pdf"):
        filename += ".pdf"
    target = out_dir / filename
    if target.exists() and not overwrite:
        fail("EXPORT_EXISTS", "目标已存在，未覆盖: %s（如需覆盖请显式 overwrite=true）" % target)
    shutil.copyfile(pdf, target)
    record = {
        "schema": 1,
        "exported_at": iso_now(),
        "source_pdf_path": str(pdf),
        "dest": str(target),
        "sha256": sha256_file(target),
        "bytes": target.stat().st_size,
        "gate_seal_id": gate.get("seal_id"),
        "engine_version": ENGINE_VERSION,
    }
    write_json(root / "audit" / "export.json", record)
    return {"ok": True, **record, "output_dir": str(out_dir)}


# ---------------------------------------------------------------------------
# check orchestration
# ---------------------------------------------------------------------------

def _add(findings, rule, severity, message, file=None, line=None, evidence=None):
    findings.append({"rule": rule, "severity": severity, "message": message,
                     "file": file or "", "line": line or 0, "evidence": evidence or ""})


def run_check(root, write_report=True, strict=False):
    root = Path(root)
    cfg = load_config(root)
    scan = scan_project(root, cfg)
    findings = list(scan["findings"])
    checks = []

    # required project files
    required = ["main.tex", "reference.bib", "glossary-terms.md", "DELIVERY-NOTES.md",
                "check.py", "contents", "figure", "image", "audit"]
    for item in required:
        if not (root / item).exists():
            _add(findings, "STRUCT-010", "ERROR", "缺少必需文件/目录: %s" % item)

    check_template_paths(root, cfg, findings)
    template_info = template_profile(root, cfg, findings, write=True)
    main_path = root / (cfg.get("main_tex") or "main.tex")
    if main_path.is_file():
        main_clean = "\n".join(strip_comment(line) for line in read_text(main_path).splitlines())
        if re.search(r"\\printbibliography\b", main_clean) and count_bib_entries(root) == 0:
            _add(findings, "BIB-002", "WARN",
                 "main.tex 启用了 \\printbibliography，但 reference.bib 没有条目；原书无文献时不要生成空白文献页")

    labels = check_labels(scan, findings)
    check_refs(scan, findings)
    figures_rows = read_csv(ledger_path(root, "figures"))
    check_graphics(scan, findings, root, figures_rows)
    check_cites(scan, findings, root)
    objects_rows = read_csv(ledger_path(root, "objects"))
    check_supplements(scan, findings, cfg, objects_rows)
    check_rigor(scan, findings)
    led = check_ledger_coverage(root, scan, findings, cfg)

    # hardcoded cross-reference candidates
    hardcoded = []
    for tf in scan["files"].values():
        in_math = False
        in_display = None
        for idx, line in enumerate(tf.lines, start=1):
            work = line
            work = re.sub(r"\\(?:label|cref|Cref|crefrange|Crefrange|subcref|subsubcref|eqref|ref|cite|citep|citet|parencite|textcite|autocite|hyperref|pageref|includegraphics|begin|end)\s*(?:\[[^\]]*\])?(?:\{[^}]*\})?", " ", work)
            # strip inline/display math so numeric formulas are not cross-reference hits
            work = re.sub(r"\$[^$]*\$", " ", work)
            work = re.sub(r"\\\[.*?\\\]", " ", work)
            for pattern, kind in HARDCODED_PATTERNS:
                for m in pattern.finditer(work):
                    text = m.group(0).strip()
                    if not text or len(text) < 3:
                        continue
                    hardcoded.append({
                        "hit_id": "HC-" + hashlib.sha1(
                            ("%s|%d|%s" % (tf.rel, idx, text)).encode("utf-8")).hexdigest()[:10],
                        "file": tf.rel, "line": idx, "text": text, "kind": kind,
                    })
    # dedupe and classify against the ledger
    seen_hits = set()
    unique_hits = []
    for hit in hardcoded:
        key = (hit["file"], hit["line"], hit["text"])
        if key in seen_hits:
            continue
        seen_hits.add(key)
        unique_hits.append(hit)
    classified_rows = read_csv(ledger_path(root, "hardcoded"))
    classified = {(r.get("source_file", ""), int(float(r.get("source_line", "0") or 0)))
                  for r in classified_rows if r.get("status") == "PASS"}
    unclassified = [h for h in unique_hits if (h["file"], h["line"]) not in classified]
    for hit in unclassified[:60]:
        _add(findings, "XREF-010", "WARN",
             "疑似手写定位引用“%s”：必须在 hardcoded-refs.csv 逐条分类（定位引用改为 \\cref，或证明为数值/题名/无关）" % hit["text"],
             hit["file"], hit["line"], hit["hit_id"])
    if len(unclassified) > 60:
        _add(findings, "XREF-011", "WARN", "还有 %d 条硬编码候选未分类（仅列出前 60 条）" % (len(unclassified) - 60))

    # final PDF and build log
    pdf_info = final_pdf_report(root, cfg)
    if pdf_info["exists"]:
        for hit in pdf_info["placeholders"][:50]:
            _add(findings, "PDF-001", "ERROR",
                 "最终 PDF 第 %d 页出现未解析标记“%s”：%s" % (hit["page"], hit["text"], hit["context"][:120]))
        log = pdf_info.get("log") or {}
        for line in log.get("errors", [])[:50]:
            _add(findings, "BUILD-001", "ERROR", "编译日志错误: %s" % line)
        for line in log.get("warnings", [])[:30]:
            _add(findings, "BUILD-002", "WARN", "编译日志警告: %s" % line)
    else:
        _add(findings, "PDF-002", "WARN", "最终 PDF 尚不存在，逐页与跳转验收无法进行")

    # build summary presence
    if not (root / "audit" / "build-summary.txt").exists():
        _add(findings, "BUILD-003", "WARN", "缺少 audit/build-summary.txt（需记录引擎/命令/退出码）")

    # requirement status sanity
    req_rows = read_csv(ledger_path(root, "requirements"))
    invalid_status = [r for r in req_rows if r.get("status") not in ("PASS", "FAIL", "BLOCKED", "NOT_CHECKED", "N/A")]
    for row in invalid_status[:10]:
        _add(findings, "LEDGER-010", "ERROR",
             "requirements 行 %s 状态非法: %r" % (row.get("req_id"), row.get("status")))

    # waivers
    for finding in findings:
        finding.setdefault("file", "")
        finding.setdefault("line", 0)
        finding.setdefault("evidence", "")
    # De-duplicate findings produced by both the generic and template-specific passes.
    seen_findings = set()
    unique_findings = []
    for finding in findings:
        key = (finding["rule"], finding["file"], finding["line"], finding["message"])
        if key in seen_findings:
            continue
        seen_findings.add(key)
        unique_findings.append(finding)
    findings = unique_findings
    waivers = read_csv(ledger_path(root, "waivers"))
    waiver_keys = {(w.get("rule_id"), w.get("file", ""), str(w.get("line", ""))) for w in waivers}
    applied_waivers = []
    remaining = []
    for finding in findings:
        matched = None
        for key in ((finding["rule"], finding["file"], str(finding["line"])),
                    (finding["rule"], finding["file"], ""),
                    (finding["rule"], "", "")):
            if key in waiver_keys:
                matched = key
                break
        if matched and finding["severity"] in ("ERROR", "WARN"):
            applied_waivers.append({"rule": finding["rule"], "file": finding["file"],
                                    "line": finding["line"], "message": finding["message"]})
        else:
            remaining.append(finding)
    findings = remaining

    summary = {
        "errors": sum(1 for f in findings if f["severity"] == "ERROR"),
        "warnings": sum(1 for f in findings if f["severity"] == "WARN"),
        "infos": sum(1 for f in findings if f["severity"] == "INFO"),
        "checks": len(findings),
        "waived": len(applied_waivers),
        "hardcoded_hits": len(unique_hits),
        "hardcoded_unclassified": len(unclassified),
    }
    by_rule = {}
    for f in findings:
        by_rule[f["rule"]] = by_rule.get(f["rule"], 0) + 1
    report = {
        "schema": 1,
        "engine_version": ENGINE_VERSION,
        "generated_at": iso_now(),
        "root": str(root),
        "mode": cfg.get("mode"),
        "inputs": {
            "source_pdf_sha256": (read_json(index_path(root), None) or {}).get("pdf", {}).get("sha256"),
            "main_tex_sha256": sha256_file(root / (cfg.get("main_tex") or "main.tex"))
            if (root / (cfg.get("main_tex") or "main.tex")).exists() else None,
            "final_pdf_sha256": pdf_info.get("sha256"),
            "check_py_sha256": sha256_file(Path(__file__).resolve()) if Path(__file__).exists() else None,
        },
        "summary": summary,
        "by_rule": by_rule,
        "findings": findings,
        "waived": applied_waivers,
        "stats": {
            "files": len(scan["files"]),
            "labels": len(scan["labels"]),
            "refs": len(scan["refs"]),
            "envs": len(scan["env_errors"]),
            "figures": len(scan["graphics"]),
            "cites": len(scan["cites"]),
            "markers": len(scan["markers"]),
            "objects_rows": len(objects_rows),
            "xrefs_rows": len(led["xrefs"]),
            "coverage_rows": len(led["coverage"]),
            "final_pdf_pages": pdf_info.get("pages"),
            "final_pdf_placeholders": len(pdf_info.get("placeholders", [])),
        },
        "pdf": pdf_info,
        "hardcoded": unclassified[:200],
        "manual_required": [
            "翻译准确性与语义忠实（逐段人工比对原页）",
            "数学证明与习题解答的正确性（逐题三轮复核）",
            "图 PNG 与原页的视觉一致性（必须打开图像核对）",
            "xrefs 的显示文字与最深层落点（逐次核 PDF）",
            "表格单元格内容（逐格重排核对）",
        ],
    }
    if write_report:
        write_json(root / REPORT_PATH, report)
    return report


# ---------------------------------------------------------------------------
# seal / manifest
# ---------------------------------------------------------------------------

BUILD_SUFFIXES = (".tex", ".bib", ".cls", ".sty", ".bst", ".bbx", ".cbx", ".cfg", ".def", ".fd")


def build_input_files(root, cfg):
    root = Path(root)
    items = []
    for path in root.rglob("*"):
        if not path.is_file():
            continue
        parts = path.relative_to(root).parts
        if any(part in EXCLUDE_DIRS for part in parts[:-1]):
            continue
        name = path.name
        if name.endswith(BUILD_SUFFIXES) or name in (CONFIG_NAME, ".latexmkrc", "latexmkrc"):
            items.append(path)
        elif path.suffix.lower() in (".png", ".jpg", ".jpeg", ".pdf", ".eps", ".svg"):
            # PDF under root could be the final PDF or the source PDF; exclude those two.
            if path.resolve() in (final_pdf_path(root, cfg), source_pdf_path(root, cfg)):
                continue
            if "figure" in parts or "image" in parts or "figures" in parts:
                items.append(path)
    for key in ("template_dir", "styles_dir"):
        value = cfg.get(key)
        if value:
            p = Path(value)
            if not p.is_absolute():
                p = (root / p).resolve()
            if p.is_dir():
                for sub in p.rglob("*"):
                    if sub.is_file() and sub.suffix.lower() in (".cls", ".sty", ".def", ".cfg"):
                        items.append(sub)
            elif p.is_file():
                items.append(p)
    unique = {}
    for path in items:
        try:
            unique[str(path.resolve())] = path
        except OSError:
            continue
    return sorted(unique.values(), key=lambda p: str(p).lower())


def fls_build_inputs(root, cfg):
    """Actual build dependencies recorded by the last XeLaTeX run (.fls)."""
    root = Path(root)
    main = root / (cfg.get("main_tex") or "main.tex")
    fls = main.with_suffix(".fls")
    if not fls.is_file():
        return []
    skip = (".aux", ".out", ".toc", ".lof", ".lot", ".bbl", ".bcf", ".blg",
            ".run.xml", ".log", ".fls", ".fdb_latexmk", ".synctex.gz", ".xdv", ".pdf")
    final = final_pdf_path(root, cfg)
    items = []
    for line in read_text(fls).splitlines():
        if not line.startswith("INPUT "):
            continue
        value = line[6:].strip()
        if not value:
            continue
        path = Path(value)
        if not path.is_absolute():
            path = (root / path).resolve()
        if not path.is_file():
            continue
        text = str(path)
        if any(text.endswith(suffix) for suffix in skip):
            continue
        if path == final:
            continue
        items.append(path)
    return items


def seal_project(root):
    root = Path(root)
    cfg = load_config(root)
    index = load_index(root)
    check_index_fresh(root, index)
    pdf = source_pdf_path(root, cfg, index)
    final = final_pdf_path(root, cfg)
    inputs = []
    seen = set()

    def add_input(path, origin):
        key = str(path.resolve())
        if key in seen:
            return
        seen.add(key)
        inputs.append({
            "path": str(path),
            "relative": rel(root, path) if str(path).startswith(str(root)) else str(path),
            "sha256": sha256_file(path),
            "bytes": path.stat().st_size,
            "origin": origin,
        })

    for path in build_input_files(root, cfg):
        add_input(path, "project")
    for path in fls_build_inputs(root, cfg):
        add_input(path, "fls")
    final_info = None
    if final.is_file():
        final_info = {"path": str(final), "sha256": sha256_file(final), "bytes": final.stat().st_size}
    manifest = {
        "schema": 1,
        "engine_version": ENGINE_VERSION,
        "created_at": iso_now(),
        "source_pdf": {"path": str(pdf), "sha256": index["pdf"]["sha256"],
                       "bytes": pdf.stat().st_size, "role": "source dependency (not a LaTeX build input)"},
        "final_pdf": final_info,
        "build_inputs": inputs,
        "tools": {
            "xelatex": tool_version("xelatex"),
            "biber": tool_version("biber"),
            "latexmk": tool_version("latexmk"),
            "python": sys.version.split()[0],
        },
        "notes": "manifest 不进行自哈希；seal.json 记录其 SHA-256，用于检测构建输入变化。",
    }
    write_json(root / MANIFEST_PATH, manifest)
    digest = sha256_text(json.dumps(
        sorted([(i["path"], i["sha256"]) for i in inputs]), ensure_ascii=False))
    seal = {
        "schema": 1,
        "engine_version": ENGINE_VERSION,
        "created_at": iso_now(),
        "manifest_sha256": sha256_file(root / MANIFEST_PATH),
        "build_inputs_digest": digest,
        "build_inputs_count": len(inputs),
        "source_pdf_sha256": index["pdf"]["sha256"],
        "final_pdf_sha256": final_info["sha256"] if final_info else None,
        "check_py_sha256": sha256_file(Path(__file__).resolve()),
    }
    write_json(root / SEAL_PATH, seal)
    return {"ok": True, "manifest": rel(root, root / MANIFEST_PATH), "seal": rel(root, root / SEAL_PATH),
            "build_inputs": len(inputs), "final_pdf": final_info["path"] if final_info else None,
            "seal_id": seal["manifest_sha256"][:16]}


def verify_seal(root):
    root = Path(root)
    cfg = load_config(root)
    seal = read_json(root / SEAL_PATH, None)
    manifest = read_json(root / MANIFEST_PATH, None)
    if not seal or not manifest:
        return {"ok": False, "code": "SEAL_MISSING",
                "message": "缺少 manifest.json/audit/seal.json；未冻结的工程不能宣布完成。"}
    problems = []
    if sha256_file(root / MANIFEST_PATH) != seal.get("manifest_sha256"):
        problems.append("manifest.json 在封存后被修改（哈希不一致）")
    index = load_index(root)
    pdf = source_pdf_path(root, cfg, index)
    current_source = sha256_file(pdf)
    if current_source != seal.get("source_pdf_sha256"):
        problems.append("原书 PDF 已变化（哈希不一致）")
    final = final_pdf_path(root, cfg)
    current_final = sha256_file(final) if final.is_file() else None
    if current_final != seal.get("final_pdf_sha256"):
        problems.append("最终 PDF 已变化或缺失（哈希不一致）")
    for item in manifest.get("build_inputs", []):
        path = Path(item["path"])
        if not path.is_file():
            problems.append("构建输入缺失: %s" % item.get("relative", path))
        elif sha256_file(path) != item["sha256"]:
            problems.append("构建输入已变化: %s" % item.get("relative", path))
    for path in build_input_files(root, cfg):
        if not any(str(path) == item["path"] for item in manifest.get("build_inputs", [])):
            problems.append("新增构建输入未封存: %s" % rel(root, path))
    for path in fls_build_inputs(root, cfg):
        if not any(str(path) == item["path"] for item in manifest.get("build_inputs", [])):
            problems.append("新增构建输入未封存（.fls）: %s" % rel(root, path))
    return {"ok": not problems, "code": None if not problems else "SEAL_STALE",
            "seal_id": seal.get("manifest_sha256", "")[:16], "problems": problems[:100]}


# ---------------------------------------------------------------------------
# completion gate
# ---------------------------------------------------------------------------

def _status_counts(rows):
    counts = {}
    for row in rows:
        counts[row.get("status", "") or "(empty)"] = counts.get(row.get("status", "") or "(empty)", 0) + 1
    return counts


def run_gate(root):
    root = Path(root)
    cfg = load_config(root)
    blockers = []
    warnings = []
    next_actions = []

    def block(code, message, **extra):
        item = {"code": code, "message": message}
        item.update(extra)
        blockers.append(item)
        return item

    report = run_check(root, write_report=True)
    if report["summary"]["errors"] > 0:
        block("CHECK_ERRORS", "机械检查仍有 %d 个 ERROR" % report["summary"]["errors"],
              sample=[f for f in report["findings"] if f["severity"] == "ERROR"][:8])
    if report["summary"]["warnings"] > 0:
        warnings.append("机械检查仍有 %d 个 WARN（须在台账中处理或显式 waiver）" % report["summary"]["warnings"])
    if report["summary"]["hardcoded_unclassified"] > 0:
        block("HARDCODED_UNCLASSIFIED",
              "有 %d 条手写定位引用候选未分类" % report["summary"]["hardcoded_unclassified"])
    if not report["pdf"]["exists"]:
        block("NO_FINAL_PDF", "缺少最终 main.pdf")
    else:
        if report["pdf"]["placeholders"]:
            block("PDF_PLACEHOLDERS", "最终 PDF 含未解析标记（??/TODO 等）")
        log = report["pdf"].get("log") or {}
        if log.get("error_count"):
            block("BUILD_LOG_ERRORS", "编译日志含错误", count=log["error_count"])

    # Requirements matrix
    req_rows = read_csv(ledger_path(root, "requirements"))
    if not req_rows:
        block("NO_REQUIREMENTS", "requirements.csv 为空：必须先建立要求矩阵")
    else:
        for row in req_rows:
            status = row.get("status")
            rid = row.get("req_id")
            if status == "PASS":
                continue
            if status == "N/A" and len((row.get("note") or "").strip()) >= 6:
                continue
            block("REQUIREMENT_NOT_PASS",
                  "要求 %s 状态为 %s（N/A 必须写明真实不适用理由）" % (rid, status),
                  req_id=rid, status=status)
        if len(req_rows) < 40:
            warnings.append("requirements.csv 只有 %d 条，可能未覆盖全部规范要求" % len(req_rows))

    # Source coverage
    index = read_json(index_path(root), None)
    if not index:
        block("NO_SOURCE_INDEX", "缺少原书索引，无法核对页覆盖")
    else:
        coverage = read_csv(ledger_path(root, "coverage"))
        by_page = {}
        for row in coverage:
            try:
                by_page[int(float(row.get("page")))] = row
            except (TypeError, ValueError):
                block("BAD_COVERAGE_PAGE", "coverage 行页码非法: %r" % row.get("page"))
        for pno in range(1, index["pdf"]["pages"] + 1):
            row = by_page.get(pno)
            if not row:
                block("COVERAGE_MISSING", "source-coverage.csv 缺少物理页 %d" % pno)
                continue
            status = row.get("status")
            note = (row.get("note") or "") + (row.get("page_type") or "")
            if status == "PASS":
                continue
            if status == "N/A" and ("排除" in note or "规范" in note):
                continue
            block("COVERAGE_NOT_PASS", "物理页 %d 状态为 %s" % (pno, status), page=pno)

    # Ledger completeness
    for kind in ("objects", "xrefs", "figures", "pdf_pages", "issues", "hardcoded"):
        rows = read_csv(ledger_path(root, kind))
        if kind == "issues":
            open_rows = [r for r in rows if r.get("status") in ("OPEN", "BLOCKED")]
            if open_rows:
                block("OPEN_ISSUES", "仍有 %d 个未关闭 issues" % len(open_rows),
                      ids=[r.get("issue_id") for r in open_rows[:10]])
            continue
        if kind == "hardcoded":
            continue
        if not rows:
            block("EMPTY_LEDGER", "%s 台账为空" % LEDGERS[kind]["file"])
            continue
        bad = [r for r in rows if r.get("status") not in ("PASS", "N/A")]
        if bad:
            block("LEDGER_NOT_PASS", "%s 有 %d 行状态非 PASS/N/A"
                  % (LEDGERS[kind]["file"], len(bad)),
                  sample=[LEDGERS[kind]["key"] for _ in [0]] and
                         [r.get(LEDGERS[kind]["key"]) for r in bad[:10]])

    # xrefs four-part evidence
    xref_rows = read_csv(ledger_path(root, "xrefs"))
    for row in xref_rows:
        bad = [c for c in ("check_source", "check_definition", "check_display", "check_jump")
               if row.get(c) != "PASS"]
        if bad:
            block("XREF_EVIDENCE_MISSING",
                  "xref %s 的 %s 未 PASS" % (row.get("xref_id"), "/".join(bad)))
            break
    if xref_rows and all(r.get("check_jump") == "PASS" for r in xref_rows):
        links = read_json(root / LINKS_PATH, None)
        if not links or links.get("pdf_sha256") != report["pdf"].get("sha256"):
            block("LINKS_STALE", "xrefs 声称跳转已核，但 audit/links.json 缺失或不是当前 PDF")
        elif not links.get("supported"):
            block("LINKS_UNSUPPORTED", "当前 PDF 的链接目的地无法解析，跳转证据应为 BLOCKED，不能判 PASS")

    # Figures
    figure_rows = read_csv(ledger_path(root, "figures"))
    for row in figure_rows:
        png = row.get("png_path", "")
        if not png:
            block("FIGURE_NO_PNG", "figures 行 %s 无 png_path" % row.get("figure_id"))
            continue
        path = Path(png)
        if not path.is_absolute():
            path = root / path
        if not path.is_file():
            block("FIGURE_MISSING", "figures 行 %s 的 PNG 不存在: %s" % (row.get("figure_id"), png))
        elif sha256_file(path) != row.get("png_sha256"):
            block("FIGURE_HASH_MISMATCH", "figures 行 %s 的 PNG 哈希与登记不符" % row.get("figure_id"))
        if row.get("visual_check") != "PASS":
            block("FIGURE_VISUAL_NOT_CHECKED", "figures 行 %s 未通过 visual_check" % row.get("figure_id"))

    # PDF page-by-page
    pdf_pages = read_csv(ledger_path(root, "pdf_pages"))
    if report["pdf"].get("pages"):
        current_pdf_sha = report["pdf"].get("sha256")
        rows_by_page = {}
        for row in pdf_pages:
            try:
                rows_by_page[int(float(row.get("page")))] = row
            except (TypeError, ValueError):
                pass
        for pno in range(1, report["pdf"]["pages"] + 1):
            row = rows_by_page.get(pno)
            if not row:
                block("PDF_PAGE_NOT_RECORDED", "最终 PDF 第 %d 页未在 pdf-pages.csv 记录" % pno)
                continue
            if row.get("pdf_sha256") != current_pdf_sha:
                block("PDF_PAGE_STALE_HASH", "最终 PDF 第 %d 页记录的不是当前 PDF 哈希" % pno)
            if row.get("status") != "PASS":
                block("PDF_PAGE_NOT_PASS", "最终 PDF 第 %d 页状态为 %s" % (pno, row.get("status")))
            render = row.get("render_path", "")
            if render:
                render_path = Path(render)
                if not render_path.is_absolute():
                    render_path = root / render_path
                if not render_path.is_file():
                    block("PDF_PAGE_RENDER_MISSING", "第 %d 页渲染证据不存在: %s" % (pno, render))
            else:
                block("PDF_PAGE_NO_RENDER", "第 %d 页缺少渲染证据路径" % pno)

    # v14 completion obligations
    if cfg.get("mode") == "complete":
        labels = {}
        scan = scan_project(root, cfg)
        for item in scan["labels"]:
            labels[item["label"]] = item
        proof_rows = read_csv(ledger_path(root, "proofs"))
        proof_parents = {r.get("parent_object") for r in proof_rows if r.get("status") == "PASS"}
        theorem_labels = [l for l, item in labels.items()
                          if item["env"] in ("theorem", "proposition", "lemma", "corollary", "axiom", "postulate")]
        exercise_labels = [l for l, item in labels.items() if item["env"] == "exercise"]
        for label in theorem_labels + exercise_labels:
            if label not in proof_parents:
                block("PROOF_TASK_MISSING", "对象 %s 缺少 proof-completion 任务行（PASS）" % label)
        for row in proof_rows:
            if row.get("status") != "PASS":
                continue
            if str(row.get("complete", "")).lower() not in ("yes", "true", "1", "pass", "是", "完成"):
                block("PROOF_NOT_COMPLETE", "proof 任务 %s 标记未完成" % row.get("task_id"))
            for rnd in ("round1", "round2", "round3"):
                if len((row.get(rnd) or "").strip()) < 8:
                    block("PROOF_ROUND_MISSING", "proof 任务 %s 缺少 %s 的实质记录" % (row.get("task_id"), rnd))
        cond_rows = read_csv(ledger_path(root, "conditions"))
        cond_parents = {r.get("parent_object") for r in cond_rows if r.get("status") == "PASS"}
        for label in [l for l, item in labels.items()
                      if item["env"] in ("definition", "theorem", "proposition", "lemma", "corollary")]:
            if label not in cond_parents:
                block("CONDITION_ANALYSIS_MISSING", "对象 %s 缺少条件分析/动机记录" % label)
        for row in cond_rows:
            if row.get("status") == "PASS" and len((row.get("remark_location") or "").strip()) < 4:
                block("CONDITION_REMARK_MISSING", "条件 %s 未登记对应 remark 位置" % row.get("condition_id"))
        supplements = read_csv(ledger_path(root, "supplements"))
        supplement_keys = {(r.get("parent_object"), r.get("kind")) for r in supplements if r.get("status") == "PASS"}
        for mark in scan["markers"]:
            if (mark["parent"], mark["kind"]) not in supplement_keys:
                block("SUPPLEMENT_NOT_REGISTERED",
                      "SUPPLEMENT 标记 %s/%s 未登记到 supplements.csv" % (mark["parent"], mark["kind"]))
        # dependency graph acyclicity
        deps = read_csv(ledger_path(root, "dependencies"))
        edges = [(r.get("from_id"), r.get("to_id")) for r in deps if r.get("status") == "PASS"]
        graph = {}
        for a, b in edges:
            graph.setdefault(a, []).append(b)
        visiting, visited = set(), set()

        def has_cycle(node, stack):
            if node in stack:
                return True
            if node in visited:
                return False
            stack.add(node)
            for nxt in graph.get(node, []):
                if has_cycle(nxt, stack):
                    return True
            stack.discard(node)
            visited.add(node)
            return False

        if any(has_cycle(n, set()) for n in list(graph)):
            block("DEPENDENCY_CYCLE", "proof-dependencies.csv 存在循环依赖")
        for row in deps:
            if row.get("acyclic") != "PASS":
                block("DEPENDENCY_NOT_CHECKED", "依赖边 %s 未标记无环 PASS" % row.get("edge_id"))

    # seal
    seal = verify_seal(root)
    if not seal.get("ok"):
        block(seal.get("code") or "SEAL_STALE", seal.get("message") or "封存校验失败",
              problems=seal.get("problems", []))

    # Build summary must correspond to the current final PDF.
    build_summary = root / "audit" / "build-summary.txt"
    current_pdf_sha = report["pdf"].get("sha256")
    if not build_summary.exists():
        block("BUILD_NOT_RECORDED", "缺少 audit/build-summary.txt：最终 PDF 没有可复现的构建记录")
    else:
        text = read_text(build_summary)
        if len(text.strip()) < 40:
            block("BUILD_SUMMARY_INCOMPLETE", "build-summary.txt 内容过短，需记录命令/引擎/退出码/PDF 哈希")
        sha_match = re.search(r"pdf_sha256=([0-9a-fA-F]{64})", text)
        if not sha_match:
            block("BUILD_SUMMARY_NO_HASH", "build-summary.txt 未记录 pdf_sha256，无法证明 PDF 来自本次构建")
        elif current_pdf_sha and sha_match.group(1).lower() != current_pdf_sha.lower():
            block("BUILD_SUMMARY_STALE", "build-summary.txt 记录的 PDF 哈希与当前 main.pdf 不一致")
        if "exit=0" not in text:
            block("BUILD_HAS_FAILED_PASS", "build-summary.txt 没有成功退出记录；不能按稳定构建验收")

    # Template capability evidence must be current and valid.
    profile = read_json(root / "audit" / "template-profile.json", None)
    if not profile:
        block("TEMPLATE_NOT_VERIFIED", "缺少 audit/template-profile.json：尚未核实真实模板环境")
    else:
        if profile.get("missing_required"):
            block("TEMPLATE_ENV_MISSING",
                  "真实模板缺少规范要求的环境: %s" % ", ".join(profile["missing_required"]))
        if profile.get("main_tex", {}).get("hide_env_content") is True:
            block("TEMPLATE_HIDDEN", "main.tex 隐藏了证明/解答/注记，无法完成可见性验收")
        if profile.get("valid") is not True:
            warnings.append("template-profile.json 标记模板未完全通过（见 TPL findings）")

    passed = not blockers
    gate_record = {
        "schema": 1,
        "generated_at": iso_now(),
        "passed": passed,
        "mode": cfg.get("mode"),
        "seal_id": seal.get("seal_id"),
        "blocker_count": len(blockers),
        "blockers": blockers[:200],
        "warnings": warnings,
        "final_pdf_sha256": current_pdf_sha,
        "check_report_sha256": sha256_file(root / REPORT_PATH) if (root / REPORT_PATH).is_file() else None,
        "output_dir": cfg.get("output_dir") or "",
        "engine_version": ENGINE_VERSION,
    }
    write_json(root / "audit" / "gate.json", gate_record)
    if passed:
        next_actions = ["全部机械与台账门槛通过：可交付。仍需在最终答复中如实报告人工验收范围。"]
    else:
        for item in blockers[:15]:
            next_actions.append("%s: %s" % (item["code"], item["message"]))
        if len(blockers) > 15:
            next_actions.append("……另有 %d 个阻塞项，请查看本结果的 blockers。" % (len(blockers) - 15))
    return {
        "ok": True,
        "passed": passed,
        "mode": cfg.get("mode"),
        "blocker_count": len(blockers),
        "warning_count": len(warnings),
        "blockers": blockers[:200],
        "blockers_total": len(blockers),
        "warnings": warnings,
        "next_actions": next_actions,
        "check_report": rel(root, root / REPORT_PATH),
        "check_summary": report["summary"],
        "seal": seal,
        "seal_id": seal.get("seal_id"),
        "gate_file": rel(root, root / "audit" / "gate.json"),
        "output_dir": cfg.get("output_dir") or "",
        "statement": ("gate passed=true：所有机械检查与台账门槛均以当前冻结版本通过。"
                      if passed else
                      "gate passed=false：以下阻塞项未解决，禁止宣称完成。"),
    }


# ---------------------------------------------------------------------------
# project scaffolding
# ---------------------------------------------------------------------------

ELEGANT_CHAPTER = r"""\documentclass[../main.tex]{subfiles}
\graphicspath{{\subfix{../image/}}}

\begin{document}
\chapter{（章名待填）}
% 有编号标题后立即给出同类型 label：
% \label{chapter:ch01-主题}

% 按真实层级引入节文件：
% \subfile{Chapter-01/section-01.tex}

\end{document}
"""

ELEGANT_SECTION = r"""\documentclass[../../main.tex]{subfiles}
\graphicspath{{\subfix{./image/}}{\subfix{../../image/}}}

\begin{document}
\section{（节名待填）}
% \label{section:ch01-01-主题}

% 正文从这里开始。不要保留本提示行；每个原书对象按规范选择环境并登记台账。

\end{document}
"""


def latex_rel(target, start):
    """Relative path with forward slashes, suitable for LaTeX arguments."""
    try:
        value = os.path.relpath(str(target), str(start))
    except ValueError:
        return str(target).replace("\\", "/")
    return value.replace("\\", "/")


def render_elegantbook_main(template_rel, styles_rel, has_logo, has_cover):
    lines = [
        "% 由 texbook init 生成：elegantbook v4.5 主文件骨架。",
        "% Template/ 与 Styles/ 是外部只读资源，不复制进本工程；路径须按真实目录核实。",
        "\\documentclass[lang=cn,newtx,10pt,scheme=chinese,citestyle=gb7714-2015,bibstyle=gb7714-2015]{%s/elegantbook}"
        % template_rel.rstrip("/"),
        "",
        "\\title{（书名待填）}",
        "\\author{（译者待填）}",
        "\\institute{}",
        "\\date{\\today}",
        "\\version{ElegantBook-4.5}",
        "\\extrainfo{}",
        "",
    ]
    if has_logo:
        lines.append("\\logo{blank-photo.png}")
    if has_cover:
        lines.append("\\cover{cover.png}")
    if has_logo or has_cover:
        lines.append("")
    lines.extend([
        "% 证明/解答/注记的显示开关：验收时必须为 false（内容全部可见）。",
        "\\newif\\ifHideEnvContent",
        "\\HideEnvContentfalse",
        "",
        "\\usepackage{%s/mystyle-elegantbook}" % styles_rel.rstrip("/"),
        "",
        "% 跨书引用：仅在真实 aux 存在时条件加载，不要凭空添加。",
        "% \\IfFileExists{../另书/main.aux}{\\externaldocument[另书-]{../另书/main}}{}",
        "",
        "\\usepackage{subfiles}",
        "",
        "\\begin{document}",
        "\\maketitle",
        "\\frontmatter",
        "\\tableofcontents",
        "\\mainmatter",
        "",
        "% 按原书结构逐章引入（确有其层级时才建立章文件）：",
        "% \\subfile{contents/chapter-01.tex}",
        "",
        "% 原书确有参考文献时才启用（reference.bib 必须有真实条目）：",
        "% \\printbibliography[heading=bibintoc, title=\\ebibname]",
        "",
        "\\end{document}",
        "",
    ])
    return "\n".join(lines)


def copy_elegantbook_assets(root, assets_dir):
    """Copy the template's real figure assets; never fabricate missing ones."""
    if not assets_dir:
        return []
    source = Path(assets_dir) / "elegantbook" / "figure"
    copied = []
    for name in ("blank-photo.png", "cover.png", "logo-blue.png"):
        candidate = source / name
        if not candidate.is_file():
            continue
        target = Path(root) / "figure" / name
        if not target.exists():
            ensure_dir(target.parent)
            shutil.copyfile(candidate, target)
        copied.append(name)
    return copied


GLOSSARY_TEMPLATE = """# 术语表（glossary-terms.md）

> 规范要求：开始正文前先扫描全书术语并建立本表；新术语先补表再使用。
> 人名与以人名命名的术语保留拉丁字母原文（如 Lebesgue 测度、Hölder 不等式）。

| 英文/原文术语 | 中文译法 | 语境/页码 | 备注 |
|---|---|---|---|
| compact set | 紧集 |  |  |
| relatively compact | 相对紧 |  |  |

## 允许保留中文的特例（须说明理由）

| 术语 | 原因 |
|---|---|
"""

DELIVERY_TEMPLATE = """# 交付说明（DELIVERY-NOTES.md）

状态：未完成（仅在 gate passed=true 后改为“完成”，并据台账填写统计）

## 范围与结构
- 原书 PDF（路径/SHA-256）：
- 处理范围（页）：
- 章/节映射：
- 排除项（按规范 v13/v14 第 2.1 节，前言与索引）：

## 编译与检查
- 引擎/后端版本：
- 编译命令与工作目录：
- 退出码：
- check.py 结果（errors/warnings）：
- gate 结果：

## 覆盖统计（必须由台账计算，不得手填）
- 原页覆盖：__ / __
- 对象数：
- 引用出现数：
- 图数：
- 习题数 / 已给解答数：
- 证明任务数 / 三轮完成数：
- 条件条目数：
- 未关闭 issues：

## 问题处理与阻塞

## 证据索引（audit/ 下文件与哈希）
"""


def _init_project_legacy(root, source_pdf=None, mode="complete", documentclass=None, force=False):
    root = Path(root).resolve()
    root.mkdir(parents=True, exist_ok=True)
    cfg_file = config_path(root)
    if cfg_file.exists() and not force:
        fail("ALREADY_INITIALIZED",
             "工程已存在 %s；如需重置请显式 force=true（会覆盖台账，谨慎）。" % CONFIG_NAME)
    for sub in ("contents", "figure", "image", "audit", "audit/source", "audit/source/pages",
                "audit/evidence", "contents/Chapter-01"):
        ensure_dir(root / sub)
    for sub in ("contents/.gitkeep", "figure/.gitkeep", "image/.gitkeep"):
        p = root / sub
        if not p.exists():
            write_text(p, "")
    cfg = dict(DEFAULT_CONFIG)
    cfg["mode"] = "faithful" if mode == "faithful" else "complete"
    if source_pdf:
        src = Path(source_pdf)
        if not src.is_absolute():
            src = (Path.cwd() / src).resolve()
        if not src.is_file():
            fail("SOURCE_PDF_MISSING", "指定的原书 PDF 不存在: %s" % src)
        try:
            src.relative_to(root)
            cfg["source_pdf"] = rel(root, src)
        except ValueError:
            cfg["source_pdf"] = str(src)
    save_config(root, cfg)

    engine_self = Path(__file__).resolve()
    target_check = root / "check.py"
    if engine_self != target_check.resolve():
        shutil.copyfile(engine_self, target_check)

    main_path = root / "main.tex"
    if not main_path.exists() or force:
        if documentclass:
            write_text(main_path, documentclass.rstrip() + "\n\\begin{document}\n\\end{document}\n")
        else:
            write_text(main_path,
                       "\\documentclass[UTF8]{ctexbook}\n\\begin{document}\n\\end{document}\n")
    if not (root / "reference.bib").exists():
        write_text(root / "reference.bib", "% 文献条目必须来自原书书目/原页，禁止凭记忆补全。\n")
    if not (root / "glossary-terms.md").exists():
        write_text(root / "glossary-terms.md", GLOSSARY_TEMPLATE)
    if not (root / "DELIVERY-NOTES.md").exists():
        write_text(root / "DELIVERY-NOTES.md", DELIVERY_TEMPLATE)
    if not (root / "audit" / "build-summary.txt").exists():
        write_text(root / "audit" / "build-summary.txt",
                   "# 构建记录\n\n请记录每轮真实命令、工作目录、引擎版本与退出码。\n")
    if not (root / "audit" / "README.md").exists():
        write_text(root / "audit" / "README.md", AUDIT_README)

    for kind in LEDGERS:
        ensure_ledger(root, kind)
    seed_requirements(root, cfg["mode"])

    index_info = None
    if source_pdf:
        try:
            index_info = build_source_index(root, force=True)
        except EngineError as exc:
            index_info = {"error": exc.message, "code": exc.code}

    return {
        "ok": True,
        "root": str(root),
        "mode": cfg["mode"],
        "check_py": str(target_check),
        "ledgers": sorted(LEDGERS.keys()),
        "requirements": len(REQUIREMENT_SEED),
        "source_index": None if not index_info else {
            "pages": index_info.get("pdf", {}).get("pages"),
            "sha256": index_info.get("pdf", {}).get("sha256"),
            "error": index_info.get("error"),
            "warnings": index_info.get("warnings", []),
        },
        "next_actions": [
            "按模板核实 main.tex 的 documentclass/usepackage 真实路径（若使用 Template/Styles）。",
            "运行 source index（若尚未建立）并逐页登记 source-coverage.csv。",
            "每写一段译文前，先用 source page/search 核对原页，再 audit record 登记引文。",
        ],
    }


def init_project(root, source_pdf=None, mode="complete", documentclass=None, force=False,
                 template_profile="elegantbook", template_dir=None, styles_dir=None,
                 output_dir=None, assets_dir=None):
    """Create a book project with the real elegantbook template wiring."""
    root = Path(root).expanduser().resolve()
    root.mkdir(parents=True, exist_ok=True)
    cfg_file = config_path(root)
    if cfg_file.exists() and not force:
        fail("ALREADY_INITIALIZED",
             "工程已存在 %s；如需重置请显式 force=true（会覆盖台账，谨慎）。" % CONFIG_NAME)
    for sub in ("contents", "figure", "image", "audit", "audit/source", "audit/source/pages",
                "audit/evidence", "contents/Chapter-01"):
        ensure_dir(root / sub)
    for sub in ("contents/.gitkeep", "figure/.gitkeep", "image/.gitkeep"):
        p = root / sub
        if not p.exists():
            write_text(p, "")

    cfg = dict(DEFAULT_CONFIG)
    cfg["mode"] = "faithful" if mode == "faithful" else "complete"
    profile = template_profile or "elegantbook"
    cfg["template_profile"] = profile

    tdir = Path(template_dir).expanduser().resolve() if template_dir else None
    sdir = Path(styles_dir).expanduser().resolve() if styles_dir else None
    if profile == "elegantbook":
        if tdir is None:
            tdir = (root.parent.parent / "Template").resolve()
        if sdir is None:
            sdir = (root.parent.parent / "Styles").resolve()
        cfg["template_dir"] = str(tdir)
        cfg["styles_dir"] = str(sdir)
    else:
        cfg["template_dir"] = str(tdir) if tdir else ""
        cfg["styles_dir"] = str(sdir) if sdir else ""

    if output_dir:
        cfg["output_dir"] = str(Path(output_dir).expanduser())

    if source_pdf:
        src = Path(source_pdf).expanduser()
        if not src.is_absolute():
            src = (Path.cwd() / src).resolve()
        else:
            src = src.resolve()
        if not src.is_file():
            fail("SOURCE_PDF_MISSING", "指定的原书 PDF 不存在: %s" % src)
        try:
            src.relative_to(root)
            cfg["source_pdf"] = rel(root, src)
        except ValueError:
            cfg["source_pdf"] = str(src)
    save_config(root, cfg)

    engine_self = Path(__file__).resolve()
    target_check = root / "check.py"
    if engine_self != target_check.resolve():
        shutil.copyfile(engine_self, target_check)

    copied_assets = copy_elegantbook_assets(root, assets_dir)
    has_logo = (root / "figure" / "blank-photo.png").is_file()
    has_cover = (root / "figure" / "cover.png").is_file()

    main_path = root / "main.tex"
    if not main_path.exists() or force:
        if profile == "elegantbook" and tdir is not None and sdir is not None:
            write_text(main_path, render_elegantbook_main(
                latex_rel(tdir, root), latex_rel(sdir, root), has_logo, has_cover))
        elif documentclass:
            write_text(main_path, documentclass.rstrip() + "\n\\begin{document}\n\\end{document}\n")
        else:
            write_text(main_path,
                       "\\documentclass[UTF8]{ctexbook}\n\\begin{document}\n\\end{document}\n")
    if profile == "elegantbook":
        chapter_path = root / "contents" / "chapter-01.tex"
        section_path = root / "contents" / "Chapter-01" / "section-01.tex"
        if not chapter_path.exists():
            write_text(chapter_path, ELEGANT_CHAPTER)
        if not section_path.exists():
            write_text(section_path, ELEGANT_SECTION)

    if not (root / "reference.bib").exists():
        write_text(root / "reference.bib", "% 文献条目必须来自原书书目/原页，禁止凭记忆补全。\n")
    if not (root / "glossary-terms.md").exists():
        write_text(root / "glossary-terms.md", GLOSSARY_TEMPLATE)
    if not (root / "DELIVERY-NOTES.md").exists():
        write_text(root / "DELIVERY-NOTES.md", DELIVERY_TEMPLATE)
    if not (root / "audit" / "build-summary.txt").exists():
        write_text(root / "audit" / "build-summary.txt",
                   "# 构建记录\n\n请记录每轮真实命令、工作目录、引擎版本与退出码。\n")
    if not (root / "audit" / "README.md").exists():
        write_text(root / "audit" / "README.md", AUDIT_README)

    for kind in LEDGERS:
        ensure_ledger(root, kind)
    seed_requirements(root, cfg["mode"])

    index_info = None
    if source_pdf:
        try:
            index_info = build_source_index(root, force=True)
        except EngineError as exc:
            index_info = {"error": exc.message, "code": exc.code}

    missing_template = []
    if profile == "elegantbook":
        if tdir is None or not (tdir / "elegantbook.cls").is_file():
            missing_template.append(str(tdir / "elegantbook.cls") if tdir else "Template/elegantbook.cls")
        if sdir is None or not (sdir / "mystyle-elegantbook.sty").is_file():
            missing_template.append(str(sdir / "mystyle-elegantbook.sty") if sdir else "Styles/mystyle-elegantbook.sty")

    next_actions = [
        "先运行 texbook_check(action=template) 读取真实模板环境/计数器；缺失路径会阻塞。",
        "按原书结构建立 contents/chapter-XX.tex 与 Chapter-XX/section-YY.tex，并由 main.tex 引入。",
        "逐页登记 source-coverage.csv；每段译文先用 source page/search 核对原页，再 audit record。",
    ]
    if missing_template:
        next_actions.insert(0, "模板路径不存在，需先修正 template_dir/styles_dir：%s" % "; ".join(missing_template))

    return {
        "ok": True,
        "root": str(root),
        "mode": cfg["mode"],
        "template_profile": profile,
        "template_dir": cfg.get("template_dir"),
        "styles_dir": cfg.get("styles_dir"),
        "output_dir": cfg.get("output_dir") or None,
        "figure_assets": copied_assets,
        "check_py": str(target_check),
        "ledgers": sorted(LEDGERS.keys()),
        "requirements": len(REQUIREMENT_SEED),
        "missing_template": missing_template,
        "source_index": None if not index_info else {
            "pages": index_info.get("pdf", {}).get("pages"),
            "sha256": index_info.get("pdf", {}).get("sha256"),
            "error": index_info.get("error"),
            "warnings": index_info.get("warnings", []),
        },
        "next_actions": next_actions,
    }


AUDIT_README = """# audit 目录说明

本目录是验收证据，不是草稿区。所有台账均为 CSV（UTF-8 with BOM，Excel 可直接打开）。

| 文件 | 用途 |
|---|---|
| requirements.csv | 要求矩阵：每条规范要求的方法、通过标准、证据与状态 |
| source-coverage.csv | 原书每个物理页 → 内容对象 → 源码 → 最终 PDF 页 |
| objects.csv | 原书对象表（object_id/页/类型/摘录/label） |
| semantic-structure.csv | 原段 → 语义类别 → 目标环境的可追溯映射 |
| xrefs.csv | 每次交叉引用出现的来源、目标、命令、显示与落点证据 |
| figures.csv | 图片来源、bbox、DPI、PNG 哈希、视觉核对 |
| pdf-pages.csv | 最终 PDF 逐页渲染与目视结论 |
| issues.csv | 疑点/冲突/阻塞 |
| proof-completion.csv | 证明与习题解答任务及三轮复核 |
| condition-analysis.csv | 逐条件动机、作用、必要性 |
| supplements.csv | 重构新增内容的身份与依据 |
| proof-dependencies.csv | 证明依赖边与无环检查 |
| hardcoded-refs.csv | 手写编号候选的逐条分类 |
| waivers.csv | 带理由的规则豁免 |
| check-report.json | 最近一次 check 的机器可读报告 |
| seal.json | 冻结的 manifest/输入哈希 |

写入方式：优先用 `check.py audit record`（会校验字段、回验引文、拒绝伪造），
不要手工编辑 CSV；确需人工修正时，必须保留审计轨迹。
"""


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def _parse_kv(values):
    out = {}
    for item in values or []:
        if "=" not in item:
            fail("BAD_FILTER", "过滤条件必须是 k=v: %r" % item)
        key, value = item.split("=", 1)
        out[key.strip()] = value.strip()
    return out


def build_parser():
    parser = argparse.ArgumentParser(prog="check.py", description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--version", action="version", version="pdfbook-engine " + ENGINE_VERSION)
    sub = parser.add_subparsers(dest="command")

    p = sub.add_parser("init", help="初始化书籍工程")
    p.add_argument("--root", required=True)
    p.add_argument("--source", default=None)
    p.add_argument("--mode", default="complete", choices=["complete", "faithful"])
    p.add_argument("--documentclass", default=None)
    p.add_argument("--template-profile", default="elegantbook")
    p.add_argument("--template-dir", default=None)
    p.add_argument("--styles-dir", default=None)
    p.add_argument("--output-dir", default=None)
    p.add_argument("--assets-dir", default=None)
    p.add_argument("--force", action="store_true")

    p = sub.add_parser("status", help="工程概览")
    p.add_argument("--root", required=True)

    p = sub.add_parser("source", help="原书 PDF 访问")
    ssub = p.add_subparsers(dest="source_command")
    q = ssub.add_parser("index"); q.add_argument("--root", required=True); q.add_argument("--force", action="store_true")
    q = ssub.add_parser("page"); q.add_argument("--root", required=True); q.add_argument("--page", type=int, required=True)
    q = ssub.add_parser("search"); q.add_argument("--root", required=True); q.add_argument("--query", required=True)
    q.add_argument("--max", type=int, default=30); q.add_argument("--context", type=int, default=70)
    q = ssub.add_parser("render"); q.add_argument("--root", required=True); q.add_argument("--page", type=int, required=True)
    q.add_argument("--dpi", type=int, default=None); q.add_argument("--out", default=None)
    q = ssub.add_parser("crop"); q.add_argument("--root", required=True); q.add_argument("--page", type=int, required=True)
    q.add_argument("--bbox", required=True); q.add_argument("--dpi", type=int, default=None); q.add_argument("--out", default=None)

    p = sub.add_parser("links", help="解析最终 PDF 链接目的地")
    p.add_argument("--root", required=True)

    p = sub.add_parser("pdf", help="最终 PDF 逐页证据")
    psub = p.add_subparsers(dest="pdf_command")
    q = psub.add_parser("render"); q.add_argument("--root", required=True)
    q.add_argument("--page", type=int, required=True); q.add_argument("--dpi", type=int, default=None)
    q.add_argument("--out", default=None)
    q = psub.add_parser("info"); q.add_argument("--root", required=True)

    p = sub.add_parser("audit", help="审计台账")
    asub = p.add_subparsers(dest="audit_command")
    q = asub.add_parser("record")
    q.add_argument("--root", required=True); q.add_argument("--kind", required=True)
    q.add_argument("--row", default=None, help="单行 JSON")
    q.add_argument("--rows", default=None, help="多行 JSON 数组或 @文件")
    q.add_argument("--replace", action="store_true")
    q = asub.add_parser("query")
    q.add_argument("--root", required=True); q.add_argument("--kind", required=True)
    q.add_argument("--filter", action="append", default=[]); q.add_argument("--status", action="append", default=[])
    q.add_argument("--limit", type=int, default=200)
    q = asub.add_parser("verify")
    q.add_argument("--root", required=True); q.add_argument("--quote", required=True); q.add_argument("--page", type=int, default=None)
    q = asub.add_parser("waive")
    q.add_argument("--root", required=True); q.add_argument("--rule", required=True)
    q.add_argument("--file", default=""); q.add_argument("--line", default=""); q.add_argument("--reason", required=True)

    p = sub.add_parser("check", help="完整机械检查")
    p.add_argument("--root", required=True); p.add_argument("--strict", action="store_true")

    p = sub.add_parser("seal", help="冻结构建输入哈希")
    p.add_argument("--root", required=True)

    p = sub.add_parser("gate", help="完成门槛")
    p.add_argument("--root", required=True)

    p = sub.add_parser("template", help="读取真实模板环境/计数器")
    p.add_argument("--root", required=True)

    p = sub.add_parser("build", help="实际运行 XeLaTeX/Biber 并记录构建")
    p.add_argument("--root", required=True)
    p.add_argument("--clean", action="store_true")
    p.add_argument("--passes", type=int, default=None)

    p = sub.add_parser("export", help="把已通过 gate 的 PDF 导出到用户选择的文件夹")
    p.add_argument("--root", required=True)
    p.add_argument("--dest", default=None)
    p.add_argument("--name", default=None)
    p.add_argument("--overwrite", action="store_true")

    return parser


def parse_bbox(value):
    try:
        parts = [float(x) for x in re.split(r"[, ]+", value.strip()) if x]
    except ValueError:
        fail("BAD_BBOX", "bbox 必须是 4 个数字: x0,y0,x1,y1")
    if len(parts) != 4:
        fail("BAD_BBOX", "bbox 必须是 4 个数字: x0,y0,x1,y1")
    return parts


def dispatch(args):
    root = Path(args.root).expanduser().resolve() if getattr(args, "root", None) else None
    if args.command == "init":
        return init_project(
            root, args.source, args.mode, args.documentclass, args.force,
            template_profile=args.template_profile,
            template_dir=args.template_dir,
            styles_dir=args.styles_dir,
            output_dir=args.output_dir,
            assets_dir=args.assets_dir,
        )
    if root is None:
        fail("ROOT_REQUIRED", "必须提供 --root")
    if args.command == "status":
        return project_status(root)
    if args.command == "source":
        if args.source_command == "index":
            index = build_source_index(root, force=args.force)
            return {"ok": True, "pdf": index["pdf"], "pages": len(index["pages"]),
                    "text_pages": sum(1 for p in index["pages"] if p["has_text"]),
                    "warnings": index.get("warnings", []),
                    "index": rel(root, index_path(root))}
        if args.source_command == "page":
            index = load_index(root)
            check_index_fresh(root, index)
            text = page_text(root, index, args.page)
            rec = index["pages"][args.page - 1]
            return {"ok": True, "page": args.page, "text": text,
                    "text_sha256": rec["text_sha256"], "has_text": rec["has_text"],
                    "size_pt": rec["size_pt"], "rotation": rec["rotation"],
                    "printed_guess": guess_printed_page(text),
                    "note": "这是原页文本层；公式/扫描页仍须渲染图像核对。"}
        if args.source_command == "search":
            return page_search(root, args.query, args.max, args.context)
        if args.source_command == "render":
            return render_page(root, args.page, args.dpi, args.out)
        if args.source_command == "crop":
            return crop_figure(root, args.page, parse_bbox(args.bbox), args.dpi, args.out)
        fail("BAD_SOURCE_COMMAND", "未知 source 子命令")
    if args.command == "links":
        return analyze_links(root)
    if args.command == "pdf":
        if args.pdf_command == "render":
            return render_final_page(root, args.page, args.dpi, args.out)
        if args.pdf_command == "info":
            info = final_pdf_report(root, load_config(root))
            return {"ok": True, **info}
        fail("BAD_PDF_COMMAND", "未知 pdf 子命令")
    if args.command == "audit":
        if args.audit_command == "record":
            rows = None
            raw = args.rows
            if raw:
                if raw.startswith("@"):
                    raw = read_text(Path(raw[1:]))
                try:
                    rows = json.loads(raw)
                except json.JSONDecodeError as exc:
                    fail("BAD_JSON", "record 的 JSON 无法解析: %s" % exc)
                if isinstance(rows, dict):
                    rows = [rows]
            elif args.row:
                try:
                    rows = [json.loads(args.row)]
                except json.JSONDecodeError as exc:
                    fail("BAD_JSON", "record 的 JSON 无法解析: %s" % exc)
            if rows is None:
                fail("NO_ROWS", "必须提供 --row 或 --rows")
            return record_rows(root, args.kind, rows, args.replace)
        if args.audit_command == "query":
            return query_rows(root, args.kind, _parse_kv(args.filter), args.limit, args.status)
        if args.audit_command == "verify":
            return verify_quote(root, args.quote, args.page)
        if args.audit_command == "waive":
            return waive_finding(root, args.rule, args.file, args.line, args.reason)
        fail("BAD_AUDIT_COMMAND", "未知 audit 子命令")
    if args.command == "check":
        report = run_check(root, write_report=True, strict=args.strict)
        return {
            "ok": True,
            "summary": report["summary"],
            "by_rule": report["by_rule"],
            "findings": report["findings"][:80],
            "findings_total": len(report["findings"]),
            "stats": report["stats"],
            "report": rel(root, root / REPORT_PATH),
            "hardcoded": report["hardcoded"][:40],
            "manual_required": report["manual_required"],
        }
    if args.command == "seal":
        return seal_project(root)
    if args.command == "gate":
        return run_gate(root)
    if args.command == "template":
        cfg = load_config(root)
        findings = []
        check_template_paths(root, cfg, findings)
        profile = template_profile(root, cfg, findings, write=True)
        return {"ok": True, "profile": profile, "findings": findings,
                "profile_path": rel(root, root / "audit" / "template-profile.json")}
    if args.command == "build":
        return build_project(root, args.clean, args.passes)
    if args.command == "export":
        return export_pdf(root, args.dest, args.name, args.overwrite)
    fail("BAD_COMMAND", "未知命令")


def guess_printed_page(text):
    lines = [l.strip() for l in text.splitlines() if l.strip()]
    candidates = []
    for line in lines[:3] + lines[-3:]:
        if re.fullmatch(r"[-–—]?\s*\d{1,4}\s*[-–—]?", line):
            candidates.append(line.strip("-–— "))
    return candidates[0] if candidates else None


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8")
        except Exception:
            pass
    parser = build_parser()
    args = parser.parse_args(argv)
    if not args.command:
        parser.print_help()
        return 2
    try:
        result = dispatch(args)
        print(json.dumps(result, ensure_ascii=False, indent=2))
        if args.command == "check" and result.get("summary", {}).get("errors", 0) > 0:
            return 1
        if args.command == "gate" and not result.get("passed"):
            return 1
        return 0
    except EngineError as exc:
        print(json.dumps({
            "ok": False, "code": exc.code, "error": exc.message, "details": exc.details,
        }, ensure_ascii=False, indent=2))
        return 2
    except BrokenPipeError:
        return 0
    except Exception as exc:  # never swallow: report as a hard failure, not a guess
        detail = {}
        if os.environ.get("PDFBOOK_DEBUG"):
            import traceback
            detail["traceback"] = traceback.format_exc().splitlines()[-8:]
        print(json.dumps({
            "ok": False, "code": "ENGINE_CRASH",
            "error": "%s: %s" % (type(exc).__name__, exc),
            "details": detail,
        }, ensure_ascii=False, indent=2))
        return 3


if __name__ == "__main__":
    sys.exit(main())



