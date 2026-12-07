#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""leannote.py — deterministic engine for the Lean–LaTeX note sync plugin.

Design rules
------------
* One invocation prints exactly ONE JSON object to stdout.
* Diagnostics go to stderr; never mix prose into stdout.
* Only the Python 3 standard library is used.
* Nothing is guessed: every environment, label, declaration, docstring and
  build result is read from the real files or produced by a real process.

Commands (the JS tools map their actions onto these):
    scan   --note PATH [--root DIR] [--action scan|labels]
    ledger --action init|record|query|verify|status --root DIR --module NAME ...
    check  --action sorry|build|axioms|gate|status --root DIR ...
    sync   --action steps|latex|diff --root DIR --file PATH ...
"""

from __future__ import annotations

import argparse
import bisect
import hashlib
import json
import os
import re
import shlex
import subprocess
import sys
import time
import traceback
from collections import Counter
from datetime import datetime
from pathlib import Path

VERSION = "0.1.0"

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Environments that carry mathematical statements.  `proof` is handled
# separately because it is attached to the preceding statement.
STATEMENT_ENVS = {
    "definition", "theorem", "proposition", "lemma", "corollary",
    "remark", "example", "examples", "axiom", "postulate",
    "claim", "conjecture", "note", "assumption", "conclusion",
    "property", "exercise", "problem",
}
PROOF_ENVS = {"proof"}
MATH_ENVS = STATEMENT_ENVS | PROOF_ENVS

LEAN_DECL_KINDS = ("theorem", "lemma", "def", "inductive", "structure")

ENV_TOKEN_RE = re.compile(r"\\(begin|end)\s*\{([A-Za-z@*]+)\}")
LABEL_RE = re.compile(r"\\label\s*\{([^{}]*)\}")
DOCSTRING_RE = re.compile(r"/--(.*?)-/", re.S)
DECL_RE = re.compile(
    r"^(?P<indent>[ \t]*)"
    r"(?P<attrs>(?:@\[[^\]]*\]\s*)*)"
    r"(?P<mods>(?:(?:private|protected|noncomputable|partial|unsafe|opaque)\s+)*)"
    r"(?P<kind>theorem|lemma|def|inductive|structure)"
    r"\s+(?P<name>[^\s:={(\[]+)"
)
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][\w.]*)\s*$")
SECTION_RE = re.compile(r"^\s*section(?:\s+[A-Za-z_][\w.]*)?\s*$")
END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_][\w.]*))?\s*$")
HAVE_RE = re.compile(r"^(?P<indent>[ \t]*)have\s+(?P<name>[^\s:=({\[]+)\s*(?=[:=(])")
LATEX_RANGE_RES = (
    re.compile(r"LaTeX\s*[:：]?\s*(?:第)?\s*(\d+)\s*(?:--|–|—|-|~|至|到)\s*(\d+)\s*行"),
    re.compile(r"LaTeX\s*lines?\s*(\d+)\s*[-–—]\s*(\d+)", re.I),
    re.compile(r"LaTeX\s*第?\s*(\d+)\s*行"),
)


# ---------------------------------------------------------------------------
# JSON / errors / small helpers
# ---------------------------------------------------------------------------

def emit(obj):
    """Write the single JSON object expected by the JS wrapper."""
    sys.stdout.write(json.dumps(obj, ensure_ascii=False, separators=(",", ":")) + "\n")
    sys.stdout.flush()


def fail(code, message, details=None, exit_code=2):
    emit({"ok": False, "code": code, "error": message, "details": details or {}})
    raise SystemExit(exit_code)


def now_iso():
    return datetime.now().astimezone().isoformat(timespec="seconds")


def sha256_text(text):
    return hashlib.sha256(text.encode("utf-8", "replace")).hexdigest()


def sha256_file(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def line_starts(text):
    starts = [0]
    for index, char in enumerate(text):
        if char == "\n":
            starts.append(index + 1)
    return starts


def line_of(starts, position):
    return bisect.bisect_right(starts, position)


def count_lines(text):
    if text == "":
        return 0
    return text.count("\n") + (0 if text.endswith("\n") else 1)


def text_tail(text, max_lines=80, max_chars=14000):
    value = str(text or "")
    lines = value.splitlines()
    if len(lines) > max_lines:
        head = len(lines) - max_lines
        lines = [f"...（前 {head} 行已省略）"] + lines[-max_lines:]
    joined = "\n".join(lines)
    if len(joined) > max_chars:
        joined = joined[-max_chars:]
    return joined


def to_posix(value):
    return str(value).replace("\\", "/")


def relative_display(root, path):
    try:
        return to_posix(Path(path).resolve().relative_to(Path(root).resolve()))
    except (ValueError, OSError):
        return to_posix(path)


# ---------------------------------------------------------------------------
# Root / file resolution
# ---------------------------------------------------------------------------

def require_root(value):
    if not value:
        fail("ROOT_REQUIRED", "该操作需要 root（Lean 工程根目录）。")
    path = Path(value).expanduser()
    if not path.is_absolute():
        path = Path.cwd() / path
    try:
        path = path.resolve()
    except OSError as error:
        fail("ROOT_NOT_FOUND", f"无法解析 root: {value}（{error}）")
    if not path.is_dir():
        fail("ROOT_NOT_FOUND", f"root 不是已存在的目录: {path}")
    return path


def resolve_path(root, value, *, must_exist=True, kind="file"):
    path = Path(value).expanduser()
    if not path.is_absolute():
        path = (Path(root) if root else Path.cwd()) / path
    try:
        path = path.resolve()
    except OSError as error:
        fail("PATH_INVALID", f"无法解析路径: {value}（{error}）")
    if must_exist:
        ok = path.is_file() if kind == "file" else path.is_dir()
        if not ok:
            fail("FILE_NOT_FOUND" if kind == "file" else "DIR_NOT_FOUND",
                 f"{'文件' if kind == 'file' else '目录'}不存在: {path}")
    return path


def require_under_root(root, path, what="文件"):
    try:
        resolved = Path(path).resolve()
        resolved.relative_to(Path(root).resolve())
    except (ValueError, OSError):
        fail("PATH_OUTSIDE_ROOT", f"{what}必须位于 Lean 工程根内: {path}")
    return resolved


def validate_module(value):
    if not value or not re.fullmatch(r"[A-Za-z0-9_.-]+", value):
        fail("BAD_MODULE", f"module 名称非法: {value!r}（只允许字母、数字、下划线、点和连字符）")
    return value


# ---------------------------------------------------------------------------
# LaTeX parsing
# ---------------------------------------------------------------------------

def strip_latex_comments(text):
    """Blank out % comments while preserving every character offset and newline."""
    lines = text.splitlines(keepends=True)
    output = []
    in_verbatim = False
    for line in lines:
        if in_verbatim:
            if re.search(r"\\end\s*\{verbatim\}", line):
                in_verbatim = False
            output.append(line)
            continue
        if re.search(r"\\begin\s*\{verbatim\}", line):
            in_verbatim = True
            output.append(line)
            continue
        chars = []
        index = 0
        while index < len(line):
            char = line[index]
            if char == "\\" and index + 1 < len(line):
                chars.append(line[index:index + 2])
                index += 2
                continue
            if char == "%":
                rest = line[index:]
                newline = "\n" if rest.endswith("\n") else ""
                content = rest[:-1] if newline else rest
                chars.append(" " * len(content))
                if newline:
                    chars.append("\n")
                break
            chars.append(char)
            index += 1
        output.append("".join(chars))
    return "".join(output)


def _statement_body(text, start, end):
    return text[start:end].strip()


def parse_note(note_path):
    try:
        text = Path(note_path).read_text(encoding="utf-8")
    except UnicodeDecodeError:
        text = Path(note_path).read_text(encoding="utf-8", errors="replace")
    except OSError as error:
        fail("NOTE_READ_FAILED", f"无法读取笔记: {note_path}（{error}）")

    cleaned = strip_latex_comments(text)
    starts = line_starts(cleaned)
    frames = []
    nodes = []
    problems = []

    for match in ENV_TOKEN_RE.finditer(cleaned):
        kind, name = match.group(1), match.group(2)
        line = line_of(starts, match.start())
        if kind == "begin":
            frames.append({
                "env": name,
                "begin_pos": match.start(),
                "body_start": match.end(),
                "begin_line": line,
                "depth": len(frames),
                "end_pos": None,
                "end_line": None,
                "end_token_end": None,
            })
            continue

        index = len(frames) - 1
        while index >= 0 and frames[index]["env"] != name:
            index -= 1
        if index < 0:
            problems.append({
                "code": "UNMATCHED_END",
                "environment": name,
                "line": line,
                "message": f"第 {line} 行有 \\end{{{name}}}，但栈中没有对应的 \\begin{{{name}}}。",
            })
            continue
        for orphan in frames[index + 1:]:
            problems.append({
                "code": "UNCLOSED_ENV",
                "environment": orphan["env"],
                "line": orphan["begin_line"],
                "message": f"第 {orphan['begin_line']} 行的 \\begin{{{orphan['env']}}} 在遇到 \\end{{{name}}} 前没有闭合。",
            })
        frame = frames[index]
        frame["end_pos"] = match.start()
        frame["end_line"] = line
        frame["end_token_end"] = match.end()
        del frames[index:]
        if frame["env"] in MATH_ENVS:
            nodes.append(frame)

    for orphan in frames:
        problems.append({
            "code": "UNCLOSED_ENV",
            "environment": orphan["env"],
            "line": orphan["begin_line"],
            "message": f"第 {orphan['begin_line']} 行的 \\begin{{{orphan['env']}}} 直到文件结尾都没有闭合。",
        })


    nodes = [node for node in nodes if node.get("end_pos") is not None]
    nodes.sort(key=lambda node: node["begin_pos"])

    for node in nodes:
        raw = text[node["begin_pos"]:node["end_token_end"]]
        body_start = node["body_start"] - node["begin_pos"]
        body_end = node["end_pos"] - node["begin_pos"]
        body = raw[body_start:body_end]
        node["type"] = node["env"]
        node["base_type"] = node["env"].rstrip("*")
        node["statement"] = _statement_body(body, 0, len(body))
        node["has_proof"] = False
        node["proof_begin_line"] = None
        node["proof_end_line"] = None
        node["attached_proof"] = None
        node["raw_length"] = len(raw)

    statements = [node for node in nodes if node["env"] in STATEMENT_ENVS]
    proofs = [node for node in nodes if node["env"] in PROOF_ENVS]

    # Labels that occur inside a nested math environment belong to that inner
    # environment, not to the outer one.  Without this filter an outer theorem
    # would inherit the label of an inner definition* and then look duplicate.
    for node in statements:
        nested = [
            other for other in nodes
            if other is not node
            and node["begin_pos"] < other["begin_pos"]
            and other["end_pos"] is not None
            and other["end_pos"] <= node["end_pos"]
            and other["env"] in MATH_ENVS
        ]
        labels = []
        for match in LABEL_RE.finditer(cleaned[node["body_start"]:node["end_pos"]]):
            position = node["body_start"] + match.start()
            if any(other["begin_pos"] <= position <= other["end_token_end"] for other in nested):
                continue
            labels.append(match.group(1).strip())
        node["labels"] = labels
        node["label"] = labels[0] if labels else ""
        node["has_proof"] = False
        node["proof_begin_line"] = None
        node["proof_end_line"] = None
        node["attached_proof"] = None

    def attach(statement, proof):
        if statement["has_proof"]:
            return
        statement["has_proof"] = True
        statement["proof_begin_line"] = proof["begin_line"]
        statement["proof_end_line"] = proof["end_line"]
        statement["attached_proof"] = {
            "begin_line": proof["begin_line"],
            "end_line": proof["end_line"],
        }
        proof["attached"] = True
        proof["attached_to"] = statement["label"] or f"{statement['type']}@{statement['begin_line']}"
        proof["attached_to_line"] = statement["begin_line"]

    # 1) immediate sibling: statement followed only by whitespace/comments, then proof
    for index, proof in enumerate(nodes):
        if proof["env"] not in PROOF_ENVS:
            continue
        proof["attached"] = False
        proof["attached_to"] = None
        proof["attached_to_line"] = None
        for previous in reversed(nodes[:index]):
            if previous["depth"] != proof["depth"]:
                continue
            if previous["end_pos"] is None or previous["end_pos"] > proof["begin_pos"]:
                continue
            if previous["env"] not in STATEMENT_ENVS:
                break
            gap = cleaned[previous["end_token_end"]:proof["begin_pos"]]
            if gap.strip() == "":
                attach(previous, proof)
            break

    # 2) nested proof inside a statement (depth + 1)
    for proof in proofs:
        if proof["attached"]:
            continue
        containers = [
            statement for statement in statements
            if statement["begin_pos"] < proof["begin_pos"]
            and proof["end_pos"] <= statement["end_pos"]
        ]
        if containers:
            attach(max(containers, key=lambda item: item["begin_pos"]), proof)

    for proof in proofs:
        proof.setdefault("attached", False)
        proof.setdefault("attached_to", None)

    label_map = {}
    for node in statements:
        for label in node["labels"]:
            label_map.setdefault(label, []).append(node)

    duplicates = [
        {"label": label, "lines": [entry["begin_line"] for entry in entries]}
        for label, entries in label_map.items() if len(entries) > 1
    ]
    duplicates.sort(key=lambda item: item["lines"][0])

    unlabeled = [
        {
            "type": node["type"],
            "begin_line": node["begin_line"],
            "end_line": node["end_line"],
            "depth": node["depth"],
        }
        for node in statements if not node["labels"]
    ]

    by_type = Counter(node["base_type"] for node in statements)
    counts = {
        "environments": len(statements),
        "proofs": len(proofs),
        "proofs_attached": sum(1 for proof in proofs if proof["attached"]),
        "proofs_orphan": sum(1 for proof in proofs if not proof["attached"]),
        "labeled": sum(1 for node in statements if node["labels"]),
        "unlabeled": len(unlabeled),
        "duplicate_labels": len(duplicates),
        "mismatches": len(problems),
        "by_type": dict(sorted(by_type.items())),
    }

    environments = []
    for node in statements:
        environments.append({
            "type": node["type"],
            "base_type": node["base_type"],
            "label": node["label"],
            "labels": node["labels"],
            "begin_line": node["begin_line"],
            "end_line": node["end_line"],
            "line_start": node["begin_line"],
            "line_end": node["end_line"],
            "depth": node["depth"],
            "statement": node["statement"],
            "has_proof": node["has_proof"],
            "proof_begin_line": node["proof_begin_line"],
            "proof_end_line": node["proof_end_line"],
        })

    proof_list = []
    for proof in proofs:
        proof_list.append({
            "begin_line": proof["begin_line"],
            "end_line": proof["end_line"],
            "depth": proof["depth"],
            "attached": proof["attached"],
            "attached_to": proof["attached_to"],
            "attached_to_line": proof["attached_to_line"],
        })

    return {
        "note": to_posix(Path(note_path).resolve()),
        "note_sha256": sha256_text(text),
        "lines": count_lines(text),
        "counts": counts,
        "environments": environments,
        "proofs": proof_list,
        "unlabeled": unlabeled,
        "duplicates": duplicates,
        "mismatches": problems,
        "warnings": [],
    }


def list_labels(note_path):
    text = Path(note_path).read_text(encoding="utf-8")
    cleaned = strip_latex_comments(text)
    starts = line_starts(cleaned)
    parsed = parse_note(note_path)
    statements = parsed["environments"]
    # Reconstruct positions to identify the innermost statement environment.
    # parse_note does not expose positions, so match by line ranges instead.
    labels = []
    for match in LABEL_RE.finditer(cleaned):
        position = match.start()
        line = line_of(starts, position)
        owner = None
        for environment in statements:
            if environment["begin_line"] <= line <= environment["end_line"]:
                if owner is None or environment["begin_line"] >= owner["begin_line"]:
                    owner = environment
        labels.append({
            "label": match.group(1).strip(),
            "line": line,
            "environment_type": owner["type"] if owner else None,
            "environment_begin_line": owner["begin_line"] if owner else None,
        })

    occurrences = {}
    for entry in labels:
        occurrences.setdefault(entry["label"], []).append(entry["line"])
    duplicates = [
        {"label": label, "lines": lines}
        for label, lines in occurrences.items() if len(lines) > 1
    ]
    return {
        "note": to_posix(Path(note_path).resolve()),
        "note_sha256": parsed["note_sha256"],
        "lines": parsed["lines"],
        "count": len(labels),
        "labels": labels,
        "duplicates": duplicates,
    }


# ---------------------------------------------------------------------------
# Lean parsing
# ---------------------------------------------------------------------------

def strip_lean_comments(text):
    """Blank Lean comments and string literals while preserving offsets/newlines."""
    output = []
    index = 0
    length = len(text)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while index < length:
        char = text[index]
        if in_line_comment:
            if char == "\n":
                in_line_comment = False
                output.append("\n")
            else:
                output.append(" ")
            index += 1
            continue
        if block_depth > 0:
            if text.startswith("/-", index):
                block_depth += 1
                output.append("  ")
                index += 2
                continue
            if text.startswith("-/", index):
                block_depth -= 1
                output.append("  ")
                index += 2
                continue
            output.append("\n" if char == "\n" else " ")
            index += 1
            continue
        if in_string:
            if char == "\\" and index + 1 < length:
                output.append("  ")
                index += 2
                continue
            if char == '"':
                in_string = False
                output.append(" ")
                index += 1
                continue
            output.append("\n" if char == "\n" else " ")
            index += 1
            continue
        if text.startswith("/-", index):
            block_depth = 1
            output.append("  ")
            index += 2
            continue
        if text.startswith("--", index):
            in_line_comment = True
            output.append("  ")
            index += 2
            continue
        if char == '"':
            in_string = True
            output.append(" ")
            index += 1
            continue
        output.append(char)
        index += 1

    return "".join(output)


def parse_lean_declarations(path):
    text = Path(path).read_text(encoding="utf-8", errors="replace")
    masked = strip_lean_comments(text)
    starts = line_starts(masked)
    raw_lines = text.splitlines()
    masked_lines = masked.splitlines()

    doc_blocks = []
    for match in DOCSTRING_RE.finditer(text):
        start_line = line_of(starts, match.start())
        end_line = line_of(starts, match.end())
        content = match.group(1)
        content = content.strip()
        doc_blocks.append({
            "start_line": start_line,
            "end_line": end_line,
            "content": content,
        })

    declarations = []
    scopes = []
    for index, line in enumerate(masked_lines):
        line_number = index + 1
        namespace_match = NAMESPACE_RE.match(line)
        if namespace_match:
            scopes.append(("namespace", namespace_match.group(1)))
            continue
        if SECTION_RE.match(line):
            scopes.append(("section", None))
            continue
        end_match = END_RE.match(line)
        if end_match and scopes:
            scopes.pop()
            continue
        match = DECL_RE.match(line)
        if not match:
            continue
        namespace = ".".join(
            name for kind, name in scopes if kind == "namespace" and name
        )
        name = match.group("name")
        full_name = f"{namespace}.{name}" if namespace else name
        declarations.append({
            "kind": match.group("kind"),
            "name": name,
            "short": name,
            "full": full_name,
            "line": line_number,
            "indent": len(match.group("indent").expandtabs(4)),
            "namespace": namespace,
        })

    for declaration in declarations:
        best = None
        for block in doc_blocks:
            if block["end_line"] >= declaration["line"]:
                continue
            if declaration["line"] - block["end_line"] > 40:
                continue
            between = masked_lines[block["end_line"]:declaration["line"] - 1]
            if any(DECL_RE.match(item) for item in between):
                continue
            if best is None or block["end_line"] > best["end_line"]:
                best = block
        declaration["docstring"] = best["content"] if best else ""
        declaration["doc_start_line"] = best["start_line"] if best else None
        declaration["doc_end_line"] = best["end_line"] if best else None

    return declarations


def decl_matches(declaration, query):
    query = query.strip()
    if not query:
        return False
    if query == declaration["name"] or query == declaration["short"] or query == declaration["full"]:
        return True
    if "." in declaration["short"] and query == declaration["short"].split(".")[-1]:
        return True
    return False


def find_declaration(declarations, query):
    return [item for item in declarations if decl_matches(item, query)]


def validate_declaration(root, lean_file, decl, label, line_start, line_end):
    if not lean_file.is_file():
        return {
            "ok": False,
            "reasons": [{"code": "LEAN_FILE_NOT_FOUND", "message": f"Lean 文件不存在: {lean_file}"}],
        }
    declarations = parse_lean_declarations(lean_file)
    matches = find_declaration(declarations, decl)
    if not matches:
        names = [item["full"] for item in declarations[:20]]
        return {
            "ok": False,
            "reasons": [{
                "code": "DECL_NOT_FOUND",
                "message": f"文件 {relative_display(root, lean_file)} 中找不到 theorem/lemma/def/inductive/structure "
                           f"声明 {decl!r}。可用声明示例: {', '.join(names) if names else '(无)'}",
            }],
            "available_declarations": names,
        }
    if len(matches) > 1:
        return {
            "ok": False,
            "reasons": [{
                "code": "DECL_AMBIGUOUS",
                "message": f"声明名 {decl!r} 在文件中出现 {len(matches)} 次（第 "
                           f"{', '.join(str(item['line']) for item in matches)} 行），无法唯一确定。",
            }],
        }
    declaration = matches[0]
    docstring = declaration["docstring"]
    reasons = []
    if not docstring:
        reasons.append({
            "code": "DOCSTRING_MISSING",
            "message": f"声明 {decl!r}（第 {declaration['line']} 行）前 40 行内没有 /-- ... -/ docstring。",
        })
    else:
        label_ok = bool(label) and label in docstring
        latex_tag = re.search(r"LaTeX\s*(?:[:：]|第|lines?\b)", docstring)
        numbers = [int(number) for number in re.findall(r"\d+", docstring)]
        # The docstring may cite the whole environment (start..end) or only the
        # statement body.  Requiring at least one number inside the real line
        # range is the honest middle ground: it still rejects unrelated/stale
        # citations, without rejecting a docstring that cites only 20–25 for an
        # environment spanning 20–32.
        line_ok = (
            line_start is not None
            and (
                line_start in numbers
                or (line_end is not None and line_end in numbers)
                or any(line_start <= number <= (line_end or line_start) for number in numbers)
            )
        )
        if not label_ok and not (latex_tag and line_ok):
            reasons.append({
                "code": "DOCSTRING_MISSING_SOURCE",
                "message": f"声明 {decl!r} 的 docstring 既不含 label {label!r}，也不含 `LaTeX:` 与行号 "
                           f"{line_start}-{line_end}。docstring 必须抄录环境 label 或 LaTeX 行号。",
            })
    return {
        "ok": not reasons,
        "reasons": reasons,
        "declaration": declaration,
        "docstring_lines": [declaration["doc_start_line"], declaration["doc_end_line"]]
        if declaration["doc_start_line"] else None,
        "label_in_docstring": bool(label) and label in docstring,
        "latex_line_in_docstring": bool(
            docstring and line_start is not None and any(
                line_start <= int(number) <= (line_end or line_start)
                for number in re.findall(r"\d+", docstring)
            )
        ),
    }


# ---------------------------------------------------------------------------
# Ledger
# ---------------------------------------------------------------------------

def ledger_dir(root, module):
    return Path(root) / "MathNote" / module


def ledger_path(root, module):
    return ledger_dir(root, module) / "FORMALIZATION.json"


def load_ledger(root, module):
    path = ledger_path(root, module)
    if not path.is_file():
        fail("LEDGER_NOT_FOUND", f"台账不存在: {path}；先运行 leannote_ledger action=init。",
             {"path": to_posix(path)})
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        fail("LEDGER_INVALID", f"无法读取台账 {path}: {error}")
    if not isinstance(data, dict) or not isinstance(data.get("environments"), list):
        fail("LEDGER_INVALID", f"台账格式非法: {path}（缺少 environments 数组）")
    return path, data


def save_ledger(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    data["updated_at"] = now_iso()
    temporary = path.with_name(path.name + ".tmp")
    payload = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
    temporary.write_text(payload, encoding="utf-8")
    os.replace(temporary, path)


def coverage_of(data):
    rows = data.get("environments", [])
    total = len(rows)
    registered = sum(1 for row in rows if row.get("lean_decl"))
    verified = sum(1 for row in rows if row.get("verified") and row.get("lean_decl"))
    failed_or_blocked = sum(
        1 for row in rows if row.get("status") in ("failed", "blocked", "rejected")
    )
    statuses = Counter(row.get("status", "unknown") for row in rows)
    types = Counter(row.get("latex_type", "unknown") for row in rows)
    unlabeled = sum(1 for row in rows if not row.get("latex_label"))
    return {
        "total": total,
        "registered": registered,
        "verified": verified,
        "pending": total - registered,
        "failed_or_blocked": failed_or_blocked,
        "unlabeled": unlabeled,
        "percent_registered": round(100.0 * registered / total, 1) if total else 0.0,
        "percent_verified": round(100.0 * verified / total, 1) if total else 0.0,
        "by_status": dict(sorted(statuses.items())),
        "by_type": dict(sorted(types.items())),
    }


def write_status_md(root, module, data):
    directory = ledger_dir(root, module)
    directory.mkdir(parents=True, exist_ok=True)
    path = directory / "STATUS.md"
    coverage = coverage_of(data)
    lines = [
        f"# 形式化进度 — {module}",
        "",
        "<!-- generated by leannote_ledger; 请用工具更新，不要手改本文件的统计数字 -->",
        "",
        f"- 模块: `{module}`",
        f"- 笔记: `{data.get('note', '')}`",
        f"- 台账: `{to_posix(path.with_name('FORMALIZATION.json'))}`",
        f"- 更新时间: {data.get('updated_at', now_iso())}",
        "",
        "## 覆盖率",
        "",
        "| 总数 | 已登记 | 已验证 | 待登记 | 失败/阻塞 |",
        "|---|---|---|---|---|",
        f"| {coverage['total']} | {coverage['registered']} | {coverage['verified']} | "
        f"{coverage['pending']} | {coverage['failed_or_blocked']} |",
        "",
        "## 环境清单",
        "",
        "| # | label | 类型 | 行号 | Lean 声明 | 状态 | verified |",
        "|---|---|---|---|---|---|---|",
    ]
    for index, row in enumerate(data.get("environments", []), 1):
        label = str(row.get("latex_label") or "(无 label)").replace("|", "\\|")
        decl = str(row.get("lean_decl") or "—").replace("|", "\\|")
        lines.append(
            f"| {index} | `{label}` | {row.get('latex_type', '')} | "
            f"{row.get('line_start', '?')}-{row.get('line_end', '?')} | `{decl}` | "
            f"{row.get('status', '')} | {str(bool(row.get('verified'))).lower()} |"
        )
    lines.append("")
    path.write_text("\n".join(lines), encoding="utf-8")
    return path


def write_readme_draft(root, module, data):
    directory = ledger_dir(root, module)
    path = directory / "README.md"
    if path.exists():
        return False
    content = f"""# {module}：LaTeX 笔记与 Lean 形式化对照

本目录的 `FORMALIZATION.json` 是该模块的**唯一形式化台账**；`STATUS.md` 是自动生成的进度
概览。不要手工修改台账中的 `verified` 字段，也不要绕过 `leannote_ledger` 的校验。

## 对应笔记

- 笔记文件：`{data.get('note', '')}`
- 章：`{data.get('chapter', '')}`
- 建的台账时间：{data.get('created_at', '')}

## 约定

1. 每个 LaTeX 环境（definition/theorem/proposition/lemma/corollary/remark/example 等）
   对应**恰好一个** Lean 声明；不得两个环境共用一个声明。
2. 声明必须是 `theorem|lemma|def|inductive|structure` 之一，名字按
   `<latex_type>_<去掉冒号与非法字符的 label>` 或项目既有命名约定。
3. 声明前 40 行内必须有一个 `/-- ... -/` docstring，内容至少包含：
   - 环境 `\\label{{}}`，或 `LaTeX:` 加该环境真实行号范围内的行号（起止行或正文行均可）；
   - 笔记原文（逐字抄录，公式可改写成 Lean 记号但不得改写数学内容）；
   - 假设、结论、量词顺序与常数依赖的逐项对照。
4. 笔记证明的每个 `Step`/编号条目/分情形分支对应一个具名 `have`，旁边写
   `-- LaTeX 第 A–B 行：...`。
5. 完成标准：`leannote_check action=gate` 返回 `passed: true`。构建通过、环境数量正确
   都不等于完成。

## 工具

- `leannote_scan`：读笔记环境与真实行号；
- `leannote_ledger`：`init` / `record` / `query` / `verify` / `status`；
- `leannote_check`：`sorry` / `build` / `axioms` / `gate` / `status`；
- `leannote_sync`：`steps` / `latex` / `diff`。
"""
    path.write_text(content, encoding="utf-8")
    return True


def ledger_init(args):
    root = require_root(args.root)
    module = validate_module(args.module)
    if not args.note:
        fail("NOTE_REQUIRED", "ledger init 需要 --note（.tex 路径）。")
    note = resolve_path(root, args.note, must_exist=True, kind="file")
    path = ledger_path(root, module)
    if path.exists() and not args.force:
        fail("LEDGER_EXISTS", f"台账已存在: {path}；如需重建请显式传 --force。",
             {"path": to_posix(path)})

    parsed = parse_note(note)
    duplicate_map = {}
    for environment in parsed["environments"]:
        for label in environment["labels"]:
            duplicate_map.setdefault(label, []).append(environment)

    rows = []
    for environment in parsed["environments"]:
        labels = environment["labels"]
        label = labels[0] if labels else ""
        issues = []
        status = "pending"
        if not labels:
            issues.append("MISSING_LABEL: 环境没有 \\label{}；先在笔记补 label，否则无法登记 Lean 声明。")
            status = "blocked"
        if len(set(labels)) < len(labels):
            issues.append("DUPLICATE_LABEL_IN_ENV: 同一环境内重复出现相同 \\label。")
            status = "blocked"
        if len(labels) > 1:
            issues.append("MULTIPLE_LABELS: 环境含多个 label：" + "、".join(labels))
        for candidate in labels:
            if len(duplicate_map.get(candidate, [])) > 1:
                issues.append(f"DUPLICATE_LABEL: {candidate} 在笔记中出现多次。")
                status = "blocked"
                break
        rows.append({
            "latex_label": label,
            "latex_labels": labels,
            "latex_type": environment["type"],
            "base_type": environment["base_type"],
            "line_start": environment["begin_line"],
            "line_end": environment["end_line"],
            "lean_decl": "",
            "lean_file": "",
            "status": status,
            "steps": [],
            "issue": "；".join(issues),
            "verified": False,
            "has_proof": environment["has_proof"],
            "proof_line_start": environment["proof_begin_line"],
            "proof_line_end": environment["proof_end_line"],
        })

    data = {
        "schema": "leannote.formalization",
        "version": 1,
        "module": module,
        "chapter": args.chapter or "",
        "note": to_posix(note),
        "note_sha256": parsed["note_sha256"],
        "lean_root": to_posix(root),
        "created_at": now_iso(),
        "updated_at": now_iso(),
        "scan_counts": parsed["counts"],
        "environments": rows,
    }
    save_ledger(path, data)
    write_status_md(root, module, data)
    readme_written = write_readme_draft(root, module, data)
    coverage = coverage_of(data)
    by_type = Counter(row["base_type"] for row in rows)
    return {
        "ok": True,
        "action": "init",
        "ledger": to_posix(path),
        "module": module,
        "chapter": data["chapter"],
        "note": data["note"],
        "rows": len(rows),
        "counts": {
            "rows": len(rows),
            "by_type": dict(sorted(by_type.items())),
            "unlabeled": coverage["unlabeled"],
            "duplicate_labels": len(parsed["duplicates"]),
            "mismatches": len(parsed["mismatches"]),
        },
        "coverage": coverage,
        "status_md": to_posix(ledger_dir(root, module) / "STATUS.md"),
        "readme_md": to_posix(ledger_dir(root, module) / "README.md"),
        "readme_written": readme_written,
    }


def _find_row(data, label):
    matches = [
        (index, row) for index, row in enumerate(data["environments"])
        if row.get("latex_label") == label or label in (row.get("latex_labels") or [])
    ]
    if not matches:
        fail("LABEL_NOT_FOUND", f"台账中没有 label {label!r}；先 init 或在笔记中补该 label。")
    if len(matches) > 1:
        fail("LABEL_AMBIGUOUS", f"台账中有 {len(matches)} 行使用 label {label!r}；请先修笔记并重建台账。",
             {"lines": [row.get("line_start") for _, row in matches]})
    return matches[0]


def ledger_record(args):
    root = require_root(args.root)
    module = validate_module(args.module)
    path, data = load_ledger(root, module)
    index, row = _find_row(data, args.label)
    if not args.decl:
        fail("DECL_REQUIRED", "record 需要 --decl（Lean 声明名）。")

    if args.file:
        lean_file = require_under_root(root, resolve_path(root, args.file, must_exist=False),
                                       "lean_file")
    elif row.get("lean_file"):
        lean_file = require_under_root(root, resolve_path(root, row["lean_file"], must_exist=False),
                                       "lean_file")
    else:
        fail("FILE_REQUIRED", "record 需要 --file（该行还没有 lean_file）。")

    validation = validate_declaration(
        root, lean_file, args.decl, args.label,
        row.get("line_start"), row.get("line_end"),
    )
    relative_file = relative_display(root, lean_file)
    if not validation["ok"]:
        return {
            "ok": True,
            "action": "record",
            "verified": False,
            "written": False,
            "label": args.label,
            "decl": args.decl,
            "lean_file": relative_file,
            "reasons": validation["reasons"],
            "declaration_line": (validation.get("declaration") or {}).get("line"),
            "docstring_lines": validation.get("docstring_lines"),
            "coverage": coverage_of(data),
            "ledger": to_posix(path),
        }

    declaration = validation["declaration"]
    steps = row.get("steps", [])
    if args.steps:
        try:
            parsed_steps = json.loads(args.steps)
        except json.JSONDecodeError as error:
            fail("BAD_STEPS", f"--steps 不是合法 JSON: {error}")
        if not isinstance(parsed_steps, list) or any(not isinstance(item, str) for item in parsed_steps):
            fail("BAD_STEPS", "--steps 必须是字符串数组。")
        steps = parsed_steps
    row.update({
        "lean_decl": args.decl,
        "lean_file": relative_file,
        "record_label": args.label,
        "lean_decl_full": declaration["full"],
        "lean_decl_kind": declaration["kind"],
        "lean_decl_line": declaration["line"],
        "docstring_start_line": declaration["doc_start_line"],
        "docstring_end_line": declaration["doc_end_line"],
        "status": "verified",
        "steps": steps,
        "verified": True,
        "verified_at": now_iso(),
    })
    if args.issue is not None:
        row["issue"] = args.issue
    row.pop("last_error", None)
    save_ledger(path, data)
    write_status_md(root, module, data)
    return {
        "ok": True,
        "action": "record",
        "verified": True,
        "written": True,
        "row": row,
        "label": args.label,
        "decl": args.decl,
        "declaration_line": declaration["line"],
        "docstring_lines": [declaration["doc_start_line"], declaration["doc_end_line"]],
        "lean_file": relative_file,
        "coverage": coverage_of(data),
        "ledger": to_posix(path),
    }


def ledger_verify(args):
    root = require_root(args.root)
    module = validate_module(args.module)
    path, data = load_ledger(root, module)
    checked = 0
    passed = 0
    failures = []
    for row in data["environments"]:
        decl = row.get("lean_decl")
        if not decl:
            continue
        checked += 1
        file_value = row.get("lean_file")
        reasons = []
        declaration = None
        if not file_value:
            reasons = [{"code": "LEAN_FILE_MISSING", "message": "台账行没有 lean_file。"}]
        else:
            try:
                candidate = Path(file_value).expanduser()
                if not candidate.is_absolute():
                    candidate = root / candidate
                candidate = candidate.resolve()
                candidate.relative_to(root)
                lean_file = candidate
            except (OSError, ValueError) as error:
                reasons = [{
                    "code": "LEAN_FILE_INVALID",
                    "message": f"lean_file 无法解析或不在 Lean 工程根内: {file_value}（{error}）",
                }]
            else:
                validation = validate_declaration(
                    root, lean_file, decl, row.get("record_label") or row.get("latex_label", ""),
                    row.get("line_start"), row.get("line_end"),
                )
                reasons = validation["reasons"]
                declaration = validation.get("declaration")
        if reasons:
            row["verified"] = False
            row["status"] = "failed"
            row["last_error"] = "；".join(reason["message"] for reason in reasons)
            failures.append({
                "latex_label": row.get("latex_label", ""),
                "lean_decl": decl,
                "reasons": reasons,
            })
        else:
            row["verified"] = True
            row["status"] = "verified"
            row["verified_at"] = now_iso()
            row["lean_decl_line"] = declaration["line"]
            row.pop("last_error", None)
            passed += 1
    save_ledger(path, data)
    write_status_md(root, module, data)
    return {
        "ok": True,
        "action": "verify",
        "checked": checked,
        "passed": passed,
        "failed": len(failures),
        "failures": failures,
        "coverage": coverage_of(data),
        "ledger": to_posix(path),
    }


def ledger_query(args):
    root = require_root(args.root)
    module = validate_module(args.module)
    path, data = load_ledger(root, module)
    rows = data["environments"]
    if args.label:
        rows = [row for row in rows if row.get("latex_label") == args.label]
    if args.status:
        wanted = {item.strip() for item in args.status.split(",") if item.strip()}
        rows = [row for row in rows if row.get("status") in wanted]
    limit = args.limit if isinstance(args.limit, int) and args.limit > 0 else 200
    return {
        "ok": True,
        "action": "query",
        "ledger": to_posix(path),
        "module": module,
        "rows": rows[:limit],
        "total": len(rows),
        "truncated": len(rows) > limit,
        "coverage": coverage_of(data),
    }


def _ledger_problems(data):
    problems = []
    rows = data.get("environments", [])
    for row in rows:
        if not row.get("latex_label"):
            problems.append(f"第 {row.get('line_start')} 行的环境没有 label。")
        if not row.get("lean_decl"):
            problems.append(f"`{row.get('latex_label') or '(无 label)'}` 尚未登记 Lean 声明。")
        elif not row.get("verified"):
            problems.append(f"`{row.get('latex_label')}` → `{row.get('lean_decl')}` 未通过 verify。")
    labels = Counter(row.get("latex_label") for row in rows if row.get("latex_label"))
    for label, count in labels.items():
        if count > 1:
            problems.append(f"label `{label}` 在台账中出现 {count} 次。")
    return problems


def ledger_status(args):
    root = require_root(args.root)
    module = validate_module(args.module)
    path, data = load_ledger(root, module)
    target = ledger_dir(root, module)
    sorry = scan_sorry(root, target)
    return {
        "ok": True,
        "action": "status",
        "ledger": to_posix(path),
        "module": module,
        "rows": data["environments"],
        "coverage": coverage_of(data),
        "problems": _ledger_problems(data),
        "sorry": sorry,
    }


# ---------------------------------------------------------------------------
# sorry / build / axioms
# ---------------------------------------------------------------------------

def iter_lean_files(target):
    target = Path(target)
    if target.is_file():
        yield target
        return
    for directory, subdirs, files in os.walk(target):
        subdirs[:] = [
            name for name in subdirs
            if name not in {".lake", ".git", "build", "node_modules", ".leannote_tmp"}
        ]
        for name in files:
            if name.endswith(".lean"):
                yield Path(directory) / name


def scan_sorry(root, target):
    target = Path(target)
    if not target.exists():
        fail("TARGET_NOT_FOUND", f"扫描目标不存在: {target}")
    files = sorted(iter_lean_files(target))
    hits = []
    counts = Counter({"sorry": 0, "admit": 0, "axiom": 0})
    for path in files:
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError as error:
            fail("LEAN_READ_FAILED", f"无法读取 {path}: {error}")
        masked = strip_lean_comments(text)
        raw_lines = text.splitlines()
        for index, line in enumerate(masked.splitlines(), 1):
            raw = raw_lines[index - 1].strip() if index - 1 < len(raw_lines) else ""
            for kind, pattern in (
                ("sorry", re.compile(r"\bsorry\b")),
                ("admit", re.compile(r"\badmit\b")),
            ):
                if pattern.search(line):
                    counts[kind] += 1
                    hits.append({
                        "file": relative_display(root, path),
                        "line": index,
                        "kind": kind,
                        "text": raw[:240],
                    })
            if re.match(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected)\s+)?axiom\b", line):
                counts["axiom"] += 1
                hits.append({
                    "file": relative_display(root, path),
                    "line": index,
                    "kind": "axiom",
                    "text": raw[:240],
                })
    hits.sort(key=lambda item: (item["file"], item["line"], item["kind"]))
    if len(hits) > 2000:
        hits = hits[:2000]
        truncated = True
    else:
        truncated = False
    return {
        "target": to_posix(target),
        "target_relative": relative_display(root, target),
        "files_scanned": len(files),
        "counts": dict(counts),
        "hits": hits,
        "truncated": truncated,
        "clean": counts["sorry"] == 0 and counts["admit"] == 0 and counts["axiom"] == 0,
    }


def _to_wsl_dir(value):
    """Best-effort conversion of a Windows root to the WSL namespace."""
    text = to_posix(value)
    unc = re.match(r"^//wsl(?:\.localhost|\$)/([^/]+)/(.*)$", text, re.I)
    if unc:
        return "/" + unc.group(2)
    drive = re.match(r"^([A-Za-z]):/(.*)$", text)
    if drive:
        return f"/mnt/{drive.group(1).lower()}/{drive.group(2)}"
    return text


def _shell_command(root, inner):
    if os.name == "nt":
        distro = os.environ.get("LEANNOTE_WSL_DISTRO", "Ubuntu")
        # The engine is normally executed inside WSL; this branch only exists so
        # a Windows-local run fails with a real command instead of a fabricated
        # result.
        return ["wsl.exe", "-d", distro, "--cd", _to_wsl_dir(root), "--", "bash", "-lc", inner]
    return ["bash", "-lc", inner]


def run_lean_command(root, inner, timeout_sec):
    timeout = max(1, min(3600, int(timeout_sec or 1200)))
    command = _shell_command(root, inner)
    started = time.time()
    try:
        process = subprocess.run(
            command,
            capture_output=True,
            text=True,
            errors="replace",
            timeout=timeout,
            cwd=str(root) if os.name != "nt" else None,
        )
        elapsed = round(time.time() - started, 2)
        stdout = process.stdout or ""
        stderr = process.stderr or ""
        code = process.returncode
        timed_out = False
    except subprocess.TimeoutExpired as error:
        elapsed = round(time.time() - started, 2)
        stdout = error.stdout or ""
        stderr = error.stderr or ""
        if isinstance(stdout, bytes):
            stdout = stdout.decode("utf-8", "replace")
        if isinstance(stderr, bytes):
            stderr = stderr.decode("utf-8", "replace")
        code = None
        timed_out = True
    except FileNotFoundError as error:
        return {
            "command": inner,
            "exit_code": 127,
            "ok": False,
            "timed_out": False,
            "elapsed_sec": round(time.time() - started, 2),
            "stdout_tail": "",
            "stderr_tail": f"无法启动命令: {error}",
            "error_lines": 1,
            "sorry_warnings": 0,
        }
    combined = stdout + "\n" + stderr
    return {
        "command": inner,
        "exit_code": code,
        "ok": code == 0 and not timed_out,
        "timed_out": timed_out,
        "elapsed_sec": elapsed,
        "stdout_tail": text_tail(stdout),
        "stderr_tail": text_tail(stderr),
        "error_lines": len(re.findall(r"(?m)^.*\berror\b.*$", combined)),
        "sorry_warnings": len(re.findall(r"declaration uses ['\"]sorry['\"]", combined)),
    }


def do_build(root, args):
    if args.module:
        module = args.module
        if not re.fullmatch(r"[A-Za-z0-9_.]+", module):
            fail("BAD_MODULE", f"module 名称非法: {module!r}")
        inner = f"cd {shlex.quote(str(root))} && lake build {shlex.quote(module)}"
        return run_lean_command(root, inner, args.timeout)
    if args.file:
        file_path = require_under_root(root, resolve_path(root, args.file, must_exist=True, kind="file"),
                                       "file")
        relative = relative_display(root, file_path)
        inner = f"cd {shlex.quote(str(root))} && lake env lean {shlex.quote(relative)}"
        return run_lean_command(root, inner, args.timeout)
    fail("BUILD_TARGET_REQUIRED", "build 需要 --module 或 --file。")


def check_sorry(args):
    root = require_root(args.root)
    if args.file:
        target = require_under_root(root, resolve_path(root, args.file, must_exist=True),
                                    "file")
    elif args.module:
        target = ledger_dir(root, validate_module(args.module))
        if not target.is_dir():
            fail("TARGET_NOT_FOUND", f"模块目录不存在: {target}")
    else:
        target = Path(root) / "MathNote"
        if not target.is_dir():
            target = root
    return scan_sorry(root, target)


def derive_module(root, file_path):
    relative = Path(file_path).resolve().relative_to(Path(root).resolve())
    parts = list(relative.with_suffix("").parts)
    return ".".join(parts)


def check_axioms(args):
    root = require_root(args.root)
    if not args.decl:
        fail("DECL_REQUIRED", "axioms 需要 --decl。")
    decl = args.decl.strip()
    if not decl or re.search(r"\s", decl):
        fail("BAD_DECL", f"声明名非法: {decl!r}")
    if args.module:
        module = args.module
        if not re.fullmatch(r"[A-Za-z0-9_.]+", module):
            fail("BAD_MODULE", f"module 名称非法: {module!r}")
    elif args.file:
        file_path = require_under_root(root, resolve_path(root, args.file, must_exist=True),
                                       "file")
        module = derive_module(root, file_path)
    else:
        fail("AXIOMS_TARGET_REQUIRED", "axioms 需要 --module 或 --file（用于推导 import）。")

    # `lake env lean` imports the compiled olean, not the source.  Rebuild the
    # module first so a stale olean cannot produce a false "unknown constant"
    # or a stale axiom list.  This is a real build and its exit code is kept.
    prepare = run_lean_command(
        root,
        f"cd {shlex.quote(str(root))} && lake build {shlex.quote(module)}",
        args.timeout,
    )
    if not prepare.get("ok"):
        return {
            "ok": False,
            "action": "axioms",
            "code": "AXIOMS_PREPARE_BUILD_FAILED",
            "error": "在运行 #print axioms 之前，`lake build` 未通过；不会伪造公理结果。",
            "decl": decl,
            "import_module": module,
            "prepare_build": prepare,
            "exit_code": prepare.get("exit_code"),
            "parsed": False,
            "axioms": [],
            "standard_only": False,
            "unexpected_axioms": [],
            "contains_sorry_ax": False,
            "temp_file": None,
            "temp_removed": True,
            "stdout_tail": prepare.get("stdout_tail", ""),
            "stderr_tail": prepare.get("stderr_tail", ""),
        }

    temporary_dir = Path(root) / ".leannote_tmp"
    temporary_dir.mkdir(parents=True, exist_ok=True)
    temporary_file = temporary_dir / f"axioms_{hashlib.sha256((module + ':' + decl).encode()).hexdigest()[:16]}.lean"
    content = f"import {module}\n\n#print axioms {decl}\n"
    temporary_file.write_text(content, encoding="utf-8")
    relative = relative_display(root, temporary_file)
    inner = f"cd {shlex.quote(str(root))} && lake env lean {shlex.quote(relative)}"
    try:
        result = run_lean_command(root, inner, args.timeout)
    finally:
        try:
            temporary_file.unlink()
        except OSError:
            pass
        try:
            temporary_dir.rmdir()
        except OSError:
            pass

    combined = (result.get("stdout_tail", "") + "\n" + result.get("stderr_tail", ""))
    axioms = []
    parsed = False
    match = re.search(r"depends on axioms:\s*\[(.*?)\]", combined, re.S)
    if match:
        parsed = True
        axioms = [item.strip().strip("`'\"").strip() for item in match.group(1).split(",")]
        axioms = [item for item in axioms if item]
    elif re.search(r"does not depend on any axioms", combined):
        parsed = True
        axioms = []
    contains_sorry = any("sorryAx" in item for item in axioms)
    unexpected = sorted(set(axioms) - STANDARD_AXIOMS)
    result.update({
        "decl": decl,
        "import_module": module,
        "prepare_build": {
            "command": prepare["command"],
            "exit_code": prepare["exit_code"],
            "ok": prepare["ok"],
            "elapsed_sec": prepare["elapsed_sec"],
        },
        "temp_file": relative,
        "temp_removed": True,
        "axioms": axioms,
        "parsed": parsed,
        "standard_only": parsed and not unexpected,
        "unexpected_axioms": unexpected,
        "contains_sorry_ax": contains_sorry,
    })
    return result


def _gate_check(name, status, summary, details=None):
    return {"name": name, "status": status, "summary": summary, "details": details or {}}


def check_gate(args):
    root = require_root(args.root)
    module = validate_module(args.module)
    path, data = load_ledger(root, module)
    rows = data["environments"]
    missing = []
    for row in rows:
        if not row.get("lean_decl") or not row.get("verified"):
            missing.append({
                "latex_label": row.get("latex_label") or "(无 label)",
                "lean_decl": row.get("lean_decl") or "",
                "status": row.get("status") or "",
            })
    ledger_ok = len(rows) > 0 and not missing

    if args.file:
        sorry_target = require_under_root(root, resolve_path(root, args.file, must_exist=True),
                                          "file")
    else:
        sorry_target = ledger_dir(root, module)
    sorry = scan_sorry(root, sorry_target)
    # 完成标准：sorry、admit、自定义 axiom 三者都必须为 0，不能只看 sorry。
    sorry_ok = bool(sorry["clean"])

    build = do_build(root, args)
    build_ok = bool(build.get("ok"))

    axioms = None
    axioms_ok = True
    if args.decl:
        axioms = check_axioms(args)
        axioms_ok = bool(axioms.get("ok") and axioms.get("standard_only"))

    checks = [
        _gate_check(
            "ledger", "pass" if ledger_ok else "fail",
            f"{len(rows)} 个环境；{len(rows) - len(missing)} 个已登记且 verified；"
            f"{len(missing)} 个缺失/未验证。",
            {"missing": missing},
        ),
        _gate_check(
            "sorry", "pass" if sorry_ok else "fail",
            f"目标 {sorry['target_relative']}: sorry={sorry['counts']['sorry']}，"
            f"admit={sorry['counts']['admit']}，自定义 axiom={sorry['counts']['axiom']}。",
            {"counts": sorry["counts"], "target": sorry["target_relative"]},
        ),
        _gate_check(
            "build", "pass" if build_ok else "fail",
            f"{build['command']} → 退出码 {build['exit_code']}，{build['elapsed_sec']}s。",
            {"exit_code": build["exit_code"], "timed_out": build["timed_out"]},
        ),
    ]
    if axioms is None:
        checks.append(_gate_check("axioms", "skip", "未提供 decl，跳过公理检查。"))
    else:
        checks.append(_gate_check(
            "axioms", "pass" if axioms_ok else "fail",
            f"{args.decl}: {('、'.join(axioms['axioms']) if axioms['axioms'] else '无公理')}；"
            f"只含标准三条={axioms['standard_only']}。",
            {"axioms": axioms["axioms"], "parsed": axioms["parsed"]},
        ))

    passed = ledger_ok and sorry_ok and build_ok and axioms_ok
    blockers = []
    if not ledger_ok:
        blockers.append(f"台账未完成：{len(missing)} 个环境缺少 lean_decl 或未 verified。")
    if not sorry_ok:
        blockers.append(
            f"目标范围仍有 sorry={sorry['counts']['sorry']}、"
            f"admit={sorry['counts']['admit']}、"
            f"自定义 axiom={sorry['counts']['axiom']}；三者必须全为 0。")
    if not build_ok:
        blockers.append(f"构建/单文件检查退出码 {build['exit_code']}（ok=false）。")
    if axioms is not None and not axioms_ok:
        if not axioms.get("ok"):
            blockers.append(f"#print axioms 运行失败：退出码 {axioms.get('exit_code')}。")
        else:
            blockers.append(f"公理检查未通过：{', '.join(axioms.get('unexpected_axioms') or ['无法解析输出'])}。")

    warnings = []
    if not sorry_ok:
        warnings.append("gate 未通过：sorry/admit/自定义 axiom 必须同时为 0。")
    return {
        "ok": True,
        "action": "gate",
        "passed": passed,
        "module": module,
        "ledger": to_posix(path),
        "checks": checks,
        "blockers": blockers,
        "warnings": warnings,
        "ledger_missing": missing,
        "sorry": sorry,
        "build": build,
        "axioms": axioms,
    }


def check_status(args):
    root = require_root(args.root)
    module = validate_module(args.module)
    path, data = load_ledger(root, module)
    target = ledger_dir(root, module)
    sorry = scan_sorry(root, target)
    return {
        "ok": True,
        "action": "status",
        "module": module,
        "ledger": to_posix(path),
        "rows": data["environments"],
        "coverage": coverage_of(data),
        "problems": _ledger_problems(data),
        "sorry": sorry,
    }


# ---------------------------------------------------------------------------
# sync: Lean proof steps -> LaTeX skeleton / diff
# ---------------------------------------------------------------------------

def _visual_indent(value):
    return len(value.expandtabs(4))


def _find_note_lines(raw_lines, index, block_start):
    """Find a -- LaTeX 第 A–B 行 comment immediately above a have line."""
    # Same-line trailing comment.
    line = raw_lines[index]
    inline = re.search(r"--\s*(LaTeX.*)$", line)
    candidates = []
    if inline:
        candidates.append(inline.group(1))
    cursor = index - 1
    while cursor >= block_start and raw_lines[cursor].strip() == "":
        cursor -= 1
    comments = []
    while cursor >= block_start:
        stripped = raw_lines[cursor].strip()
        if not stripped.startswith("--"):
            break
        comments.append(stripped)
        cursor -= 1
    comments.reverse()
    candidates.extend(comment[2:].strip() for comment in comments)
    for candidate in reversed(candidates):
        for pattern in LATEX_RANGE_RES:
            found = pattern.search(candidate)
            if found:
                if found.lastindex and found.lastindex >= 2:
                    return {
                        "start": int(found.group(1)),
                        "end": int(found.group(2)),
                        "text": candidate.strip(),
                    }
                return {
                    "start": int(found.group(1)),
                    "end": int(found.group(1)),
                    "text": candidate.strip(),
                }
    return None


def extract_steps(root, file_path, decl):
    text = Path(file_path).read_text(encoding="utf-8", errors="replace")
    raw_lines = text.splitlines()
    masked = strip_lean_comments(text)
    masked_lines = masked.splitlines()
    declarations = parse_lean_declarations(file_path)
    matches = find_declaration(declarations, decl)
    if not matches:
        fail("DECL_NOT_FOUND", f"文件 {relative_display(root, file_path)} 中找不到声明 {decl!r}。")
    if len(matches) > 1:
        fail("DECL_AMBIGUOUS", f"声明 {decl!r} 在文件中出现 {len(matches)} 次。")
    declaration = matches[0]
    decl_index = declaration["line"] - 1
    decl_indent = declaration["indent"]

    by_index = None
    by_match = None
    for index in range(decl_index, len(masked_lines)):
        line = masked_lines[index]
        if index > decl_index and line.strip():
            indent = _visual_indent(re.match(r"^[ \t]*", raw_lines[index]).group(0))
            if indent <= decl_indent and re.match(
                r"^\s*(?:theorem|lemma|def|inductive|structure|end|namespace|section|open|variable|#)",
                line,
            ):
                break
        found = re.search(r":=\s*by\b", line)
        if found:
            by_index = index
            by_match = found
            break
    if by_index is None:
        fail("NO_BY_BLOCK", f"声明 {decl!r} 中找不到 `:= by` 块。")

    block_end = by_index + 1
    while block_end < len(masked_lines):
        raw = raw_lines[block_end] if block_end < len(raw_lines) else ""
        if raw.strip() == "":
            block_end += 1
            continue
        indent = _visual_indent(re.match(r"^[ \t]*", raw).group(0))
        if masked_lines[block_end].strip() == "":
            # Comment-only line: inside the proof it belongs to the block; at
            # or left of the declaration indentation it marks the next item.
            if indent <= decl_indent:
                break
            block_end += 1
            continue
        if indent <= decl_indent:
            break
        block_end += 1

    step_starts = []
    for index in range(by_index, block_end):
        line = masked_lines[index]
        match = HAVE_RE.match(line)
        if not match:
            continue
        name = match.group("name")
        if name in {":", ":=", "(", "["}:
            continue
        step_starts.append({
            "index": index,
            "line": index + 1,
            "name": name,
            "indent": _visual_indent(match.group("indent")),
        })

    steps = []
    for position, step in enumerate(step_starts):
        end_index = block_end
        for later in step_starts[position + 1:]:
            if later["indent"] <= step["indent"]:
                end_index = later["index"]
                break
        while end_index > step["index"] + 1 and raw_lines[end_index - 1].strip() == "":
            end_index -= 1
        statement = "\n".join(raw_lines[step["index"]:end_index]).strip()
        note_lines = _find_note_lines(raw_lines, step["index"], by_index)
        steps.append({
            "index": position + 1,
            "name": step["name"],
            "line": step["line"],
            "end_line": end_index,
            "indent": step["indent"],
            "note_lines": note_lines,
            "statement": statement,
        })

    return {
        "ok": True,
        "action": "steps",
        "file": relative_display(root, file_path),
        "decl": decl,
        "decl_line": declaration["line"],
        "by_line": by_index + 1,
        "block_end_line": min(block_end, len(raw_lines)),
        "steps": steps,
    }


def _latex_escape(value):
    replacements = [
        ("\\", r"\textbackslash{}"),
        ("&", r"\&"),
        ("%", r"\%"),
        ("$", r"\$"),
        ("#", r"\#"),
        ("_", r"\_"),
        ("{", r"\{"),
        ("}", r"\}"),
        ("~", r"\textasciitilde{}"),
        ("^", r"\textasciicircum{}"),
    ]
    result = str(value)
    for source, target in replacements:
        result = result.replace(source, target)
    return result


def sync_latex(args):
    root = require_root(args.root)
    file_path = require_under_root(root, resolve_path(root, args.file, must_exist=True), "file")
    if not args.decl:
        fail("DECL_REQUIRED", "sync latex 需要 --decl。")
    extracted = extract_steps(root, file_path, args.decl)
    lines = [
        r"\begin{proof}",
        f"% Lean 声明：{args.decl}（{extracted['file']}:{extracted['decl_line']}）",
        f"% 由 leannote_sync 依据真实 `:= by` 块生成；请按笔记原文改写占位说明，不要照抄 Lean 代码。",
    ]
    if not extracted["steps"]:
        lines.append(r"\textit{（该声明中没有具名 have；请手工补写证明结构。）}")
    for step in extracted["steps"]:
        if step["note_lines"]:
            source = f"LaTeX 第 {step['note_lines']['start']}--{step['note_lines']['end']} 行"
        else:
            source = "LaTeX 行号未标注"
        lines.append("")
        lines.append(
            rf"\textbf{{Step {step['index']}}}（对应 Lean \texttt{{{_latex_escape(step['name'])}}}，"
            rf"{source}）："
        )
        first_line = step["statement"].splitlines()[0] if step["statement"] else ""
        lines.append(f"% Lean 第 {step['line']} 行：{first_line[:160]}")
        lines.append(r"\textit{（在此按笔记原文重写这一步的论证；Lean 的对应步骤是 "
                     rf"\texttt{{{_latex_escape(step['name'])}}}。）}}")
    lines.append("")
    lines.append(r"\end{proof}")
    return {
        "ok": True,
        "action": "latex",
        "file": extracted["file"],
        "decl": args.decl,
        "decl_line": extracted["decl_line"],
        "by_line": extracted["by_line"],
        "steps": extracted["steps"],
        "latex": "\n".join(lines),
        "written": False,
    }


def _sanitize_label(value):
    if ":" in value:
        value = value.split(":", 1)[1]
    sanitized = re.sub(r"[^0-9A-Za-z_\u4e00-\u9fff]", "_", value)
    return sanitized.strip("_")


def expected_decl_name(row):
    if row.get("lean_decl"):
        return row["lean_decl"]
    label = row.get("latex_label") or ""
    kind = (row.get("latex_type") or "theorem").rstrip("*")
    sanitized = _sanitize_label(label)
    return f"{kind}_{sanitized}" if sanitized else ""


def sync_diff(args):
    root = require_root(args.root)
    file_path = require_under_root(root, resolve_path(root, args.file, must_exist=True), "file")
    relative_file = relative_display(root, file_path)
    module = args.module
    if not module:
        parts = Path(relative_file).parts
        if len(parts) >= 2 and parts[0] == "MathNote":
            module = parts[1]
        else:
            fail("MODULE_REQUIRED", "无法从 file 路径推导 module；请显式传 module。")
    module = validate_module(module)
    path, data = load_ledger(root, module)
    rows = [
        row for row in data["environments"]
        if row.get("lean_file") and os.path.normpath(row["lean_file"]) == os.path.normpath(relative_file)
    ]
    declarations = parse_lean_declarations(file_path)
    matched = []
    missing = []
    matched_names = set()
    for row in rows:
        expected = expected_decl_name(row)
        found = find_declaration(declarations, expected) if expected else []
        if found:
            matched.append({
                "latex_label": row.get("latex_label"),
                "expected_decl": expected,
                "actual_decl": found[0]["full"],
                "line": found[0]["line"],
            })
            matched_names.add((found[0]["full"], found[0]["line"]))
        else:
            missing.append({
                "latex_label": row.get("latex_label"),
                "expected_decl": expected,
                "line_start": row.get("line_start"),
                "line_end": row.get("line_end"),
            })
    extra = [
        {
            "name": declaration["full"],
            "short": declaration["short"],
            "kind": declaration["kind"],
            "line": declaration["line"],
        }
        for declaration in declarations
        if (declaration["full"], declaration["line"]) not in matched_names
    ]
    return {
        "ok": True,
        "action": "diff",
        "file": relative_file,
        "module": module,
        "ledger": to_posix(path),
        "ledger_rows": len(rows),
        "matched_count": len(matched),
        "matched": matched,
        "missing": missing,
        "extra": extra,
        "unassigned_rows": sum(1 for row in data["environments"] if not row.get("lean_file")),
    }


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

class JSONArgumentParser(argparse.ArgumentParser):
    def error(self, message):
        emit({
            "ok": False,
            "code": "BAD_ARGS",
            "error": message,
            "details": {"usage": self.format_usage().strip()},
        })
        raise SystemExit(2)


def build_parser():
    parser = JSONArgumentParser(prog="leannote.py", description=__doc__)
    parser.add_argument("--version", action="version", version=f"leannote {VERSION}")
    subparsers = parser.add_subparsers(dest="command", required=True)

    scan = subparsers.add_parser("scan")
    scan.add_argument("--note", required=True)
    scan.add_argument("--root", default="")
    scan.add_argument("--action", choices=["scan", "labels"], default="scan")

    ledger = subparsers.add_parser("ledger")
    ledger.add_argument("--action", required=True,
                        choices=["init", "record", "query", "verify", "status"])
    ledger.add_argument("--root", required=True)
    ledger.add_argument("--module", required=True)
    ledger.add_argument("--note", default="")
    ledger.add_argument("--chapter", default="")
    ledger.add_argument("--label", default="")
    ledger.add_argument("--decl", default="")
    ledger.add_argument("--file", default="")
    ledger.add_argument("--steps", default="")
    ledger.add_argument("--issue", default=None)
    ledger.add_argument("--status", default="")
    ledger.add_argument("--limit", type=int, default=200)
    ledger.add_argument("--force", action="store_true")

    check = subparsers.add_parser("check")
    check.add_argument("--action", required=True,
                       choices=["sorry", "build", "axioms", "gate", "status"])
    check.add_argument("--root", required=True)
    check.add_argument("--file", default="")
    check.add_argument("--module", default="")
    check.add_argument("--decl", default="")
    check.add_argument("--timeout", type=int, default=1200)

    sync = subparsers.add_parser("sync")
    sync.add_argument("--action", required=True, choices=["steps", "latex", "diff"])
    sync.add_argument("--root", required=True)
    sync.add_argument("--file", required=True)
    sync.add_argument("--decl", default="")
    sync.add_argument("--module", default="")

    return parser


def dispatch(args):
    if args.command == "scan":
        note = resolve_path(args.root or None, args.note, must_exist=True, kind="file") \
            if args.root else resolve_path(None, args.note, must_exist=True, kind="file")
        if args.action == "labels":
            result = list_labels(note)
            result.update({"ok": True, "action": "labels"})
            return result
        result = parse_note(note)
        result.update({"ok": True, "action": "scan"})
        return result
    if args.command == "ledger":
        actions = {
            "init": ledger_init,
            "record": ledger_record,
            "verify": ledger_verify,
            "query": ledger_query,
            "status": ledger_status,
        }
        return actions[args.action](args)
    if args.command == "check":
        actions = {
            "sorry": check_sorry,
            "build": lambda value: do_build(require_root(value.root), value),
            "axioms": check_axioms,
            "gate": check_gate,
            "status": check_status,
        }
        return actions[args.action](args)
    if args.command == "sync":
        actions = {
            "steps": lambda value: extract_steps(
                require_root(value.root),
                require_under_root(require_root(value.root),
                                   resolve_path(value.root, value.file, must_exist=True), "file"),
                value.decl,
            ),
            "latex": sync_latex,
            "diff": sync_diff,
        }
        result = actions[args.action](args)
        return result
    fail("UNKNOWN_COMMAND", f"未知命令: {args.command}")


def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        result = dispatch(args)
        emit(result)
    except SystemExit:
        raise
    except Exception as error:  # noqa: BLE001 - the engine must return JSON on any failure
        traceback.print_exc(file=sys.stderr)
        emit({
            "ok": False,
            "code": "INTERNAL_ERROR",
            "error": f"{type(error).__name__}: {error}",
            "details": {},
        })
        raise SystemExit(3)


if __name__ == "__main__":
    main()
