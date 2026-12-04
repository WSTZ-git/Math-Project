#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Build derived plugin assets from the canonical engine and prompt sources.

Outputs (all inside this master folder):
  plugin/assets/check.py
  plugin/skills/pdf-latex-rebuild/SKILL.md
  plugin/skills/pdf-latex-rebuild/references/spec-v13.md
  plugin/skills/pdf-latex-rebuild/references/spec-v14.md
  plugin/skills/pdf-latex-rebuild/references/LEDGERS.md
  plugin/assets/BUILD_INFO.json
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import shutil
import sys
from pathlib import Path

MASTER = Path(__file__).resolve().parent.parent
ENGINE = MASTER / "engine" / "check.py"
SKILL_DIR = MASTER / "plugin" / "skills" / "pdf-latex-rebuild"
V13 = MASTER / "src" / "v13-baseline.txt"
V14 = MASTER / "src" / "v14-complete.txt"


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def load_engine():
    spec = importlib.util.spec_from_file_location("pdfbook_engine_build", ENGINE)
    module = importlib.util.module_from_spec(spec)
    sys.modules["pdfbook_engine_build"] = module
    spec.loader.exec_module(module)
    return module


def build_ledgers(eng):
    lines = [
        "# 台账字段（audit/*.csv）",
        "",
        "所有台账由 `check.py audit record` 写入：字段缺失、状态非法、外键不存在、引文回验失败都会被拒绝。",
        "不要手工编辑 CSV；确需修正时用 `record replace=true` 保留审计轨迹。",
        "",
        "通用自动列：",
        "",
        "| 列 | 含义 |",
        "|---|---|",
        "| `source_sha256` | 写入时的原书 PDF SHA-256；用于识别过期证据 |",
        "| `recorded_at` | 写入时间（ISO） |",
        "| `quote_status` | 引文回验结果：`PASS` / `UNVERIFIED_NO_TEXT`（仅带图像证据的扫描页） |",
        "| `quote_score` | 规范化逐字匹配的相似度；`PASS` 时通常为 1.0 |",
        "| `page_text_sha256` | 对应物理页文本哈希；页文本变化即失效 |",
        "",
    ]
    quote_kinds = []
    for kind, spec in eng.LEDGERS.items():
        lines.append("## `%s` → `%s`" % (kind, spec["file"]))
        lines.append("")
        lines.append("- 主键：`%s`" % spec["key"])
        lines.append("- 状态允许值：%s" % "、".join("`%s`" % s for s in spec["statuses"]))
        q = spec.get("quote")
        if q:
            quote_kinds.append(kind)
            lines.append("- 引文回验：`%s`（物理页 `%s`）——必须是该页逐字原文，否则拒绝写入。"
                         % (q["field"], q["page_field"]))
        lines.append("")
        columns = list(spec["columns"])
        columns += [c for c in eng.ledger_header(kind) if c not in columns]
        lines.append("| 列 | 必填 | 说明 |")
        lines.append("|---|---|---|")
        for col in columns:
            required = "是" if col in spec["required"] else ""
            lines.append("| `%s` | %s | |" % (col, required))
        lines.append("")
    lines.append("## 引文回验覆盖")
    lines.append("")
    lines.append("以下台账的引文必须逐字来自原页：%s。" % "、".join("`%s`" % k for k in quote_kinds))
    lines.append("扫描页（无文本层）无法自动回验，记录必须附 `evidence` 页面图像路径，状态为 `UNVERIFIED_NO_TEXT`；"
                 "这不等于 PASS，交付时须在 DELIVERY-NOTES 中列出。")
    lines.append("")
    return "\n".join(lines)


def build_skill(contract, v14_text, v13_text, ledgers_note):
    delta = """
---

# v13 基线差异（faithful 模式）

当 `texbook.json` 的 `mode` 为 `faithful` 时执行 v13：**不补写证明、习题解答、教学注解**。
原书的“略去证明”“类似地”“留给读者”照实翻译。引擎在 faithful 模式下关闭 proof/condition/supplement 的补写门槛，
但内容完整、语义环境、引用、图、文献、逐页验收仍全部适用。完整 v13 文本见 `references/spec-v13.md`。
v14 是默认模式（`mode=complete`），见 `references/spec-v14.md`。
""".strip()
    parts = [
        contract.rstrip(),
        "",
        "---",
        "",
        "# 规范全文（v14：完整翻译、语义结构化重构、全证明补全与教学注解）",
        "",
        "> 以下文本逐字来自用户提供的规范文件，具有约束力。示例中的页码、编号、路径均为格式示范，"
        "不是本书事实；必须以真实原页与台账为准。",
        "",
        v14_text.strip(),
        "",
        delta,
        "",
        "---",
        "",
        "# 参考文件",
        "",
        "- `references/spec-v14.md`：v14 规范逐字副本",
        "- `references/spec-v13.md`：v13 忠实基线逐字副本",
        "- `references/LEDGERS.md`：全部台账字段与状态",
        "- `references/TOOLS.md`：四个工具的调用示例与错误处理",
        "",
    ]
    return "\n".join(parts)


def main():
    if not ENGINE.is_file():
        raise SystemExit("missing engine: %s" % ENGINE)
    if not V14.is_file() or not V13.is_file():
        raise SystemExit("missing prompt sources under src/")
    eng = load_engine()

    plugin_dir = MASTER / "plugin"
    (plugin_dir / "assets").mkdir(parents=True, exist_ok=True)
    (SKILL_DIR / "references").mkdir(parents=True, exist_ok=True)

    shutil.copyfile(ENGINE, plugin_dir / "assets" / "check.py")
    shutil.copyfile(V13, SKILL_DIR / "references" / "spec-v13.md")
    shutil.copyfile(V14, SKILL_DIR / "references" / "spec-v14.md")

    ledgers = build_ledgers(eng)
    (SKILL_DIR / "references" / "LEDGERS.md").write_text(ledgers, encoding="utf-8", newline="\n")

    contract = (SKILL_DIR / "OPERATING-CONTRACT.md").read_text(encoding="utf-8-sig")
    v14_text = V14.read_text(encoding="utf-8-sig")
    v13_text = V13.read_text(encoding="utf-8-sig")
    skill = build_skill(contract, v14_text, v13_text, ledgers)
    (SKILL_DIR / "SKILL.md").write_text(skill, encoding="utf-8", newline="\n")

    info = {
        "engine_version": eng.ENGINE_VERSION,
        "built_at": eng.iso_now(),
        "engine_sha256": sha256(ENGINE),
        "skill_sha256": sha256(SKILL_DIR / "SKILL.md"),
        "skill_chars": len(skill),
        "spec_v14_sha256": sha256(V14),
        "spec_v13_sha256": sha256(V13),
        "ledgers_sha256": sha256(SKILL_DIR / "references" / "LEDGERS.md"),
        "sources": {
            "v13": str(V13.relative_to(MASTER)),
            "v14": str(V14.relative_to(MASTER)),
        },
    }
    figure_dir = plugin_dir / "assets" / "elegantbook" / "figure"
    figure_assets = {p.name: sha256(p) for p in sorted(figure_dir.glob("*.png"))}
    info["figure_assets"] = figure_assets
    missing_assets = [name for name in ("blank-photo.png", "cover.png", "logo-blue.png")
                      if name not in figure_assets]
    info["missing_figure_assets"] = missing_assets
    (plugin_dir / "assets" / "BUILD_INFO.json").write_text(
        json.dumps(info, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(info, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
