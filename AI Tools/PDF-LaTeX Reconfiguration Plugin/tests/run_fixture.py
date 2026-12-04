#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""End-to-end fixture test for the PDF->LaTeX reconstruction engine.

It builds a small book project from tests/fixtures/reconstruction, compiles it
with XeLaTeX, records every audit ledger through the engine (so every quote is
verified against the real source PDF), then asserts that check/seal/gate behave.

Run:
    <bundled-python> tests/run_fixture.py
Exit code 0 means every assertion passed.
"""

from __future__ import annotations

import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
sys.stderr.reconfigure(encoding="utf-8")

MASTER = Path(__file__).resolve().parent.parent
ENGINE_PATH = MASTER / "engine" / "check.py"
FIXTURES = MASTER / "tests" / "fixtures"
RECON = FIXTURES / "reconstruction"
SOURCE = FIXTURES / "source-book.pdf"
ROOT = FIXTURES / "book-a"

spec = importlib.util.spec_from_file_location("pdfbook_engine", ENGINE_PATH)
eng = importlib.util.module_from_spec(spec)
sys.modules["pdfbook_engine"] = eng
spec.loader.exec_module(eng)

FAILURES = []


def check(condition, label, detail=""):
    if condition:
        print("PASS  %s" % label)
        return True
    FAILURES.append({"label": label, "detail": detail})
    print("FAIL  %s  %s" % (label, detail))
    return False


def compile_book(root, passes=2):
    for index in range(passes):
        proc = subprocess.run(
            ["xelatex", "-interaction=nonstopmode", "-halt-on-error", "main.tex"],
            cwd=str(root), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if proc.returncode != 0:
            tail = proc.stdout.decode("utf-8", "replace").splitlines()[-25:]
            raise RuntimeError("xelatex pass %d failed:\n%s" % (index + 1, "\n".join(tail)))


def final_pdf_pages(root):
    pdf = eng.final_pdf_path(root)
    rc, raw, err = eng.run_cmd(
        [eng.require_tool("pdftotext"), "-layout", "-enc", "UTF-8", eng.ascii_path(pdf), "-"],
        timeout=300,
    )
    if rc != 0:
        raise RuntimeError("pdftotext failed: " + (err or raw))
    return raw.split("\f")


def make_objects():
    return [
        {
            "object_id": "obj-ch01-def-compact", "physical_page": "1", "printed_page": "",
            "region": "§1", "chapter": "1", "section": "1.1", "orig_type": "Definition",
            "orig_number": "1.1", "orig_name": "Compact subset",
            "excerpt": "A subset K of a topological space X is called compact if every open cover of K admits a finite subcover.",
            "parent_id": "", "target_file": "contents/Chapter-01/section-01.tex",
            "target_env": "definition", "label": "definition:ch01-紧子集",
            "status": "PASS", "evidence": "audit/evidence/page-0001-150dpi.png",
        },
        {
            "object_id": "obj-ch01-thm-closed", "physical_page": "1", "printed_page": "",
            "region": "§1", "chapter": "1", "section": "1.1", "orig_type": "Theorem",
            "orig_number": "1.2", "orig_name": "Closed subsets of compact spaces",
            "excerpt": "Let X be a compact topological space and let F",
            "parent_id": "obj-ch01-def-compact", "target_file": "contents/Chapter-01/section-01.tex",
            "target_env": "theorem", "label": "theorem:ch01-闭子集",
            "status": "PASS", "evidence": "audit/evidence/page-0001-150dpi.png",
        },
        {
            "object_id": "obj-ch01-lem-image", "physical_page": "1", "printed_page": "",
            "region": "§2", "chapter": "1", "section": "1.2", "orig_type": "Lemma",
            "orig_number": "1.3", "orig_name": "Continuous image",
            "excerpt": "Then f(K) is compact in Y.",
            "parent_id": "", "target_file": "contents/Chapter-01/section-02.tex",
            "target_env": "lemma", "label": "lemma:ch01-连续像",
            "status": "PASS", "evidence": "audit/evidence/page-0001-150dpi.png",
        },
        {
            "object_id": "obj-ch01-ex-interval", "physical_page": "1", "printed_page": "",
            "region": "§2", "chapter": "1", "section": "1.2", "orig_type": "Example",
            "orig_number": "2.2", "orig_name": "",
            "excerpt": "The interval [0,1] is compact by the Heine",
            "parent_id": "", "target_file": "contents/Chapter-01/section-02.tex",
            "target_env": "example", "label": "example:ch01-区间",
            "status": "PASS", "evidence": "audit/evidence/page-0001-150dpi.png",
        },
        {
            "object_id": "obj-ch01-ex-01", "physical_page": "2", "printed_page": "",
            "region": "Exercises 1", "chapter": "1", "section": "1.2", "orig_type": "Exercise",
            "orig_number": "1", "orig_name": "",
            "excerpt": "Prove that every closed subset of a compact space is compact.",
            "parent_id": "", "target_file": "contents/Chapter-01/section-02.tex",
            "target_env": "exercise", "label": "exercise:ch01-01",
            "status": "PASS", "evidence": "audit/evidence/page-0002-150dpi.png",
        },
        {
            "object_id": "obj-ch01-ex-02", "physical_page": "2", "printed_page": "",
            "region": "Exercises 2", "chapter": "1", "section": "1.2", "orig_type": "Exercise",
            "orig_number": "2", "orig_name": "",
            "excerpt": "Show that a continuous image of a compact set is compact.",
            "parent_id": "", "target_file": "contents/Chapter-01/section-02.tex",
            "target_env": "exercise", "label": "exercise:ch01-02",
            "status": "PASS", "evidence": "audit/evidence/page-0002-150dpi.png",
        },
        {
            "object_id": "obj-ch01-fig-cover", "physical_page": "2", "printed_page": "",
            "region": "Figure 1", "chapter": "1", "section": "1.2", "orig_type": "Figure",
            "orig_number": "1", "orig_name": "",
            "excerpt": "A schematic of a compact set and an open cover.",
            "parent_id": "", "target_file": "contents/Chapter-01/section-02.tex",
            "target_env": "figure", "label": "figure:ch01-覆盖",
            "status": "PASS", "evidence": "image/fig-ch01-cover.png",
        },
        {
            "object_id": "obj-ch01-eq-cover", "physical_page": "1", "printed_page": "",
            "region": "§1 陈列式 (1)", "chapter": "1", "section": "1.1", "orig_type": "Equation",
            "orig_number": "1", "orig_name": "",
            "excerpt": "The following identity is used repeatedly",
            "parent_id": "", "target_file": "contents/Chapter-01/section-01.tex",
            "target_env": "align", "label": "align:ch01-覆盖",
            "status": "PASS", "evidence": "audit/evidence/page-0001-150dpi.png",
        },
    ]


def main():
    print("== reset project ==")
    if ROOT.exists():
        shutil.rmtree(ROOT)
    eng.init_project(ROOT, SOURCE, mode="complete", template_profile="custom")
    check((ROOT / "texbook.json").exists(), "init writes config")
    check((ROOT / "audit" / "source" / "index.json").exists(), "init builds source index")

    print("== install reconstruction ==")
    shutil.copyfile(RECON / "main.tex", ROOT / "main.tex")
    (ROOT / "contents").mkdir(exist_ok=True)
    for name in ("chapter-01.tex", "appendix-A.tex"):
        shutil.copyfile(RECON / "contents" / name, ROOT / "contents" / name)
    (ROOT / "contents" / "Chapter-01").mkdir(exist_ok=True)
    for name in ("section-01.tex", "section-02.tex"):
        shutil.copyfile(RECON / "contents" / "Chapter-01" / name,
                        ROOT / "contents" / "Chapter-01" / name)

    crop = eng.crop_figure(ROOT, 2, [0.355, 0.085, 0.645, 0.165], 300,
                           "image/fig-ch01-cover.png")
    check(crop["width"] == 756 and crop["height"] == 281, "figure crop dimensions",
          json.dumps(crop.get("bbox_pixels")))

    print("== compile ==")
    compile_book(ROOT, passes=2)
    check((ROOT / "main.pdf").is_file(), "final PDF exists")
    pdf_info = eng.final_pdf_report(ROOT, eng.load_config(ROOT))
    check(pdf_info["pages"] and pdf_info["pages"] >= 5, "final PDF has pages",
          str(pdf_info["pages"]))
    check(not pdf_info["placeholders"], "final PDF has no ??/TODO",
          json.dumps(pdf_info["placeholders"][:3], ensure_ascii=False))
    log = pdf_info.get("log") or {}
    check(log.get("error_count", 1) == 0, "build log has no errors",
          json.dumps(log.get("errors", [])[:3], ensure_ascii=False))

    links = eng.analyze_links(ROOT)
    check(links["supported"] is True, "PDF links parseable")
    check(links["link_count"] > 0 and links["unresolved_count"] == 0, "links resolved",
          json.dumps({"links": links["link_count"], "unresolved": links["unresolved_count"]}))

    print("== negative control: hallucinated quote is rejected ==")
    try:
        eng.record_rows(ROOT, "objects", [{
            "object_id": "obj-fake", "physical_page": "1", "chapter": "1",
            "orig_type": "Definition",
            "excerpt": "A subset K is called compact if every open cover has a countable subcover.",
            "target_file": "contents/Chapter-01/section-01.tex", "target_env": "definition",
            "label": "definition:fake", "status": "PASS",
        }])
        rejected = False
    except eng.EngineError as exc:
        rejected = exc.code == "RECORD_REJECTED"
    check(rejected, "fabricated quote rejected")

    print("== record source index evidence renders ==")
    for page in range(1, eng.load_index(ROOT)["pdf"]["pages"] + 1):
        eng.render_page(ROOT, page, 150)

    print("== record ledgers ==")
    objects = make_objects()
    eng.record_rows(ROOT, "objects", objects)

    coverage = [
        {"page": "1", "printed_page": "", "page_type": "content",
         "content_summary": "标题页、目录、第 1 章 §1–§2（定义、定理、引理、例）",
         "object_ids": "obj-ch01-def-compact;obj-ch01-thm-closed;obj-ch01-lem-image;obj-ch01-ex-interval",
         "target_file": "contents/Chapter-01/section-01.tex;contents/Chapter-01/section-02.tex",
         "final_pdf_page": "1-6", "evidence": "audit/evidence/page-0001-150dpi.png",
         "status": "PASS", "note": ""},
        {"page": "2", "printed_page": "", "page_type": "content",
         "content_summary": "图 1、习题 1–2、参考文献、附录 A",
         "object_ids": "obj-ch01-fig-cover;obj-ch01-ex-01;obj-ch01-ex-02",
         "target_file": "contents/Chapter-01/section-02.tex;contents/appendix-A.tex",
         "final_pdf_page": "6-9", "evidence": "audit/evidence/page-0002-150dpi.png",
         "status": "PASS", "note": ""},
    ]
    eng.record_rows(ROOT, "coverage", coverage)

    semantic = [
        {"segment_id": "seg-0001", "source_object_id": "obj-ch01-def-compact",
         "physical_page": "1", "region": "§1 第 1 段", "semantic_role": "definition",
         "basis": "原文以 is called compact if 引入概念，属完整定义",
         "src_excerpt": "A subset K of a topological space X is called compact if every open cover of K admits a finite subcover.",
         "target_object_ids": "obj-ch01-def-compact", "target_env": "definition",
         "parent_object": "", "invented_title": "紧子集", "orig_number": "",
         "translated_number": "定义 1.1", "label": "definition:ch01-紧子集",
         "status": "PASS", "evidence": "contents/Chapter-01/section-01.tex:7"},
        {"segment_id": "seg-0002", "source_object_id": "obj-ch01-thm-closed",
         "physical_page": "1", "region": "§1", "semantic_role": "theorem",
         "basis": "原文有独立定理与 Proof",
         "src_excerpt": "Let X be a compact topological space and let F",
         "target_object_ids": "obj-ch01-thm-closed", "target_env": "theorem",
         "parent_object": "", "invented_title": "", "orig_number": "1.2",
         "translated_number": "定理 1.1", "label": "theorem:ch01-闭子集",
         "status": "PASS", "evidence": "contents/Chapter-01/section-01.tex:18"},
        {"segment_id": "seg-0003", "source_object_id": "obj-ch01-lem-image",
         "physical_page": "1", "region": "§2", "semantic_role": "lemma",
         "basis": "原文独立陈述并证明的辅助结论",
         "src_excerpt": "Then f(K) is compact in Y.",
         "target_object_ids": "obj-ch01-lem-image", "target_env": "lemma",
         "parent_object": "", "invented_title": "", "orig_number": "1.3",
         "translated_number": "引理 1.1", "label": "lemma:ch01-连续像",
         "status": "PASS", "evidence": "contents/Chapter-01/section-02.tex:7"},
        {"segment_id": "seg-0004", "source_object_id": "obj-ch01-ex-interval",
         "physical_page": "1", "region": "§2", "semantic_role": "example",
         "basis": "原文提供具体实例",
         "src_excerpt": "The interval [0,1] is compact by the Heine",
         "target_object_ids": "obj-ch01-ex-interval", "target_env": "example",
         "parent_object": "", "invented_title": "", "orig_number": "2.2",
         "translated_number": "例 1.1", "label": "example:ch01-区间",
         "status": "PASS", "evidence": "contents/Chapter-01/section-02.tex:20"},
    ]
    eng.record_rows(ROOT, "semantic", semantic)

    scan = eng.scan_project(ROOT, eng.load_config(ROOT))
    object_by_label = {o["label"]: o for o in objects}
    aux = eng.parse_aux(ROOT)
    xref_rows = []
    for index, ref in enumerate(scan["refs"], start=1):
        target = object_by_label.get(ref["arg"])
        if target is None:
            continue
        label_info = aux.get(ref["arg"], {})
        xref_rows.append({
            "xref_id": "xref-%04d" % index,
            "source_file": ref["file"],
            "source_line": str(ref["line"]),
            "physical_page": target["physical_page"],
            "region": "由目标对象反推的引用位置",
            "source_excerpt": target["excerpt"],
            "target_object_id": target["object_id"],
            "target_label": ref["arg"],
            "command": "\\" + ref["cmd"],
            "display_text": label_info.get("number", ""),
            "pdf_page": label_info.get("page", ""),
            "pdf_region": "目的地页",
            "expected_anchor": label_info.get("anchor", ""),
            "check_source": "PASS", "check_definition": "PASS",
            "check_display": "PASS", "check_jump": "PASS",
            "status": "PASS", "evidence": "audit/links.json",
        })
    check(bool(xref_rows), "source references discovered", str(len(xref_rows)))
    eng.record_rows(ROOT, "xrefs", xref_rows)

    figure_rel = "image/fig-ch01-cover.png"
    figure_row = {
        "figure_id": "fig-ch01-cover", "physical_page": "2", "orig_number": "1",
        "page_size": "595.276 x 841.89", "cropbox": "MediaBox", "rotation": "0",
        "coord_convention": "fractional top-left bbox over the page",
        "bbox": "0.355,0.085,0.645,0.165", "dpi": "300",
        "keep_elements": "矩形图示本体", "exclude_elements": "图题、正文、页码",
        "orig_caption": "A schematic of a compact set and an open cover.",
        "zh_caption": "紧集与开覆盖的示意图。", "png_path": figure_rel,
        "png_sha256": eng.sha256_file(ROOT / figure_rel), "final_pdf_page": "",
        "visual_check": "PASS", "status": "PASS",
        "evidence": "read_image 对照原页：图形完整、无残片",
    }
    eng.record_rows(ROOT, "figures", [figure_row])

    proofs = []
    rounds = {
        "round1": "逐行验证推导并补齐闭合性步骤，核对开覆盖构造。",
        "round2": "从目标倒查依赖，检查 $F$ 闭与 $X$ 紧的使用位置及边界情形。",
        "round3": "在定稿版本重新独立推演，核对 PDF 中编号与证明终点。",
    }
    for index, (parent, env, goal) in enumerate([
        ("theorem:ch01-闭子集", "proof", "证明紧空间的闭子集紧"),
        ("lemma:ch01-连续像", "proof", "证明连续像紧"),
        ("exercise:ch01-01", "solution", "给出习题 1 的完整证明"),
        ("exercise:ch01-02", "solution", "给出习题 2 的完整证明"),
    ], start=1):
        proofs.append({
            "task_id": "task-%04d" % index, "parent_object": parent,
            "physical_page": "1" if index <= 2 else "2",
            "orig_state": "complete" if index <= 2 else "exercise",
            "goal": goal, "target_env": env,
            "target_location": "contents/Chapter-01/section-0%d.tex" % (1 if index <= 2 else 2),
            "dependencies": "obj-ch01-def-compact",
            "complete": "yes", **rounds,
            "findings": "无", "fixes": "无", "status": "PASS",
            "evidence": "audit/checks.md#task-%04d" % index,
        })
    eng.record_rows(ROOT, "proofs", proofs)

    conditions = [
        {"condition_id": "cond-def-01", "parent_object": "definition:ch01-紧子集",
         "physical_page": "1", "orig_text": "A subset K of a topological space X is called compact",
         "zh_text": "设 X 为拓扑空间，K ⊆ X", "explicit_or_inherited": "显式",
         "category": "定义域条件", "motivation": "紧性是相对于环境空间 X 的性质",
         "role": "确定相对拓扑与覆盖的讨论范围", "used_in": "定义全文",
         "necessity": "必要条件：脱离 X 无法谈 K 的开覆盖",
         "counterexample": "无（定义性约定）", "remark_location": "定义后 remark",
         "status": "PASS", "evidence": "section-01.tex:13"},
        {"condition_id": "cond-thm-01", "parent_object": "theorem:ch01-闭子集",
         "physical_page": "1", "orig_text": "Let X be a compact topological space",
         "zh_text": "设 X 为紧拓扑空间", "explicit_or_inherited": "显式",
         "category": "对象性质", "motivation": "需要 X 的紧性从 X 的开覆盖取有限子覆盖",
         "role": "证明中用于合并覆盖并取有限子覆盖", "used_in": "proof 第 2 句",
         "necessity": "必要：X=ℝ 时闭子集 [0,∞) 不紧",
         "counterexample": "X=ℝ, F=[0,∞)", "remark_location": "定理后 remark",
         "status": "PASS", "evidence": "section-01.tex:24"},
        {"condition_id": "cond-thm-02", "parent_object": "theorem:ch01-闭子集",
         "physical_page": "1", "orig_text": "F ⊆ X be closed",
         "zh_text": "F ⊆ X 为闭集", "explicit_or_inherited": "显式",
         "category": "对象性质", "motivation": "闭性保证 X∖F 是开集，可与覆盖合并",
         "role": "构造 X 的开覆盖", "used_in": "proof 第 1 句",
         "necessity": "必要：否则 X∖F 不参与覆盖，无法用 X 的紧性",
         "counterexample": "取 F 非闭则不能保证 X∖F 开",
         "remark_location": "定理后 remark", "status": "PASS",
         "evidence": "section-01.tex:24"},
        {"condition_id": "cond-lem-01", "parent_object": "lemma:ch01-连续像",
         "physical_page": "1", "orig_text": "Let f : X → Y be continuous",
         "zh_text": "f: X → Y 连续", "explicit_or_inherited": "显式",
         "category": "映射性质", "motivation": "连续性保证开集的原像开",
         "role": "把 f(K) 的开覆盖拉回为 K 的开覆盖", "used_in": "proof 第 1 句",
         "necessity": "必要：不连续时原像未必开",
         "counterexample": "常义下的不连续双射可使紧集像不紧",
         "remark_location": "引理后 remark", "status": "PASS",
         "evidence": "section-02.tex:13"},
        {"condition_id": "cond-lem-02", "parent_object": "lemma:ch01-连续像",
         "physical_page": "1", "orig_text": "K ⊆ X be compact",
         "zh_text": "K ⊆ X 紧", "explicit_or_inherited": "显式",
         "category": "对象性质", "motivation": "需要 K 的有限子覆盖",
         "role": "取拉回覆盖的有限子覆盖", "used_in": "proof 第 2 句",
         "necessity": "必要：非紧 K 的连续像可以非紧",
         "counterexample": "K=(0,1), f=id", "remark_location": "引理后 remark",
         "status": "PASS", "evidence": "section-02.tex:13"},
    ]
    eng.record_rows(ROOT, "conditions", conditions)

    supplements = []
    for index, mark in enumerate(scan["markers"], start=1):
        supplements.append({
            "supplement_id": "sup-%04d" % index,
            "parent_object": mark["parent"],
            "location": "%s:%d" % (mark["file"], mark["line"]),
            "kind": mark["kind"],
            "basis": "依据原书定义/陈述独立撰写动机与条件说明；习题解为独立推导",
            "external_source": "", "history": "v1", "status": "PASS",
        })
    check(len(supplements) == 5, "supplement markers found", str(len(supplements)))
    eng.record_rows(ROOT, "supplements", supplements)

    dependencies = [
        {"edge_id": "edge-001", "from_id": "exercise:ch01-01", "to_id": "theorem:ch01-闭子集",
         "kind": "uses", "acyclic": "PASS", "evidence": "习题 1 复用定理 1 的论证", "status": "PASS"},
        {"edge_id": "edge-002", "from_id": "exercise:ch01-02", "to_id": "lemma:ch01-连续像",
         "kind": "uses", "acyclic": "PASS", "evidence": "习题 2 复用例 1 的论证", "status": "PASS"},
        {"edge_id": "edge-003", "from_id": "lemma:ch01-连续像", "to_id": "definition:ch01-紧子集",
         "kind": "uses", "acyclic": "PASS", "evidence": "引理使用紧性定义", "status": "PASS"},
    ]
    eng.record_rows(ROOT, "dependencies", dependencies)

    print("== record pdf-pages ==")
    pages = final_pdf_pages(ROOT)
    current_pdf_sha = eng.sha256_file(ROOT / "main.pdf")
    pdf_page_rows = []
    for index, chunk in enumerate(pages, start=1):
        if index > pdf_info["pages"]:
            break
        render = eng.render_final_page(ROOT, index, 200)
        text = " ".join(chunk.split())[:120]
        pdf_page_rows.append({
            "page": str(index), "pdf_sha256": render["pdf_sha256"],
            "render_path": render["relative_path"],
            "source_objects": "", "observation": text or "（空白页）",
            "issues": "", "status": "PASS",
            "evidence": "read_image 打开 %s" % render["relative_path"],
        })
    eng.record_rows(ROOT, "pdf_pages", pdf_page_rows)
    check(len(pdf_page_rows) == pdf_info["pages"], "all final PDF pages recorded")

    # locate the figure's final PDF page from the rendered text
    for index, chunk in enumerate(pages, start=1):
        if "紧集与开覆盖的示意图" in chunk:
            figure_row["final_pdf_page"] = str(index)
            break
    eng.record_rows(ROOT, "figures", [figure_row], replace=True)

    print("== requirements matrix ==")
    requirements = eng.read_csv(eng.ledger_path(ROOT, "requirements"))
    for row in requirements:
        row["status"] = "PASS"
        row["evidence_path"] = "tests/run_fixture.py + audit/check-report.json"
        row["note"] = "fixture 端到端测试"
    eng.record_rows(ROOT, "requirements", requirements, replace=True)

    print("== check ==")
    report = eng.run_check(ROOT, write_report=True)
    check(report["summary"]["errors"] == 0, "check has zero errors",
          json.dumps([f for f in report["findings"] if f["severity"] == "ERROR"][:6],
                     ensure_ascii=False))
    check(report["summary"]["hardcoded_unclassified"] == 0, "no unclassified hardcoded refs")

    print("== seal + gate ==")
    eng.write_text(ROOT / "audit" / "build-summary.txt",
                   "engine=pdfbook %s\ncommand=xelatex -interaction=nonstopmode main.tex (2 passes)\n"
                   "cwd=%s\nexit=0\npdf_sha256=%s\n"
                   % (eng.ENGINE_VERSION, ROOT, eng.sha256_file(ROOT / "main.pdf")))
    seal = eng.seal_project(ROOT)
    check(seal["build_inputs"] > 0, "seal records build inputs", str(seal["build_inputs"]))
    gate = eng.run_gate(ROOT)
    check(gate["passed"] is True, "gate passes on complete project",
          json.dumps(gate["blockers"][:8], ensure_ascii=False))

    print("== export after gate ==")
    export_dir = MASTER / "work" / "export-out"
    exported = eng.export_pdf(ROOT, str(export_dir), "fixture-book", overwrite=True)
    check(Path(exported["dest"]).is_file(), "gated PDF exported to chosen folder")
    check(exported["sha256"] == eng.sha256_file(ROOT / "main.pdf"), "exported PDF hash matches")

    print("== stale seal is detected ==")
    original = eng.read_text(ROOT / "main.tex")
    eng.write_text(ROOT / "main.tex", original + "\n% tamper\n")
    stale_gate = eng.run_gate(ROOT)
    codes = {b["code"] for b in stale_gate["blockers"]}
    check(stale_gate["passed"] is False and ("SEAL_STALE" in codes or "CHECK_ERRORS" in codes),
          "gate blocks after build input change", json.dumps(sorted(codes), ensure_ascii=False))
    eng.write_text(ROOT / "main.tex", original)

    print("== export is refused after a failed gate ==")
    try:
        eng.export_pdf(ROOT, str(MASTER / "work" / "export-out"), "fixture-book", overwrite=True)
        refused = False
    except eng.EngineError as exc:
        refused = exc.code in ("EXPORT_BLOCKED", "EXPORT_STALE")
    check(refused, "export refuses a stale/unverified PDF")

    print()
    if FAILURES:
        print("RESULT: FAIL (%d assertions)" % len(FAILURES))
        for item in FAILURES:
            print(" - %s :: %s" % (item["label"], item["detail"]))
        return 1
    print("RESULT: PASS")
    print(json.dumps({
        "project": str(ROOT),
        "check": report["summary"],
        "gate": {"passed": gate["passed"], "blockers": gate["blockers_total"]},
        "xrefs": len(xref_rows),
        "pdf_pages": len(pdf_page_rows),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        import traceback
        traceback.print_exc()
        print("RESULT: ERROR — %s" % exc)
        sys.exit(2)
