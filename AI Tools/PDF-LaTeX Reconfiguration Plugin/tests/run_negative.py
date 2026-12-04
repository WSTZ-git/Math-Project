#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Negative controls: the linter and the completion gate must reject violations.

Prerequisite: tests/run_fixture.py has produced tests/fixtures/book-a.
"""

from __future__ import annotations

import importlib.util
import shutil
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")

MASTER = Path(__file__).resolve().parent.parent
ENGINE = MASTER / "engine" / "check.py"
BOOK = MASTER / "tests" / "fixtures" / "book-a"
WORK = MASTER / "work"

spec = importlib.util.spec_from_file_location("pdfbook_engine_negative", ENGINE)
eng = importlib.util.module_from_spec(spec)
sys.modules["pdfbook_engine_negative"] = eng
spec.loader.exec_module(eng)

FAILURES = []


def check(condition, label, detail=""):
    if condition:
        print("PASS  %s" % label)
    else:
        FAILURES.append(label)
        print("FAIL  %s  %s" % (label, detail))


def fresh_copy(name):
    target = WORK / name
    if target.exists():
        shutil.rmtree(target)
    shutil.copytree(BOOK, target)
    return target


def main():
    if not (BOOK / "texbook.json").exists():
        print("book-a missing; run tests/run_fixture.py first")
        return 2

    print("== linter negative controls ==")
    root = fresh_copy("negative-lint")
    section = root / "contents" / "Chapter-01" / "section-02.tex"
    text = eng.read_text(section)
    injected = r"""
\begin{problem}
手写 problem 环境应被拒绝。
\end{problem}
\label{thm:bad-prefix}
$$\epsilon$$
参见 \cref {definition:ch01-紧子集}。
定理 1.1 是手写定位引用。
\begin{theorem}{名称}{label}
测试
\end{theorem}
"""
    text = text.replace("\\end{document}", injected + "\n\\end{document}")
    eng.write_text(section, text)
    section1 = root / "contents" / "Chapter-01" / "section-01.tex"
    text1 = eng.read_text(section1)
    text1 = text1.replace("% SUPPLEMENT: parent=definition:ch01-紧子集; kind=motivation\n", "")
    eng.write_text(section1, text1)
    main = eng.read_text(root / "main.tex")
    main = main.replace("\\begin{document}", "\\HideEnvContenttrue\n\\begin{document}", 1)
    eng.write_text(root / "main.tex", main)

    report = eng.run_check(root, write_report=True)
    rules = {finding["rule"] for finding in report["findings"]}
    expected = {
        "MATH-001": "$$ 禁用",
        "MATH-005": "\\epsilon 残留",
        "ENV-002": "problem 禁用",
        "ENV-010": "定理环境 {名称}{label}",
        "XREF-003": "\\cref 前空格",
        "XREF-010": "手写编号候选",
        "LABEL-004": "旧缩写前缀",
        "SUP-001": "缺少 SUPPLEMENT 标记",
        "TPL-003": "HideEnvContenttrue",
    }
    for rule, label in expected.items():
        check(rule in rules, "detects %s (%s)" % (rule, label),
              "found: " + ", ".join(sorted(rules)))

    print("== gate negative controls ==")
    gate_root = fresh_copy("negative-gate")
    coverage_path = eng.ledger_path(gate_root, "coverage")
    rows = eng.read_csv(coverage_path)
    rows = [row for row in rows if str(row.get("page")) != "2"]
    eng.write_csv(coverage_path, eng.ledger_header("coverage"), rows)
    requirements_path = eng.ledger_path(gate_root, "requirements")
    req_rows = eng.read_csv(requirements_path)
    if req_rows:
        req_rows[0]["status"] = "FAIL"
        eng.write_csv(requirements_path, eng.ledger_header("requirements"), req_rows)
    gate = eng.run_gate(gate_root)
    codes = {blocker["code"] for blocker in gate["blockers"]}
    check(gate["passed"] is False, "gate refuses an incomplete project")
    check("COVERAGE_MISSING" in codes, "gate blocks missing source page",
          json_codes(codes))
    check("REQUIREMENT_NOT_PASS" in codes, "gate blocks a FAIL requirement",
          json_codes(codes))

    print()
    if FAILURES:
        print("RESULT: FAIL (%d)" % len(FAILURES))
        return 1
    print("RESULT: PASS")
    return 0


def json_codes(codes):
    return ", ".join(sorted(codes))[:500]


if __name__ == "__main__":
    sys.exit(main())
