#!/bin/bash
set -u
L="/home/sk2063/Math Project/LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05"
cd "$L" || exit 1
echo "=== section-08 的 section/subsection ==="
grep -nE '\(sub\)?section\{' section-08.tex | head -30
echo "=== 行数 ==="
wc -l section-08.tex
echo "=== 第 180 行之后的环境分布 ==="
grep -nE '^\\begin\{(theorem|proposition|lemma|corollary|definition|example|remark)\}' section-08.tex | awk -F: '$1>=170'
