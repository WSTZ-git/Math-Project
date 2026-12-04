#!/bin/bash
set -u
L="/home/sk2063/Math Project/LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05"
PDE="/home/sk2063/Math Project/Lean Project/MathNote/PDE"
cd "$L" || exit 1

echo "########## section-08 的 subsection 结构 ##########"
grep -nE '^\\\\(sub)*section\{' section-08.tex | head -20
echo
echo "########## 各文件环境计数（theorem/prop/lemma/cor/def/example/remark）##########"
for f in section-*.tex; do
  t=$(grep -cE '^\\begin\{(theorem|proposition|lemma|corollary)\}' "$f")
  d=$(grep -cE '^\\begin\{definition\}' "$f")
  e=$(grep -cE '^\\begin\{(example|examples)\}' "$f")
  r=$(grep -cE '^\\begin\{remark\}' "$f")
  printf "%-16s thm/prop/lem/cor=%-3s def=%-3s ex=%-3s rmk=%-3s\n" "$f" "$t" "$d" "$e" "$r"
done
echo
echo "########## 全部 definition / example 的 label ##########"
grep -hoE '\\label\{[^}]*\}' section-*.tex | sed -E 's/\\label\{([^}]*)\}/\1/' | sort -u \
  | grep -E '^(definition|example|examples):' > /tmp/dl.txt
wc -l < /tmp/dl.txt | xargs echo "definition/example label 数:"
echo "--- 未出现在 Lean 中的 ---"
while read -r lb; do
  grep -rqF --include='*.lean' "$lb" "$PDE" 2>/dev/null || echo "MISSING  $lb"
done < /tmp/dl.txt
