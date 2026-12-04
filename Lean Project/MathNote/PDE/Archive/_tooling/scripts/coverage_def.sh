#!/bin/bash
# 定义类/例子类 label 覆盖率（definition:, example:, examples:, remark:）
set -u
ROOT="/home/sk2063/Math Project/Lean Project"
cd "$ROOT"
TEXDIR="/home/sk2063/Math Project/LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05"

tmp=$(mktemp)
grep -rhoE '\\label\{(definition|example|examples|remark):ch05[^}]*\}' "$TEXDIR" \
  | sed 's/\\label{//; s/}//' | sort -u > "$tmp"
total=$(wc -l < "$tmp")
found=0
missing=0
while IFS= read -r l; do
  if grep -rqF "$l" MathNote/PDE/ 2>/dev/null; then
    found=$((found+1))
  else
    echo "MISSING  $l"
    missing=$((missing+1))
  fi
done < "$tmp"
rm -f "$tmp"
echo "---"
echo "定义/例子/注 类 label 总数: $total"
echo "已引用: $found   未引用: $missing"
