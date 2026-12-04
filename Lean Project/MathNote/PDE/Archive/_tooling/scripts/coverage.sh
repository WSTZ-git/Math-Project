#!/bin/bash
set -u
LATEX="/home/sk2063/Math Project/LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05"
PDE="/home/sk2063/Math Project/Lean Project/MathNote/PDE"
cd "$LATEX" || exit 1

grep -hoE '\\label\{[^}]*\}' section-*.tex | sed -E 's/\\label\{([^}]*)\}/\1/' | sort -u \
  | grep -E '^(theorem|proposition|lemma|corollary):' > /tmp/tl.txt
echo "定理类 label 总数: $(wc -l < /tmp/tl.txt)"

miss=0; hit=0
while read -r lb; do
  if grep -rqF --include='*.lean' "$lb" "$PDE" 2>/dev/null; then
    hit=$((hit+1))
  else
    miss=$((miss+1)); echo "MISSING  $lb"
  fi
done < /tmp/tl.txt
echo "已引用: $hit   未引用: $miss"
