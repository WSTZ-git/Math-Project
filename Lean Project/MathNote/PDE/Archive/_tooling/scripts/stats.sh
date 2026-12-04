#!/bin/bash
# 逐文件行数 / sorry 数 / 声明数。
set -u
cd "/home/sk2063/Math Project/Lean Project/MathNote/PDE" || exit 1
printf "%-46s %7s %7s %7s\n" file lines sorries decls
T=0; S=0; D=0
while read -r f; do
  l=$(wc -l < "$f")
  s=$(grep -cE '^[[:space:]]*(·[[:space:]]*)?sorry[[:space:]]*$' "$f" || true)
  d=$(grep -cE '^(theorem|lemma|def|abbrev|instance|structure|class) ' "$f" || true)
  T=$((T+l)); S=$((S+s)); D=$((D+d))
  printf "%-46s %7d %7d %7d\n" "${f#./}" "$l" "$s" "$d"
done < <(find . -name '*.lean' | sort)
printf "%-46s %7d %7d %7d\n" TOTAL "$T" "$S" "$D"
