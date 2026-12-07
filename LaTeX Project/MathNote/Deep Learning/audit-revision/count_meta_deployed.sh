#!/bin/bash
cd '/home/sk2063/Math Project/LaTeX Project/MathNote/Deep Learning/contents' || exit 1
for f in chapter-16.tex Chapter-16/section-01.tex Chapter-16/section-02.tex Chapter-16/section-03.tex Chapter-16/section-04.tex Chapter-16/section-05.tex; do
  n=$(grep -o '原书\|本书\|本稿\|笔者\|译者\|重构\|补写\|原文\|新增' "$f" | wc -l)
  echo "$f : $n"
done
echo 'TOTAL:'
grep -o '原书\|本书\|本稿\|笔者\|译者\|重构\|补写\|原文\|新增' chapter-16.tex Chapter-16/section-0*.tex | wc -l
