#!/bin/bash
cd /mnt/c/Users/32063/AppData/Local/Temp/dsh-work
for f in ch16t-chapter-16.tex ch16t-section-01.tex ch16t-section-02.tex ch16t-section-03.tex ch16t-section-04.tex ch16t-section-05.tex; do
  echo "== $f"
  grep -n '原书\|本书\|本稿\|笔者\|译者\|重构\|补写\|原文\|新增' "$f" || true
done
echo '--- total ---'
grep -o '原书\|本书\|本稿\|笔者\|译者\|重构\|补写\|原文\|新增' ch16t-chapter-16.tex ch16t-section-0*.tex | wc -l
