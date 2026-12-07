#!/bin/bash
set -e
SRC='/home/sk2063/Math Project/LaTeX Project/MathNote/Deep Learning/contents'
D=/mnt/c/Users/32063/AppData/Local/Temp/dsh-work
cp "$D/ch16t-chapter-16.tex" "$SRC/chapter-16.tex"
for i in 01 02 03 04 05; do
  cp "$D/ch16t-section-$i.tex" "$SRC/Chapter-16/section-$i.tex"
done
md5sum "$D/ch16t-chapter-16.tex" "$SRC/chapter-16.tex"
md5sum "$D/ch16t-section-01.tex" "$SRC/Chapter-16/section-01.tex"
wc -l "$SRC/chapter-16.tex" "$SRC"/Chapter-16/section-0*.tex
