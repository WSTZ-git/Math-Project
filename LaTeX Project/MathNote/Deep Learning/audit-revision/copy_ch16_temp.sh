#!/bin/bash
set -e
SRC='/home/sk2063/Math Project/LaTeX Project/MathNote/Deep Learning/contents'
D=/mnt/c/Users/32063/AppData/Local/Temp/dsh-work
cp "$SRC/chapter-16.tex" "$D/ch16t-chapter-16.tex"
for i in 01 02 03 04 05; do
  cp "$SRC/Chapter-16/section-$i.tex" "$D/ch16t-section-$i.tex"
done
md5sum "$SRC/chapter-16.tex" "$D/ch16t-chapter-16.tex" "$SRC/Chapter-16/section-01.tex" "$D/ch16t-section-01.tex"
wc -c "$D"/ch16t-*.tex
