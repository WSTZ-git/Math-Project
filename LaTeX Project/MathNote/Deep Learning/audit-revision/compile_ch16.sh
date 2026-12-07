#!/bin/bash
cd '/home/sk2063/Math Project/LaTeX Project/MathNote/Deep Learning/contents' || exit 99
rm -f chapter-16.aux chapter-16.log chapter-16.out chapter-16.toc chapter-16.pdf
xelatex -interaction=nonstopmode -halt-on-error chapter-16.tex > /tmp/ch16-run1.out 2>&1
rc1=$?
xelatex -interaction=nonstopmode -halt-on-error chapter-16.tex > /tmp/ch16-run2.out 2>&1
rc2=$?
echo "rc1=$rc1 rc2=$rc2"
if [ -f chapter-16.pdf ]; then
  pdfinfo chapter-16.pdf | grep -E 'Pages|Page size'
fi
echo '--- errors ---'
grep -n '^!' chapter-16.log | head -20
echo '--- undefined refs ---'
grep -n 'undefined' chapter-16.log | head -20
echo '--- overfull (count) ---'
grep -c 'Overfull' chapter-16.log
echo '--- warnings tail ---'
grep -n 'LaTeX Warning' chapter-16.log | tail -20
