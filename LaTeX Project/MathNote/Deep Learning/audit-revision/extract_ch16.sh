#!/bin/bash
PDF='/mnt/d/Data/Mathematics Materials/深度学习 基础与概念 ([英] 克里斯托弗・毕晓普, [英] 休・毕晓普 著, 邹欣, 阮思捷, 刘志毅, 王树良 译) (Z-Library).pdf'
for i in $(seq 451 482); do
  pdftotext -f "$i" -l "$i" -layout "$PDF" "/tmp/dlpages/p$i.txt"
done
wc -c /tmp/dlpages/p45*.txt /tmp/dlpages/p46*.txt /tmp/dlpages/p47*.txt /tmp/dlpages/p48*.txt
