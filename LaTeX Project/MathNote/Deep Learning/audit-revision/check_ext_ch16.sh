#!/bin/bash
cd '/home/sk2063/Math Project/LaTeX Project/MathNote/Deep Learning/contents' || exit 1
for l in chapter:ch15-离散潜变量 chapter:ch17-生成对抗网络 chapter:ch18-标准化流 chapter:ch19-自编码器 chapter:ch20-扩散模型 definition:ch19-变分自编码器 definition:ch19-摊销推理 section:ch03-多元Gauss分布 subsection:ch19-重参数化; do
  printf '%s -> ' "$l"
  grep -rl "label{$l}" --include='*.tex' . | grep -v 'chapter-16.tex' | grep -v 'Chapter-16/' | head -1
done
