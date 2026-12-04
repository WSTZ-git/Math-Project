#!/bin/bash
set -eu
ROOT="/home/sk2063/Math Project/Lean Project"
SC="/home/sk2063/Math Project/Scratch_outside"
cd "$ROOT"

echo "=== 清理前：PDE 之外的 .lean ==="
find . -name '*.lean' -not -path './.lake/*' -not -path './MathNote/PDE/*'

mkdir -p "$SC"
# Scratch 目录整个移走（探针文件不应在工程内）
if [ -d Scratch ]; then
  mv Scratch "$SC/Scratch_$(date +%H%M%S)"
  echo "moved Scratch/"
fi
# 根目录杂项
for f in ScratchCheck.lean; do
  [ -e "$f" ] && mv "$f" "$SC/" && echo "moved $f"
done

echo "=== 清理后：PDE 之外的 .lean（应只剩库根 MathNote.lean / Paper.lean）==="
find . -name '*.lean' -not -path './.lake/*' -not -path './MathNote/PDE/*'

echo "=== 计数 ==="
echo "PDE 内: $(find MathNote/PDE -name '*.lean' | wc -l)"
echo "全工程: $(find . -name '*.lean' -not -path './.lake/*' | wc -l)"
