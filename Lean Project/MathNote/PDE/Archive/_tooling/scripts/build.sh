#!/bin/bash
# 全库构建（默认目标 MathNote）。用法：bash build.sh [模块名]
set -u
export PATH="$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin"
cd "/home/sk2063/Math Project/Lean Project" || exit 1
if [ $# -eq 0 ]; then timeout 3000 lake build 2>&1; else timeout 3000 lake build "$@" 2>&1; fi
