#!/bin/bash
# 单文件检查。用法：bash check-one.sh MathNote/PDE/WeakDeriv/Sobolev.lean
set -u
export PATH="$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin"
cd "/home/sk2063/Math Project/Lean Project" || exit 1
timeout 900 lake env lean "$1" 2>&1 | grep -E ': error|error:' || echo "no error"
