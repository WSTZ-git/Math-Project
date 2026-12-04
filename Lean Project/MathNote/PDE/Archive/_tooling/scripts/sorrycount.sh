#!/bin/bash
# 统计 MathNote/PDE 下所有 .lean 的裸 sorry。
#
# 口径修正（2026-12-01，第十七轮）：
#   原正则 `^\s*(·\s*)?sorry\s*$` 只匹配「整行只有 sorry」，会漏掉
#   `:= by sorry`、`exact sorry`、`by sorry`、`; sorry` 等同一行还有其他内容的形式，
#   也会把 docstring 里出现的 “sorry” 误算（如果它单独成行）。
#   现在给三层：(1) 原「整行 sorry」明细（保持向后兼容）；
#   (2) 同行代码位 sorry 的补查；(3) Python 剥掉行注释/块注释/字符串后
#   按 `\bsorry\b` 计数的**权威口径**，合计以 (3) 为准。
set -u
cd "/home/sk2063/Math Project/Lean Project/MathNote/PDE" || exit 1
echo "--- 明细（整行 sorry） ---"
grep -rnE '^[[:space:]]*(·[[:space:]]*)?sorry[[:space:]]*$' --include='*.lean' . || echo "(none)"
echo "--- 明细（同行代码位 sorry） ---"
grep -rnE '(:=[[:space:]]*sorry|exact[[:space:]]+sorry|refine[[:space:]]+sorry|apply[[:space:]]+sorry|by[[:space:]]+sorry|[·;][[:space:]]*sorry)' --include='*.lean' . || echo "(none)"
echo "--- 明细（剥离注释后的 \\bsorry\\b，权威口径） ---"
python3 - <<'PY'
import re
import pathlib

hits = []
for p in sorted(pathlib.Path('.').rglob('*.lean')):
    src = p.read_text(encoding='utf-8', errors='replace')
    out = []
    i, n = 0, len(src)
    depth = 0  # 块注释嵌套深度（Lean 的 /- -/ 可嵌套）
    while i < n:
        c = src[i]
        if depth > 0:
            if src.startswith('/-', i):
                depth += 1
                i += 2
                continue
            if src.startswith('-/', i):
                depth -= 1
                i += 2
                continue
            if c == '\n':
                out.append('\n')
            else:
                out.append(' ')
            i += 1
            continue
        if src.startswith('--', i):
            while i < n and src[i] != '\n':
                i += 1
            continue
        if src.startswith('/-', i):
            depth = 1
            i += 2
            continue
        if c == '"':
            i += 1
            while i < n:
                if src[i] == '\\':
                    i += 2
                    continue
                if src[i] == '"':
                    i += 1
                    break
                if src[i] == '\n':
                    out.append('\n')
                i += 1
            continue
        out.append(c)
        i += 1
    code = ''.join(out)
    for m in re.finditer(r'\bsorry\b', code):
        ln = code.count('\n', 0, m.start()) + 1
        hits.append('%s:%d' % (p, ln))
print('\n'.join(hits) if hits else '(none)')
print('--- 合计 ---')
print(len(hits))
PY
