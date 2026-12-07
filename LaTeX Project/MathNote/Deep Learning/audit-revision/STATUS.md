# Deep Learning 笔记：独立教材重构（2026-12-06）

## 口径

按 `audit-revision/TEXTBOOK-REWRITE.md`：

- 以原书为唯一数学来源，不改变原书意思、条件与强弱；
- 每个专业名词给出严格定义，每个小结论整理成命题/定理并给证明或明确依据；
- 原书的解释性、动机性、比较性文字尽可能保留，放入正文或 remark；
- 正文、证明、remark 中不出现“原书/本书/本稿/笔者/译者/补写/原文”等元叙述；
- 成稿是独立可读的教材，不依赖对照原书。

## 完成范围

- 第 0–20 章、附录 A–C 全部重写。
- 第 5 章新增显式的 Gauss 生成分类器（定义 5.34、命题 5.34）与训练步骤（定义 5.35）：
  - 5.3.1：`definition:ch05-Gauss分类器`、`proposition:ch05-Gauss分类器形式`；
  - 5.3.2：`definition:ch05-Gauss分类器训练`。
- 全书构建：`xelatex -synctex=1 main.tex`，**754 页**；`!` 错误 0，未定义引用 0，PDF 文本 `??` 0。
- SyncTeX：`main.synctex.gz` 已生成并保留（约 7.1 MB），PDF 与源码可双向跳转。
- 源文件中“原书/本书/本稿/笔者/译者/补写/原文”计数为 0。
- label/引用检查：约 4828 个 label、4750 处引用，缺失 0、重复 0。

## 插件与工作区规则

- 插件版本 **1.4.1**：
  - `engine/check.py` 的 XeLaTeX 构建命令加入 `-synctex=1`，缺少 `.synctex.gz` 时报 `BUILD_NO_SYNCTEX`；
  - `OPERATING-CONTRACT.md` / `SKILL.md` 新增“构建保留 SyncTeX”规则；
  - `BUILD_INFO.json` 已重建。
- 工作区 `AGENTS.md` 新增 §9“构建与 SyncTeX（双向链接）”：
  - 编译必须启用 `-synctex=1`；
  - 最终构建后保留 `main.synctex.gz`；
  - `latexmk -C` 清理后必须重新构建并确认该文件存在。

## 构建

```bash
cd "/home/sk2063/Math Project/LaTeX Project/MathNote/Deep Learning"
latexmk -g -xelatex -synctex=1 main.tex   # 或 xelatex -synctex=1 main.tex
pdfinfo main.pdf | grep Pages
ls -l main.synctex.gz
pdftotext main.pdf - | grep -c '??'
```
