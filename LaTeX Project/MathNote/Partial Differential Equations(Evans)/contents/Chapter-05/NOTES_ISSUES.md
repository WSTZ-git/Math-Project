# Chapter-05 交叉引用台账（NOTES_ISSUES）

本文件登记 `contents/Chapter-05/*.tex` 中**无法解析**的交叉引用，以及被判为「悬空」但实际可解析的引用的归属。
笔记正文不改（引用是数学内容），只在此登记。

## 判定口径

1. **可解析集合** = 本书 `contents/**/*.tex` 中全部 `\label` ∪ `main.tex` 第 44–66 行
   `\externaldocument[前缀]{../某书/main}` 引入的 `前缀+label`（仅当该书 `main.aux` 存在时生效）。
2. **实测**：`xelatex -synctex=1 -halt-on-error -interaction=nonstopmode main.tex` 两遍，
   以 `main.log` 的 `Reference ... undefined` / `Hyper reference ... undefined` 为准，
   并用 `pdftotext main.pdf` 抽查 `??`。
3. 跨书引用的目标书若没有 `main.aux`，`\IfFileExists` 会跳过 `\externaldocument`，
   该书的所有 `前缀+label` 都变成未定义——这类记为「已知跨书断链」。

## A. 被报为「悬空」的 27 个引用：全部可在工程内解析

结论：**27 个全部存在，无一个是断链，也没有一个前缀写错。**
其中 **9 个是跨书引用**（`Basis of Analytics` 书，前缀 `Basis of Analytics-` 与
`main.tex:47` 的 `\externaldocument[Basis of Analytics-]` 完全一致，已用 xr-hyper 试验档
单独验证可解析）；**18 个是本工程其他章/附录**的定义（同一部书，裸 label 即正确形式）。
两遍编译的 `main.log` 对这 27 个**没有任何** undefined 警告，PDF 对应位置无 `??`。

| # | 引用标签（源文件写法） | 归属 | 定义位置（文件:行） | 章内引用处 |
|---|---|---|---|---|
| 1 | `Basis of Analytics-proposition:凸性不等式` | 跨书 Basis of Analytics | `Basis of Analytics/contents/Chapter-18/section-03.tex:57`（书内 label 为 `proposition:凸性不等式`） | section-01.tex:179, section-03.tex:1904, section-04.tex:2702, section-05.tex:60, section-05.tex:208 |
| 2 | `Basis of Analytics-proposition:组合数基本性质` | 跨书 Basis of Analytics | `Basis of Analytics/contents/Chapter-18/section-05.tex:33`（书内 label 为 `proposition:组合数基本性质`） | section-02.tex:721 |
| 3 | `Basis of Analytics-theorem:Gauss-Green公式(散度定理)` | 跨书 Basis of Analytics | `Basis of Analytics/contents/Chapter-8/section-07.tex:294`（书内 label 为 `theorem:Gauss-Green公式(散度定理)`） | section-08.tex:618 |
| 4 | `Basis of Analytics-theorem:Green恒等式` | 跨书 Basis of Analytics | `Basis of Analytics/contents/Chapter-8/section-07.tex:315`（书内 label 为 `theorem:Green恒等式`） | section-02.tex:2612, section-05.tex:486, section-08.tex:569 |
| 5 | `Basis of Analytics-theorem:Green恒等式-3` | 跨书 Basis of Analytics | `Basis of Analytics/contents/Chapter-8/section-07.tex:332`（书内 label 为 `theorem:Green恒等式-3`） | section-02.tex:854, section-02.tex:2612, section-04.tex:1861, section-04.tex:1887, section-04.tex:1905, section-08.tex:569 |
| 6 | `Basis of Analytics-theorem:Minkowski(闵可夫斯基)不等式` | 跨书 Basis of Analytics | `Basis of Analytics/contents/Chapter-13/section-01.tex:130`（书内 label 为 `theorem:Minkowski(闵可夫斯基)不等式`） | section-03.tex:1357 |
| 7 | `Basis of Analytics-theorem:Young不等式` | 跨书 Basis of Analytics | `Basis of Analytics/contents/Chapter-18/section-04.tex:220`（书内 label 为 `theorem:Young不等式`） | section-06.tex:278 |
| 8 | `Basis of Analytics-theorem:多元函数带Peano余项的Taylor公式` | 跨书 Basis of Analytics | `Basis of Analytics/contents/Chapter-7/section-01.tex:801`（书内 label 为 `theorem:多元函数带Peano余项的Taylor公式`） | section-03.tex:1178 |
| 9 | `Basis of Analytics-theorem:离散的Hölder不等式` | 跨书 Basis of Analytics | `Basis of Analytics/contents/Chapter-18/section-04.tex:247`（书内 label 为 `theorem:离散的Hölder不等式`） | section-04.tex:631, section-07.tex:28 |
| 10 | `definition:appC-Ck边界` | 本工程 附录 C | `Partial Differential Equations(Evans)/contents/appendix-C.tex:9` | section-03.tex:1124, section-04.tex:2279, section-04.tex:2284 |
| 11 | `definition:appC-磨光子` | 本工程 附录 C | `Partial Differential Equations(Evans)/contents/appendix-C.tex:162` | section-03.tex:176, section-05.tex:375, section-05.tex:584, section-05.tex:799 |
| 12 | `definition:ch04-fourier` | 本工程 第 4 章 §4.3 | `Partial Differential Equations(Evans)/contents/Chapter-04/section-03.tex:16` | section-08.tex:695 |
| 13 | `eq:ch05-局部弱导数-积分恒等式` | 本工程 第 5 章 | `Partial Differential Equations(Evans)/contents/Chapter-05/section-08.tex:433` | section-08.tex:437, section-08.tex:476 |
| 14 | `section:appE-Banach值函数` | 本工程 附录 E | `Partial Differential Equations(Evans)/contents/appendix-E.tex:174` | section-09.tex:167 |
| 15 | `subsection:ch04-fourier` | 本工程 第 4 章 §4.3 | `Partial Differential Equations(Evans)/contents/Chapter-04/section-03.tex:10` | section-08.tex:737 |
| 16 | `theorem:1222-Fourier变换的性质` | 本工程 第 4 章 §4.3 | `Partial Differential Equations(Evans)/contents/Chapter-04/section-03.tex:62` | section-08.tex:741, section-08.tex:743, section-08.tex:745 |
| 17 | `theorem:Plancherel定理` | 本工程 第 4 章 §4.3 | `Partial Differential Equations(Evans)/contents/Chapter-04/section-03.tex:29` | section-08.tex:737 |
| 18 | `theorem:appB-插值` | 本工程 附录 B | `Partial Differential Equations(Evans)/contents/appendix-B.tex:191` | section-06.tex:242 |
| 19 | `theorem:appC-光滑算子的性质` | 本工程 附录 C | `Partial Differential Equations(Evans)/contents/appendix-C.tex:197` | section-02.tex:26, section-02.tex:324, section-02.tex:339, section-02.tex:527, section-02.tex:1264, section-02.tex:1317, section-03.tex:54, section-03.tex:116, section-03.tex:127, section-03.tex:145, section-03.tex:255, section-03.tex:296, section-03.tex:500, section-03.tex:1250, section-03.tex:1298, section-04.tex:986, section-04.tex:990, section-04.tex:1209, section-04.tex:1344, section-06.tex:695 |
| 20 | `theorem:appC-光滑算子的性质-1` | 本工程 附录 C | `Partial Differential Equations(Evans)/contents/appendix-C.tex:221` | section-02.tex:527, section-02.tex:1264, section-03.tex:54, section-03.tex:60, section-03.tex:296, section-03.tex:500, section-03.tex:833, section-03.tex:1250, section-03.tex:1298, section-06.tex:744 |
| 21 | `theorem:appC-光滑算子的性质-2` | 本工程 附录 C | `Partial Differential Equations(Evans)/contents/appendix-C.tex:227` | section-06.tex:778 |
| 22 | `theorem:appC-光滑算子的性质-6` | 本工程 附录 C | `Partial Differential Equations(Evans)/contents/appendix-C.tex:233` | section-02.tex:339, section-02.tex:527, section-03.tex:518, section-03.tex:834, section-05.tex:385, section-05.tex:634, section-05.tex:799, section-06.tex:695 |
| 23 | `theorem:appC-极坐标` | 本工程 附录 C | `Partial Differential Equations(Evans)/contents/appendix-C.tex:112` | section-02.tex:784, section-02.tex:820, section-02.tex:1016, section-02.tex:1124 |
| 24 | `theorem:appE-Lebesgue微分1` | 本工程 附录 E | `Partial Differential Equations(Evans)/contents/appendix-E.tex:167` | section-08.tex:268 |
| 25 | `theorem:向量求导基本性质` | 本工程 第 1 章 §1.1 | `Partial Differential Equations(Evans)/contents/Chapter-01/section-01.tex:75` | section-03.tex:1828, section-04.tex:2403 |
| 26 | `theorem:带参的Cauchy不等式` | 本工程 附录 B | `Partial Differential Equations(Evans)/contents/appendix-B.tex:73` | section-08.tex:631, section-08.tex:680 |
| 27 | `theorem:广义Holder不等式` | 本工程 附录 B | `Partial Differential Equations(Evans)/contents/appendix-B.tex:180` | section-06.tex:105, section-06.tex:118, section-06.tex:295, section-06.tex:318, section-07.tex:197 |

### 关于这份清单为何会被误报为「悬空」

这 27 个 label **没有一个定义在引用它们的那一节里**：

- 9 个在另一部书（`Basis of Analytics`）里，只有带 `Basis of Analytics-` 前缀才可解析；
- 17 个在本工程的其他章（第 1、4 章）或附录（B、C、E）；
- 第 27 个（`eq:ch05-局部弱导数-积分恒等式`）原先定义在 `section-04.tex`，该节改写期间 label 曾短暂消失，
  现落在 `section-08.tex:433`（本轮 Ch05 重排时由 `section-06.tex` 移入 §5.8），已可解析。
  本轮另有一次整章重排（`corollary:ch05-Morrey局部估计` 与 `§5.8 a.e.可微` 由 `section-06.tex`
  移入 `section-08.tex`，`lemma:ch05-Bochner乘积可测` 在 `section-09.tex` 内前移），
  **本表行号已按重排后的文件重算**。

因此任何「只取本章某几个文件 / 只取本书一部分 .tex 的 label 作为全集」的静态检查，
都会把这 27 个误判为悬空。**它们不是断链，无需改前缀，也无需删引用。**

## B. 真正的断链（`main.log` 实测，整书两遍编译）

整书编译（2026-12-07，`xelatex -synctex=1 -halt-on-error -interaction=nonstopmode main.tex` 两遍）：
`0` 个 error、`0` 个 `multiply defined`、`578` 页、`8` 处未定义引用（`7` 个 label）。
下表就是这 7 个 label，**全部在 `section-01/08/09` 之外**。

| # | 引用标签 | 引用处 | 原因 | 处置 |
|---|---|---|---|---|
| 1 | `Topology-theorem:topology-紧集的连续像是紧集` | `section-04.tex:216`、`section-04.tex:229` | `../Topology/main.aux` 不存在（该书在本工作区从未编译过），`main.tex:65` 的 `\IfFileExists` 跳过 `\externaldocument`，该书所有 `前缀+label` 都无定义 | 已知跨书断链。先编译 `Topology` 工程生成 `main.aux`，或改引本书内命题 |
| 2 | `Topology-theorem:同胚保持集合内点闭包边界` | `section-03.tex:1136` | 同上 | 同上 |
| 3 | `Topology-proposition:连续映射下闭集的原像是闭集` | `section-04.tex:315` | 同上 | 同上 |
| 4 | `Topology(Munkres)-theorem:ch01-良序性质` | `section-03.tex:697` | `../Topology(Munkres)/main.aux` 不存在，`main.tex:66` 同理 | 同上 |
| 5 | `Real Analysis-proposition:AC函数无穷远极限` | `section-06.tex:228` | label **存在**于 `Real Analysis/contents/Chapter-05/section-03.tex:605`，但 `Real Analysis/main.aux` 里没有这一条（该书 aux 过期，未包含后加的命题） | 重新编译 `Real Analysis` 工程刷新其 `main.aux` 即可解析 |
| 6 | `align:ch06-Bgamma` | `Chapter-06/section-02.tex:364` | 全工程只有 `\eqref` 引用，没有任何 `\label{align:ch06-Bgamma}`（属第 6 章，非本章） | 由第 6 章维护者补 label 或删引用 |
| 7 | `align:ch06-内部H2估计` | `Chapter-06/section-03.tex:208` | 同上（属第 6 章，非本章） | 同上 |

第 1–5 行的共同性质：**label 侧没有问题，缺的是目标书的 `.aux`**。补齐 `main.aux` 后引用即可解析；
在那之前它们在 PDF 里显示为 `??`（本次抽查整书 `??` 共 5 处：上述 1、2、5 各 1 处，第 6 章 2 处）。

## C. 验证记录

| 项 | 改前（另一路 17:49 的整书编译） | 本轮两遍编译后 |
|---|---|---|
| error | 0 | 0 |
| `multiply defined` | 0 | 0 |
| 页数 | 578 | 578 |
| 未定义引用（处/个 label） | 8 / 7 | 8 / 7（同一批，未增减） |
| PDF 中 `??` | 5 | 5 |
| `main.synctex.gz` | 有 | 有（6.39 MB） |

说明：本轮**没有改动任何引用**，只整理书写格式，因此未定义引用数与 `??` 数应与改前完全一致；
新出现的未定义引用为 0。

**计数口径**（两个数都对，只是范围不同）：

- `grep -c 'LaTeX Warning: Reference'` 只数 `\ref` / `\cref` / `\eqref` 这一类，得 **5**；
- `\hyperref[label]{...}` 的告警写成 `LaTeX Warning: Hyper reference ...`，另计 **3**
  （`Topology(Munkres)-theorem:ch01-良序性质` 1 处；`Topology-theorem:topology-紧集的连续像是紧集` 2 处）；
- 合计 **8 处 / 7 个不同 label**。

**结构重排后的复验**（`corollary:ch05-Morrey局部估计` 等由 section-06 移入 section-08、
`lemma:ch05-Bochner乘积可测` 在 section-09 内前移之后，再跑两遍整书编译）：
0 error、0 `multiply defined`、578 页、8 处（5+3）/ 7 label、PDF 中 `??` 5 处、
`main.synctex.gz` 6,387,241 B —— 与重排前**逐项一致**。

## D. 备注

1. `theorem:appB-插值`（`section-06.tex:242`）经核对**不是**断链：label 在 `appendix-B.tex:191`，
   `main.aux` 有该条目，两遍编译均无警告。
2. A 表第 1–9 行的 9 个跨书引用，前缀 `Basis of Analytics-` 与 `main.tex:47` 的
   `\externaldocument[Basis of Analytics-]{../Basis of Analytics/main}` 一致；已另建 xr-hyper
   试验档（同样的前缀、同样的目标 aux）单独验证可解析，两遍整书编译也无警告。
3. A 表的行号以本次扫描时的文件版本为准；`section-04.tex` 与 `section-06.tex` 正被其他工作改写，
   其行号可能漂移，但 label 字符串不变。
4. 若后续把 `Topology` / `Topology(Munkres)` 编译出 `main.aux`、并刷新 `Real Analysis/main.aux`，
   B 表第 1–5 行会自动解析，届时请把对应行标记为已解决。
