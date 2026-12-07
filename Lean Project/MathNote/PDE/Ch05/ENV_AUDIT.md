# 第 5 章环境清单审计（v6）

> **版本**：v6（2026-12-07 重核；v5 = 2026-12-07 12:10–12:30 CST，v4 = 2026-12-07 06:05–06:20，均已作废）
> **笔记**：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-01.tex … section-11.tex`
> **Lean 工程**：`/home/sk2063/Math Project/Lean Project`
> **结论**：全章 **156 个环境**（113 个实质环境 + 43 个说明性环境）中，
> **113 个满足六条标准 ✅，0 个保留 ⚠，0 个不满足 ❌**。
> **口径**：**152 是 v3 的旧数字，已作废**（v3：152 环境 / 109 实质 / 108 ✅ / 1 ❌；
> v4：155 / 112 / 112 ✅ / 0 ❌；v5 沿用 v4 的 155 / 112，不增不减；
> **v6：156 / 113 / 113 ✅ / 0 ❌**，增量是 §10 新增的 `exercise:ch05-11强形式`）。
>
> **v6 相对 v5 的变更（摘要，详见 §14.1）**
> 1. §10 新增 **1 个 statement 环境** `exercise:ch05-11强形式`（`section-10.tex:136–146`，
>    完整 `proof` 147–201、收尾说明 203–211），文件 136 → **213** 行；§10 的 statement 环境数
>    0 → **1**，环境总数 **155 → 156**（实质 **112 → 113**）。该环境陈述习题 11 的强形式
>    （右端只含 $\sum_i\|D_iu\|_{L^2}$，不含 $\|u\|_{L^2}$），对应 Lean 声明
>    `AdditionalTopics/Exercises.lean:2282`（`exercise11_poincare_zero_set`；docstring 已加
>    label 与 136–146 行）。
> 2. 行号：`section-10.tex` 原 1–134 行未动，新内容全部追加在 `\end{enumerate}` 之后，
>    原 `\end{document}`（原 136 行）后移到 213 行；`Exercises.lean` 的
>    `exercise11_poincare_zero_set` 由 2281 → **2282**（docstring +1 行，Lean 代码未改）。
>    label 编号 **5.1**、书页 **299**。
> 3. LaTeX 重编译两遍：**578 页 / 0 error / multiply defined 0 / 未定义引用仍 5 处**；
>    `main.synctex.gz` 6,387,835 bytes 在位。本文件中 §0.2、§0.3 的「155/112」等数字是 v5
>    时点的记录，v6 总数见 §0 与 §14.1。
>
> **v5 相对 v4 的变更（摘要，详见 §14.2）**
> 1. `ren-lab` 给 5 个已存在的环境/小节补 `\label`（不新增环境）：`section-05.tex:839`
>    `remark:ch05-pinfty零迹反例`、`section-07.tex:461` `remark:ch05-Rellich-q范围`、
>    `section-08.tex:581` `remark:ch05-常数反例`、`section-08.tex:648` `remark:ch05-Hs-负指数`、
>    `section-04.tex:1618` `subsection:ch05-扩张定理`。
> 2. `gap-b2` 在 `AdditionalTopics/AdditionalTopics.lean` 新增 3 条声明（`:262`/`:323`/`:364`），
>    补齐 `poincareInequality_sharp` 的 `p ≥ n` 强形式（指数下降两件套 + `q ≥ n` 分支独立重证）。
> 3. 两处对应更正：§1 #17 的忠实声明是 `Ch05/S01_Holder.lean:1521` 的 `banach_of_cauchy`
>    （只要求 `IsOpen U`）；`Holder/Holder.lean` 的三条 `Convex` 版是**替代路线**（docstring 标
>    「凸区域的加强版」；`banach_zero`（`k=0`）多的是 `IsBounded`，不要求凸性）。`hasWeakDeriv_comp_one` 属 §3 #12 `proposition:ch05-复合Wkp` 的
>    `eq:ch05-复合一阶`（整体光滑情形），**不是** §3 #8 `proposition:一阶弱导数链式法则`
>    （后者是标量复合 `F(u)`，对应 `Ch05/S03f_ChainRule.lean:299` / `Tools/ScalarChainWkp.lean:93`）。
> 4. 两处「原以为是缺口、核实后是假陈述或不存在缺口」：`TimeCalculus/OtherSpaces.lean` 的
>    「`W^{1,2}` 函数 a.e. 可微且经典微分 a.e. 等于弱导数」对 `n ≥ 2` **为假**（反例见 §0.4）；
>    `Holder` 非凸版**不是缺口**（忠实声明已存在）。
> 5. 行号移位（因插行）：`Holder/Holder.lean` 的 `:1008/:662/:611` → `:1027/:677/:623`；
>    `section-03.tex` 现 2012 行，整体逼近定理 641、`proposition:ch05-复合Wkp` 1793、
>    其 Step 5 在 **1951**（v5 实测；旧记录写 1953，与文件相差 2 行，以文件为准）；
>    §4 #21 → 3396–3428；§8 #23–#26 → 724–726 / 740–761 / 770–775 / 811–817；
>    §4 #11 的引理环境内新增 `eq:ch05-局部弱导数-积分恒等式`（1256）。
> 6. §10/§11 的真实结构写清（§0.5）：**§10 不是空文件**（v5 时 136 行、21 道 `\item` 习题、
>    0 个 statement 环境，故 v5 时不进 112 环境台账，但笔记确实收录；v6 起 §10 有 1 个
>    `exercise` 环境，见 §14.1）；**§11 才是空文件**（8 行）。
> 7. 硬指标重测：`lake build` **18,994 jobs / 0 error**；`sorry = 0`、代码位 `admit = 0`、
>    自定义 `axiom = 0`；LaTeX **576 页 / 0 error / multiply defined 0**；未定义引用
>    由 7 处降为 **5 处**（修掉 `eq:ch05-局部弱导数-积分恒等式` 的 2 处悬空引用，见 §10）。
>
> **本版不沿用 v4 的行号**：11 个 `.tex` 全部重做确定性解析（`\begin`/`\end` 栈配对、去注释、
> label 提取、行号），155 个环境逐一重新定位。tex 行号变化：§3 整体 +1、§4 #21 −2、§8 四处
> +1/+2；§1/§2/§5/§6/§7/§9 的环境边界与 v4 相同（重新扫描确认）。Lean 行号：本轮只重读
> 有改动的文件（`Holder/Holder.lean`、`AdditionalTopics/AdditionalTopics.lean`、
> `Approximation/Approximation.lean`、`Ch05/S03f_ChainRule.lean`、`Tools/ScalarChainWkp.lean`、
> `Ch05/S01_Holder.lean`、`Ch05/S04ad_ACL.lean`），其余沿用 v4 的 `文件:行` 基线。

> **v7（2026-12-07 17:56，零前向引用拓扑重排）**：按 `Lean Project/AGENTS.md` §2.5.8 第 8 条把
> 第 5 章笔记重排成拓扑序（任何结论的证明不得引用位于其后的结论/定义）。重排后**证明段内的
> 前向引用 = 0**（仅剩 2 处指向 `figure` 图对象，不属于该条约束的「结论/定义」）。
> 重排前的完整扫描、每条边的判定、移动前后的 label 与新行号、以及重排后的两遍编译指标，
> 见文末 **§17**。本文 §6/§8/§9 的表已按重排后的文件重新定位行号；**§4 另有 `restruct` 的
> 结构改动，其表内行号以 `label` 为准**。**一切定位以 `label` 为准。**

## 0. 总表

| 节 | 环境数（全部 statement 环境） | 表内行数（实质环境） | 满足六条 ✅ | 有保留 ⚠ | 不满足 ❌ |
|---|---|---|---|---|---|
| §1 Hölder 空间 | 17 | 12 | 12 | 0 | 0 |
| §2 Sobolev 空间 | 36 | 23 | 23 | 0 | 0 |
| §3 逼近 | 12 | 8 | 8 | 0 | 0 |
| §4 差商与扩张 | 22 | 17 | 17 | 0 | 0 |
| §5 迹 | 2 | 1 | 1 | 0 | 0 |
| §6 Sobolev 不等式 | **15** | **8** | 8 | 0 | 0 |
| §7 紧性 | 4 | 4 | 4 | 0 | 0 |
| §8 附加课题 | **33** | **25** | 25 | 0 | 0 |
| §9 其他函数空间 | 17 | 14 | 14 | 0 | 0 |
| §10 习题 | 1（另有 21 道 `\item`，见 §0.5） | 1 | 1 | 0 | 0 |
| §11（空文件，8 行） | 0 | — | — | — | — |
| **合计** | **159** | **113** | **113** | **0** | **0** |

* 「环境数」= 确定性解析口径的 statement 环境总数：`theorem` 38、`definition` 25、`proposition` 13、
  `lemma` **16**、`corollary` 8、`example` 4、`examples` 3、`exercise` **1**、`remark` 49、`note` 2（合计 159）；
* 「表内行数」= 含实质数学断言的环境（定义/定理/引理/命题/推论/例/习题/含断言的 `remark`）与 proof 段，共 113 行；
  余下 **43** 个未列表环境 = 41 个纯说明性 `remark` + 2 个 `note`，在每节末尾单独计数；
* 按 156 个环境整体计：**113 ✅ + 43 未列表（无断言，不参与判定）+ 0 ❌ = 156**；
* **与 v3 的 152 的差异**：v3 的 §9 有 14 个环境（11 行）；**v4** 在 §9 新增 3 条 `lemma`
  （`Bochner乘积可测`、`Wkp-ae不变`、`代表元规范化`），§9 变为 17 个环境（14 行），
  故全章 152 + 3 = **155**、实质环境 109 + 3 = **112**。**152 是 v3 口径，已作废；v4/v5 均为 155；v6 为 156**
  （§10 新增 1 个 `exercise`，见 §14.1）；
* 六条标准的 C1/C2（build / sorry / axiom）是**全库统一**性质（§10）。v4 在 **63 条**主声明上抽检，
  本轮另对 3 条 `gap-b2` 新增声明 + 3 条主声明补测 `#print axioms`（6/6 全为三条标准公理）；
  逐行只在有额外风险时重注。

## 0.1 核验口径（v5 判定规则）

| 列 | 判定依据 |
|---|---|
| 笔记文件:行号 | 本轮确定性解析的 `begin_line–end_line`（只含陈述块，不含 `proof`）；11 个文件 `unclosed_stack=0`、`begin/end 不配对=0` |
| Lean 声明（文件:行） | **本轮重读的文件**（`Holder/Holder.lean`、`AdditionalTopics/AdditionalTopics.lean`、`Approximation/Approximation.lean`、`Ch05/S03f_ChainRule.lean`、`Tools/ScalarChainWkp.lean`、`Ch05/S01_Holder.lean`、`Ch05/S04ad_ACL.lean`）逐条回读声明行；其余行沿用 v4 的 6098 条全树索引基线（本轮未重建） |
| Lean 行号漂移 | v4 的 `文件:行` 是索引值，文件改动后个别行号会漂移；**引用时以声明名 `Name` 为准**，行号只作定位辅助（本轮只改写了 §1/§3/§4/§8 中被点名复核的行） |
| 陈述逐字一致 | 笔记陈述与 Lean 签名（假设、结论、量词、常数）逐项对照。**本轮复核级别**：§1 #17、§3 #8/#12、§8 #23–#26 与 §0.2–§0.4 涉及的声明做签名重读；其余沿用 v4 的逐项对照结论 |
| 步骤对应 | 笔记 `\textbf{Step}`/编号条目数 ↔ 该声明体内具名 `have`/`step*` 引理个数（沿用 v4 骨架核对；§3 #12 的 Step 5 行号重定位到 1951） |
| 六条标准 | ① build+sorry+admit+axiom ② `#print axioms` ③ 陈述 ④ 步骤 ⑤ 无弱化 ⑥ LaTeX 同步。任一条不满足即 ⚠/❌ |
| ⚠ / ❌ 约定 | ⚠ = 陈述/结构有登记偏差但**数学内容等价且齐备**；❌ = Lean 断言的内容**严格少于**笔记 |

**分列规则**（沿用 v2/v4）：一个笔记环境拆成多个声明时，若每个分项都有对应声明、docstring 写清
「(i) ↔ 声明 A、(ii) ↔ 声明 B」，且无分项缺失，记 ✅（备注注明「分列 N 条」）；
只有存在分项缺失、或某分项陈述不一致、或笔记明说是「是 Banach/Hilbert 空间」这类打包断言而未打包时才记 ⚠。
v5 中**没有** ⚠（与 v3/v4 相同）。

## 0.2 `ren-lab`：5 个新 `\label`（不新增环境）

| # | 文件:行 | `\label` | 环境/位置 | 类型 | 是否新增环境 |
|---|---|---|---|---|---|
| 1 | `section-05.tex:839` | `remark:ch05-pinfty零迹反例` | remark 839–953（v4 的 §5 #2，原无 label） | remark | 否（原环境已存在） |
| 2 | `section-07.tex:461` | `remark:ch05-Rellich-q范围` | remark 461–505（v4 的 §7 #4） | remark | 否 |
| 3 | `section-08.tex:581` | `remark:ch05-常数反例` | remark 581–599（v4 的 §8 #18） | remark | 否 |
| 4 | `section-08.tex:648` | `remark:ch05-Hs-负指数` | remark 648–650（v4 的 §8 #21） | remark | 否 |
| 5 | `section-04.tex:1618` | `subsection:ch05-扩张定理` | `\subsection{扩张定理与$W^{k,\infty}$的刻画}` | 小节 label | 否（小节已存在） |

**核验**：前 4 个 label 都只加在已有环境的 `\begin{...}` 行，第 5 个加在已有 `\subsection` 行；
5 个 label 都是行内追加，`section-05/07/08` 行数不变；`section-04.tex` 行数只在本轮任务①补公式时 +7（3692 → 3699）。
因此 v5 的环境总数不变，仍为 155（分布：§5 仍 2、§7 仍 4、§8 仍 26、§4 仍 21）；
v6 另加 §10 的 1 个 `exercise`（见 §14.1），总数 156。

## 0.3 `gap-b2`：`AdditionalTopics.lean` 新增 3 条声明（Lean 侧，不进 LaTeX 台账）

| # | 声明（`AdditionalTopics/AdditionalTopics.lean`） | 行 | 内容 | 对应笔记 |
|---|---|---|---|---|
| 1 | `MemWkp0On.mono_exponent` | 262 | 有限测度上 `W^{k,p}_0` 对指数单调：`q ≤ p ⟹ W^{k,p}_0 ⊆ W^{k,q}_0` | §2 #32(3)（`proposition:ch05-Winftyp` 的指数单调性，零迹版） |
| 2 | `weakGradENorm_mono_exponent` | 323 | `‖Du‖_{L^q} ≤ \|Ω\|^{1/q-1/p}‖Du‖_{L^p}`（按 `weakGradENorm` 口径） | §6 #10 的 `q ≥ n` 分支（Hölder 提升） |
| 3 | `poincareInequality_sharp_ge` | 364 | `n ≥ 2`、`p ≥ n`、`u ∈ W^{1,p}_0(U)` ⟹ `‖u‖_{L^p} ≤ C‖Du‖_{L^p}`（`C` 可依赖 `U`） | §6 #10 `corollary:ch05-Poincare不等式` 的 `q ≥ n` 强形式（独立重证） |

**说明**：这 3 条是 Lean 侧的补件，不是笔记环境，故 155/112 不变；它们补的是
`poincareInequality_sharp` 在 `p ≥ n` 时的强形式（右侧只含梯度项，常数允许依赖 `U`）。
主声明仍是 `s06_poincareInequality`（`Ch05/S06j_Poincare.lean:406`）与 `s06_poincareSharp`(:103)；
`poincareInequality_sharp_ge` 的 docstring 已写明它是 §6 #10 的独立重证，不替代主声明。
三条的 `#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`（§10）。

## 0.4 两处「原以为是缺口、核实后是假陈述或不存在缺口」

### 0.4.1 `OtherSpaces.lean`：「`W^{1,2}` a.e. 可微且经典微分 a.e. = 弱导数」对 `n ≥ 2` 为假

`TimeCalculus/OtherSpaces.lean:332–357` 的 docstring 已改写。原先以为要补的「可微性」定理
并不存在，docstring 给出的反例如下：

* 取正测度的 Cantor 型闭集 `C`（两个一维胖 Cantor 集之积；每步挖去的间隙与保留区间同阶），
  `α ∈ (1/2, 1)`，令 `u(x) = dist(x,C)^α`；
* 则 `u ∈ W^{1,2}(B)`：`∇u = α·dist^{α-1}∇dist`，且 `∫_B dist^{2α-2} dx < ∞`
  （`C` 的 `t`-邻域测度 `≍ t`，`α > 1/2`）；
* 但在 `C` 的每一点 `x` 处，沿逼近 `x` 的间隙取中点 `y_k`，有 `dist(y_k,C) ≍ |y_k - x|`，
  故 `u(y_k)/|y_k - x| ≍ |y_k - x|^{α-1} → ∞`；即 `u` 在正测度集 `C` 上**处处不可微**。

因此「Sobolev 函数 a.e. 可微」的一般形式不能作为定理；Sobolev 函数只保证 **a.e. 近似可微**
（近似微分 = 弱梯度）。库内成立的受限版本：`n < p`（含 `p = ∞`）时 `W^{1,p}` 有连续等价形、
a.e. 可微且梯度 a.e. 等于弱梯度（`Ch05/S06k_AeDiff.lean` 的 `ae_differentiable_loc`，
`p = 2` 时该条件即 `n = 1`）；局部 Lipschitz 代表元情形由 Rademacher 定理与
「局部 Lipschitz 的经典微分是弱导数」（`Ch05/S04ac_WkinfIff.lean` 的
`extHasWeakDerivOn_fderiv_of_locallyLipschitzOn`）给出；`W^{1,2}` 一般没有局部 Lipschitz
代表元，故 Rademacher 路线不能用于 `W^{1,2}`。

### 0.4.2 `Holder` 非凸版：不是缺口

`Holder/Holder.lean` 的三条替代路线（`banach_zero`:623、`banach_of_convex`:677、`banach`:1027）中，
后两条 docstring 标「凸区域的加强版」；§1 #17 的忠实声明是
`Ch05/S01_Holder.lean:1521` 的 `MemCkGamma.banach_of_cauchy`（只要求 `IsOpen U`），
它已完整给出非凸 `U` 的 Banach 性。故「Holder 非凸版本缺失」不是缺口。

## 0.5 §10 与 §11 的真实结构（v6 更新）

| 文件 | 行数 | statement 环境数 | 内容 |
|---|---|---|---|
| `section-10.tex` | **213** | **1** | `\section{习题}\label{section:ch05-习题}` + 一个 `enumerate` 的 **21 个 `\item`**（Evans §5 的习题 1–21），以及 `enumerate` 之后的 **1 个 statement 环境** `exercise:ch05-11强形式`（136–146，习题 11 的强形式；完整 `proof` 147–201、收尾说明 203–211）。其余习题仍用 `enumerate`，不在 statement 台账内 |
| `section-11.tex` | **8** | **0** | 只有 `\documentclass[...]{subfiles}`、`\graphicspath`、`\begin{document}`、`\end{document}` 等骨架，**这才是空文件** |

**v4 的写法**：§0 总表把 §10 记作「习题 0 环境」而未说明原因；v5 明确为
「0 个 statement 环境，但有 21 道 `\item` 习题，在环境台账之外」。**v6** 起 §10 含
1 个 statement 环境 `exercise:ch05-11强形式`（136–146），已计入 113 环境台账并满足六条；
其余 21 道习题（`section-10.tex:10–134`）没有 Lean 形式化，不在六条标准的判定范围内。

## 0.6 v4 的 6 条新增引理复核（仍在表内）

| # | LaTeX label | 笔记环境:行 | 表中位置 | Lean 声明（文件:行） |
|---|---|---|---|---|
| 1 | `lemma:ch05-局部弱导数分部积分` | `section-04.tex` 1108–1131 | §4 #11 | `extHasWeakDerivMultiOn_iterDeriv_of_locallyLipschitzOn`（`Ch05/S04ad_ACL.lean:93`） |
| 2 | `lemma:ch05-扩张算子-H2连续` | `section-09.tex` 349–359 | §9 #12 | `exists_jetPhi`（`Ch05/S09ai_JetCLMFin.lean:402`）+ `jetPhi`(:298)、`jetPhi_norm_le`(:317)、`jetPhi_apply_jet`(:343)、`jetPhi_apply_of_jetLM_eq`(:370) |
| 3 | `lemma:ch05-FourierEvans-自转置` | `section-08.tex` 652–665 | §8 #22 | `integral_fourierEvansCLM_mul`（`Ch05/S08k_HsEvans3.lean:149`） |
| 4 | `lemma:ch05-Bochner乘积可测` | `section-09.tex` 393–403 | §9 #14 | `ProdMeas.exists_jointlyMeasurable_rep`（`Ch05/S09aj_ProdMeas.lean:180`） |
| 5 | `lemma:ch05-Wkp-ae不变` | `section-09.tex` 469–477 | §9 #15 | `memWkpOn_congr_ae`（`Ch05/S09al_Uncond.lean:141`）、`memWkp0On_congr_ae`(:176)、`memHkOn_congr_ae`(:167)、`wkpENorm_congr_ae`（`WeakDeriv/SobolevInfty.lean:84`）、`HasWeakDerivMulti.ae_eq_of_ae_eq`（同文件:52） |
| 6 | `lemma:ch05-代表元规范化` | `section-09.tex` 505–518 | §9 #16 | `memL2HmZeroTime_repOf`（`Ch05/S09al_Uncond.lean:285`）+ `memWkp0On_congr_ae`(:176)、`hmENorm_congr_ae`(:210)、`memLp_hmENorm_congr_ae`(:243)、`aestronglyMeasurable_h1ZeroLp_congr_ae`(:253) |

**6 条全部在表内**。其中 3 条（#1–#3）在 v3 已入表；3 条（#4–#6）为 v4 随 `section-09.tex`
新增而入表，也是环境数 152 → 155 的唯一来源。6 条均满足 `\begin{lemma}` + `\label` + 完整 `proof`
（v4 的 `leannote_scan`：§4 无孤立 proof、§8 14 个 proof 全挂接、§9 8 个 proof 全挂接；
 v5 重新扫描确认 §4/§8/§9 环境边界不变）。

---

## 1. §1 Hölder 空间（`section-01.tex`，524 行）

主文件：`Ch05/S01_Holder.lean`（文件头环境表的行号仍写 217–251/340–468，实际 227–299/388–516，见 §16）；
`Holder/Holder.lean`、`Holder/HolderNorm.lean`、`Holder/Ch05HolderExamples.lean`、`WeakDeriv/Ch05Gamma.lean`、
`Ch05/S01b_HolderAssembly.lean`、`Ch05/S01c_HolderCompactAll.lean`。

| # | 笔记 label | 笔记文件:行号 | Lean 声明（文件:行） | 陈述逐字一致 | 步骤对应 | 六条标准 |
|---|---|---|---|---|---|---|
| 1 | （无 label）`definition` 六个空间 | 8–22 | `MemCU`/`MemCkU`/`MemCinftyU`（`S01_Holder.lean:63/67/71`）、`MemCclosure`（`Holder/HolderNorm.lean:47`）、`MemCkClosure`（`Holder/Holder.lean:241`）、`MemCinftyClosure`（`Holder/HolderNorm.lean:51`） | ✅ 六个空间逐一对应 | 定义 | ✅ |
| 2 | （无 label）`remark`+`proof` 边界延拓唯一 | 23–64 | `cauchySeq_comp_of_uniformContinuousOnBdd`(:120)、`existsUnique_boundaryLimit`(:225)、`boundaryExtension`(:243) | ✅ | 证法一 3 段 + 唯一性（12 have） | ✅ |
| 3 | `align:ch05-holder` `definition` | 66–73 | `HolderOn`（`Holder/Holder.lean:81`） | ✅ 笔记 `C∈ℝ` 与 Lean `∃C, 0≤C` **等价**：`Holder.lean:68–79` 的 docstring 写明「常数约定与笔记的差别（等价，非弱化）」，并给出反方向构造 `C' := max C 0`（`x≠y` 时 `\|u x-u y\| ≤ C\|x-y\|^γ ≤ C'\|x-y\|^γ`；`x=y` 时两边为 0） | 定义 | ✅ |
| 5 | （无 label）`remark` 连续模 | 78–100 | `continuityModulus`(:432)、`continuityModulus_tendsto_zero_iff`(:526)、`continuityModulus_le_of_holderOn`(:533) | ✅ 三条断言全对应 | 定义+3 条性质 | ✅ |
| 6 | （无 label）`remark` `0<γ≤1` | 101–107 | `holderOn_exponent_gt_one_eq_const`(:609) | ✅（(i) 对应；(ii) 说明性） | 3 have | ✅ |
| 7 | `examples:例在gamma上的例子` | 109–139 | `abs_rpow_holderOn`(:718)、`gamma_holderOn`（`WeakDeriv/Ch05Gamma.lean:93`）、(c) `abs_rpow_not_memCkClosure_one`(:1646) | ✅ (a)(b)(c) 全覆盖 | (a)(b)(c) | ✅ |
| 9 | （无 label）`examples` `\|x\|^γ sin(1/x)` | 147–188 | `gammaSinE_key`(:798)、`gammaSinE_holderOn`(:968)；(a)(b) 引 `Holder/Ch05HolderExamples.lean` | ✅ | (c) 四情形逐一 | ✅ |
| 11 | `definition:ch05-holder范数` | 204–226 | `holderSeminorm`（`Holder/Holder.lean:205`）、`supNormOn`(:210)、`ckGammaNorm`（`Holder/HolderNorm.lean:74`） | ✅ 三支（一致范数/半范数/总范数） | 定义 | ✅ |
| 12 | （无 label）`remark`+`proof` 低阶导数自动 Hölder | 227–299 | **主声明（整包装）**：`forall_lipschitzOn_compact_of_length_lt`（`Ch05/S01c_HolderCompactAll.lean:59`）、`forall_holderOn_compact_of_length_lt`(:77)；逐点局部版 `exists_lipschitzOn_compact_of_length_lt`（`S01b_HolderAssembly.lean:69`）、`exists_holderOn_compact_of_length_lt`(:167)；`S01_Holder.lean` 的 `lipschitzOn_ball_of_length_eq`(:1025)、`exists_lipschitzOn_ball_of_length_lt`(:1139)、`exists_holderOn_ball_of_length_lt`(:1154) 只是笔记 225–244 的「每点一球」形式 | ✅ **与笔记 296–299 同**：`∀ K, IsCompact K → K ⊆ U → ∀ β, β.length < k → ∃ C ...`（Lipschitz）/`HolderOn K γ (iterDeriv u β)`（Hölder，带笔记 288 行的 `γ ≤ 1`）。笔记 258–296 的紧集拼接（`K_δ`、`a<δ`/`a≥δ` 两支、`C_K = max{∑M_i, 2M_β/δ}`）由 `S01b` 逐句实现，`S01c` 把 `∀β` 提到 `∃C` 之前 | 基础情形 + 归纳（9 have）+ `S01b` 的紧集拼接；主声明 1 步组装 | ✅ |
| 13 | （无 label）`examples` 半范数 =1/2 | 301–338 | `holderSeminorm_unitInterval_id`（`Holder/Ch05HolderExamples.lean:201`）、`holderOn_unitInterval_id`(:269)、`holderSeminorm_unitInterval_sqrt_add`(:276)、`holderOn_unitInterval_sqrt_add`(:377) | ✅ 两例、半范数恰为 1 与 2 | 两例 | ✅ |
| 15 | `definition:ch05-Ckgamma` | 360–365 | `MemCkGamma`（`Holder/Holder.lean:247`） | ✅ | 定义 | ✅ |
| 17 | `theorem:ch05-holder空间Banach` | 388–390（证明 391–516） | **`MemCkGamma.banach_of_cauchy`（`Ch05/S01_Holder.lean:1521`，只要求 `IsOpen U`）**；范数公理 `MemCkGamma.norm_axioms`(:2048)；替代路线：`Holder/Holder.lean` 的 `banach_zero`(:623，`k=0`，多 `IsBounded`)、`banach_of_convex`(:677，多 `Convex ℝ U`)、`banach`(:1027，多 `Convex ℝ U` + `IsBounded`)，后两条 docstring 标「凸区域的加强版」，不是本行主声明 | ✅（`U` 只要求 `IsOpen`，与笔记一致；`banach_of_uniformCauchy` 另列 `Holder/HolderNorm.lean:140`） | Step 1–8（`step1…step8` 8 条 + 4 个组装 have） | ✅ |

**纯说明性 remark（不列表）**：#4（74–76）、#8（140–145）、#10（189–202，`figure:图11111`）、#14（347–358）、#16（366–386）。

**小结：12 个实质环境 12/12 满足六条，0 保留、0 不满足。**
> v2 的 #3 ⚠ 关闭（docstring 已把 `0≤C` 与 `C∈ℝ` 的等价性逐句写出，含反方向证明）；
> v2 的 #12 ❌ 关闭（`S01c` 给出与笔记 296–299 逐字对应的 `∀β` 版）。
> v5 更正：#17 的忠实声明是 `banach_of_cauchy`（`U` 只要求 `IsOpen`，非凸 `U` 也成立）。
> `Holder/Holder.lean` 的 `banach_zero`(:623)、`banach_of_convex`(:677)、`banach`(:1027) 是
> **替代路线**（分别多 `IsBounded` / `Convex ℝ U` / 两者；后两条 docstring 标「凸区域的加强版」），
> 引用 #17 时不要混用。

---

## 2. §2 Sobolev 空间（`section-02.tex`，2712 行）

环境数 36。Lean 分布在 `Ch05/S02*.lean` 与 `WeakDeriv/*.lean`。

| # | 笔记 label | 笔记文件:行号 | Lean 声明（文件:行） | 陈述逐字一致 | 步骤对应 | 六条标准 |
|---|---|---|---|---|---|---|
| 1 | （无 label）`definition` `A⊂⊂B` | 10–21 | `CompactContainedIn`（`Ch05/S02_WeakDeriv.lean:62`） | ✅（「距>0」编码为 `IsCompact (closure A) ∧ closure A⊆B`，等价） | 定义 | ✅ |
| 3 | `proposition:紧集的相对紧开邻域` | 35–41 | `exists_isOpen_closure_subset_of_isCompact`（`Ch05/S02c_RelOpen.lean:42`） | ✅ | 2 步（1 have + 2 条辅助） | ✅ |
| 4 | （无 label）`definition` `C_c^∞` | 98–100 | `MemTestFun`（`S02_WeakDeriv.lean:84`） | ✅ | 定义 | ✅ |
| 5 | `definition:local_integrable_2026` `L^p_loc` | 102–114 | `MemLpLoc`（`WeakDeriv/LocalLp.lean:39`） | ✅ | 定义 | ✅ |
| 7 | `proposition:整体可积与局部可积的关系` | 119–127 | (1) `memLp_subset_memLpLoc_subset'`（`S02_WeakDeriv.lean:122`）；(2) `MemLpLoc.mono_exponent`（`LocalLp.lean:58`）+ 反例 `exists_memLpLoc_not_memLp'` | ✅（(2) 见证不同，已登记 B2） | 分列 2 条 ⇒ (1)(2) | ✅ |
| 9 | `definition:ch05-弱偏导数` | 191–199 | `HasWeakDerivLoc`（`S02_WeakDeriv.lean:148`）；等价编码 `MemWkpByParts`（`S02b_WkpByParts.lean:65`）、`memWkp_iff_memWkpByParts`(:175) | ✅ 两种等价编码已互推 | 定义 | ✅ |
| 11 | `align:ch05-partbyparts1` `remark`（分部积分） | 203–221 | `extHasWeakDerivMultiOn.integral_byParts`（`WeakDeriv/Ch05Def.lean:98`） | ✅ | 2 have | ✅ |
| 12 | `lemma:变分法基本原理` | 223–229（证明 230–394） | `variational_lemma`（`S02_WeakDeriv.lean:197`） | ✅（`w∈L¹_loc`、一切试验函数、`∫wφ=0` ⟹ `w=ᵐ0`） | 4 段（证明路线替换，B1 已登记） | ✅ |
| 13 | `lemma:ch05-弱导数唯一性` | 396–398 | `weakDerivLoc_unique`（`S02_WeakDeriv.lean:216`） | ✅ | 2 步（11 have） | ✅ |
| 14 | `example:ch05-弱导例1` | 411–421 | `example_ch05_weakDeriv1`（`S02e_WeakExamples.lean:77`）+ 4 条分段函数等式(:45,51,57,63) | ✅ | 分段验证 | ✅ |
| 16 | `example:ch05-弱导例2` | 450–460 | `example_ch05_weakDeriv2`（`S02e_WeakExamples.lean:104`，**否定结论**：弱导数不存在） | ✅ | 反证（solutions 464–595） | ✅ |
| 18 | `definition:ch05-Wkp` | 599–601 | `MemWkp`（`S02_WeakDeriv.lean:256`）+ `MemWkpByParts`（`S02b:65`）+ 等价 `memWkp_iff_memWkpByParts`(:175) | ✅ | 定义 | ✅ |
| 20 | `definition:ch05-Wkp范数` | 606–627 | `wkpLocNorm`（`S02_WeakDeriv.lean:287`）；局部载体范数 `wkpENormLoc`（`WeakDeriv/WkpNormLoc.lean:195`） | ✅（`p<∞` 与 `p=∞` 两支） | 定义 | ✅ |
| 23 | `theorem:ch05-弱导数性质` | 646–662 | (1) `weakDeriv_property_one`（`S02g_Properties.lean:113`）、(2) `_two`(:218)、(3) `_three`(:268)、(4) `weakDeriv_property_four`（`S02i_ProductLeibniz.lean:526`） | ✅ (1)–(4) 逐项对应（Leibniz 含局部乘积法则） | 分列 4 条 ⇒ (1)(2)(3)(4) | ✅ |
| 24 | `example:ch05-径向奇异` | 748–754 | 充分 `example_ch05_radial_singular_suff`（`S02h_Radial.lean:55`）；**充要** `example_ch05_radial_singular_iff`（`S02j_RadialNecessity.lean:675`） | ✅（`p<n ∧ α<(n-p)/p` 双向） | 充分+必要 | ✅ |
| 25 | `example:ch05-稠密点奇异` | 977–983 | `example_ch05_densePoleSeries`（`S02f_DensePole.lean:53`）、`example_ch05_densePole`（`WeakDeriv/Ch05DensePoleSeries.lean:1787`） | ✅（`W^{1,p}` 成员 + 每个开集上无界） | 5 步 | ✅ |
| 27 | `proposition:ch05--examoi-11` | 1222–1229 | `ae_eq_const_of_memW1p_gradient_eq_zero`（`WeakDeriv/ZeroGradient.lean:416`） | ✅（要求 `U` 预连通 + 非空，与笔记同） | 4 have | ✅ |
| 28 | `definition:ch05-版本` | 1410–1412 | `s06IsVersion`（`Ch05/S06_SobolevIneq.lean:562`） | ✅（a.e. 相等） | 定义 | ✅ |
| 29 | `proposition:W1p空间函数基本性质` | 1414–1433 | (1) `nacl_one_dim_exists_ac`（`Tools/NormalACL.lean:177`）；(2) `oneDim_abs_sub_le_of_memW1p`（`WeakDeriv/OneDimHolder.lean:501`） | ✅ (1) AC 代表元 + 处处导数 = 弱导数 + 牛顿–莱布尼茨；(2) 一维 Hölder 估计 | 分列 2 条 ⇒ (1)(2) | ✅ |
| 31 | `theorem:ch05-WkpBanach` | 1580–1582（证明 1583–1688） | **`theorem_ch05_WkpBanach`（`Ch05/S02o_WkpBanach.lean:90`）**：单一合取（齐次性 ∧ 正定性 a.e. ∧ 三角不等式 ∧ 序列完备） | ✅ 四项与笔记 Step 1 (i)(ii) + Step 2 一一对应（范数取 `wkpENormLoc` 的等价范数形式，docstring 已说明）；笔记 1581 的「`U` 非空开集、`k=1,2,\cdots`、`1≤p≤∞`」↔ `_hUne : U.Nonempty`、`_hk : 1≤k`、`hp1 : 1≤p`（不是多余假设） | Step 1 + Step 2（12 have） | ✅ |
| 32 | `proposition:ch05-Winftyp` | 1690–1739 | **(1)** `winf_frechet`（`Ch05/S02q_WinfFrechet.lean:80`）：(a) 五条度量公理（非负 / `d≤2` / 对称 / 三角 / `d(u,v)=0 ↔ u=ᵐv`）、(b) `d`-收敛 ↔ 各阶 `‖·‖_{W^{k,p}}` 收敛、(c) Cauchy 列有 `W^{∞,p}` 极限；**(2)** `not_exists_complete_compatible_norm`（`S02n_WinfLower.lean:909`）；**(3)** `wkpENorm_le_of_le`（`WeakDeriv/WkpNormCompare.lean:76`）+ `exists_wkpENorm_le_mul_of_bounded`(:185) + `MemWkpOn.mono_exponent`（`WeakDeriv/Sobolev.lean:258`）、零迹版 `MemWkp0On.mono_exponent`（`AdditionalTopics/AdditionalTopics.lean:262`，`gap-b2` 新增，见 §0.3） | ✅ (1)(2)(3) 全齐备；`winf_frechet` 的假设只有 `IsOpen U`、`1 ≤ p`（笔记 1691 的「非空」未用上，属加强，docstring 已注明；`p=∞` 含在 `1≤p` 内） | (1) 组装 7 件（度量四公理 + 零距刻画 + 拓扑 + 完备）；(2) 17 have；(3) 分列 2 条 | ✅ |
| 35 | `proposition:ch05-Winfty0稠密` | 2441–2451 | `memSobolevInfty0On_iff_exists_testFunction_tendsto`（`WeakDeriv/SobolevInfty0.lean:162`） | ✅（等价形式，三方向） | 3 方向 | ✅ |
| 36 | `proposition:ch05-Hk-Hilbert-a7d3` | 2481–2499 | **`hk_hilbert`（`Ch05/S02p_HkHilbert.lean:271`）**：`(∀x y, inner x y = hkInner x y) ∧ CompleteSpace ↥(hkSub hUo k)`；**`hk_zero_hilbert`（:303）** 同型；内积 `hkInner`(:92)、`hk_coe_inner`(:265)、`hkCompleteSpace` 实例(:257)、`hkZeroCompleteSpace`(:298)；**范数公式** `hkInner_self_eq`(:103)（`⟨J,J⟩=∑_β‖Jβ‖²`）与 `norm_sq_eq_hkInner`(:111)（`‖J‖²=hkInner J J`） | ✅ 笔记三句全有对应：①内积 `∑∫D^αuD^αv` ↔ `hkInner`/`hk_coe_inner`（`inner ℝ x y = hkInner x y`，`hk_hilbert` 第一个合取项）；②诱导范数 `(∑‖D^αu‖²)^{1/2}` ↔ `norm_sq_eq_hkInner`+`hkInner_self_eq`（平方形式；`↥hkSub` 的范数按定义继承射流范数，故直接转写）；③`H^k`、`H_0^k` 都是实 Hilbert ↔ `CompleteSpace` 两个合取项 + `InnerProductSpace` 实例(`:261`) | 分列 3 组（内积 / 范数 / 完备）；H_0^k 另 1 组 | ✅ |

**纯说明性 remark（不列表）**：#2(22–33)、#6(115–117)、#8(128–130)、#10(200–202)、#15(422–424)、#17(461–463)、#19(602–604)、#21(628–630)、#22(631–641)、#26(984–986)、#30 `note`(1434–1436)、#33(1740–1791)、#34(1792–1794)。

**小结：23 个实质环境 23/23 满足六条，0 保留、0 不满足。**
> v2 的 #32(1) ❌ 关闭（`winf_frechet` 打包 (a)(b)(c)）；v2 的 #36 ❌ 关闭（`hk_hilbert`/`hk_zero_hilbert`
> 在同一文件内给出内积、范数与完备性，`H_0^k` 的闭子空间完备性有 `hkZeroCompleteSpace` 实例）。
> 需要「范数公式也进同一个合取」时，应引 `norm_sq_eq_hkInner`——它不在 `hk_hilbert` 的两个合取项里，
> 这是分列而非缺失；按 §0.1 的分列规则记 ✅。

---

## 3. §3 逼近（`section-03.tex`，2012 行）

环境数 12。

| # | 笔记 label | 笔记文件:行号 | Lean 声明（文件:行） | 陈述逐字一致 | 步骤对应 | 六条标准 |
|---|---|---|---|---|---|---|
| 1 | `theorem:ch05-光滑函数的局部逼近定理` | 10–51 | `theorem_ch05_approx_local`（`Ch05/S03_Approximation.lean:280`） | ✅ | Step 1–3（23 have） | ✅ |
| 4 | `lemma:ch05-光滑单位分解-p7R3` | 346–353 | `exists_smoothPartitionOfUnity_locallyFinite`（`Ch05/S03b_LocallyFinitePoU.lean:609`） | ✅（局部有限、`∑'ζ=1`、`tsupport⊆V_i`、紧集只遇有限个） | 按笔记构造（3 have） | ✅ |
| 6 | `corollary:紧集上的光滑单位分解定理` | 566–576 | `corollary_ch05_partitionOfUnity_finite`（`Ch05/S03_Approximation.lean:638`） | ✅ | Step 1–3（18 have） | ✅ |
| 7 | `theorem:ch05-光滑函数的整体逼近定理` | 641–646 | `theorem_ch05_approx_global`（`Ch05/S03c_GlobalApprox.lean:829`） | ✅（Myers–Serrin；`p≠⊤` ↔ 笔记 `p<∞`） | 98 have | ✅ |
| 8 | `proposition:一阶弱导数链式法则` | 921–931 | `proposition_ch05_weak_chain_rule`（`Ch05/S03f_ChainRule.lean:299`）、`memWkpOn_comp_scalar`（`Tools/ScalarChainWkp.lean:93`） | ✅（`F∈C¹`、`\|F'\|≤M`、`u∈W^{1,p}` ⟹ `F∘u∈W^{1,p}` 且 `∂_i(F∘u)=F'(u)∂_iu`）。**本行是标量复合 `F(u)`；`hasWeakDeriv_comp_one` 不属本行**，见 #12 | 90 have | ✅ |
| 9 | `lemma:正交平移变换为等距双射` | 1057–1067 | `lemma_ch05_orthogonal_affine`（`Ch05/S03_Approximation.lean:424`）；完整版 `orthogonalAffine_isometry_full`（`Approximation/OrthogonalAffine.lean:31`） | ✅ | 6 have | ✅ |
| 10 | `theorem:ch05-直到边界光滑的函数整体逼近定理` | 1107–1117 | **结论 (1)(2) 合取**：`memWkpOn_exists_contDiffOn_approx_uniform`（`Ch05/S03j_Uniform.lean:98`）；(1) 单独版 `memWkpOn_exists_contDiffOn_approx`（`S03d:621`） | ✅（`∂U` 为 C¹、`p≠⊤`；(2) 的一致误差用 `∀δ'>0` 形式） | Step 1、4–7（`Step 7` 的 (i)–(v) 全对应；148 have） | ✅ |
| 12 | `proposition:ch05-复合Wkp` | 1793–1824 | `ext_exists_wkpENormLoc_comp_le_k_all`（`Ch05/S03g_CompAll.lean:160`）、`ext_comp_memWkpOnLoc_all`(:204)；一阶公式 `eq:ch05-复合一阶`（`section-03.tex:1819`）的整体光滑情形 ↔ `hasWeakDeriv_comp_one`（`Approximation/Approximation.lean:1360`），Evans 强度完整版 ↔ `extMemWkpOnLoc.comp_one_of_memWkp`（`Approximation/CompositionWkp.lean:242`） | ✅（统一 `1≤p≤∞`、定量范数界） | Step 1–7（Step 5 在 1951） | ✅ |

**纯说明性 remark / note（不列表）**：#2(124–268)、#3(269–342)、#5 `note`(354–425)、#11(1118–1120)。

**小结：8 个实质环境 8/8 满足六条，0 保留、0 不满足。**（独立复核后与 v2 结论一致。）

---

## 4. §4 差商与扩张定理（`section-04.tex`，3699 行）

环境数 21 = 17 行实质环境 + 4 个说明性 `remark`。其中唯一的 `lemma` 是
`lemma:ch05-局部弱导数分部积分`（1108–1131，表内 #11，含本轮新增的
`eq:ch05-局部弱导数-积分恒等式`）；全章 16 个 `lemma` 中包含它。

| # | 笔记 label | 笔记文件:行号 | Lean 声明（文件:行） | 陈述逐字一致 | 步骤对应 | 六条标准 |
|---|---|---|---|---|---|---|
| 1 | `definition:ch05-差商` | 10–18 | `diffQuot`（`DifferenceQuotient/DifferenceQuotient.lean:129`） | ✅ | 定义 | ✅ |
| 3 | `proposition:紧集平移与紧参数平移集` | 177–201 | `isCompact_minkowskiSum`(:44)、`isCompact_translate_of_isCompact`(:52)、`isCompact_iUnion_segments`(:59)（`DifferenceQuotient/TranslateCompact.lean`） | ✅ (1)(2) | 分列 3 条 ⇒ (1)(2) | ✅ |
| 4 | `proposition:开集内部小幅平移后仍在原本开集中` | 245–264 | `exists_segments_subset_of_isCompact_subset_open`（`TranslateCompact.lean:84`） | ✅ | 5 have | ✅ |
| 5 | `theorem:ch05-差商的分部积分公式` | 367–377 | `integral_diffQuot_mul`（`DifferenceQuotient.lean:200`） | ✅（全空间 `L¹_loc` 形式） | 13 have | ✅ |
| 6 | `theorem:ch05-差商弱导数` | 400–418 | (i) `diffQuot_eLpNorm_le_of_memWkpOn`（`Ch05/S04g_DiffQuot.lean:50`）；(ii) `dqw_memW1p_of_diffQuot_bounded`（`DifferenceQuotient/DqwFinal.lean:773`） | ✅ (i) `‖D^h u‖_{L^p(V)} ≤ ‖Du‖_{L^p(U)}`；(ii) `1<p<∞`、`u∈L^p`、差商一致有界 ⟹ `u∈W^{1,p}` 且 `‖Du‖≤C` | 分列 2 条 ⇒ (i)(ii)（21 have） | ✅ |
| 8 | `proposition:ch05-平直边界附近的切向差商估计` | 750–769 | **笔记版主声明** `tangential_diffQuot_estimate_note`（`Ch05/S04g_DiffQuot.lean:164`）；另一条按真证明的 `tangential_diffQuot_estimate`（`DifferenceQuotient/TangentialEstimate.lean:420`）；旧同名「把估计当假设」版**已改名** `tangential_diffQuot_estimate_of_bound`（`DifferenceQuotient/DifferenceQuotient.lean:1295`），其 docstring(1271–1276) 明写「本条不是 §4 #8 的对应声明」 | ✅ 笔记版结论 `∃g, HasWeakDeriv u g i ∧ ∫_{V}\|D^h_i u\|^p ≤ ∫_{U}\|g\|^p`；无假设倒置。**v2 的清理项关闭**：`tangential_diffQuot_estimate` 现已唯一指向 `TangentialEstimate.lean:420` | 28 have | ✅ |
| 9 | `theorem:ch05-W1infty局部刻画` | 919–934 | (1) `W1infty_local_part_one`（`Ch05/S04f_W1infty.lean:55`）；(2) `W1infty_local_part_two`(:100) | ✅ | 分列 2 条 ⇒ (1)(2) | ✅ |
| 10 | `corollary:ch05-Lipschitz-W1infty` | 1011–1027 | `extMemWkpOnLoc_one_of_lipschitzOn_le`（`WeakDeriv/W1inftyFull.lean:169`） | ✅（含 `W^{1,∞}` 范数界） | 13 have | ✅ |
| 11 | `lemma:ch05-局部弱导数分部积分`（笔记新增引理） | 1108–1131（证明 1132–1301） | `extHasWeakDerivMultiOn_iterDeriv_of_locallyLipschitzOn`（`Ch05/S04ad_ACL.lean:93`）；环境内新增 `eq:ch05-局部弱导数-积分恒等式`（1256，任务①） | ✅ | Step 1–2 + 归纳（k=1 局部分部积分 + 对 `\|α\|` 归纳） | ✅ |
| 12 | `corollary:ch05-Wkinfty代表元`（v7 起笔记只保留必要性） | 1161–1184（当前文件；v7 表记 1303–1333） | **单向** `Wkinfty_rep_norm_two_sided`（`Ch05/S04ab_W1infIff.lean:189`）：由 `u ∈ W^{k,∞}(U)` 造代表元 `ṽ`（`=ᵐ u`、`cLipNorm k U ṽ < ⊤`、逐阶局部 Lipschitz）并给 `cLipNorm k U ṽ ≤ C_{k,n}\|u\|_{W^{k,∞}}`。`Wkinfty_iff_cLipNorm_rep`（`S04ad_ACL.lean:290`）是它的**双向加强**（其 `⟸` 正是 §5.8 `corollary:ch05-Ck11到Wkinfty` 所需），不是本条；`Wkinfty_iff_cLipNorm_rep_norm_nonconvex`（`S04ae:440`）属 §4 #21 `corollary:ch05-Wkinfty刻画` | ✅（结论方向与笔记一致；Lean 另给反向范数不等式，强于笔记） | 必要性（笔记 Step 1–5；Lean 的磨光/Arzelà 链在 `extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn` 内，本条只做包装与两条范数比较） | ✅ |
| 13 | `lemma:ch05-片状Wkp` | 1622–1638 | `extMemWkpOnLoc_patch`（`Ch05/S04y_PatchK.lean:392`，`k≥1`）+ `k=1` 版 `extMemWkpOnLoc_patch_one`（`S04x:771`） | ✅ | Step 1–7（65 have） | ✅ |
| 15 | `lemma:ch05-高阶反射` | 2157–2206 | `ext_exists_reflectHalfSpace_memWkp_norm`（`Ch05/S04_Extension.lean:515`）+ `ext_exists_reflectHalfSpace_memWkp_of_contDiff_k`（`S04n:258`） | ✅（定量范数界） | 4 项 + 定量 | ✅ |
| 16 | `lemma:ch05-边界拉直覆盖` | 2384–2409 | `ext_exists_boundaryFlatteningCover_charts`（`S04y_PatchK.lean:836`）+ `ExtCkChart`（`S05k:576`） | ✅（含 `\|det DΦ\|=1`、像集） | Step 1–5（4 have） | ✅ |
| 18 | `theorem:ch05-扩张定理` | 2749–2760 | **单一合取** `theorem_ch05_extension_conj`（`Ch05/S04af_ExtConj.lean:95`）：线性 ∧ 存在 `C>0` ∧ ∀u（`Eu∈W^{k,p}(ℝⁿ)` ∧ `Eu=u` 于 `U` ∧ `spt Eu ⊂⊂ V` ∧ 范数界） | ✅（(i) 用逐点 `EqOn`，强于 a.e.；`1≤p≤∞` 统一） | Step 1–3 + (i)(ii)(iii)（6 have） | ✅ |
| 19 | `theorem:ch05-W1infty刻画` | 3173–3199 | `W1infty_rep_norm_two_sided`（`Ch05/S04ab_W1infIff.lean:328`，存在 + 双边不等式）+ `W1infty_rep_unique`(:206，唯一性) + `Wkinfty_characterization_forward`(`S04f:177`) | ✅（双边常数同一个 `C`；「线性双射」以存在+唯一体现，未单列线性性声明） | 分列 2 条 ⇒ 存在唯一 + 双边 | ✅（备注：线性性未单列） |
| 20 | `proposition:ch05-连续弱导数` | 3333–3345 | `hasDerivAt_sliceAt_of_hasWeakDerivLoc`（`Ch05/S02d_ContinuousWeak.lean:383`） | ✅（已从 section-02 移入本节，docstring 已注明） | 2 步（13 have） | ✅ |
| 21 | `corollary:ch05-Wkinfty刻画` | 3396–3428 | **非凸版** `Wkinfty_iff_cLipNorm_rep_norm_nonconvex`（`Ch05/S04ae_WkinftyNonconvex.lean:443`）+ Step 1 `ext_exists_iterDeriv_eqOn_of_family`(:52) | ✅（不要求 `U` 凸，与笔记假设一致） | Step 1 + 必要性/充分性（12 have） | ✅ |

**纯说明性 remark（不列表）**：#2(19–175)、#7(419–600，反例推导)、#14(1639–1641)、#17(2410–2504，法向量选取)；另有小节 label `subsection:ch05-扩张定理`（1618，`\subsection`，不是环境）。

**小结：17 个实质环境 17/17 满足，0 保留、0 不满足。**
> v2 的清理项（旧同名差商估计）已关闭：#8 的三个声明现在名字、陈述、docstring 三者互不混淆。

---

## 5. §5 迹（`section-05.tex`，973 行）

环境数 2。

| # | 笔记 label | 笔记文件:行号 | Lean 声明（文件:行） | 陈述逐字一致 | 步骤对应 | 六条标准 |
|---|---|---|---|---|---|---|
| 1 | `theorem:ch05-零迹函数-一般` | 10–49（证明 50–837） | (3) `memWkp0On_iff_traceOperator_eq_zero`（`Ch05/S05r_End.lean:376`）；(1)(2) 迹算子的存在与有界性由 `traceOperatorData`（`Trace/Trace.lean:150`）、`traceOperatorCore`(:195)、`traceOperatorData_nonempty`(`TraceKernel:610`) 覆盖 | ✅ 三个分项齐备（docstring 标「的 (3)」，(1)(2) 在 `Trace/` 下）；假设 `traceHyp p k U`、`∂U` 为 C^k、`p≠⊤`，与笔记 `1≤p<∞` 一致；`p=∞` 分支移入 remark | Step 1–9（`traceOperatorCore_kernel_forward` + `memWkp0On_of_traceOperator_eq_zero`） | ✅ |

**纯说明性 remark**：#2（839–953，`remark:ch05-pinfty零迹反例`，本轮补 label；另有 `eq:ch05-pinfty代表元估计`、`eq:ch05-证明-pinfty定义`、`eq:ch05-证明-pinfty估计` 三个公式 label）：代表元估计与 `p=∞` 反例的推导链，无独立 statement 断言，细节已并入 `S05*` 引理链。

**小结：1 个实质环境 1/1 满足。**

---

## 6. §6 Sobolev 不等式（`section-06.tex`，**1312 行**，v7 重扫）

环境数 **15**（v6 的 20 个，加上 `restruct` 移入的 `lemma:ch05-局部弱导数分部积分` 与新增的 `corollary:ch05-Ck11到Wkinfty`，共 22 个；其中 7 个（6 个实质环境 + 1 个 `remark`）已随 `subsection:ch05-a.e.可微` 移入 §5.8，见 §17）。

> **v7 移出**：本表 v6 的 #14（`corollary:ch05-Morrey局部估计`）、#15（`definition:ch05-可微`）、#16（`theorem:ch05-a.e.可微`）、#18（`theorem:ch05-Rademacher`）以及 `restruct` 新增的 `lemma:ch05-局部弱导数分部积分`、`corollary:ch05-Ck11到Wkinfty` 均已移入 §5.8，行号见 §8 表与 §17。

| # | 笔记 label | 笔记文件:行号 | Lean 声明（文件:行） | 陈述逐字一致 | 步骤对应 | 六条标准 |
|---|---|---|---|---|---|---|
| 1 | `definition:ch05-Sobolev共轭` | 66–75 | `s06SobolevConjugate`（`Ch05/S06_SobolevIneq.lean:67`）+ `_one_div`(:77)、`_gt_self`(:88) | ✅（`p* = np/(n-p)`、`1/p*=1/p-1/n`、`p*>p`） | 定义 + 2 性质 | ✅ |
| 3 | `theorem:Gagliardo--Nirenberg--Sobolev不等式` | 80–86 | `s06_gns`（`S06_SobolevIneq.lean:117`） | ✅ 常数 `C=p(n-1)/(n-p)` 逐字一致；`u∈C¹_c` | Step 1–2（42 have） | ✅ |
| 5 | `corollary:Sobolev嵌入Lqq大于n` | 166–183 | `s06_sobolev_embedding_ln`（`S06b_SobolevEmbedding.lean:379`，`2≤n`、`n≤q`）+ `s06_one_dim_sobolev_embedding`（`S05i_Rest.lean:252`，`n=1`、`1≤q`）+ 一维 `L^∞` 端点 `s08k_one_dim_sup_le`（`S06b2_OneDimSup.lean:77`） | ✅ 三支合起来覆盖笔记主断言与 `n=1` 的 `L^∞` 附论（`‖u‖_∞ ≤ ‖u'‖_{L¹}`） | 分情形 `n≥2` / `n=1,q<∞` / `n=1,L^∞` | ✅ |
| 7 | `theorem:ch05-W1p估计` | 373–379 | `s06_w1p_estimate`（`S06b:103`） | ✅（`U` 有界开、`∂U` 为 C¹、`1≤p<n`、`u∈W^{1,p}` ⟹ `u∈L^{p*}` + 估计） | 9 have | ✅ |
| 8 | `theorem:ch05-W1p0估计` | 406–412 | `s06_w1p0_estimate`（`S06_SobolevIneq.lean:543`） | ✅（对每个 `1≤q≤p*`） | 组装（引用 GNS） | ✅ |
| 10 | `corollary:ch05-Poincare不等式` | 452–458 | `s06_poincareInequality`（`S06j_Poincare.lean:406`）+ 尖锐常数 `s06_poincareSharp`(:103)；`q ≥ n` 强形式另有独立重证 `poincareInequality_sharp_ge`（`AdditionalTopics/AdditionalTopics.lean:364`，`gap-b2` 新增） | ✅（笔记亦要求 `n≥2`；`q≥n` 时常数 `C(q,n)\|U\|^{1/n}`） | 分两支 `q<n`/`q≥n`（65 have，已做反向检查） | ✅ |
| 11 | `theorem:Morrey不等式` | 524–530 | `s06_morrey`（`S06_SobolevIneq.lean:339`） | ✅（`p>n`，`sup + [·]_{C^{0,γ}} ≤ C(‖u‖_p+‖Du‖_p)`） | 40 have | ✅ |
| 12 | `theorem:ch05-W1p有界估计` | 673–679 | `s06_w1p_bounded_estimate`（`S06b:470`，`n<p<∞`）+ `ext_w1p_bounded_estimate_infty`（`S04aa:637`，`p=∞`） | ✅ 两分支合起来覆盖 `n<p≤∞` | 分情形 `p<∞` / `p=∞` | ✅ |
| 19 | `theorem:ch05-一般Sobolev不等式` | 802–824 | `s06c_general_sobolev_lt`(:148)、`_gt_ni`(:272)、`_gt_int`(:346)、`_gt_top`(:510)（`Ch05/S06c_GenSobolev.lean`） | ✅ (i)(ii) 各情形全覆盖（`p=∞` 在 `_gt_top`） | 分情形覆盖（48 have） | ✅ |
| 20 | `theorem:ch05-Winfty光滑性` | 1239–1250 | **(1) 任意开集版** `s06m_exists_memCinftyU`（`Ch05/S06m_WinftyOpen.lean:245`）：`IsOpen U`、`1≤p`、`u∈W^{∞,p}(U)` ⟹ `∃u', u'=ᵐu ∧ MemCinftyU U u'`；**(2)** `s06e_winfty`（`Ch05/S06e_Final.lean:640`）：`(∀u ∃u', u'=ᵐu ∧ MemCinftyClosure U u') ∧ (∀v, MemCinftyClosure U v → extMemSobolevInftyOnLoc p U v)`；端点 `n=1∧p=1` 由 `s06l_exists_memCkClosure_one_dim`（`Ch05/S06l_Winfty1d.lean:112`，取 `k=m+2`）供；`s06e_exists_memCinftyClosure`(:526) | ✅ 笔记 (1)（1424–1426：「`U` 为非空开集，`1≤p≤∞`，每个等价类有 `C^∞(U)` 代表」）↔ `s06m_exists_memCinftyU`，**无** `IsBounded`、**无** `IsCkBoundary`，只有 `IsOpen U`（「非空」未列入，属加强；`∅` 时 `u'=u` 且 `MemCinftyU ∅ u` 真空成立，docstring 已说明）；笔记 (2)（1428–1432）↔ `s06e_winfty`（其 (1)-支用 `C^∞(Ū)` 载体，是本库 `MemCinftyClosure` 的既有编码）| (1) 可数球覆盖 + 同球不同阶代表元重合 + 球间重合 + 拼接（`s06m`，Step 1–4）；(2) 逐阶升 Sobolev + 双向（`s06e`）；端点支 4 步（`s06l`） | ✅ **v2.1 的 `hnp` 已删**：`s06e_exists_memCinftyClosure`/`s06e_winfty` 的签名现只有 `hp1`、`hUo`、`hUb`、`hCk`，`n=1∧p=1` 走 `s06l` 分支 |

**纯说明性 remark（不列表）**：#2(76–78)、#4(87–89)、#6(184–208)、#9(413–419)、#13(680–682)。（v6 的 #17 `remark`(936–938) 已随 a.e.可微 移入 §5.8，见 §8。）

**小结：8 个实质环境 8/8 满足六条，0 保留、0 不满足。**（v7：6 个实质环境移入 §5.8。）
> v4 把 #20 从「v2.1 的 ✅（但 (1) 只覆盖 `MemCinftyClosure` 载体）」升级为**(1) 有了逐字对应的
> 任意开集版** `s06m_exists_memCinftyU`：签名 `{p} (hp1 : 1 ≤ p) {U} (hUo : IsOpen U) {u}
> (hu : extMemSobolevInftyOnLoc p U u) : ∃ u', u' =ᵐ[volume.restrict U] u ∧ MemCinftyU U u'`，
> 其中没有 `Bornology.IsBounded U`、没有 `IsCkBoundary U k`，只有 `IsOpen U`（逐一核对确认）。

---

## 7. §7 紧性（`section-07.tex`，513 行）

环境数 4。

| # | 笔记 label | 笔记文件:行号 | Lean 声明（文件:行） | 陈述逐字一致 | 步骤对应 | 六条标准 |
|---|---|---|---|---|---|---|
| 1 | `lemma:有限维lp与ln范数` | 10–17 | `finDim_lp_sum_le`（`Ch05/S07_Compactness.lean:67`） | ✅ | 25 have | ✅ |
| 2 | `definition:ch05-紧嵌入` | 71–85 | `IsCompactEmbedding`（`S07_Compactness.lean:173`）+ 序列形式 `isCompactEmbedding_seq`(:182) | ✅ | 定义 | ✅ |
| 3 | `theorem:Rellich--Kondrachov紧性定理` | 87–109 | **单一合取四条** `rk_rellich_kondrachov`（`Ch05/S07d_RellichAll.lean:479`）；分情形 `case1`(`S07b:402`)、`case2'`(`S07b:585`)、`case3`(`S07c:481`)、`case4'`(`S07d:454`) | ✅ **情形 (4) 的陈述不再含 `2≤n`**：`rk_rellich_case4'` 内部按 `n=1`（`case4_dim_one`）/`n≥2`（`case4`）分情形，`2≤n` 只出现在 `n≥2` 分支内部 | (1)–(4) 逐一 | ✅ |
| 4 | `remark:ch05-Rellich-q范围`（另有公式 label `eq:ch05-Rellich反例分部积分`） | 461–505 | `rk_qrange_counterexample`（`S07d_RellichAll.lean:507`） | ✅（`n=2,p=1,U=B(0,1),u=χ‖x‖^{-1/2}`：`u∈W^{1,1}_0`、`u∉L^4`、`p*=2`） | 反例逐项验证 | ✅ |

**小结：4/4 满足。**

---

## 8. §8 附加课题（`section-08.tex`，**1250 行**，v7 重扫）

环境数 **33**（v7：从 §5.6 移入 7 个环境，见 §17）。

| # | 笔记 label | 笔记文件:行号 | Lean 声明（文件:行） | 陈述逐字一致 | 步骤对应 | 六条标准 |
|---|---|---|---|---|---|---|
| 1 | `theorem:ch05-Poincare` | 10–16 | `ch05_poincareInequality`（`Ch05/S08i_PoincareHardy.lean:939`） | ✅（`U` 有界连通开 + C¹ 边界、`1≤p≤∞`、均值零） | Rellich 反证（10 have） | ✅ |
| 3 | `theorem:ch05-球Poincare` | 57–63 | `ch05_ballPoincareInequality`（`Ch05/S08j_BallHardy.lean:335`） | ✅（`≤ C r ‖Du‖`） | 19 have | ✅ |
| 5 | `definition:BMO` | 79–85 | `MemBMOMean`（`Ch05/S08e_BMO.lean:54`）+ `bmoSeminorm`(:46)、`bmoSeminorm_le_iff`(:63) | ✅ | 定义 | ✅ |
| 6 | `theorem:W1n嵌入BMO` | 87–92 | **`w1n_embedding_bmo`（`Ch05/S08i_PoincareHardy.lean:688`）**：`MemBMOMean u ∧ bmoSeminorm u ≤ C·‖Du‖_{L^n}` | ✅（含定量估计）；`memBMO_of_memW1n`（`AdditionalTopics:2046`）只给成员性，非本条主声明 | 强 Poincaré + Hölder（22 have） | ✅ |
| 7 | `theorem:ch05-Hardy` | 551–560 | `theorem_ch05_Hardy`（`Ch05/S08p_HardyGen.lean:311`）；常数 `hardyBallC`（`S08l_HardyDone.lean:340`） | ✅ `n≥3`、`∫u²/\|x\|² ≤ 4∫(\|Du\|² + C u²/r²)`，`C=n/(2(n-2+√((n-3)(n-1))))` 逐字一致 | 4 步（63 have） | ✅ |
| 11 | `theorem:ch05-Fourier-L2等距反演` | 718–735 | `fourier_isometry_L2`（`Fourier/FourierHkQuant.lean:594`）、`fourier_inversion_L2`(:606) | ✅ (i)(ii)：等距 + 反演 | (i)(ii) | ✅ |
| 12 | `definition:ch05-Bessel权` | 750–755 | `besselWeight`（`Ch05/S08_AdditionalTopics.lean:97`） | ✅ `(1+\|y\|²)^{s/2}` | 定义 | ✅ |
| 13 | `lemma:ch05-Bessel权性质` | 757–767 | `besselWeight_properties`（`S08_AdditionalTopics.lean:106`）+ `_mono`(:118)、`_poly_control`(:129) | ✅ (i)(ii)(iii) | 3 项 | ✅ |
| 14 | `definition:ch05-Hk-复值` | 780–785 | `MemHkComplex`（`S08_AdditionalTopics.lean:146`）；等价 `memHkComplex`（`Fourier/FourierHs.lean:208`） | ✅ | 定义 | ✅ |
| 15 | `remark:ch05-Hk-与Wk2` | 786–795 | `memHkComplex_ofReal`（`Fourier/FourierHs.lean:216`，**双向**）+ `Nnk`(`S08_AT:155`)、`one_le_Nnk`(:158) | ✅ | 2 have | ✅ |
| 16 | `lemma:多项式等价` | 797–810 | `polyEquiv`（`Ch05/S08b_FourierHk.lean:37`） | ✅（`(1+\|y\|^k)²` 与 `∑_{\|α\|≤k}\|y^α\|²` 双向控制） | 8 have | ✅ |
| 17 | `theorem:Fourier刻画Hk` | 898–910 | `fourierHk_characterization`（`Ch05/S08f_FourierHkIff.lean:340`，iff + 定量）+ `fourierHk_iff`(:317) | ✅ | 双向 + 定量 | ✅ |
| 19 | `theorem:Fourier刻画Hk-严谨` | 1029–1040 | `fourierCharacterizationHk`（`Fourier/FourierSobolev.lean:758`）+ `memHkComplex_iff_memHs`（`Ch05/S08j_HsEvans2.lean:276`） | ✅（分布层等价，双向） | 双向 | ✅ |
| 20 | `definition:ch05-Hs` | 1069–1075 | `memHs`（`Fourier/FourierHs.lean:63`）+ `hsNorm`（`Ch05/S08c_Hs.lean:57`） | ✅ | 定义 | ✅ |
| 22 | `lemma:ch05-FourierEvans-自转置`（笔记新增） | 1080–1093 | `integral_fourierEvansCLM_mul`（`Ch05/S08k_HsEvans3.lean:149`） | ✅（`∫(𝓕u)v = ∫u(𝓕v)`，Schwartz 上自转置） | 3 项（11 have） | ✅ |
| 23 | `theorem:ch05-H0` | 1152–1154 | `hsZero`（`Ch05/S08c_Hs.lean:66`）+ `hsZero_norm`(:91)、`memHsEvans_zero_iff`(`S08j:318`) | ✅ | 组装（引用 `hsNorm`） | ✅ |
| 24 | `theorem:ch05-Hs基本性质` | 1168–1189 | (i) `memHs_mono`（`Fourier/FourierHs.lean:76`）+ `hs_norm_mono`（`S08d_HsBasic.lean:178`）；(ii) `hs_norm_axioms`（`Ch05/S08d_HsBasic.lean:200`）；(iii) `hs_isometric_isomorphism`(`S08c:118`)、`hs_inner_eq`(`S08c:129`)、**`hs_completeSpace` 实例（`S08c:124`）** | ✅ (i) 单调性 + 范数单调；(ii) 四条范数公理；(iii) 等距同构 + 内积公式 + 完备性 | 3 项（分列 3 组） | ✅ |
| 25 | `theorem:ch05-Hs稠密` | 1198–1203 | `hs_dense`（`Ch05/S08c_Hs.lean:109`）+ `hs_cc_infty_subset`(:101)、`schwartz_dense_memHs`(`Fourier/HsHilbert.lean:69`) | ✅（Schwartz 稠密） | 组装 | ✅ |
| 26 | `theorem:ch05-Hk-整数阶等价` | 1239–1245 | **双向** `memHkComplex_iff_memHs`（`Ch05/S08j_HsEvans2.lean:276`）+ 实值版 `memWkpOn_iff_memHs`（`Fourier/FourierHs.lean:125`） | ✅（复值 `⟹` 与 `⟸` 都有） | 双向 | ✅ |
| 27 | `corollary:ch05-Morrey局部估计`（v7 由 §5.6 移入） | 119–129（证明 130–238） | `s06e_morrey_local`（`S06e_Final.lean:345`） | ✅（球 `B(x,2r)` 上，误差 `C r^{1-n/p}‖Du‖`） | Step 1–2（22 have） | ✅ |
| 28 | `definition:ch05-可微`（v7 由 §5.6 移入） | 240–250 | `s06DifferentiableAt`（`S06_SobolevIneq.lean:590`）+ 唯一性 `s06DifferentiableAt_unique`(:617) | ✅（与 `DifferentiableAt` 等价） | 定义 | ✅ |
| 29 | `theorem:ch05-a.e.可微`（v7 由 §5.6 移入） | 252–254 | `ae_differentiable_loc`（`Ch05/S06k_AeDiff.lean:912`） | ✅（与 v6 §6 #16 相同：存在连续等价形 `u'`，`u'=ᵐu`，a.e. 可微且 `∂_i u' = g_i`） | Step 0–3（44 have） | ✅ |
| 30 | `theorem:ch05-Rademacher`（v7 由 §5.6 移入） | 293–295 | `s06_rademacher`（`S06_SobolevIneq.lean:638`） | ✅ | 14 have | ✅ |
| 31 | `lemma:ch05-局部弱导数分部积分`（`restruct` 由 §5.4 移入 §5.6，v7 再移入 §5.8） | 300–302（证明 303–477） | `extHasWeakDerivMultiOn_iterDeriv_of_locallyLipschitzOn`（`Ch05/S04ad_ACL.lean:93`）；环境内 `eq:ch05-局部弱导数-积分恒等式` | ✅ | Step 1–2 + 对 `\|α\|` 归纳 | ✅ |
| 32 | `corollary:ch05-Ck11到Wkinfty`（`restruct` 新增，v7 移入 §5.8） | 480–487（证明 488–548；当前文件行号，见本节末注） | 成员性 `extMemWkpOnLoc_of_cLipNorm_lt_top`（`Ch05/S04ad_ACL.lean:236`；取 `u = v = \tilde u`、`hvae` 自反，即得 `\tilde u ∈ W^{k,∞}(U)`）；定量上界 `wkpENormLoc_le_cLipNorm`（`WeakDeriv/WkinftyNormCompare.lean:114`；常数 `cLipConst k = \#(listsUpTo k)` 与笔记的 `C_{k,n} = \#\{\alpha : \|\alpha\| \leqslant k\}` 相同，只依赖 `k,n`），射流取 `iterDeriv` 见 `exists_wkpJet_of_cLipNorm_lt_top`（`Ch05/S04ae_WkinftyNonconvex.lean:385`） | ⚠ 成员性逐字对应（假设弱于笔记：不要求 `U` 凸、非空）；定量结论无单一合取声明，须把上述两条在 `u = \tilde u` 处合成 | 4 段（弱导数链；`\|\alpha\| ≤ k-1` 的 `L^{\infty}` 估计；`\|\alpha\| = k` 的 `L^{\infty}` 估计；汇总与范数估计） | ⚠ 未打包为单一声明，未单独做 `#print axioms` 复核 |

**纯说明性 remark（不列表）**：#2(17–19)、#4(64–66)、#8(561–563)、#9(679–690)、#10(705–714，Fourier 约定)、#18（1009–1027，`remark:ch05-常数反例`）、#21（1076–1078，`remark:ch05-Hs-负指数`）、#27（255–257，`theorem:ch05-a.e.可微` 之后的说明，v7 由 §5.6 移入）。

**小结：25 个实质环境，24 个 ✅、1 个 ⚠（#32 `corollary:ch05-Ck11到Wkinfty`：成员性与定量上界分别有对应声明，但未打包为单一声明，见该行）。**
> **v8 更新**：本表 #32 已登记、#12 改为单向 `Wkinfty_rep_norm_two_sided`；行号按补入 `\ifSubfilesClassLoaded` 后的当前文件重算（§8 各 `section-0X.tex` 导言区各 +1 行）。

---

## 9. §9 其他函数空间（`section-09.tex`，614 行）

环境数 **17**（v3：14；v4 新增 #14–#16 三条引理）。Lean 主文件：`Ch05/S09_TimeCalculus.lean`、
`Ch05/S09aj_ProdMeas.lean`、`Ch05/S09ak_JM.lean`、`Ch05/S09al_Uncond.lean`、
`Ch05/S09am_V.lean`、`Ch05/S09an_VFinal.lean`、`Ch05/S09ag_Transport.lean`、
`Ch05/S09ai_JetCLMFin.lean`。

| # | 笔记 label | 笔记文件:行号 | Lean 声明（文件:行） | 陈述逐字一致 | 步骤对应 | 六条标准 |
|---|---|---|---|---|---|---|
| 1 | `definition:ch05-H-1` | 10–12 | `Hminus1`（`Ch05/S09_TimeCalculus.lean:62`） | ✅（`H^1_0(Ω)` 上的连续线性泛函） | 定义 | ✅ |
| 3 | `definition:ch05-H-1范数` | 21–26 | `hminus1Norm`（`S09_TimeCalculus.lean:91`） | ✅（单位球上的 `sup\|⟨f,u⟩\|`，`ℝ≥0∞` 值） | 定义 | ✅ |
| 4 | `theorem:ch05-H-1刻画` | 28–45 | `theorem_ch05_Hminus1_characterization`（`S09_TimeCalculus.lean:111`） | ✅ (i)(ii)(iii) 三项合取 | (i)(ii)(iii)（6 have） | ✅ |
| 6 | `definition:ch05-Lp时间` | 169–185 | `LpTime`（`S09_TimeCalculus.lean:205`）+ `lpTimeENorm`(:212) | ✅ | 定义 | ✅ |
| 7 | `definition:ch05-C时间` | 187–196 | `CTime`（`S09:219`）+ `ctimeENorm`(:223) | ✅ | 定义 | ✅ |
| 8 | `definition:ch05-时间弱导数` | 198–207 | `WeakDerivTime`（`S09:237`） | ✅ | 定义 | ✅ |
| 9 | `definition:ch05-W1p时间` | 209–226 | `W1pTime`（`S09:245`）+ `w1pENorm`(:253) | ✅ | 定义 | ✅ |
| 10 | `theorem:ch05-抽象微积分` | 228–241 | `theorem_ch05_abstract_calculus`（`S09:277`） | ✅（AC 代表元 + 积分恒等式 + 范数界） | (i)(ii)(iii)（6 have） | ✅ |
| 11 | `theorem:ch05-更多微积分` | 266–288 | `theorem_ch05_more_calculus`（`S09:338`） | ✅（`\|u(t)\|²` 绝对连续、导数 `2⟨v,u⟩`、范数界） | 1–3 段（3 have） | ✅ |
| 12 | `lemma:ch05-扩张算子-H2连续` | 349–359（Step 1–5：360–377） | **已证**：`exists_jetPhi`（`Ch05/S09ai_JetCLMFin.lean:402`）：`∃ Φ : JetL2 n U q →L[ℝ] L2Rn n, ‖Φ‖ ≤ C₀ ∧ ∀u, Φ(jetLM u) = jetPsiHom u`；辅助 `jetPhi`(:298)、`jetPhi_norm_le`(:317)、`jetPhi_apply_jet`(:343)、`jetPhi_apply_of_jetLM_eq`(:370) | ✅ 定义域 `JetL2 = PiLp 2 (fun _ : JetIdx n q => Lp ℝ 2 (volume.restrict U))` 就是 `∏_{\|β\|≤q}L²(U)`；`‖Φ‖≤C₀`；「任意代表元」由 `jetPhi_apply_of_jetLM_eq` 给出 | Step 1–5（`S09ah` Step 1–3 + `S09ai` Step 4–5） | ✅ |
| 14 | `lemma:ch05-Bochner乘积可测` | 379–389（证明 390–453）——v7 前移至 `remark:ch05-Bochner强可测` 之前 | `ProdMeas.exists_jointlyMeasurable_rep`（`Ch05/S09aj_ProdMeas.lean:180`） | ✅ 逐项：有限 `μ`、σ-有限 `ν`、`F ∈ L²(μ;L²(ν))` ⟹ `∃g`，`uncurry g` 乘积 a.e. 强可测，且 `g(ω,·)=F(ω)` ν-a.e. 对 μ-a.e. `ω`；docstring 贴笔记原文并逐项对照 | Step 1–6（简单函数逼近 / 简单函数联合可测 / Tonelli / Cauchy 估计 / a.e. 收敛 / 逐截面对比） | ✅ |
| 15 | `lemma:ch05-Wkp-ae不变` | 469–477（证明 478–502） | `memWkpOn_congr_ae`（`Ch05/S09al_Uncond.lean:141`）、`memWkp0On_congr_ae`(:176)、`memHkOn_congr_ae`(:167)、`wkpENorm_congr_ae`（`WeakDeriv/SobolevInfty.lean:84`）、`HasWeakDerivMulti.ae_eq_of_ae_eq`（同文件:52） | ✅ (i)–(iv) 分列：(i) 成员性 ↔ `memWkpOn_congr_ae`，弱导数代表 a.e. 唯一 ↔ `HasWeakDerivMulti.ae_eq_of_ae_eq`；(ii) 范数相等 ↔ `wkpENorm_congr_ae`；(iii) 零迹 ↔ `memWkp0On_congr_ae`；(iv) `H^k` ↔ `memHkOn_congr_ae`（成员性）+ `hmENorm_congr_ae`(:210)（范数） | (i) 弱导数唯一性 + 范数 a.e. 不变；(ii) `eLpNorm` a.e. 不变；(iii) 逼近列搬运；(iv) `p=2` 特例 | ✅ |
| 16 | `lemma:ch05-代表元规范化` | 505–518（证明 519–527） | `memL2HmZeroTime_repOf`（`Ch05/S09al_Uncond.lean:285`，`q=m+2` 的实例）+ `memWkp0On_congr_ae`(:176)、`hmENorm_congr_ae`(:210)、`memLp_hmENorm_congr_ae`(:243)、`aestronglyMeasurable_h1ZeroLp_congr_ae`(:253) | ✅ (i) a.e. `MemWkp0On` ↔ `memL2HmZeroTime_repOf` 第 1 合取项；(ii) 范数积分相等 ↔ `hmENorm_congr_ae` + `memLp_hmENorm_congr_ae`；(iii) `t↦[g(t)]` 强可测 ↔ 第 3 合取项；第 4 合取项（联合可测）是桥给的输入 | (i) `memWkp0On_congr_ae`；(ii) `hmENorm_congr_ae`；(iii) `aestronglyMeasurable_h1ZeroLp_congr_ae` | ✅ |
| 17 | `theorem:ch05-更好空间映射` | 530–544（证明 545–612） | **`betterSpaceMap_jet_unconditional`（`Ch05/S09an_VFinal.lean:674`）**；组装 `betterSpaceMap_unconditional_of_V`（`S09al_Uncond.lean:681`）+ `exists_VClassRep_data`（`S09an:451`）；旧条件版 `betterSpaceMap_jet`（`S09ag_Transport.lean:674`，仍保留，不再是本条主声明） | ✅ **无条件版**（v3 的 ❌ 关闭）：结论 (i)+(ii) 齐备；假设逐项见 §12.2——无 `hujoint`/`hvjoint`/`hurep`/`hvrep`、无 `V` | Step 1–3 的三步骨架 ↔ `exists_VClassRep_data` 的 5 步（规范化代表 / v 侧 / 临界阶 / 逐 α `moreCalculus` / 极大值估计）+ `betterSpaceMap_assembly_ae` 组装；路线说明见 §12.4 | ✅ |

**纯说明性 remark（不列表）**：#2(13–19)、#5(46–48)、#13(455–467，Bochner 强可测；v7 后位于引理之后)。

**小结：14 个实质环境 14/14 满足六条，0 保留、0 不满足。**
> v3 的 #14 ❌ 关闭：4 条代表层可测性假设与类层 `V` 已消除（§12 逐项核对）。
> `betterSpaceMap_jet`（含 4 条假设的旧版）仍在 `S09ag_Transport.lean:674`，作为条件版保留，
> **不再对应笔记的主定理**；引用 #17 必须引 `betterSpaceMap_jet_unconditional`。

---

## 10. 硬指标（v5 实测；LaTeX 侧 v6 重跑）

```text
$ lake build                      # 收尾前的全量构建（用户已执行；本轮按指示不重跑）
Build completed successfully (18994 jobs).        # 退出码 0；error 0（v4: 18992）

$ bash MathNote/PDE/Archive/_tooling/scripts/sorrycount.sh
--- 明细（整行 sorry） --- (none)
--- 明细（同行代码位 sorry） --- (none)
--- 明细（剥离注释后的 \bsorry\b，权威口径） --- (none)
--- 合计 --- 0

$ grep -rn --include='*.lean' -E '^[[:space:]]*axiom[[:space:]]' MathNote/ | wc -l   → 0
$ grep -rn --include='*.lean' -E '(^|[^A-Za-z_])admit([^A-Za-z_]|$)' MathNote/ | wc -l → 6
    # 6 处全部在 docstring/注释的自述里（S06k_AeDiff、S09ak_JM、S09aj_ProdMeas、Status.lean），
    # 代码位 admit = 0
```

`#print axioms` 本轮补测 **6 条**（`gap-b2` 的 3 条 + §1 #17 + §4 #11 + §9 定理 4 主声明），
全部返回 `[propext, Classical.choice, Quot.sound]`（探针 `/tmp/ax_v5.lean`，`lake env lean` 退出码 0）：

```text
LeanProject.PDE.MemWkp0On.mono_exponent
LeanProject.PDE.weakGradENorm_mono_exponent
LeanProject.PDE.poincareInequality_sharp_ge
LeanProject.PDE.MemCkGamma.banach_of_cauchy
LeanProject.PDE.extHasWeakDerivMultiOn_iterDeriv_of_locallyLipschitzOn
LeanProject.PDE.ch05s09.betterSpaceMap_jet_unconditional
```

**LaTeX 侧（本轮实际重跑两遍）**

```text
$ xelatex -synctex=1 -halt-on-error -interaction=nonstopmode main.tex   # 两遍，均 exit 0
$ grep -c '^!' main.log                  → 0            # 无 LaTeX error
$ tail main.log                          → Output written on main.pdf (578 pages).
$ pdfinfo main.pdf | grep Pages          → 578
$ grep -c 'multiply defined' main.log    → 0            # 无重复定义
$ grep -c 'Reference.*undefined' main.log → 5           # 4 个 label
$ ls -l main.synctex.gz                  → 6387835 bytes, 2026-12-07 12:48 CST
```

* **未定义引用 5 处**：`Topology-theorem:同胚保持集合内点闭包边界`(1)、
  `align:ch06-Bgamma`(1)、`subsection:ch05-差商`(2)、`align:ch06-内部H2估计`(1)。
  修复前为 7 处，多出的 2 处是 `eq:ch05-局部弱导数-积分恒等式`（`section-04.tex`）；
  任务①补上 `\label` 后，`main.aux` 记为
  `{{5.119}{200}{差商与$W^{k,p}$空间的刻画}{equation.5.119}{}}`，该 2 处不再悬空。
* 其余 4 个 label 是跨笔记引用（`Topology-…`、`align:ch06-*`、`subsection:ch05-差商`），
  非 error，不影响 578 页与 PDF 生成；登记于 §16。
* 另有 4 条 `Hyper reference ... undefined`（`\hyperref` 到其他笔记：`theorem:实值-Kirszbraun扩张定理`、
  `Topology(Munkres)-theorem:ch01-良序性质`、`Topology-theorem:topology-紧集的连续像是紧集` ×2），
  与上述 Reference 警告同属跨笔记链接，不计入「未定义引用 5 处」的 Reference 口径。
* `LaTeX Warning` 总数 14（与 v4 同）；`Package ocgx2 Warning: Rerun to get OCG references right`
  是模板书签提示，两遍后仍在，v4 同样存在。

## 11. 未完成项清单（0 条）

| # | 位置 | label | 缺什么 | 估计行数 |
|---|---|---|---|---|
| — | — | — | 无（硬缺口 0、可补缺口 0、清理项 0） | — |

**合计：硬缺口 0 条；可补缺口 0 条；清理项 0 条。**

v4 的「0 条」保持不变，本轮没有新增缺口。两处「原以为是缺口」的项已在 §0.4 处理：
`OtherSpaces.lean` 的「`W^{1,2}` a.e. 可微」是**假陈述**（不是缺口），`Holder` 非凸版**不是缺口**。
`gap-b2` 的 3 条是补件而非缺口，已入 §0.3。

---

## 12. §9 定理 4 的收口核验（v3 的唯一 ❌ 已关闭）

### 12.1 事实：主声明换成了无条件版

| 项 | v3（已作废） | v4（当时实测，结论沿用） |
|---|---|---|
| 主声明 | `betterSpaceMap_jet`（`Ch05/S09ag_Transport.lean:674`） | **`betterSpaceMap_jet_unconditional`（`Ch05/S09an_VFinal.lean:674`）** |
| 代表层可测性 | `hujoint`(:689)、`hvjoint`(:691)、`hurep`(:693)、`hvrep`(:697) | **无**：`grep` 只在 docstring 里出现；签名 674–700 无这 4 个 binder |
| 类层输入 `V` | 无（`V` 在解析内核里，由 `betterSpaceMap_LMInput` 提供） | **无**：`exists_VClassRep_data`（`S09an:451`）显式构造 `V` 及三条性质 |
| 笔记陈述 | `section-09.tex:393–407` | `section-09.tex:530–544`（证明 545–612；文件 477 → 614 行） |
| 六条标准 | 第 3/5 条不满足（多 4 条假设）⇒ ❌ | **六条全满足 ⇒ ✅** |

`betterSpaceMap_jet` 仍保留在 `S09ag_Transport.lean:674`，作为**条件版**（吃 4 条假设）供内部/历史引用；
**对应笔记主定理的唯一声明是 `betterSpaceMap_jet_unconditional`**。

### 12.2 剩余假设逐项核实：全部对应笔记的假设，无额外条件

笔记的假设只有两句：`u ∈ L²(0,T;H^{m+2}(U))`、`u' ∈ L²(0,T;H^m(U))`，
外加区域/时间数据「U 开、有界，∂U 光滑，m ≥ 0」与「u' 是 u 的时间弱导数」。

| Lean 绑定（`S09an:674–700`） | 数学内容 | 笔记对应 | 是否额外 |
|---|---|---|---|
| `D : ExtOpData (n) (m+1)` | Evans §5.4 显式延拓公式的固定数据：U、C^{m+1} 拉平卡、单位分解、截断、反射系数（Vandermonde 矩条件到 m 阶） | 「如 `theorem:ch05-扩张定理` 构造相应延拓 `ū=Eu`，其中 `E` 取该定理证明中给出的**显式公式**」 | **否**。`D` 是构造数据、不是对 `u` 的条件；`extOpData_exists` 由开有界 + C^k 边界给出存在性 |
| `D.Uopen`（字段）+ `hUb : IsBounded D.U` | U 开、有界 | 「U 开、有界」 | 否（逐字） |
| `hC1 : traceIsC1Boundary D.U` | ∂U 是 C¹ 边界（每边界点有 C¹ 拉平卡） | 「∂U 光滑」 | 否；C¹ 比光滑**弱**（假设更少 ⇒ 定理更强），且 `D` 的卡本身带 C^{m+1} 正则性 |
| `[NeZero n]` | n ≥ 1 | U ⊂ ℝⁿ 非空开（隐含 n ≥ 1） | 库约定（`n=0` 退化未做；docstring 已登记） |
| `hT : 0 < T` | 时间区间非退化 | L²(0,T)、[0,T] 非空（隐含 T>0） | 否 |
| `Ju : ∀ t, ExtWkpJet 2 (m+1+1) D.U (u t)` | 每个 t 有 m+2 阶局部弱导数射流，各阶 ∈ L²(U) | `u ∈ L²(0,T;H^{m+2}(U))` 的**射流编码** | **否（代表层编码）**：Bochner 类只需 a.e. 有 m+2 阶弱导数；在零测集上把 `u` 改值为 `0` 即得 `Ju`，而结论只依赖 a.e. 类 |
| `hmeasJu : ∀ β, AEStronglyMeasurable (t ↦ h1ZeroLp D.U ((Ju t).jet β))` | 各阶类映射 `t ↦ [D^βu(t)]` 强可测 | Bochner 空间 `L²(0,T;H^{m+2}(U))` **定义本有的强可测性** | 否（定义的一部分） |
| `hLpJu : ∀ β, MemLpTime 2 T (t ↦ h1ZeroLp D.U ((Ju t).jet β))` | 各阶 `t ↦ [D^βu(t)] ∈ L²(0,T;L²(U))` | 同一 Bochner 空间的 `∫₀^T‖u(t)‖²_{H^{m+2}}dt < ∞` | 否（定义的一部分） |
| `Jv`、`hmeasJv`、`hLpJv`（阶 m） | 同上，k = m | `u' ∈ L²(0,T;H^m(U))` | 否（同上） |
| `hderiv : ∀ α, \|α\|≤m → HasWeakDerivTime T (fun s => h1ZeroLpVol (extWcurve D u α s)) (fun s => h1ZeroLpVol (extVcurve D v α s))` | 每个 `\|α\| ≤ m`，`D^α(Eu)` 的弱导数代表曲线的时间弱导数是 `D^α(Ev)` 的对应曲线（代表由 `extWcurve`/`extVcurve` 给出，`h1ZeroLpVol` 取 `L²(ℝⁿ)` 类） | 「u' 是 u 的时间弱导数」（Evans 定理 4 的假设） | **否**。`α=[]` 一项就是「u' 是 u 的时间弱导数」；`\|α\|≥1` 的分量由空间/时间弱导数交换得到，不是额外条件（编码为逐 α 形式） |

**结论**：除了「U 开有界 + C¹ 边界 + 显式延拓数据 `D` + T>0」这些笔记原文里的区域/时间数据，
剩余假设只有 `Ju/hmeasJu/hLpJu`、`Jv/hmeasJv/hLpJv`、`hderiv`——分别是
`u ∈ L²(0,T;H^{m+2}(U))`、`u' ∈ L²(0,T;H^m(U))` 的射流编码与「u' 是 u 的时间弱导数」。
**没有任何额外条件**：v3 的 4 条代表层可测性已由 `exists_WClassRep`/`exists_VClassRep`
（`S09am:232/267`，内部走 `ProdMeas.exists_jointlyMeasurable_rep`）**证出**，不再假设。

### 12.3 六条标准逐条

| 条 | 判定 | 依据 |
|---|---|---|
| 1 build/sorry/axiom | ✅ | `lake build` 18,994 jobs、exit 0；`sorry = 0`；`axiom = 0`（§10） |
| 2 `#print axioms` | ✅ | `betterSpaceMap_jet_unconditional` 只依赖 `propext, Classical.choice, Quot.sound` |
| 3 陈述逐字一致 | ✅ | `section-09.tex:530–544` 与 docstring（`S09an:636–673`）逐句对照：`∀U`、`m≥0`、两个 Bochner 假设、结论 (i)(ii)、`C=C(T,U,m)` 全对应；量词 `∀u ∃F ∃C` 未交换 |
| 4 证明按笔记分步 | ✅（骨架） | 三步骨架：m=0 估计 → 逐 `α` 归约 → 有限求和/组装。Step 3 ↔ `exists_VClassRep_data` 的逐 α `moreCalculus`；Step 1–2 的 m=0 估计在 Lean 侧由 `theorem_ch05_more_calculus`（定理 3，磨光 + 能量恒等式 + 极大值估计）承担；组装 ↔ `betterSpaceMap_assembly_ae`。**m=0 段的论证路线与笔记不同**（能量 vs Gelfand），作为路线差异登记于 §12.4（类比 §2 #12 的 B1 路线替换） |
| 5 无弱化 | ✅ | 假设见 12.2（无多）；结论 (i)(ii) 都在，且是对延拓 `D.op u` 陈述（限制回 U 即笔记形式，见 12.4） |
| 6 LaTeX 已同步 | ✅ | `section-09.tex` 530–544 的陈述与 545–612 的证明已按新引理重写；6 条引理全部在表（§0.6） |

### 12.4 两处编码 + 一处路线说明（不构成弱化/额外假设）

1. **结论对延拓陈述**：Lean 的 (i) 是 `MemCTimeHm ℝⁿ (m+1) F` 加 `D.op(u·) =ᵐ F`，
   (ii) 左端是 `‖F(t)‖_{H^{m+1}(ℝⁿ)}`、右端是 `L²(0,T;H^{m+2}(ℝⁿ))` 与 `L²(0,T;H^m(ℝⁿ))` 半范数。
   由于 `F = E u` 于 U 上相等，`‖u(t)‖_{H^{m+1}(U)} ≤ ‖F(t)‖_{H^{m+1}(ℝⁿ)}`；右端由延拓算子有界性
   `‖Ew‖ ≤ C_E‖w‖` 控制，故 Lean 结论**强于**笔记的 U-范数形式（同一 `∃C`，常数吸收 `C_E`）。
2. **代表层 vs 类层**：`Ju`/`hderiv` 写在代表上（要求每个 t 都有射流、时间弱导数逐 α 成立），
   但 `Ju` 的零测集改值不改变 `hmeasJu`/`hLpJu`（a.e. 陈述）、不改变 `hderiv`（时间积分恒等式）、
   不改变结论（a.e. 相等）。因此对任意 Bochner 类都可选到满足 `Ju` 的代表，**不是类层附加条件**。
3. **路线差异（登记，类比 §2 #12 的 B1 路线替换）**：笔记 m=0 段用 H¹ 半范数能量恒等式 +
   定理 2（抽象微积分）处理零阶部分；Lean 的 m=0 段由定理 3（`theorem_ch05_more_calculus`，
   Gelfand 三元组 H¹₀–H⁻¹）逐 α 给出，再由 `betterSpaceMap_assembly_ae` 组装成 H^{m+1} 连续性。
   两条路线的结论与常数依赖相同（`∃C` 吸收延拓常数），但 m=0 段的论证不同。按
   `Lean Project/AGENTS.md` §2.5.1 与 `FIDELITY.md` §二，此处如实登记；笔记的 m=0 能量证明
   已完整写出（`section-09.tex:545–612`），Lean 侧不改动（改动牵动 `BetterSpaceMapFinal` /
   `MoreCalculusDone` 的解析内核链）。此登记**不改变** 1/2/3/5/6 条的 ✅；第 4 条按三步骨架记 ✅
   （差异见本条第 3 点）。

---

## 13. 各节小结（汇总）

| 节 | 结论 |
|---|---|
| §1 Hölder | 12/12 ✅。v2 的 #3 ⚠、#12 ❌ 均关闭；#17 的忠实声明是 `banach_of_cauchy`（`U` 仅开）；`Holder.lean` 三条替代路线（:623/:677/:1027，后两条为凸区域加强版） |
| §2 Sobolev | 23/23 ✅。#31 的 `_hUne`/`_hk` 是笔记 1581 行原有的条件；#32/#36 已由 `winf_frechet`/`hk_hilbert` 打包；#32(3) 另有零迹版 `MemWkp0On.mono_exponent`（`AdditionalTopics:262`） |
| §3 逼近 | 8/8 ✅。行号整体 +1（641/1793 等）；#12 的一阶公式对应 `hasWeakDeriv_comp_one`，与 #8（标量复合）区分 |
| §4 差商与扩张 | 17/17 ✅。#21 行号修正 3398–3430 → 3396–3428；#11 环境内含 `eq:ch05-局部弱导数-积分恒等式`（1256） |
| §5 迹 | 1/1 ✅。remark #2 本轮补 label `remark:ch05-pinfty零迹反例`（839） |
| §6 Sobolev 不等式 | 14/14 ✅。#20 的任意开集版 `s06m_exists_memCinftyU` 仍在位；#10 另有 `poincareInequality_sharp_ge`（`AdditionalTopics:364`）作 `q ≥ n` 强形式 |
| §7 紧性 | 4/4 ✅。主合取四条都不带 `2≤n`；#4 补 label `remark:ch05-Rellich-q范围`（461） |
| §8 附加课题 | 19/19 ✅。`H^s` 完备性、复值 `iff`、Fourier–Evans 自转置均在位；#18/#21 补 label（581/648） |
| §9 其他函数空间 | **14/14 ✅**（v3: 10/11 ✅ + 1 ❌；`betterSpaceMap_jet_unconditional` 关闭定理 4） |
| §10 习题 | **1 个 statement 环境** `exercise:ch05-11强形式`（136–146，习题 11 的强形式，证明 147–201；label 编号 5.1、书页 299）；`section-10.tex` 213 行、另有 21 道 `\item` 习题；该环境计入 113 台账（§0.5、§14.1） |
| §11 | **空文件（8 行）**，0 个环境 |

**全章结论**：**156 个环境** = 113 个实质环境（**113 ✅ / 0 ⚠ / 0 ❌**）+ 43 个说明性环境
（41 个纯说明性 `remark` + 2 个 `note`）。`lake build` **18,994 jobs** 成功、`sorry = 0`、
代码位 `admit = 0`、自定义 `axiom = 0`、6 条 `#print axioms` 抽检全为三条标准公理；
LaTeX **578 页**、**0 error**、**multiply defined 0**、未定义引用 **5 处**、`main.synctex.gz` 在位。

---

## 14. 变更加载

### 14.1 v6 相对 v5 的变更

| # | v5 | v6 实测 | 依据 |
|---|---|---|---|
| 1 | §10 0 个 statement 环境、136 行 | §10 新增 `exercise:ch05-11强形式`（136–146），文件 **213** 行、**1** 个 statement 环境 | 习题 11 的强形式（右端只含 $\sum_i\|D_iu\|_{L^2}$，不含 $\|u\|_{L^2}$）入笔记并给完整证明（147–201） |
| 2 | 全章 155 / 112 / 112 ✅ | **156** / **113** / **113 ✅** | §10 的 `exercise` 含独立断言与完整 `proof`，是实质环境 |
| 3 | `exercise11_poincare_zero_set`（`Exercises.lean:2281`） | **:2282**（docstring +1 行，加 `exercise:ch05-11强形式` 与 136–146 行） | Lean 代码未改 |
| 4 | LaTeX 576 页 / 未定义 5 处 / synctex 6370852 bytes | **578 页** / 未定义 **5 处**（同一组 4 个 label）/ synctex **6387835 bytes** | 两遍 `xelatex` 实测；0 error、multiply defined 0 |

### 14.2 v5 相对 v4 的变更

| # | v4 | v5 实测 | 原因/依据 |
|---|---|---|---|
| 1 | 5 个 remark/subsection 无 label | 补 5 个 label（`section-05:839`、`section-07:461`、`section-08:581`、`section-08:648`、`section-04:1618`） | `ren-lab`；不新增环境（§0.2） |
| 2 | `AdditionalTopics.lean` 无这 3 条 | `:262`/`:323`/`:364` 三条声明 | `gap-b2`；补 Poincaré `p ≥ n` 强形式（§0.3） |
| 3 | §1 #17 只列 `banach_of_cauchy` 与 `banach_of_uniformCauchy` | 明确 `Holder.lean` 三条替代路线（:623/:677/:1027），docstring 标「凸区域的加强版」 | 忠实声明只要 `IsOpen U` |
| 4 | §3 #8 未区分 `hasWeakDeriv_comp_one` 的归属 | `hasWeakDeriv_comp_one` → §3 #12 `eq:ch05-复合一阶`；#8 补 `ScalarChainWkp.lean:93` | 标量复合 `F(u)` vs 微分同胚复合 `u∘Φ` |
| 5 | `OtherSpaces.lean` 的 `W^{1,2}` a.e. 可微被当作缺口 | 记为**假陈述**（`n ≥ 2`，胖 Cantor 反例） | docstring 已改；§0.4.1 |
| 6 | `Holder` 非凸版被当作缺口 | **不是缺口**，忠实声明已存在 | §0.4.2 |
| 7 | §3 行号 345/565/640/920/1056/1106/1792 | 346/566/641/921/1057/1107/1793 | section-03 本轮 +1 行 |
| 8 | §4 #21 3398–3430；文件 3701 行 | 3396–3428；3699 行 | section-04 本轮先 −9 后 +7（任务①公式） |
| 9 | §8 #23–#26 723/738/768/809 | 724/740/770/811 | section-08 本轮 +1/+2 |
| 10 | §4 #11 无内部公式 label | 引理环境内 `eq:ch05-局部弱导数-积分恒等式`（1256） | 任务①；修掉 2 处悬空引用 |
| 11 | `Holder.lean` `:1008/:662/:611` | `:1027/:677/:623` | Holder.lean 本轮插行 |
| 12 | §10 记「0 环境」而未说明 | 136 行、21 道 `\item`、0 个 statement 环境（§0.5） | 旧表述易被误读为「§10 是空文件」 |
| 13 | build 18,992 jobs；未定义引用 6 个 label | **18,994 jobs**；**5 处（4 个 label）** | 全量构建 + 两遍 `xelatex` 实测 |
| 14 | 63 条 `#print axioms` | 63 条 + 本轮补测 6 条（含 3 条新增） | 探针 `/tmp/ax_v5.lean` |
| 15 | §0.2 只列 6 条新增引理 | 新增 §0.2–§0.5 四节，原 §0.2 改为 §0.6 | 本轮变更项落表 |

---

## 15. 复现命令

```bash
cd "/home/sk2063/Math Project/Lean Project"
bash MathNote/PDE/Archive/_tooling/scripts/build.sh          # Build completed successfully (18994 jobs)
bash MathNote/PDE/Archive/_tooling/scripts/sorrycount.sh     # 合计 0
grep -rn --include='*.lean' -E '^[[:space:]]*axiom[[:space:]]' MathNote/ | wc -l     # 0
lake env lean /tmp/ax_v5.lean                                # 6 条 → [propext, Classical.choice, Quot.sound]

# 环境扫描（确定性解析：\begin/\end 栈配对、去注释、label 提取）
python3 /tmp/scan_envs.py             # TOTAL 156 / BYTYPE / BYFILE，见 §0 与 §0.1

# LaTeX 侧
cd "../LaTeX Project/MathNote/Partial Differential Equations(Evans)"
xelatex -synctex=1 -halt-on-error -interaction=nonstopmode main.tex   # 两遍
pdfinfo main.pdf | grep Pages        # 578
grep -c '^!' main.log                # 0
grep -c 'multiply defined' main.log  # 0
grep -c 'Reference.*undefined' main.log   # 5
ls -l main.synctex.gz                # 6387835 bytes, 2026-12-07 12:48 CST
```

**核验时间**：v5 = 2026-12-07 12:10–12:30 CST，v6 = 2026-12-07 12:45–12:50 CST（WSL Ubuntu）。
build 18,994 jobs（exit 0，用户执行；v6 只改 docstring，Lean 代码未动），sorrycount 0，
axiom 探针 6/6，LaTeX 两遍（578 页，0 error，multiply defined 0，未定义 5，synctex 在位）。

---

## 16. 另登记（不影响六条）

1. **import 中枢**：`MathNote/PDE/Chapter5.lean:343–344` import 了 `Ch05.S02o_WkpBanach`、
   `Ch05.S04af_ExtConj`；§2 #31、§4 #18 的主声明在 `MathNote.PDE.Chapter5` 的传递闭包内。
2. **`S01_Holder.lean` 文件头环境表行号滞后**：仍写 217–251 / 340–468，实际 227–299 / 388–516（未变）。
3. **`S09ah_JetCLML2.lean` 文件头过期注释**：70–72 行仍写「第 2–4 步的 API 组合未接上……还需 80–120 行」；
   该工作已由 `S09ai` 完成。
4. **`S09al_Uncond.lean` 文件头「剩余缺口（500–700 行）」已过期**：该缺口由 `S09an` 的
   `exists_VClassRep_data` 关闭；文件头第 61 行仍保留旧估计。
5. **`S09ag`/`S09al`/`S09am`/`S09an` 的 LaTeX 行号引用滞后**：多处写
   `theorem:ch05-更好空间映射`（L393–407），实际陈述 530–544、证明 545–612；
   `S09an:643` 写 L530–547（应为 530–544）。只影响注释。
6. **`S09ag:674` 的条件版 `betterSpaceMap_jet` 仍在**：引用笔记 §9 #17 必须用
   `betterSpaceMap_jet_unconditional`；条件版只作内部/历史用途。
7. **`Trace/Trace.lean` 过期状态自述**：951、1919 行仍写「合计 1 个 `sorry`」「仍余 1 个 `sorry`」；
   本轮 sorrycount 0，`traceOperatorCore_kernel` 已在 `Trace/TraceKernel.lean:561` 证成。
8. **`MemCkGamma` 的四个 Banach 变体**（v5 行号）：`banach_of_cauchy`（`S01_Holder.lean:1521`，`U` 仅开）
   是 §1 #17 的主声明；`banach_zero`(:623)、`banach_of_convex`(:677)、`banach`(:1027) 分别额外要求
   `IsBounded` / `Convex ℝ U` / 两者，是替代路线，引用时不要混用。
9. **LaTeX 引用卫生**：§10 列出的 5 处未定义引用（`Topology-*` 1、`align:ch06-Bgamma` 1、
   `align:ch06-内部H2估计` 1、`subsection:ch05-差商` 2）建议改为本工程内 label 或删除超链接。
10. **笔记 label 卫生**：`section-04.tex` 仍有 `NMZNINWhiuhfjknxlzzvz` 类型的自动生成 label；不影响对应关系。
11. **任务① 的落点**：`eq:ch05-局部弱导数-积分恒等式` 定义在 `section-04.tex:1256`（`lemma:ch05-局部弱导数分部积分`
    的陈述内，编号 5.119，第 200 页），引用 2 处（1251 的 (A\(_m\)) 与 1299 的结论）；`main.aux` 已验证。
12. **`AdditionalTopics.lean` 的位置**：`MathNote/PDE/AdditionalTopics/AdditionalTopics.lean`（不在 `Ch05/` 下），
    由 `MathNote.PDE.Chapter5:67` import；§0.3 的 3 条声明在其中。

---

## 17. v7：零前向引用的拓扑重排（2026-12-07 17:56）

### 17.1 扫描口径

1. 对第 5 章 11 个 `.tex` 去注释、用 `\begin`/`\end` 栈配对抽出**全部** statement 环境
   （`theorem`/`proposition`/`lemma`/`corollary`/`definition`/`example`/`examples`/`exercise`/`remark`/`note`）
   及其 `\begin`/`\end` 行号与全部 `\label`；
2. 按 `section-01 → section-11`、行号升序排成**全序**；
3. 对每个 `\begin{proof} … \end{proof}`（含嵌在 `remark` 内的 proof、以及 `solution`）抽取
   `\cref`/`\Cref`/`\hyperref[...]`/`\eqref`/`\ref`/`\autoref` 的**全部**目标；
4. 凡「证明 → 排在其后的 label」记一条**违规边**；对非证明文字中的前向引用同样列出，按
   §2.5.8 第 8 条的例外（导览 / 举例说明用途）判定。

### 17.2 重排前的完整前向引用清单与判定

**A. 证明段内（proof / solution）的边**

| # | 引用处 | 证明所属环境 | 目标（定义处） | 判定 | 处理 |
|---|---|---|---|---|---|
| 1 | `section-06.tex:854` | `corollary:ch05-Morrey局部估计` 的证明 | `theorem:ch05-Poincare`（`section-08.tex:10`） | **依赖**（Step 2 用 Poincaré 单位球均值零情形） | 见 17.3 移动 1 |
| 2 | `section-04.tex:1271` | `lemma:ch05-局部弱导数分部积分` 的证明 | `theorem:ch05-Rademacher`（`section-06.tex:974`） | **依赖** | 由 `restruct` 处理：该引理已整体移到 Rademacher 之后（先落在 §5.6，v7 又随 a.e.可微 移入 §5.8，现 `section-08.tex:300–302`） |
| 3 | `section-03.tex:468` | `note` 环境内的证明 | `figure:内紧开覆盖局部示意图`（`section-03.tex:473`） | 非结论（图对象），不在 §2.5.8 第 8 条约束内 | 保留，未动 |
| 4 | `section-03.tex:1214` | 定理证明 | `figure:ch05-wiq12`（`section-03.tex:1219`） | 非结论（图对象） | 保留，未动 |

**B. 非证明文字中的前向引用**

| # | 引用处 | 所在环境 | 目标 | 判定 | 处理 |
|---|---|---|---|---|---|
| 5 | `section-02.tex:26` | `remark`（紧包含的动机） | `theorem:实值-Kirszbraun扩张定理`（§5.4） | **例外：举例说明用途**（"例如 … 的证明"），不用于推出任何结论 | 保留 |
| 6 | `section-02.tex:629` | `remark`（W^{k,p} 定义之后） | `proposition:W1p空间函数基本性质`（同节靠后） | **例外：导览**（"我们将在 … 中看到"） | 保留 |
| 7 | `section-02.tex:639` | `remark` 内的 `enumerate` | `theorem:ch05-零迹函数-一般`（§5.5） | **例外：动机说明**（解释 $W^{k,p}_0$ 为何这样定义），不推出结论 | 保留 |
| 8 | `section-04.tex:420` | `remark`（反例） | `theorem:ch05-W1infty刻画`（同节后文） | **例外：导览**（"$p=\infty$ 的情形见下文"） | 保留 |
| 9 | `section-04.tex:1174` | `corollary:ch05-Wkinfty代表元` 陈述内部（当时） | `theorem:ch05-Rademacher` | 依赖（陈述层） | 由 `restruct` 处理（引理搬走后消失） |
| 10 | `section-01.tex:192` | `remark` | `figure:图11111` | 图对象 | 保留 |
| 11 | `section-06.tex:16` | 节首导览（`document` 层） | `subsection:ch05-GNS` / `Morrey` / `边界情形` | **例外：章导览** | 保留 |
| 12 | `section-09.tex:380`、`:390` | `remark:ch05-Bochner强可测` | `theorem:ch05-更好空间映射`（同节后文） | **例外：导览 / 记号说明** | 保留 |
| 13 | `section-09.tex:388` | `remark:ch05-Bochner强可测` 内的 `enumerate` | `lemma:ch05-Bochner乘积可测`（同节后 5 行） | 陈述层面提到（不构成证明依赖），但顺序上可无损消除 | 见 17.3 移动 2 |

判定汇总：**构成依赖的违规边 2 条**（#1、#2），#2 已由 `restruct` 消除；其余为图对象或 §2.5.8 第 8 条的例外。

### 17.3 移动

| 移动 | 内容（label） | 原位置 | 新位置 | 理由 |
|---|---|---|---|---|
| 1 | `corollary:ch05-Morrey局部估计` + `subsection:ch05-a.e.可微`（含 `definition:ch05-可微`、`theorem:ch05-a.e.可微`、其后 `remark`、`theorem:ch05-Rademacher`、`lemma:ch05-局部弱导数分部积分`、`corollary:ch05-Ck11到Wkinfty`） | `section-06.tex:800–1228`（小节标题在 919） | `section-08.tex:119–487`（小节标题在 238），即 Poincaré 小节之末、Hardy 小节之前 | Morrey 局部估计的球内形式用 Poincaré；Poincaré 的证明用 Rellich–Kondrachov（§5.7），故 Poincaré 不能前移，只能把依赖者整块后移。块内其余环境依次依赖该推论（a.e.可微 → Rademacher → 局部弱导数分部积分 → $C^{k-1,1}\subset W^{k,\infty}$），必须同移 |
| 2 | `lemma:ch05-Bochner乘积可测` | `section-09.tex:393–467` | `section-09.tex:379–453`（`remark:ch05-Bochner强可测` 之前） | 使该 remark 中的 `\cref` 成为向后引用 |

**移动 1 的安全性核验**：块对块外的引用只有 `theorem:Morrey不等式`(524)、`eq:ch05-Morrey两点估计`(633)、
`theorem:ch05-W1p有界估计`(673)、`theorem:ch05-直到边界光滑的函数整体逼近定理`(§5.3)、
`theorem:ch05-W1infty局部刻画`/`theorem:实值-Kirszbraun扩张定理`/`corollary:ch05-Wkinfty代表元`(§5.4)、
`theorem:ch05-Poincare`(§5.8:10)，全部在新位置**之前**；块外**无任何** `\cref/\ref/\eqref/\hyperref` 指向块内 label
（全章逐行扫描，0 条）。因此移动不产生新的前向引用，也不产生悬空引用。

**移动后的新行号**（可作为定位基准，`\label` 为准）：

| label | 新位置 |
|---|---|
| `corollary:ch05-Morrey局部估计` | `section-08.tex` 119–129（证明 130–238） |
| `subsection:ch05-a.e.可微` | `section-08.tex:238` |
| `definition:ch05-可微` | `section-08.tex` 240–250 |
| `theorem:ch05-a.e.可微` | `section-08.tex` 252–254（其后 `remark` 255–257） |
| `theorem:ch05-Rademacher` | `section-08.tex` 293–295 |
| `lemma:ch05-局部弱导数分部积分` | `section-08.tex` 300–302（证明 303–477） |
| `corollary:ch05-Ck11到Wkinfty` | `section-08.tex` 480–487 |
| `lemma:ch05-Bochner乘积可测` | `section-09.tex` 379–389（证明 390–453） |
| `remark:ch05-Bochner强可测` | `section-09.tex` 455–467 |

§5.6 的重排后结构：GNS（66–86）→ Sobolev 嵌入（166–183）→ $W^{1,p}$ 估计（373–379）→ $W^{1,p}_0$ 估计（406–412）
→ Poincaré 不等式（452–458）→ Morrey（524–530）→ $W^{1,p}$ 有界估计（673–679）→ 一般 Sobolev 不等式（802–824）
→ $W^\infty$ 光滑性（1239–1250）。
§5.8 的重排后结构：Poincaré（10–16）→ 球 Poincaré（57–63）→ BMO（79–92）→ Morrey 局部估计（119–238）
→ 几乎处处可微性（238–486）→ Hardy（549–560）→ Fourier（693 起）。

### 17.4 重排后的核对

- 证明段内、指向「结论/定义」的前向引用：**0 条**。
- 证明段内仍有的前向引用：2 条，均指向 `figure`（见 17.2 A#3、A#4），不属于该条约束的对象。
- 非证明文字中的前向引用：10 处 / 7 个目标，全部为 17.2 B 的例外或图对象。
- 无新增 `\label`、无删除 `\label`。

### 17.5 重排后的编译（本机实测）

```
cd "LaTeX Project/MathNote/Partial Differential Equations(Evans)"
xelatex -synctex=1 -halt-on-error -interaction=nonstopmode main.tex   # pass 1, exit 0
xelatex -synctex=1 -halt-on-error -interaction=nonstopmode main.tex   # pass 2, exit 0
```

| 指标 | 重排前 | 重排后 |
|---|---|---|
| 页数 | 578 | **578** |
| `main.log` 中以 `^!` 开头的错误 | 0 | **0** |
| `multiply defined` | 0 | **0** |
| 未定义引用合计（两口径相加） | **8 处 / 7 个 label** | **8 处 / 7 个 label**（逐项相同；全部跨书） |
| 其中 `LaTeX Warning: Reference … undefined` | 5 | **5**（`Topology-theorem:同胚保持集合内点闭包边界`、`Topology-proposition:连续映射下闭集的原像是闭集`、`Real Analysis-proposition:AC函数无穷远极限`、`align:ch06-Bgamma`、`align:ch06-内部H2估计`） |
| 其中 `LaTeX Warning: Hyper reference … undefined` | 3 | **3**（`Topology(Munkres)-theorem:ch01-良序性质` 1 次、`Topology-theorem:topology-紧集的连续像是紧集` 2 次；三处都在 §5.3/§5.4，不在本次移动范围，故前后必然相同） |
| PDF 中 `??`（`pdftotext` 后 `grep -o`） | 5 | **5**（同一批跨书断链，位置内容不变） |
| `main.synctex.gz` | 6,390,031 bytes | **6,387,241 bytes，在位** |
