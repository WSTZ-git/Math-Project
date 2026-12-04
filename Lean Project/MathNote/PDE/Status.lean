import Mathlib
import MathNote.PDE.Chapter5

/-!
# 形式化状态地图：Evans 第 5 章（Sobolev 空间）

本文件不含新定理，只记录**已证 / 未证**的精确对照，以及每个剩余 `sorry`
所缺的确切前置工具。

## 总览

| 指标 | 数值 |
|---|---|
| Lean 源文件 | 37（`MathNote/PDE/*.lean`） |
| 总行数 | ≈ 35 900 |
| 声明总数 | 1153 |
| **已证声明** | **1134** |
| `sorry` 总数 | **1**（2026-12-01 更新；下方第四节为历史清单，未随本轮回填） |
| `axiom` | 0 |
| 以 `True` 代替命题 | 0 |
| `lake build MathNote.PDE.Chapter5` | **通过（0 error，18 315 jobs）** |

## 一、章节对照

| 节 | LaTeX | Lean 文件 | 行数 | 声明 | sorry |
|---|---|---|---|---|---|
| §1 | H"older 空间 | `Holder` | 321 | 20 | 1 |
| §2 | Sobolev 空间 | `WeakDeriv` `Sobolev` `WkpNorm` `Uniqueness` `MultiUniqueness` `Completeness` `Product` `MultiIndex` `SobolevBasic` | 2 771 | 168 | **0** |
| §3 | 逼近 | `Mollifier` `LpTools` `Approximation` `CompositionSobolev` `CompositionLp` `SecondOrder` `FaDiBruno` `ChangeOfVariables` `Inequalities` | 4 519 | 200 | 2 |
| §4 | 差商与扩张 | `DifferenceQuotient` `DifferenceQuotientW1p` `Extension` | 1 262 | 49 | 5 |
| §5 | 迹 | `TraceBase` `BoundaryTools` `Trace` | 2 440 | 107 | 3 |
| §6 | Sobolev 不等式 | `SobolevExp` `GNS` `SobolevInequality` | 3 606 | 89 | 7 |
| §7 | 紧性 | `Compactness` | 161 | 5 | 2 |
| §8 | 附加课题 | `AdditionalTopics` | 383 | 13 | 6 |
| §9 | 其他函数空间 | `OtherSpaces` | 967 | 60 | 5 |
| §10 | 习题 | `Exercises` | 618 | 26 | 9 |
| — | 一维线积分工具 | `LineIntegral` | 2 214 | 92 | 1 |
| §11 | `section-11.tex`（空） | — | — | — | — |

## 二、本轮新建立的底层数学工具（全部无 sorry）

这些是 Evans 第 5 章证明所依赖、而 Mathlib v4.36 中**不存在**的分析工具，
已自底向上完整实现：

### `LpTools.lean`（940 行，0 sorry）
* `lpTools_rpow_lintegral_mul_le` — 概率密度下的幂平均（Hölder 推出）
* `lpTools_eLpNorm_mollify_le` — **卷积的 `L¹ * Lᵖ → Lᵖ` 界** `‖u^ε‖_p ≤ ‖u‖_p`
  （Jensen + Tonelli，绕过 Mathlib 缺失的 Young 不等式）
* `lpTools_tendsto_eLpNorm_sub_translation` — **平移在 `Lᵖ` 中连续**
* `lpTools_mollify_tendsto_Lp` — **`u^ε → u` 于 `Lᵖ`**

### `LineIntegral.lean`（2 214 行，1 sorry）
* `sliceAt` 及 13 条基本引理（坐标切片）
* `lineIntegral_integral_eq_sub_of_hasDerivAt` — 一维 FTC
* `lineIntegral_abs_sub_le_integral_abs_deriv` — `|f b - f a| ≤ ∫|f'|`
* `lineIntegral_contDiff_sub_eq_integral` — **沿直线的牛顿–莱布尼茨公式**
* `lineIntegral_contDiff_abs_le_lintegral` — **点态 Sobolev 界** `|u x| ≤ ∫‖Dᵢu‖`
* `lineIntegral_testFunction_abs_le_lintegral` — 试验函数版本
* `lineIntegral_ae_slice_hasWeakDeriv` — **弱导数的几乎每条线版本**（Fubini 分解
  + 可数 `C¹` 稠密试验族，950 行）

### `BoundaryTools.lean`（1 734 行，1 sorry）
* `bndSurfMeasure` — 超平面上的曲面测度，**证明了它就是 Hausdorff 测度**
  （`bndSurfMeasure_eq_euclideanHausdorffMeasure`），σ-有限、平移/伸缩不变
* `bnd_lintegral_split`、`bnd_integral_slab`、`bnd_lintegral_eq_integral_slices` —
  Fubini / 层饼 / coarea 公式
* `bnd_halfspace_divergence` — **半空间散度定理**
  `∫_{x_i>0} ∂ᵢu = -∫_{x_i=0} u dσ`
* `bnd_isometry_divergence` — 线性等距版本
* `bnd_one_dim_trace`、`bnd_trace_inequality`、`bnd_trace_inequality_halfSpace` —
  **迹不等式**
* `bnd_ftc_bound`、`bnd_rpow_integral_le_two` — 一维迹估计的两个分析核心

### `GNS.lean`（1 333 行，**0 sorry**）
* `gns.gridLines` — Gagliardo 网格线引理（Evans 5.6.1 Step 2）
* **`gns.gagliardo`** — `∫|u|^{n/(n-1)} ≤ (∫‖Du‖)^{n/(n-1)}`，常数 1
* **`gns.testFunction` / `gns.gns_shadow`** — **GNS 不等式，常数 `p(n-1)/(n-p)`**
* `gns.map_smul_translate_ball`、`gns.lintegral_le_eLpNorm_mul_rpow_volume` —
  Morrey 所需的球换元与球 Hölder
* `gns.ball_integral_estimate`、`gns.abs_sub_le_holderConst`、`gns.supNorm_le`
* **`gns.morrey_testFunction`** — **Morrey 不等式**

### `SobolevExp.lean`（323 行，0 sorry）
从 `SobolevInequality.lean` 切出的定义层（`conjugateExponent`、`gradNorm`、
`morreyExponent`、`generalExponent`、`HasExtension`、`MemCinftyClosure` 等
及其全部算术引理），使 `SobolevExp → GNS → SobolevInequality` 依赖无环。

### `TraceBase.lean`（97 行，0 sorry）
迹层共享定义（`traceRn`、`traceIsC1Boundary`、`traceSurfaceMeasure` 等），
使 `TraceBase → BoundaryTools → Trace` 依赖无环。

## 三、本轮关闭的重要定理

| 定理 | 出处 |
|---|---|
| **`sobolevIneq.gns`**（GNS 不等式） | §6 |
| **`sobolevIneq.morrey`**（Morrey 不等式） | §6 |
| **`sobolevIneq.w1p_estimate`**（`W^{1,p}` 估计） | §6 |
| **`sobolevIneq.w1p0_estimate`** | §6 |
| **`sobolevIneq.sobolev_embedding_ln`** | §6 |
| **`traceHalfSpaceEstimate`**（迹估计） | §5 |
| `bnd_halfspace_divergence`（散度定理） | §5 |
| `approxLocal`（局部逼近） | §3 |
| `MemWkp0On.exists_testFunction_approx`（Evans Thm 3） | §3 |
| `hasWeakDerivMulti_leib`（**多指标弱 Leibniz 法则**） | §3 |
| `mollify_tendsto_Lp`、`mollify_contDiff` | §3 |
| `rademacher`（**Rademacher 定理**） | §8 |
| `hasWeakDeriv_of_lipschitzOn`（Lipschitz ⟹ 弱导数存在） | §4 |
| `exists_boundaryFlatteningCover`（边界拉平覆盖） | §4 |
| `radial_singular_memWkp`（径向奇异函数） | §2 |
| `MemWkpOn.completeSpace`（见下方审计备注） | §2 |
| `MemCkGamma.mono` 等 Hölder 代数 | §1 |

## 四、历史缺口记录（**已过期**：2026-12-03 复核全库 `sorry = 0`）

> 以下清单是 2026-11 的历史记录，保留以便追溯。**当前全库 `sorry = 0`**（用
> `bash MathNote/PDE/Archive/_tooling/scripts/sorrycount.sh` 的「剥离注释后的
> `\bsorry\b`」权威口径核验）；`moreCalculus`、`abstractCalculus`、
> `betterSpaceMap_LMInput`、`memHneg1_iff_exists_representation` 等均已闭合。

### §6（4）—— `SobolevInequality.lean`（`general_sobolev_gt` 的 `k=1` 情形已证：`general_sobolev_gt_one`）
| 定理 | 缺口 |
|---|---|
| `morrey_local` | 把 `gns.ball_integral_estimate` 局部化到 `eLpNorm … (restrict (ball x (2r)))`，再用 `approxLocal` 过到弱导数（5 步计划已写入 docstring） |
| `general_sobolev_lt` | `k` 归纳；**注意陷阱**：必须先用 `eLpNorm_rpow_interp` 建立 `L^{P(m+1)}` 才能得 `L^{P(m)}` |
| `general_sobolev_gt` / `_gt_integer` | `morrey` + `k` 归纳 + 构造 `MemCkGamma` 代表元 |
| `contDiffOn_of_memSobolevInfty` | 依赖上一条 |
| `w1p_bounded_estimate` | 需直接用扩展 + `morrey`（不能由 `general_sobolev_gt` 推出） |
| `exists_memCinftyClosure_of_memSobolevInfty` | `p = ⊤` 分支需要 `p = ∞` 的 Sobolev/Morrey 嵌入与 `HasExtension` 的指数单调性 |

### §10 习题（8）
`exercise6`、`exercise10`、`exercise11`、`exercise12`、`exercise13a/13b/13c`、
`exercise15a/15b`。多数需要 `W^{1,p}` 的 Lipschitz 复合链式法则
（路线已记录：局部 `L¹_loc` 闭包 + 磨光收敛 + `G_δ = √(t²+δ²)−δ`）、
覆盖引理（Vitali）、或 Fourier 乘子与弱导数的交换。

### §8 附加课题（4）
`poincareInequality`（`p < n` 分支几乎可由 `w1p0_estimate` 得到）、
`poincareInequality_ball`、`memBMO_of_memW1n`（缺 John–Nirenberg）、
`ae_differentiable`（需 ACL）、`hardyInequality`（需 `W^{1,p}_0` 的散度定理）、
`fourierCharacterizationHk`（两条 Plancherel 公理不足；建议改用
Mathlib 的 `Real.fourierIntegral`）。

### §4 差商与扩张（5）

**导入环已解开**：`memW1p_of_diffQuot_bounded`（`theorem:ch05-差商弱导数`）已从
`DifferenceQuotient.lean` 移到 `DifferenceQuotientW1p.lean`——后者排在
`Compactness.lean` 之后，同时引用 `Compactness.fk_exists_subseq_tendsto` 与差商文件，
故 `DifferenceQuotient.lean → Extension.lean → Compactness.lean` 的环不再妨碍它。
`DifferenceQuotient.lean` 现已 **0 sorry**。

`memW1p_of_diffQuot_bounded` 的**陈述被再次修正**（`TODO(statement fixed)`）：
上一轮加的 `hout : ∀ x, x ∉ U → u x = 0` 仍不足——`HasWeakDeriv` 要求对**一切**
`φ ∈ C_c^∞(ℝⁿ)` 分部积分，而差商界只给出 `Lᵖ(U)` 内部的信息。反例：
`n = 1`、`U = (0,1)`、`u = 1_U`、`C = 0` 时 `hC`、`hout` 全成立，但
`∫ u ∂φ = φ(1) - φ(0)` 只能由「测度 `δ_1 - δ_0`」实现，任何
`g =ᵐ 0` 于 `U` 的 `Lᵖ` 函数都不行。现结论改为「按 `TestFunction U` 检验」的
弱导数（Evans 5.8.2 (ii) 的 `u ∈ W^{1,p}(V)` 写法）。

剩余缺口**不是** Fréchet–Kolmogorov，而是 `Lᵖ` 弱紧性：由
`‖D^{h_k}u‖_{Lᵖ} ≤ C` 抽弱/强收敛子列等价于 Riesz 表示 `(L^{p'})* ≃ L^p`
（= `L^p` 自反性 / Banach–Alaoglu）。Mathlib v4.36 全库无 `ReflexiveSpace`、
`Mathlib/Analysis/Normed/Lp/` 无对偶结果。`fk_exists_subseq_tendsto` 不能用：
其平移模假设 `sup_k ‖τ_z D^{h_k}u - D^{h_k}u‖_{Lᵖ} → 0` 无法从一致 `Lᵖ` 界推出，
因为 `τ_z D^h u - D^h u = D^h(τ_z u - u)` 是 `u` 的**二阶**差商，而一阶差商
有界的 `Lᵖ` 函数恰是 `W^{1,p}` 函数，其二阶差商在 `1 < p < ∞` 时无一致界。

已证的「取极限第一步」：`DifferenceQuotientW1p.tendsto_integral_mul_diffQuot`
——`∫ u · D^h φ → ∫ u · ∂_i φ`（控制收敛定理；`φ` 光滑紧支撑、`u` 局部可积）。
配合差商文件已证的 `integral_diffQuot_mul`，弱导数恒等式的取极限只剩
「`∫ D^{-h}u · φ → ∫ g φ`」这一半（Hölder + 弱紧性给 `g`）。

其余未证：`memWkinfty_iff_contDiffOn_lipschitz`（需迭代 ACL）；
`exists_reflectHalfSpace_memWkp`（需 Vandermonde 系数 + 光滑逼近 + 分片分布导数）、
`extension_exists`（需反射 + 高阶链式法则 + `C^k` 微分同胚下的 `wkpENorm` 控制）。

### §9 其他函数空间（**已全部闭合**，2026-12-03）
`memHneg1_iff_exists_representation`、`hneg1HilbertENorm_eq_iInf_representation`
（用 `H^1_0` 的 Hilbert 结构与 Riesz 表示，已证）、`abstractCalculus`（含 `p = ∞`：
`TimeCalculus/AbstractCalculusTop.lean`）、`moreCalculus`（`MoreCalculusDone.lean`）、
`betterSpaceMap`（非零迹版为假，已删除；零迹版
`BetterSpaceMapFinal.betterSpaceMap_zeroTrace` 依赖的解析内核
`betterSpaceMap_LMInput` **已证**，其两条 v-槽可测性假设 `hN`/`hVstar` 也已由
`MemL2HmZeroTimeMeas` 推出，见 `TimeCalculus/BetterSpaceMapVStarMeas.lean` 与
`README.md` 第 80 条）。

**2026-11-28 更新**：`abstractCalculus` 已闭合。`betterSpaceMap` 的「bundled `H^m_0(Ω)`、
完备性、**闭性**、`H^m_0 ↪ L²` 的**单射性**」已在 `HmSpaceClosed.lean`（631 行，零 `sorry`）
中全部完成：`hmz_isClosed_sub`（`hmzSub` 闭）、`hmzSub_completeSpace`、
`hmzClosedToL2_injective` / `hmzClosedToL2_eq_zero_iff`。仍剩的缺口是：
(a) `moreCalculus` —— **已闭合**（`TimeCalculus/MoreCalculusDone.lean`，零 `sorry`）；
(b) `betterSpaceMap` 的解析主体 —— **已闭合**（`betterSpaceMap_LMInput`，零 `sorry`）；
(c) `betterSpaceMap` 的陈述层缺口 —— 用 `MemL2HmZeroTimeMeas` **恢复** Evans 原假设
（Bochner 空间定义本身要求取值强可测；这是恢复而非额外加强）。

### §5 迹（2）
`traceOperatorData_nonempty`（迹算子存在性）、`trace_linfty_kernel_strict`、
`bnd_domain_divergence`（全局 Gauss–Green）。**已改为图形参数化（向量测度）形式，在
`DomainDivergence.lean` 中完整证明：零 `sorry`，`#print axioms` 仅 `propext /
Classical.choice / Quot.sound`，无 `sorryAx`。** 左端 `∫_U (Du)·v` 与假设同原 σ-形式逐字相同。
原 σ-形式与 `C¹` Hausdorff 面积公式等价（机器验证见 `GraphAreaEquiv.lean` 的
`svmGraphVariation_eq_surfaceMeasure_iff`），故在本库不可证；其**唯一**缺口是
`AreaFormula.bndAreaFormulaHolds`，与已证的参数化形式互不阻塞。

### §3 逼近（2）
`exists_contDiff_approx_memWkp`（组装；缺一个内正则性引理 + 对角化）、
`hasWeakDeriv_comp_one`（陈述缺陷已报告：`OpenPartialHomeomorph` 在 `source`
之外是任意函数）。

### §7 紧性（2）
`rellichKondrachov`、`rellichKondrachov_holder`（需 Fréchet–Kolmogorov，
Mathlib 无）。

### §1 / line integral（2）
`MemCkGamma.banach`（需「`C^n` 函数的一致极限仍 `C^n`」，Mathlib 无）、
`lineIntegral_sub_eq_integral_of_hasWeakDeriv`（缺"光滑原函数"砖块）。

## 五、审计备注（重要）

1. **`MemWkpOn.completeSpace` 虽已证，但陈述不是完备性**：它的 Cauchy 条件
   只约束范数序列 `m ↦ wkpNormReal (u m)` 而非 `‖u m − u l‖`，结论也只要求
   该数列收敛到某个元素的范数。真正的 `W^{k,p}` Banach 完备性仍未建立。
   已在 docstring 中标注 `⚠️ 审计结论`。
2. **`HasWeakDeriv` 是全空间谓词**（试验函数不限制在 `Ω` 上），因此
   「`u` 在 `Ω` 上 Lipschitz ⟹ `u ∈ W^{1,p}(Ω)`」一类陈述需要额外假设。
   本轮据此修正了 20 余条陈述（见 `Status` 历史记录与各文件 `TODO(statement fixed)`）。
3. **弱导数只决定 a.e. 类**：对任意代表元，「逐点的沿直线牛顿–莱布尼茨公式」
   是假的；`LineIntegral` 的结论必须带 `∀ᵐ x` 与 `Continuous u`（或陈述在
   AC 代表元上）。Morrey/Trace 的证明必须针对 AC 代表元。
4. 本轮修正的**假命题**（均在 docstring 中留有反例）：
   `Holder.MemCkGamma.banach`（结论需限制在 `U`）、
   `AdditionalTopics.ae_differentiable`、`AdditionalTopics.poly_weight_equiv`
   （系数 `c = 2^{-k}`）、`Extension.reflectHalfSpace`（定义本身写错）、
   `Extension.W1infty_iff_lipschitz_norm` / `Wkinfty_iff_ck_lipschitz`（`↔` 需修正）、
   `DifferenceQuotient.W1infty_iff_lipschitzOn`、
   `Approximation.exists_testFunction_approx_memWkp`（`C_c^∞` 只在 `W^{k,p}_0` 中稠密）、
   `Approximation.approxLocal`（漏了 `−D^αu`）、
   `SobolevInequality.morrey`/`morrey_top`/`morrey_local`/`contDiffOn_of_memSobolevInfty`、
   `OtherSpaces.abstractCalculus`（缺 `[CompleteSpace X]`）、`Hneg1Rep.pairing`、
   `Exercises.exercise15a/15b/6/11/12`。


## 七、最新一轮进展（追加）

* **标量弱导数链式法则（未纳入）**：`hasWeakDeriv_comp_scalar`
  （`u` 有弱导数 `g`、`F(0)=0`、`|F'|` 有界 ⟹ `F∘u` 有弱导数 `F'(u)·g`）
  的尝试版 `ScalarChain.lean` **无法通过编译**：其 `hasWeakDeriv_comp_scalar_of_memLp`
  中手写的磨光逼近触发 Lean 的 `whnf` 病态展开（12M heartbeats 超时、RSS 涨到 13GB）。
  已把该文件移出工程（存档于 `Scratch/archive/ScalarChain.lean.broken`），
  因为「留在工程里但编不过」比「移出」更糟。**重写方案**：把手写磨光换成
  `Approximation.approxLocal`（已证）+ 局部 `L¹` 版的 `HasWeakDeriv.of_tendsto_l1`，
  使 `whnf` 不再展开 `mollify …` 项。§10 习题 13a/13b/13c 因此仍缺这一条。
* **`LineIntegral.lean` 已 0 sorry**：`lineIntegral_sub_eq_integral_of_hasWeakDeriv`
  证毕 —— 即 **ACL 定理**（弱导数 = 有 AC 代表元的 a.e. 经典导数）。
* **`Holder.lean`**：`MemCkGamma.banach_of_convex`（`U` 凸时的**完整**证明，
  0 sorry）与 `banach_zero`（`k = 0` 且 `U` 任意）已证；一般 `U` 的
  `MemCkGamma.banach` 仍差**一条引理**（`|α| < k` 时低阶导数族的等度连续性，
  非凸 `U` 段不可用中值定理）。
* **`OtherSpaces.lean`**：修复了一个**假定义** `hneg1HilbertENorm`
  （单位球漏了 `u ∈ H^1_0(Ω)` 的成员条件，导致定理 (ii) 为假）。
* **`SobolevInequality.lean`**：新增 `general_sobolev_gt_one`
  （`general_sobolev_gt` 的 `k = 1` 完整情形）、`memCkGamma_zero_of_holderOn`、
  `HasWeakDerivMulti.jet_append_left`（**弱导数可左接**，绕开"弱导数可交换"
  这一并不存在的定理）。


## 八、再追加一轮（重要更正）

* **`ScalarChain.lean` 已重写并成功编译**（652 行，0 sorry）。上一版因 `whnf` 病态展开
  而编不过；解决办法是把磨光序列作为**自由变量** `τ` 传入辅助引理，使热点项停在投影上、
  无法展开 `mollify` 的参数。主定理 `hasWeakDeriv_comp_scalar` 是**一般 `L¹_loc` 版本**。
* **`OtherSpaces.memHneg1_iff_exists_representation`（Riesz 表示）已证**（约 900 行）：
  `H^1_0` 的子模结构 → `L² ⊕ (L²)ⁿ` 嵌入 → Hahn–Banach → 各坐标的 Riesz 表示。
* **`DifferenceQuotient.tangential_diffQuot_estimate` 已证**，且证明**不需要 ACL**
  （`iterDeriv` 在不可微点取 0，故 Fatou 直接给出结论）；`memWkinfty_iff_contDiffOn_lipschitz`
  的 `↔` 为假（两个反例），已替换为可证方向并证明。
* **`Exercises.exercise13a/13b/13c` 已证**（并带动习题 14）：靠新链式法则 + `F_δ` 逼近
  + 弱导数 a.e. 唯一性。
* **`Extension.hasWeakDeriv_piecewise` 已证** —— 分片 `C¹` 函数在界面上连续 ⟹ 弱导数存在
  且等于分片经典导数（跳跃项抵消的基始情形）；另有 `memWkpOn_of_hasWeakDeriv`、
  `bnd_halfspace_divergence_weighted`。
* **重要更正**：`exists_contDiff_approx_memWkp` 原先记录的「截断 + 磨光 + 对角线」配方
  **是错的**。反例：`u ≡ 1`、`α = [i]` 时截断误差 `= ‖∂_iζ_m‖_{L^p}`，而
  `Σ_i‖∂_iζ‖_{L¹} ≥ osc ζ = 1`，与 `p` 无关地下界为正，磨光又是 `L^p` 压缩，
  故任何取法都不收敛。正确路线是 **Meyers–Serrin 望远镜构造**
  （`η_k := ζ_k − ζ_{k−1}`，`Σ η_k = 1`，逐项用
  `exists_testFunction_approx_of_hasCompactSupport` 并以 `δ/2^k` 控制误差，
  级数在 `L^p` 绝对收敛）。该更正已写入文件。

## 九、命题 5.6（`W^{∞,p}`，`LaTeX: proposition:ch05-Winftyp`）

新增文件（均为 0 sorry）：`WeakDeriv/WkpNormCompare.lean`、`WeakDeriv/SobolevInfty.lean`、
`Tools/LpComplete.lean`、`WeakDeriv/WkpNormLoc.lean`、`WeakDeriv/SobolevInftyLoc.lean`、
`WeakDeriv/SobolevInftyLocComplete.lean`。

**已完成**

* (3) 前半：`wkpENorm_le_of_le`（`l ≤ m` 时 `‖·‖_{W^{l,p}} ≤ ‖·‖_{W^{m,p}}`）、
  `wkpENorm_le_of_mem`、`wkpENorm_le_of_memSobolevInftyOn`。
* (3) 后半：`wkpENorm_le_mul_of_le`（`0 < p ≤ q`，常数 `#(listsUpTo k) · |Ω|^{1/p-1/q}`）、
  `one_div_toReal_sub_nonneg`、`exists_wkpENorm_le_mul_of_bounded`（有界区域的 `∃ C ∈ (0,∞)` 形式）。
  集合包含本身用既有的 `MemWkpOn.mono_exponent`。
* (1) 距离：`sobolevInftyDist`（`ℝ` 值；用截断半范数 `wkpENormNat` 使 `u - v` 无条件可代入）、
  `sobolevInftyDist_nonneg` / `_comm` / `_triangle` / `_le_two`、
  `ae_eq_of_sobolevInftyDist_eq_zero`（`d=0 ⇒ Ω` 上 a.e. 相等）、
  `sobolevInftyDist_eq_zero_of_ae_eq`（全局 a.e. 相等 `⇒ d=0`）、
  `tendsto_sobolevInftyDist_iff`（`d` 收敛 `⇔` 各阶半范数收敛）、
  `ae_eq_of_tendsto_sobolevInftyDist`（极限 a.e. 唯一）。
  配套：`HasWeakDerivMulti.neg`、`HasWeakDerivMulti.ae_eq_of_ae_eq`、`wkpENorm_neg`、
  `wkpENorm_congr_ae`、`wkpENorm_sub_le`。
* (2) `not_exists_lipschitz_equivalent_norm`：不存在与 `d` **双向 Lipschitz 等价**的范数
  （陈述弱化，理由见该定理 docstring 的 `TODO(statement weakened)`）。

**完备性（已补）与剩余阻塞**

* (1) 的**局部层与完备性**：**已完成**（`WeakDeriv/SobolevInftyLoc.lean` 与
  `WeakDeriv/SobolevInftyLocComplete.lean`，均 0 sorry）。
  * `WeakDeriv/SobolevInftyLoc.lean`：局部度量 `sobolevInftyDistLoc` 及非负、`≤ 2`、
    对称、三角不等式、`d = 0 ⟹ a.e.` 相等（`ae_eq_of_sobolevInftyDistLoc_eq_zero`）。
  * `WeakDeriv/SobolevInftyLocComplete.lean`：
    - `sobolevInftyDistLoc_eq_zero_of_ae_eq`：`d = 0` 的**反方向**。先证
      「`w =ᵐ_Ω 0`、`extHasWeakDerivOn w g Ω i` 且 `g` 局部可积 ⟹ `g =ᵐ_Ω 0`」
      （`extHasWeakDerivOn.ae_eq_zero_of_ae_eq_zero`，用局部基本引理），
      再对射流归纳（`ExtWkpJet.ae_eq_zero_of_ae_eq_zero`）。
    - `cauchy_wkpENormLocJet_of_cauchy_sobolevInftyDistLoc`、
      `cauchy_eLpNorm_jet_of_cauchy_sobolevInftyDistLoc`：`d`-Cauchy ⟹
      各阶射流分量在 `L^p(Ω)` 中 Cauchy。
    - `extHasWeakDerivOn.of_tendsto_eLpNorm`：局部弱导数在 `L^p(Ω)` 收敛下**封闭**
      （`volume.restrict Ω` 上的 `eLpNorm` 形式 Hölder 不等式，
      配 `ENNReal.conjExponent` 统一处理 `1 ≤ p`）。
    - `exists_extWkpJet_limit`、`exists_tendsto_sobolevInftyDistLoc`：把各阶 `L^p` 极限
      打包成 `ExtWkpJet` 并证明 `d`-Cauchy 列收敛（**完备性**）。
    - `tendsto_sobolevInftyDistLoc_iff`（`d` 收敛 ⟺ 各阶 `wkpENormLoc` 收敛）、
      `ae_eq_of_tendsto_sobolevInftyDistLoc`（`d` 极限 a.e. 唯一）。
  * `Tools/LpComplete.lean`：`exists_memLp_tendsto_eLpNorm_of_cauchy(_ae)`，
    `eLpNorm`-Cauchy 列经 `MemLp.toLp` 与 `MeasureTheory.Lp` 的 `CompleteSpace`
    取出 `MemLp` 极限（`1 ≤ p`，含 `p = ∞`）。
  * **边界与差别**：`p = ∞` 含在 `1 ≤ p` 中；`p = 0` 被排除。LaTeX 的 `W^{k,p}(U)` 用
    全空间弱导数，本库的 `d` 建立在**局部**弱导数 `extMemSobolevInftyOnLoc` 上；
    完备性只需要 `volume.restrict Ω` 上的 `L^p` 行为，故这一层是恰当的。
* (2) 的**拓扑原陈述**（不存在诱导相同拓扑的完备范数）：需要拓扑线性空间的赋范判据
  （可赋范 `⇔` 存在有界邻域，Baire 纲定理）以及 `‖·‖_{W^{k+1,p}}` 不被
  `‖·‖_{W^{k,p}}` 控制的显式例子（例如 `sin(λ x₁)` 型或尺度变换型函数）。

---

## 六、重要技术记录

* `ContDiff 𝕜 n f` 的 `n` 是 `WithTop ℕ∞`：`⊤` 是 `C^ω`，`↑(⊤ : ℕ∞)` 才是 `C^∞`。
* `∫ x, A - ∫ x, B` 会被解析成 `∫ x, (A - ∫ x, B)`，必须加括号。
* `EuclideanSpace` 上写 `‖x‖`；`|a+b| ≤ |a|+|b|` 叫 `abs_add_le`。
* `ContDiffBump` 用 `ContDiffBump.mk rIn rOut h₁ h₂`。
* Mathlib 有 `HasCompactSupport.contDiff_convolution_left`、`LipschitzOnWith.
  ae_differentiableWithinAt`（**Rademacher**）、`hasFDerivAt_of_tendstoUniformly`、
  `SmoothPartitionOfUnity.exists_is_subordinate`、`lintegral_prod_lintegral_pow_le`
  （Gagliardo 网格线）、`integrableOn_ball_of_norm_le_rpow`。
* `EuclideanSpace` 是 `WithLp 2`，坐标打印为 `x.ofLp i`；`set` 展开 `x i` 会失败。
* `lintegral_mono_set (subset_univ _)` 会在 `isDefEq` 上超时；改用
  `lintegral_mono' Measure.restrict_le_self le_rfl`。
* `LeanProject.lean` 的默认 target 是毕业论文，不含 `MathNote/PDE`；
  有意义的是 `lake build MathNote.PDE.Chapter5`。
-/

namespace LeanProject.PDE

/-- 已证声明数（手动维护）。 -/
def pdeChapter5ProvedCount : ℕ := 1163

/-- 尚未闭合的 `sorry` 数（手动维护；2026-12-03 复核为 `0`，见 `sorrycount.sh`）。 -/
def pdeChapter5SorryCount : ℕ := 0

/-- 声明总数。 -/
def pdeChapter5DeclarationCount : ℕ := 1165

end LeanProject.PDE
