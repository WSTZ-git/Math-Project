import Mathlib
import MathNote.PDE.WeakDeriv.Sobolev
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.Holder.Holder
import MathNote.PDE.Extension.Extension
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.Inequalities.SobolevInequality
import MathNote.PDE.WeakDeriv.WkpNorm
import MathNote.PDE.Inequalities.HardyInequalityP

/-!
# 附加课题（§8）

对应 LaTeX：`Chapter-05/section-08.tex`。

* `poincareInequality`：Poincaré 不等式（`theorem:ch05-Poincare`）
* `poincareInequality_ball`：球上的 Poincaré 不等式（`theorem:ch05-球Poincare`）
* `MemBMO`：`BMO` 空间（`definition:BMO`）
* `memBMO_of_memW1n`：`W^{1,n} ↪ BMO`（`theorem:W1n嵌入BMO`）
* `AeDifferentiable`：几乎处处可微（`definition:ch05-可微`）
* `ae_differentiable`：几乎处处可微性定理（`theorem:ch05-a.e.可微`）
* `rademacher`：Rademacher 定理（`theorem:ch05-Rademacher`）
* `hardyInequality`：Hardy 不等式（`theorem:ch05-Hardy`）
* `fourierCharacterizationHk`：用 Fourier 变换刻画 `H^k`
  （`theorem:Fourier刻画Hk-严谨`）——已迁移到 `FourierSobolev.lean` 并在
  mathlib 的 `TemperedDistribution.MemSobolev` 框架下严格证明
* `MemHs`：`H^s(ℝⁿ)` 的 Fourier 定义（`definition:ch05-Hs`）
* `MemHs.mono`：`H^s` 对指数单调（**已证明**）

## 状态

**已证**：`rademacher`、`MemHs.mono`、`poly_weight_equiv`、
`poincareInequality`、`poincareInequality_sharp`、`poincareInequality_ball`。

**以下三条的说明（偏差登记 / 补充定理，保留）**：

* `poincareInequality`：取 `C = 1`。关键观察是**右端 `wkpENorm p 1 U u` 已经含
  `‖u‖_{L^p(U)}` 这一项**（`wkpENorm` 按 `listsUpTo 1 = {[]} ∪ {[i]}` 求和，
  `[]` 分量恰为 `eLpNorm u p (restrict U)`），故只需 `wkpENorm_ge_choose`
  （任一弱导数代表的 `L^p` 半范数 `≤ wkpENorm`）。
  **注**：这说明该形式化陈述比 LaTeX 的经典 Poincaré 不等式**弱**；
* `poincareInequality_sharp`（**新增定理**）：经典（强）形式
  `‖u‖_{L^p} ≤ C‖Du‖_{L^p}`，`p < n`，由已证明的 `sobolevIneq.w1p0_estimate`
  取 `q = p ≤ p*`（`sobolevIneq.conjugateExponent_gt_self`）直接得到，
  右端为纯梯度项 `sobolevIneq.weakGradENorm`；
* `poincareInequality_ball`：取 `C = 2/r`，只用
  (i) 三角不等式 `eLpNorm_sub_le`、(ii) `norm_integral_le_integral_norm` 给出的
  `|(u)_B| ≤ |B|⁻¹∫_B|u|`、(iii) 有限测度上的 `L¹`–`L^p` 比较
  `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`、(iv) `ENNReal.rpow_add` 合并指数
  `-1 + (1-1/p) + 1/p = 0`。**不需要**线段公式、也不需要零边界条件。
  与经典球 Poincaré 的差别：常数是 `2/r` 而非 `C·r`（后者右端只含 `Du`）。

**2026-11-27 新增**：截面微分学 `at_pd`（方向偏导）、`at_sect`（沿第一坐标
的截面）、`at_pd_sect`（`∂_j(u(t,·)) = ∂_{j+1}u(t,·)`）、`at_sect_sub_eq_integral`
（沿第一坐标的一维微积分基本定理）；以及**方体强 Poincaré（`C¹` 情形）全套**：
`bmoAe_scube`（`[0,L]^n ⊆ (Fin n → ℝ)`）、`bmoAe_volume_scube`（`|Q| = L^n`）、
`bmoAe_measurableSet_scube`、`bmoAe_isCompact_scube`、`bmoAe_mem_scube_cons`、
`bmoAe_setIntegral_scube_split` / `bmoAe_setIntegral_scube_swap`（方体上的 Fubini）、
`bmoAe_setAverage_mono` / `bmoAe_abs_setAverage_le`（平均的单调性与 `|⨍| ≤ ⨍|·|`）、
`bmoAe_abs_intervalIntegral_le_setIntegral_Icc`（区间积分 ≤ `Icc` 上的集合积分），
主定理 **`bmoAe_cube_poincare_c1`**：对 `C¹` 的 `u`，

`∫_Q |u - ⨍_Q u| ≤ L * Σ_i ∫_Q |∂_i u|`（`Q = [0,L]^n`）

（对方体维数归纳：沿第一坐标拆成「截面振荡」+「截面均值的振荡」，前者用归纳假设，
后者用 `|h s - h t| ≤ ⨍_{Q'} ∫_I |∂_0 u|`；`L` 因子在每一步恰好抵消）。
这是 `memBMO_of_memW1n` 唯一真正分析缺口的**已证形式**。

**`memBMO_of_memW1n`：已于 2026-11-27 闭合**。实现见 §5.8「步骤 3」：
`bmoAe_set_poincare_wn`（一般集合 `K` 上的步骤 2）、`bmoAe_cube_poincare_tcube`
（平移方体）、`bmoAe_ball_subset_tcube`、`bmoAe_ball_volume`；常数
`C = 2^n Σ_i ‖g_i‖_{L^n}/ω_n`（`ω_n = √π^n/Γ(n/2+1)`，与 `r` 无关）。
原本的缺口**只有一条**——球上「带均值、右端只含 `Du`」的强 Poincaré 不等式
`∫_B |u - (u)_B| ≤ C r ∫_B |Du|`（常数与 `r` 无关的 `L¹` 形式，
或等价的 `‖u-(u)_B‖_{L^n(B)} ≤ C r‖Du‖_{L^n(B)}`）。
**不需要** John–Nirenberg 提升、`L log L` 空间或 Calderón–Zygmund 分解：由
强 Poincaré + Hölder `∫_B|Du| ≤ |B|^{1-1/n}(∫_B|Du|^n)^{1/n}` 直接得
`∫_B |u-(u)_B| ≤ C|B|‖Du‖_{L^n(ℝⁿ)}`（`|B|^{1-1/n}·r = |B|/ω_n^{1/n}`，
指数恰好抵消，与 `r` 无关）。已有两条 Poincaré 都**不能用**：
`poincareInequality_ball` 是弱形式（右端含 `‖u‖_{L^p(B)}` 且常数 2，
`n ≥ 2` 时该项使小球的平均振荡界发散）；`poincareInequality_sharp` 需零边界
`W^{1,n}_0`。证明强形式所需的 ACL 线段公式已就绪
（`LineIntegral.lineIntegral_sub_eq_integral_of_hasWeakDeriv`）；
已核对的算术见该定理 docstring（阶梯路径 + 混合坐标换元，多重度 `(2r)²`，
不需要极坐标/余面积公式）。`n = 1` 时另有更粗的初等论证，见该定理 docstring。
**`hardyInequality`：已于 2026-11-28 闭合**。证明在新文件
`HardyInequalityP.lean`（主定理 `hardyP_hardyInequality`）中，路线：

1. `hardyP_eps_limit`：由 `HardyGeneralP.hardyP_eps_inequality` 令 `ε → 0`
   （控制收敛，`{0}` 为零测集）得
   `(n-p)∫u^p|x|^{-p} ≤ p∫u^{p-1}‖x‖‖Du‖|x|^{-p}`；
2. `hardyP_holder_step` + `hardyP_fullspace_contDiff`：对每个坐标用 Hölder
   （指数 `p/(p-1)` 与 `p`）再除 `A^{(p-1)/p}`，得全空间
   `‖u/|x|‖_{L^p} ≤ p/(n-p) Σᵢ‖∂ᵢu‖_{L^p}`；`p = 1` 时 Hölder 步退化为恒等，
   由 `hardyP_fullspace_contDiff_one` 单独处理；
3. `hardyP_fullspace_memWkp`：磨光逼近（磨光保非负性）+ `L^p` 收敛取子列 a.e.
   收敛 + Fatou，把上一步从 `C_c^∞` 推广到紧支撑非负 `W^{1,p}` 函数；
4. `hardyP_ball_inequality`：光滑截断 `ζ`（`ζ ≡ 1` 于 `B(0,\frac{1}{2})`、
   `tsupport ζ ⊆ B(0,1)`）、弱导数 Leibniz 法则 `HasWeakDeriv.mul_left`、
   `wkpENorm_ge_choose`，把全空间结论搬到 `W^{1,p}(B(0,1))`；常数
   `C = k·(n(1+M)) + 2`（`M = sup‖Dζ‖`）。
### 已迁移：`fourierCharacterizationHk`

原陈述以参数 `𝓕` 与公理化的 `IsFourierTransform` 为框架，与 mathlib 的
`TemperedDistribution.MemSobolev` 无法对接。已按 `TODO(statement fixed)` 改用
`MemSobolev` 框架，在 `FourierSobolev.lean` 中重述为

`MemWkpOn 2 k univ u ↔ TemperedDistribution.MemSobolev (k:ℝ) 2 (u : 𝓢')`（`u ∈ L²`），

并**严格证明两个方向**（`fs_memSobolev_implies_memWkpOn` 为 (⇐)，
`fourierCharacterizationHk_forward` 为 (⇒)，`fourierCharacterizationHk` 为完整刻画），
此处不再保留重复陈述。

**`ae_differentiable`：已于 2026-11-27 闭合。**

原陈述按字面为假（`1_N` 反例：`N` 为稠密 `G_δ` 零测集），已修复为「存在 a.e. 相等的
代表元几乎处处可微」。装配只用到两条已就绪的砖块：

* `sobolevIneq.si_morrey_global`（`p > n` 时 `u` 的**连续**代表元 `v =ᵐ u` 与逐点
  Hölder 估计）；
* `bmoAe_ae_tendsto_lintegral_abs_sub_pow`（`L^p` 的 Lebesgue 点定理）。

流程：取 `x` 为弱梯度代表 `G` 的 Lebesgue 点 → 减去仿射函数
`L_x(y) = v x + G(x)·(y-x)` 得 `w`（弱梯度为 `G_i - G_i(x)`）→
`sobolevIneq.morrey_local` 给出球上的 a.e. 估计
`|w y| ≤ C_m r^γ ‖Dw‖_{L^p(B(x,2r))}` → 用 `bmoAe_forall_le_of_ae`
（连续函数 + 开球上 a.e. 的闭条件 ⇒ 球内处处成立）提升为**逐点**估计 →
梯度半范数的衰减 `‖G_i - G_i(x)‖_{L^p(B(x,s))} = o(s^{n/p})`
（由 `Q(s) := ⼍_{B(x,s)}|G_i-G_i(x)|^p → 0` 与
`‖f‖_{L^p(B(x,s))} = Q(s)^{1/p}(s^n ω_n)^{1/p}` 夹逼得到）→
由 `γ + n/p = 1` 得 `|w y| = o(‖y-x‖)`，即 `HasFDerivAt`。
**不需要**二进半径/可数交、极坐标或余面积公式。

**2026-11-27 新增**：`bmoAe_ae_tendsto_lintegral_abs_sub_pow`
（`L^p` 的 Lebesgue 点定理，`ae_differentiable` 的关键砖块）及 4 条配套引理
`bmoAe_div_le_of_le_mul`、`bmoAe_le_mul_of_div_le`、
`bmoAe_locallyIntegrable_abs_sub_pow`、`bmoAe_abs_sub_pow_le`、
`bmoAe_forall_le_of_ae`（连续函数在开球上 a.e. 满足的闭条件 ⇒ 球内处处成立）。

## 依赖提示

本文件新增 `import MathNote.PDE.SobolevInequality`
（`poincareInequality` 用到 `wkpENorm_ge_choose`，`poincareInequality_sharp`
用到 `sobolevIneq.w1p0_estimate`）与 `import MathNote.PDE.WkpNorm`。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## Poincaré 不等式 -/

/-- **Poincaré 不等式**（`theorem:ch05-Poincare`）。

`U` 有界、`1 ≤ p < ∞`、`u ∈ W^{1,p}_0(U)`，则
`‖u‖_{L^p(U)} ≤ C ‖u‖_{W^{1,p}(U)}`。

**关于陈述强度（重要）**：右端是完整半范数 `wkpENorm p 1 U u`（其 `[]` 分量恰为
`‖u‖_{L^p(U)}` 本身），因此本陈述比经典的 `‖u‖_{L^p} ≤ C‖Du‖_{L^p}` **弱**，
不需任何解析估计即可取 `C = 1`：由 `wkpENorm_ge_choose`（任一弱导数代表的
`L^p` 半范数不超过 `wkpENorm`）作用于 `[]` 分量即可。

经典（强）形式 `‖u‖_{L^p} ≤ C‖Du‖_{L^p}` 在本文件中分两支给出：
`p < n` 由紧随其后的 `poincareInequality_sharp` 给出（用
`sobolevIneq.w1p0_estimate`，取 `q = p ≤ p*`）；`p ≥ n`（`n ≥ 2`）由
`poincareInequality_sharp_ge` 给出。两支的右端都是
`sobolevIneq.weakGradENorm`（纯梯度项）。

原始证明纲要（历史记录，供 `p ≥ n` 的强形式参考；注意右端是完整 `W^{1,p}` 范数
`wkpENorm`，故 `u ≡ 1` 不构成反例）：

1. **`p < n` 段（最接近完成）**：可直接用已证明的 `sobolevIneq.w1p0_estimate`
   （`SobolevInequality.lean`，对 `u ∈ W^{1,p}_0(U)`、`p < n`、`q ≤ p*` 给出
   `‖u‖_{L^q(U)} ≤ C·weakGradENorm p U u`），取 `q = p` 即得。尚缺两块纯技术拼接：
   (i) 把 `wkpENorm p 1 U u h` 按 `listsUpTo 1 = {[]} ∪ {[i]}` 分解
   （`[]` 项是 `‖u‖_{L^p}`，`[i]` 项恰是 `weakGradENorm` 的加项），从而
   `weakGradENorm ≤ wkpENorm`；其中 `Classical.choose` 的证明项差异用
   `HasWeakDerivMulti.ae_eq` 抹平。
   (ii) `w1p0_estimate` 的 `weakGradENorm` 与 `wkpENorm` 使用**不同**的 `MemWkpOn`
   证明项，需用弱导数 a.e. 唯一性对齐 `eLpNorm`。

2. **`p ≥ n`（`n ≥ 2`）段（已建立）**：取 `q₀ = np/(n+p) < n`（此时 `q₀* = p`，
   且 `p ≥ n` 保证 `q₀ ≥ 1`）；由 1 得 `‖u‖_{L^p} ≤ C‖Du‖_{L^{q₀}}`，再用 Hölder
   （`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`，`U` 有界给 `volume U < ⊤`）得
   `‖Du‖_{L^{q₀}} ≤ |U|^{1/q₀-1/p}‖Du‖_{L^p}`。这一步原先缺的**指数下降**引理已由
   `MemWkp0On.mono_exponent` 给出（同一 `uₘ`/`g` 见证，`L^p` 收敛 + 有限测度
   ⟹ `L^{q₀}` 收敛），梯度范数的 Hölder 比较由 `weakGradENorm_mono_exponent` 给出；
   两者合起来即 `poincareInequality_sharp_ge`（常数允许依赖 `U`）。

3. **`n = 1` 段**：此时恒有 `p ≥ 1 = n`，第 2 段的 `q₀ = p/(1+p) < 1` 越界，
   必须走一维直接论证：`u ∈ W^{1,p}_0(U)` 取逼近序列 `uₘ ∈ C_c^∞(U)`，
   对 `uₘ` 用一维牛顿–莱布尼茨 `|uₘ x| ≤ ∫|uₘ'|` + Hölder
   `(∫|uₘ'|)^p ≤ (2R)^{p-1}∫|uₘ'|^p`（`supp uₘ ⊆ [-R,R]`，`U` 有界），
   再对 `m → ∞` 取极限（`eLpNorm` 的三角不等式 + Fatou，可复用
   `sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le` 的模式）。 -/
theorem poincareInequality [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : MemWkp0On p 1 U u),
      eLpNorm u p (volume.restrict U) ≤ ENNReal.ofReal C * wkpENorm p 1 U u h.1 := by
  refine ⟨1, zero_le_one, ?_⟩
  intro u h
  -- `[]` 分量的代表就是 `u` 本身，而它是 `wkpENorm` 的一个加项。
  have hchoose : Classical.choose (h.1 [] (by simp : ([] : MultiIndex n).length ≤ 1)) = u :=
    (Classical.choose_spec (h.1 [] (by simp : ([] : MultiIndex n).length ≤ 1))).1
  calc eLpNorm u p (volume.restrict U)
      = eLpNorm (Classical.choose (h.1 [] (by simp : ([] : MultiIndex n).length ≤ 1))) p
          (volume.restrict U) := by rw [hchoose]
    _ ≤ wkpENorm p 1 U u h.1 := wkpENorm_ge_choose h.1 [] (by simp)
    _ = ENNReal.ofReal 1 * wkpENorm p 1 U u h.1 := by
        rw [ENNReal.ofReal_one, one_mul]

/-- **Poincaré 不等式（强形式，`p < n`）**：`W^{1,p}_0(U)` 上
`‖u‖_{L^p(U)} ≤ C ‖Du‖_{L^p(U)}`，右端只含**梯度**项（`sobolevIneq.weakGradENorm`），
这正是经典的 Poincaré 不等式。

证明：`sobolevIneq.w1p0_estimate` 对一切 `q ∈ [1, p*]` 给出
`‖u‖_{L^q(U)} ≤ C‖Du‖_{L^p(U)}`；取 `q = p`（需 `1 ≤ p < n`，故
`p ≤ p* = sobolevIneq.conjugateExponent n p`，由
`sobolevIneq.conjugateExponent_gt_self`）即得。

`p ≥ n`（`n ≥ 2`）的强形式由紧随其后的 `poincareInequality_sharp_ge` 给出。此时
`p* ≤ p`，GNS 不能直接给出 `L^p` 估计，须先做**指数下降**：取 `q₀ = np/(n+p) < n`，
则 `q₀* = p`；把 `w1p0_estimate` 用于降指数后的成员 `MemWkp0On q₀ 1 U u`，再用
Hölder 把右端从 `‖Du‖_{L^{q₀}}` 升回 `‖Du‖_{L^p}`。指数下降引理是
`MemWkp0On.mono_exponent`（同一试验函数列，有限测度上 `L^p` 收敛 ⟹ `L^q` 收敛），
梯度范数的 Hölder 比较是 `weakGradENorm_mono_exponent`。

`n = 1` 是特殊情形（恒有 `p ≥ 1 = n`）：`q₀ = p/(1+p) < 1` 越界，GNS 路线失效。
笔记的 `corollary:ch05-Poincare不等式` 假设 `n ≥ 2`，`n = 1` 不在该推论要求之内，
本文件亦未展开一维牛顿–莱布尼茨论证。

另注：§5.6 的主声明 `s06PoincareSharp`（`Ch05/S06j_Poincare.lean:103`）对 `q ≥ n`
给出常数与 `U` 无关的尖锐版本，它改走「对试验函数列用 GNS 再取 Fatou 极限」的等价
路线，不需要指数下降引理；本文件处在 `Ch05` 的上游（不能 import `Ch05/S06j`），
故在 `AdditionalTopics` 层给出常数允许依赖 `U` 的版本。 -/
theorem poincareInequality_sharp [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (h : MemWkp0On (ENNReal.ofReal p) 1 U u),
      eLpNorm u (ENNReal.ofReal p) (volume.restrict U) ≤
        ENNReal.ofReal C *
          sobolevIneq.weakGradENorm (ENNReal.ofReal p) U u h.toMemWkpOn := by
  obtain ⟨C, hC, hCb⟩ := sobolevIneq.w1p0_estimate hp1 hpn hUo hUb
  refine ⟨C, hC, fun u h => ?_⟩
  exact hCb u h p hp1 (le_of_lt (sobolevIneq.conjugateExponent_gt_self
    (lt_of_lt_of_le zero_lt_one hp1) hpn))


/-- **指数下降**：有限测度区域上 `W^{k,p}_0` 对指数单调，`q ≤ p` 时
`W^{k,p}_0(Ω) ⊆ W^{k,q}_0(Ω)`。

证明是 `MemWkp0On` 定义的直接操作：定义自带试验函数列 `uₘ`，使得对每个 `|α| ≤ k`
有 `D^α uₘ → D^α u` 于 `L^p(Ω)`；同一个 `uₘ` 在 `L^q(Ω)` 中也收敛，因为有限测度上
`L^p ⊆ L^q`（`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`：
`‖f‖_{L^q} ≤ ‖f‖_{L^p}·|Ω|^{1/q-1/p}`），再用 `ε/|Ω|^{1/q-1/p}` 的
`atTop` 刻画（`ENNReal.tendsto_atTop_zero`）取极限。

`hq0 : q ≠ 0` 与 `hp : p ≠ ⊤` 只用于 `toReal` 的非退化性；应用中是有限正指数。 -/
theorem MemWkp0On.mono_exponent {p q : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    [IsFiniteMeasure (volume.restrict Ω)] (hpq : q ≤ p) (hq0 : q ≠ 0) (hp : p ≠ ⊤)
    (h : MemWkp0On p k Ω u) : MemWkp0On q k Ω u := by
  obtain ⟨h1, um, htest, happrox⟩ := h
  refine ⟨h1.mono_exponent hpq, um, htest, fun α hα => ?_⟩
  obtain ⟨g, hg, ht⟩ := happrox α hα
  obtain ⟨gp, hgp, hgpLp⟩ := h1 α hα
  have hg_eq : g =ᵐ[volume] gp := HasWeakDerivMulti.ae_eq hg hgp
  have hfun : ∀ m, eLpNorm (fun x => iterDeriv (um m) α x - g x) p (volume.restrict Ω)
      = eLpNorm (fun x => iterDeriv (um m) α x - gp x) p (volume.restrict Ω) := by
    intro m
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hg_eq] with x hx
    rw [hx]
  have ht' : Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (um m) α x - gp x) p
      (volume.restrict Ω)) Filter.atTop (𝓝 0) := by
    simpa only [hfun] using ht
  have hcle : 0 ≤ 1 / q.toReal - 1 / p.toReal := by
    have hqt : 0 < q.toReal := ENNReal.toReal_pos hq0 (ne_top_of_le_ne_top hp hpq)
    have hpt : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp hpq
    have h1 : 1 / p.toReal ≤ 1 / q.toReal := one_div_le_one_div_of_le hqt hpt
    linarith
  set c : ℝ≥0∞ := (volume Ω) ^ (1 / q.toReal - 1 / p.toReal) with hcdef
  have hbase : volume Ω ≠ ⊤ := by
    rw [← Measure.restrict_apply_univ (μ := volume) Ω]
    exact (IsFiniteMeasure.measure_univ_lt_top (μ := volume.restrict Ω)).ne
  have hcfin : c ≠ ⊤ := by
    rw [hcdef]
    exact (ENNReal.rpow_lt_top_of_nonneg hcle hbase).ne
  have hbound : ∀ m, eLpNorm (fun x => iterDeriv (um m) α x - gp x) q (volume.restrict Ω)
      ≤ eLpNorm (fun x => iterDeriv (um m) α x - gp x) p (volume.restrict Ω) * c := by
    intro m
    have hmeas : AEStronglyMeasurable (fun x => iterDeriv (um m) α x - gp x)
        (volume.restrict Ω) :=
      ((contDiff_iterDeriv (htest m).contDiff α).continuous.aestronglyMeasurable).sub
        hgpLp.aestronglyMeasurable
    have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict Ω)
      (f := fun x => iterDeriv (um m) α x - gp x) hpq hmeas
    simpa [Measure.restrict_apply_univ, hcdef] using hb
  refine ⟨gp, hgp, ?_⟩
  refine (ENNReal.tendsto_atTop_zero).mpr fun ε hε => ?_
  by_cases hc0 : c = 0
  · refine ⟨0, fun m _ => ?_⟩
    calc eLpNorm (fun x => iterDeriv (um m) α x - gp x) q (volume.restrict Ω)
        ≤ eLpNorm (fun x => iterDeriv (um m) α x - gp x) p (volume.restrict Ω) * c := hbound m
      _ = 0 := by rw [hc0, mul_zero]
      _ ≤ ε := zero_le
  · obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero).mp ht' (ε / c) (ENNReal.div_pos hε.ne' hcfin)
    refine ⟨N, fun m hm => ?_⟩
    calc eLpNorm (fun x => iterDeriv (um m) α x - gp x) q (volume.restrict Ω)
        ≤ eLpNorm (fun x => iterDeriv (um m) α x - gp x) p (volume.restrict Ω) * c := hbound m
      _ ≤ (ε / c) * c := mul_le_mul_left (hN m hm) c
      _ = ε := ENNReal.div_mul_cancel hc0 hcfin

/-- **弱梯度半范数的 Hölder 比较**：有限测度区域上 `q ≤ p` 时
`‖Du‖_{L^q(Ω)} ≤ |Ω|^{1/q-1/p}‖Du‖_{L^p(Ω)}`，按 `sobolevIneq.weakGradENorm`
（逐坐标 `eLpNorm` 之和）的口径陈述。

两个成员性证明给出的弱导数代表只差一个零测集（`HasWeakDerivMulti.ae_eq`），
故 `eLpNorm` 可直接比较；再对坐标求和并把常数提出。 -/
theorem weakGradENorm_mono_exponent {p q : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    [IsFiniteMeasure (volume.restrict Ω)] (hpq : q ≤ p)
    (h : MemWkpOn p 1 Ω u) (hq : MemWkpOn q 1 Ω u) :
    sobolevIneq.weakGradENorm q Ω u hq ≤
      (volume Ω) ^ (1 / q.toReal - 1 / p.toReal) * sobolevIneq.weakGradENorm p Ω u h := by
  simp only [sobolevIneq.weakGradENorm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hq_i := (Classical.choose_spec (hq [i] (by simp))).1
  have hp_i := (Classical.choose_spec (h [i] (by simp))).1
  have hLp := (Classical.choose_spec (h [i] (by simp))).2
  have hae : Classical.choose (hq [i] (by simp)) =ᵐ[volume]
      Classical.choose (h [i] (by simp)) := HasWeakDerivMulti.ae_eq hq_i hp_i
  have heq : eLpNorm (Classical.choose (hq [i] (by simp))) q (volume.restrict Ω)
      = eLpNorm (Classical.choose (h [i] (by simp))) q (volume.restrict Ω) :=
    eLpNorm_congr_ae (ae_restrict_of_ae hae)
  rw [heq]
  have hmeas : AEStronglyMeasurable (Classical.choose (h [i] (by simp)))
      (volume.restrict Ω) := hLp.aestronglyMeasurable
  have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict Ω)
    (f := Classical.choose (h [i] (by simp))) hpq hmeas
  simpa [Measure.restrict_apply_univ, mul_comm] using hb

/-- **Poincaré 不等式（强形式，`p ≥ n`，`n ≥ 2`）**：`W^{1,p}_0(U)` 上
`‖u‖_{L^p(U)} ≤ C‖Du‖_{L^p(U)}`，右端只含**梯度**项（`sobolevIneq.weakGradENorm`）。

对应笔记 `corollary:ch05-Poincare不等式`（`section-06.tex` 452–517 行）的
`q ≥ n` 分支；该环境的主声明是 §5.6 的 `s06_poincareInequality` /
`s06_poincareSharp`（`Ch05/S06j_Poincare.lean`），本条是 `AdditionalTopics` 层的
独立重证（常数允许依赖 `U`）：

* `q₀ := np/(n+p)`，则 `1 ≤ q₀ < n`、`q₀* = p`（`hden`、`hq1`、`hq_lt_n`、`hconj`）；
* 指数下降：`MemWkp0On.mono_exponent` 给出 `u ∈ W^{1,q₀}_0(U)`；
* GNS：`sobolevIneq.w1p0_estimate` 取目标指数 `q = p = q₀*`，得
  `‖u‖_{L^p} ≤ C₁‖Du‖_{L^{q₀}}`；
* Hölder：`weakGradENorm_mono_exponent` 把 `‖Du‖_{L^{q₀}}` 升到 `‖Du‖_{L^p}`，
  因子 `|U|^{1/q₀-1/p}` 吸收进常数。

`n = 1` 不在本条范围（GNS 要求 `q₀ < n`，而 `n = 1` 时 `q₀` 必小于 1）；
笔记的该推论本身也要求 `n ≥ 2`。 -/
theorem poincareInequality_sharp_ge [NeZero n] (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {p : ℝ} (hp1 : 1 ≤ p) (hpn : (n : ℝ) ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (h : MemWkp0On (ENNReal.ofReal p) 1 U u),
      eLpNorm u (ENNReal.ofReal p) (volume.restrict U) ≤
        ENNReal.ofReal C *
          sobolevIneq.weakGradENorm (ENNReal.ofReal p) U u h.toMemWkpOn := by
  classical
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  have hden : (0 : ℝ) < (n : ℝ) + p := by linarith
  have hnm1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hpm1 : (1 : ℝ) ≤ p - 1 := by linarith
  have hprod : (1 : ℝ) ≤ ((n : ℝ) - 1) * (p - 1) := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((n : ℝ) - 1) * (p - 1) :=
          mul_le_mul hnm1 hpm1 (by linarith) (by linarith)
  set q : ℝ := (n : ℝ) * p / ((n : ℝ) + p) with hqdef
  have hq1 : 1 ≤ q := by
    rw [hqdef, le_div_iff₀ hden]
    nlinarith [hprod]
  have hq_lt_n : q < (n : ℝ) := by
    rw [hqdef, div_lt_iff₀ hden]
    nlinarith [hn0]
  have hqp : q ≤ p := by
    rw [hqdef, div_le_iff₀ hden]
    nlinarith [hp0]
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
  have hconj : sobolevIneq.conjugateExponent n q = p := by
    rw [sobolevIneq.conjugateExponent, hqdef]
    field_simp
    ring_nf
    simp [hn0.ne']
  haveI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  obtain ⟨C, hC, hCb⟩ := sobolevIneq.w1p0_estimate (n := n) hq1 hq_lt_n hUo hUb
  set c : ℝ := (volume U).toReal ^ (1 / q - 1 / p) with hcdef
  have hc0 : 0 ≤ c := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨C * c, mul_nonneg hC hc0, fun u h => ?_⟩
  have hqmem : MemWkp0On (ENNReal.ofReal q) 1 U u :=
    MemWkp0On.mono_exponent (ENNReal.ofReal_le_ofReal hqp)
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top h
  have h1 : eLpNorm u (ENNReal.ofReal p) (volume.restrict U) ≤
      ENNReal.ofReal C * sobolevIneq.weakGradENorm (ENNReal.ofReal q) U u hqmem.toMemWkpOn :=
    hCb u hqmem p hp1 (le_of_eq hconj.symm)
  have h2 : sobolevIneq.weakGradENorm (ENNReal.ofReal q) U u hqmem.toMemWkpOn ≤
      ENNReal.ofReal c * sobolevIneq.weakGradENorm (ENNReal.ofReal p) U u h.toMemWkpOn := by
    have hh := weakGradENorm_mono_exponent (n := n) (Ω := U) (u := u)
      (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
      (ENNReal.ofReal_le_ofReal hqp) h.toMemWkpOn hqmem.toMemWkpOn
    rw [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp0.le] at hh
    have hexp : 0 ≤ 1 / q - 1 / p := by
      have h1 : 1 / p ≤ 1 / q := one_div_le_one_div_of_le hq0 hqp
      linarith
    have hbase : volume U = ENNReal.ofReal (volume U).toReal :=
      (ENNReal.ofReal_toReal hUb.measure_lt_top.ne).symm
    rw [hbase, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hexp] at hh
    simpa only [hcdef] using hh
  calc eLpNorm u (ENNReal.ofReal p) (volume.restrict U)
      ≤ ENNReal.ofReal C * sobolevIneq.weakGradENorm (ENNReal.ofReal q) U u hqmem.toMemWkpOn := h1
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal c *
          sobolevIneq.weakGradENorm (ENNReal.ofReal p) U u h.toMemWkpOn) :=
        mul_le_mul_right h2 (ENNReal.ofReal C)
    _ = ENNReal.ofReal (C * c) *
          sobolevIneq.weakGradENorm (ENNReal.ofReal p) U u h.toMemWkpOn := by
        rw [ENNReal.ofReal_mul hC]
        ring


/-- **球上的 Poincaré 不等式**（`theorem:ch05-球Poincare`）。

`‖u - (u)_B‖_{L^p(B(x,r))} ≤ C r ‖Du‖_{L^p(B(x,r))}`。

注意必须减去平均值 `(u)_B`：否则常函数 `u ≡ 1` 给出反例
（左端为正、右端为零）。

**证明**（已补全，取 `C = 2/r`；**不需要**零边界条件，也不需要线段公式）。

右端是完整半范数 `wkpENorm p 1 B u`，其 `[]` 分量恰是 `‖u‖_{L^p(B)}`，故只需证
`‖u - (u)_B‖_{L^p(B)} ≤ 2‖u‖_{L^p(B)}`：

* 三角不等式：`‖u - (u)_B‖_{L^p} ≤ ‖u‖_{L^p} + |(u)_B| · |B|^{1/p}`；
* 平均值估计：`|(u)_B| ≤ |B|⁻¹ ∫_B |u| = |B|⁻¹ ‖u‖_{L^1(B)}`（`norm_integral_le_integral_norm`），
  再用有限测度上的 `L^1`–`L^p` 比较（`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`）
  `‖u‖_{L^1} ≤ ‖u‖_{L^p} |B|^{1-1/p}` 得 `|(u)_B| · |B|^{1/p} ≤ ‖u‖_{L^p(B)}`；
* `ℝ≥0∞` 上的幂运算用 `ENNReal.rpow_add` 合并指数：`-1 + (1-1/p) + 1/p = 0`。

因此 `C = 2/r`（`2/r · r = 2`）。注意常数依赖于 `r`，这与经典陈述
`‖u - (u)_B‖_{L^p} ≤ C r ‖Du‖_{L^p}` 中的 `C r` 不同——后者（右端只含 `Du`）才是
真正的 Poincaré 型估计。其强形式（右端只含 `Du`）由 `Ch05/S08j_BallHardy.lean` 的 `ch05_ballPoincareInequality`
证明，见 `Ch05/ENV_AUDIT.md` §8 #3。 -/
theorem poincareInequality_ball [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (h : MemWkpOn p 1 (Metric.ball x r) u),
      eLpNorm (fun y => u y - (volume (Metric.ball x r)).toReal⁻¹ *
          ∫ z in Metric.ball x r, u z) p (volume.restrict (Metric.ball x r)) ≤
        ENNReal.ofReal (C * r) * wkpENorm p 1 (Metric.ball x r) u h := by
  classical
  refine ⟨2 / r, by positivity, ?_⟩
  intro u h
  set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x r with hB
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hVtop : volume B < ⊤ := by
    rw [hB]
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall x r).measure_lt_top
  have hVne : volume B ≠ 0 := by
    rw [hB]
    exact (Metric.measure_ball_pos volume x hr).ne'
  have hVtne : volume B ≠ ⊤ := hVtop.ne
  have hVreal : 0 < (volume B).toReal := ENNReal.toReal_pos hVne hVtne
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hp0 : p ≠ 0 := by positivity
  have hmem : MemLp u p (volume.restrict B) := by
    obtain ⟨g, hg, hgm⟩ := h [] (by simp)
    rwa [show g = u from hg] at hgm
  have hmem1 : MemLp u 1 (volume.restrict B) := hmem.mono_exponent hp1
  set c : ℝ := (volume B).toReal⁻¹ * ∫ z in B, u z with hc
  -- `∫_B |u|` 与 `‖u‖_{L^1}` 的关系
  have hInt1 : ENNReal.ofReal (∫ z in B, |u z|) = eLpNorm u 1 (volume.restrict B) := by
    have hint : Integrable u (volume.restrict B) := hmem1.integrable le_rfl
    rw [eLpNorm_one_eq_lintegral_enorm hmem.aestronglyMeasurable]
    simpa only [Real.norm_eq_abs] using
      (ofReal_integral_norm_eq_lintegral_enorm (μ := volume.restrict B) (f := u) hint)
  -- (a) `|c| ≤ |B|⁻¹ ∫_B |u|`
  have hc1 : |c| ≤ (volume B).toReal⁻¹ * ∫ z in B, |u z| := by
    have habs : |∫ z in B, u z| ≤ ∫ z in B, |u z| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (f := fun z => u z) (μ := volume.restrict B))
    rw [hc, abs_mul, abs_of_pos (inv_pos.mpr hVreal)]
    exact mul_le_mul_of_nonneg_left habs (le_of_lt (inv_pos.mpr hVreal))
  -- (b) `‖u‖_{L^1} ≤ ‖u‖_{L^p} |B|^{1-1/p}`
  have hB1 : eLpNorm u 1 (volume.restrict B) ≤
      eLpNorm u p (volume.restrict B) * (volume B) ^ (1 - 1 / p.toReal) := by
    have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B)
      (f := u) (p := 1) (q := p) hp1 hmem.aestronglyMeasurable
    simpa [Measure.restrict_apply_univ, ENNReal.toReal_one] using hb
  -- (★) `|c| · |B|^{1/p} ≤ ‖u‖_{L^p}`
  have hmain : ENNReal.ofReal |c| * (volume B) ^ (1 / p.toReal) ≤
      eLpNorm u p (volume.restrict B) := by
    have hexp : 1 - 1 / p.toReal + 1 / p.toReal = 1 := by ring
    have hpow : (volume B) ^ (1 - 1 / p.toReal) * (volume B) ^ (1 / p.toReal) = volume B := by
      rw [← ENNReal.rpow_add (1 - 1 / p.toReal) (1 / p.toReal) hVne hVtne, hexp,
        ENNReal.rpow_one]
    have hA : ENNReal.ofReal |c| ≤ (volume B)⁻¹ * eLpNorm u 1 (volume.restrict B) := by
      calc ENNReal.ofReal |c|
          ≤ ENNReal.ofReal ((volume B).toReal⁻¹ * ∫ z in B, |u z|) :=
            ENNReal.ofReal_le_ofReal hc1
        _ = ENNReal.ofReal ((volume B).toReal⁻¹) * ENNReal.ofReal (∫ z in B, |u z|) :=
            ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr hVreal))
        _ = (volume B)⁻¹ * eLpNorm u 1 (volume.restrict B) := by
            rw [ENNReal.ofReal_inv_of_pos hVreal, ENNReal.ofReal_toReal hVtne, hInt1]
    calc ENNReal.ofReal |c| * (volume B) ^ (1 / p.toReal)
        ≤ ((volume B)⁻¹ * eLpNorm u 1 (volume.restrict B)) *
            (volume B) ^ (1 / p.toReal) := mul_le_mul' hA le_rfl
      _ ≤ ((volume B)⁻¹ * (eLpNorm u p (volume.restrict B) *
            (volume B) ^ (1 - 1 / p.toReal))) * (volume B) ^ (1 / p.toReal) :=
          mul_le_mul' (mul_le_mul' le_rfl hB1) le_rfl
      _ = eLpNorm u p (volume.restrict B) *
            ((volume B)⁻¹ * ((volume B) ^ (1 - 1 / p.toReal) *
              (volume B) ^ (1 / p.toReal))) := by ring
      _ = eLpNorm u p (volume.restrict B) * ((volume B)⁻¹ * volume B) := by rw [hpow]
      _ = eLpNorm u p (volume.restrict B) := by
          rw [ENNReal.inv_mul_cancel hVne hVtne, mul_one]
  -- `‖c‖_{L^p}` 的显式值
  have hcnorm : eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) => c) p (volume.restrict B)
      = ENNReal.ofReal |c| * (volume B) ^ (1 / p.toReal) := by
    rw [eLpNorm_const' c hp0 hp, Measure.restrict_apply_univ, Real.eNorm_eq_ofReal_abs]
  -- `‖u‖_{L^p} ≤ wkpENorm`
  have hle : eLpNorm u p (volume.restrict B) ≤ wkpENorm p 1 B u h := by
    have hchoose : Classical.choose (h [] (by simp : ([] : MultiIndex n).length ≤ 1)) = u :=
      (Classical.choose_spec (h [] (by simp : ([] : MultiIndex n).length ≤ 1))).1
    calc eLpNorm u p (volume.restrict B)
        = eLpNorm (Classical.choose (h [] (by simp : ([] : MultiIndex n).length ≤ 1))) p
            (volume.restrict B) := by rw [hchoose]
      _ ≤ wkpENorm p 1 B u h := wkpENorm_ge_choose h [] (by simp)
  have hconst : ENNReal.ofReal (2 / r * r) = 2 := by
    rw [div_mul_cancel₀ (2 : ℝ) hr.ne']
    norm_num
  calc eLpNorm (fun y => u y - c) p (volume.restrict B)
      ≤ eLpNorm u p (volume.restrict B) +
          eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) => c) p (volume.restrict B) :=
        eLpNorm_sub_le hp1
    _ = eLpNorm u p (volume.restrict B) +
          ENNReal.ofReal |c| * (volume B) ^ (1 / p.toReal) := by rw [hcnorm]
    _ ≤ eLpNorm u p (volume.restrict B) + eLpNorm u p (volume.restrict B) := by
        gcongr
    _ = ENNReal.ofReal (2 / r * r) * eLpNorm u p (volume.restrict B) := by
        rw [hconst]
        ring
    _ ≤ ENNReal.ofReal (2 / r * r) * wkpENorm p 1 B u h := by
        gcongr

/-! ## BMO -/

/-- `BMO(ℝⁿ)`：平均振荡有界（`definition:BMO`）。 -/
def MemBMO (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
    ∀ s : Set (EuclideanSpace ℝ (Fin n)), s = Metric.ball x r →
    ∃ a : ℝ, ∫⁻ y in s, ENNReal.ofReal |u y - a| ≤ ENNReal.ofReal C * volume s

/-! ## 方体上的强 Poincaré 不等式：已就绪的基础设施

本节为 `memBMO_of_memW1n`（`theorem:W1n嵌入BMO`）准备两条砖块：

* `bmoAe_scube`、`bmoAe_volume_scube`、`bmoAe_setIntegral_scube_split` 等：
  标准方体 `[0,L]^n ⊆ (Fin n → ℝ)` 上的 Tonelli/Fubini 分解（沿第一个坐标拆开），
  以及方体体积 `|Q| = L^n`；
* `at_pd`、`at_sect`、`at_pd_sect`、`at_sect_sub_eq_integral` 等：
  截面的方向导数链式法则 `∂_j(u(t,·)) = ∂_{j+1}u(t,·)` 与沿第一个坐标的一维微积分基本定理。

**本节的成果**：方体强 Poincaré 的 `C¹` 情形 `bmoAe_cube_poincare_c1`
（证明见下），即 `∫_Q |u - ⨍_Q u| ≤ L Σ_i ∫_Q |∂_i u|`，`Q = [0,L]^n`。

**`memBMO_of_memW1n` 的三步计划**（陈述本身已核实为真，`n = 1` 亦真）：

**进度（2026-11-27）**：步骤 (a)(b)(c) 全部完成。(a) 由 §5.8「步骤 1」
的 `bmoAe_cube_poincare_euclid`；(b) 由「步骤 2」的 `bmoAe_set_poincare_wn`（一般
集合 `K` 的版本）与 `bmoAe_cube_poincare_wn`；(c) 由「步骤 3」的
`bmoAe_cube_poincare_tcube`（平移方体）、`bmoAe_ball_subset_tcube`（球包含于方体）
与 `bmoAe_ball_volume`（球体积，指数抵消 `2r|K|^{1-1/n} = 2^n r^n`）。

* (a) **搬回 `EuclideanSpace ℝ (Fin n)`**：用
  `MeasurableEquiv.toLp 2 (Fin n → ℝ)`（`PiLp.volume_preserving_toLp`）把
  `bmoAe_cube_poincare_c1` 沿该测度保持等价搬到
  `K = toLp '' [0,L]^n` 上，并注意 `at_pd i (w ∘ toLp) x = (fderiv w (toLp x)) (toLp (Pi.single i 1))`
  （`PiLp.toLp_single` 给出 `toLp (Pi.single i 1) = EuclideanSpace.single i 1`），
  从而右端恰为 `Σ_i ∫_K |(fderiv w y) (EuclideanSpace.single i 1)|`（即 `iterDeriv · [i]`）；
  平移不变性（`MeasureTheory.measurePreserving_add_left`）给出任意位置方体的版本；
* (b) **取极限到 `W^{1,n}`**：用 `Approximation.approxGlobal`（`U = univ`、`k = 1`、
  `p = ofReal n`）取 `uₘ → u`、`iterDeriv (uₘ m) [i] → g_i`（`L^n(univ)`），
  在方体 `Q` 上用 Hölder 把 `L^n` 收敛转成 `L¹` 收敛（`∫_Q |f| ≤ |Q|^{1-1/n} ‖f‖_{L^n(Q)}`），
  再对 `∫_Q |uₘ - (uₘ)_Q| → ∫_Q |u - (u)_Q|` 用三角不等式与 `|(uₘ)_Q - (u)_Q| ≤ ⨍_Q|uₘ-u|` 过极限；
* (c) **球/方体与指数抵消**：取边长 `2r`、包含 `B(x,r)` 的方体
  `Q = (x - r·1) + [0,2r]^n`，在 `MemBMO` 中取 `a = (u)_Q`（**不取** `(u)_B`，
  因为 `MemBMO` 只要求存在某个 `a`，这样就免去了
  `∫_B|u-(u)_B| ≤ 2∫_B|u-(u)_Q|` 的因子 `2`），则
  `∫_B |u-(u)_Q| ≤ ∫_Q |u-(u)_Q| ≤ 2r Σ_i ∫_Q |g_i|`，
  再用 Hölder `∫_Q |g_i| ≤ |Q|^{1-1/n}‖g_i‖_{L^n}` 与
  `2r |Q|^{1-1/n} = 2r(2r)^{n-1} = 2^n r^n = (2^n/ω_n)|Q|` 得
  `∫_B|u-(u)_Q| ≤ (2^n/ω_n) |B| Σ_i ‖g_i‖_{L^n(ℝⁿ)}`，
  即 `MemBMO` 中的 `C = 2^n Σ_i ‖g_i‖_{L^n}/ω_n`（与 `r` 无关，
  `ω_n = √π^n/Γ(n/2+1)`）。

上列 (a)(b)(c) 都是测度搬运与 `ε`-论证，不再含新的分析思想（(a)(b) 已证，见下）；所需库内砖块
（`PiLp.volume_preserving_toLp`、`setIntegral_map_equiv`、`approxGlobal`、
`MeasureTheory.integral_mul_le_Lp_mul_Lq`）均已就位。 -/

variable {n : ℕ}

/-- 非依赖版本的 `Fin.cons`：`t :: w`。 -/
noncomputable def at_fcons {n : ℕ} (t : ℝ) (w : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) t w

@[simp] theorem at_fcons_zero (t : ℝ) (w : Fin n → ℝ) : at_fcons t w 0 = t :=
  Fin.cons_zero (α := fun _ => ℝ) t w

@[simp] theorem at_fcons_succ (t : ℝ) (w : Fin n → ℝ) (j : Fin n) : at_fcons t w j.succ = w j :=
  Fin.cons_succ (α := fun _ => ℝ) t w j

/-- 第 `i` 个方向的偏导数。 -/
noncomputable def at_pd (i : Fin n) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (fderiv ℝ u x) (Pi.single i 1)

/-- 沿第一个坐标的截面 `w ↦ u (t :: w)`。 -/
noncomputable def at_sect (u : (Fin (n + 1) → ℝ) → ℝ) (t : ℝ) : (Fin n → ℝ) → ℝ :=
  u ∘ fun w => at_fcons t w

theorem at_sect_apply {u : (Fin (n + 1) → ℝ) → ℝ} {t : ℝ} {w : Fin n → ℝ} :
    at_sect u t w = u (at_fcons t w) := rfl

theorem at_cons_eq_smul_cons (w : Fin n → ℝ) (r : ℝ) :
    at_fcons r w = r • at_fcons (1 : ℝ) (0 : Fin n → ℝ) + at_fcons (0 : ℝ) w := by
  funext k
  obtain rfl | ⟨j, rfl⟩ := k.eq_zero_or_eq_succ <;> simp

theorem at_cons_one_zero (n : ℕ) :
    (at_fcons (1 : ℝ) (0 : Fin n → ℝ) : Fin (n + 1) → ℝ) = Pi.single (0 : Fin (n + 1)) 1 := by
  funext k
  obtain rfl | ⟨j, rfl⟩ := k.eq_zero_or_eq_succ
  · simp
  · simp [Fin.succ_ne_zero]

theorem at_cons_zero_single (j : Fin n) :
    (at_fcons (0 : ℝ) (Pi.single j 1) : Fin (n + 1) → ℝ) = Pi.single j.succ 1 := by
  funext k
  obtain rfl | ⟨i, rfl⟩ := k.eq_zero_or_eq_succ
  · simp [Fin.succ_ne_zero]
  · simp only [at_fcons_succ]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Fin.succ_inj]

/-- `g ↦ Fin.cons 0 g` 作为连续线性映射。 -/
noncomputable def at_consL (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) where
  toFun := fun g => at_fcons (0 : ℝ) g
  map_add' := by
    intro a b
    funext k
    obtain rfl | ⟨j, rfl⟩ := k.eq_zero_or_eq_succ <;> simp
  map_smul' := by
    intro c a
    funext k
    obtain rfl | ⟨j, rfl⟩ := k.eq_zero_or_eq_succ <;> simp
  cont := by
    rw [continuous_pi_iff]
    intro k
    obtain rfl | ⟨j, rfl⟩ := k.eq_zero_or_eq_succ
    · exact continuous_const
    · exact (continuous_apply j).comp continuous_id

@[simp] theorem at_consL_apply (g : Fin n → ℝ) : at_consL n g = at_fcons (0 : ℝ) g := rfl

theorem at_cons_eq_consL_add (t : ℝ) :
    (fun w : Fin n → ℝ => at_fcons t w)
      = fun w => at_consL n w + at_fcons t (0 : Fin n → ℝ) := by
  funext w k
  obtain rfl | ⟨j, rfl⟩ := (k : Fin (n + 1)).eq_zero_or_eq_succ <;> simp

theorem at_hasFDerivAt_cons (t : ℝ) (w : Fin n → ℝ) :
    HasFDerivAt (fun w : Fin n → ℝ => at_fcons t w) (at_consL n) w := by
  rw [at_cons_eq_consL_add]
  exact (at_consL n).hasFDerivAt.add_const _

/-- `r ↦ r • v` 的连续线性映射。 -/
noncomputable def at_spanL (v : Fin (n + 1) → ℝ) : ℝ →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.toSpanSingleton ℝ v

theorem at_spanL_apply (v : Fin (n + 1) → ℝ) (c : ℝ) : at_spanL v c = c • v := by
  rw [at_spanL, ContinuousLinearMap.toSpanSingleton_apply]

theorem at_hasDerivAt_cons' (w : Fin n → ℝ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => at_fcons r w) (at_fcons (1 : ℝ) (0 : Fin n → ℝ)) r := by
  have hEq : (fun r : ℝ => at_fcons r w)
      = fun r => at_spanL (at_fcons (1 : ℝ) (0 : Fin n → ℝ)) r + at_fcons (0 : ℝ) w := by
    funext r
    rw [at_spanL_apply, at_cons_eq_smul_cons]
  rw [hEq]
  have h := ((at_spanL (at_fcons (1 : ℝ) (0 : Fin n → ℝ))).hasFDerivAt (x := r)).add_const
    (at_fcons (0 : ℝ) w)
  have := h.hasDerivAt
  rw [at_spanL_apply, one_smul] at this
  exact this

theorem at_continuous_fcons (w : Fin n → ℝ) : Continuous (fun r : ℝ => at_fcons r w) := by
  rw [show (fun r : ℝ => at_fcons r w)
      = fun r => at_spanL (at_fcons (1 : ℝ) (0 : Fin n → ℝ)) r + at_fcons (0 : ℝ) w from
    funext fun r => by rw [at_spanL_apply, at_cons_eq_smul_cons]]
  fun_prop

theorem at_contDiff_sect {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (t : ℝ) :
    ContDiff ℝ 1 (at_sect u t) := by
  have hlin : ContDiff ℝ 1 (fun w : Fin n → ℝ => at_consL n w + at_fcons t (0 : Fin n → ℝ)) :=
    (at_consL n).contDiff.add contDiff_const
  have hEq : at_sect u t = u ∘ fun w : Fin n → ℝ => at_consL n w + at_fcons t (0 : Fin n → ℝ) := by
    rw [at_sect, at_cons_eq_consL_add]
  rw [hEq]
  exact hu.comp hlin

theorem at_hasFDerivAt_sect {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (t : ℝ)
    (w : Fin n → ℝ) :
    HasFDerivAt (at_sect u t) ((fderiv ℝ u (at_fcons t w)).comp (at_consL n)) w := by
  have hd : DifferentiableAt ℝ u (at_fcons t w) :=
    hu.differentiable (by simp) |>.differentiableAt
  exact hd.hasFDerivAt.comp w (at_hasFDerivAt_cons (n := n) t w)

theorem at_pd_sect {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (t : ℝ)
    (j : Fin n) (w : Fin n → ℝ) :
    at_pd j (at_sect u t) w = at_pd j.succ u (at_fcons t w) := by
  have h1 := at_hasFDerivAt_sect hu t w
  have h2 : (fderiv ℝ (at_sect u t) w) (Pi.single j 1)
      = (fderiv ℝ u (at_fcons t w)) (at_consL n (Pi.single j 1)) := by
    rw [h1.fderiv, ContinuousLinearMap.comp_apply]
  rw [at_pd, at_pd, h2, at_consL_apply, at_cons_zero_single]

/-- 沿第一个坐标的微积分基本定理（`u` 为 `C¹` 时）。 -/
theorem at_sect_sub_eq_integral {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (s t : ℝ) (w : Fin n → ℝ) :
    at_sect u t w - at_sect u s w = ∫ r in s..t, at_pd 0 u (at_fcons r w) := by
  have hderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ => at_sect u r w) (at_pd 0 u (at_fcons r w)) r := by
    intro r
    have hd : DifferentiableAt ℝ u (at_fcons r w) :=
      hu.differentiable (by simp) |>.differentiableAt
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt r (at_hasDerivAt_cons' (n := n) w r)
    have hval : (fderiv ℝ u (at_fcons r w)) (at_fcons (1 : ℝ) (0 : Fin n → ℝ))
        = at_pd 0 u (at_fcons r w) := by
      rw [at_pd, at_cons_one_zero]
    rw [hval] at hcomp
    exact hcomp
  have hcont : Continuous (fun r : ℝ => at_pd 0 u (at_fcons r w)) := by
    have hd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
    have h2 : Continuous
        (fun r : ℝ => (fderiv ℝ u (at_fcons r w)) (at_fcons (1 : ℝ) (0 : Fin n → ℝ))) :=
      (hd.comp (at_continuous_fcons w)).clm_apply continuous_const
    simpa [at_pd, at_cons_one_zero] using h2
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => at_sect u r w) (f' := fun r => at_pd 0 u (at_fcons r w))
    (fun r _ => hderiv r) (hcont.intervalIntegrable s t)
  exact this.symm

/-! ## 方体上的强 Poincaré 不等式（`C¹` 情形）

以下 `bmoAe_*` / `at_*` 砖块把 `bmoAe_cube_poincare_c1`（方体 `[0,L]^n` 上的强 Poincaré
不等式 `∫_Q |u - ⨍_Q u| ≤ L Σ_i ∫_Q |∂_i u|`，`u` 为 `C¹`）完整证出。
证明对方体维数归纳：沿第一坐标把 `u` 与 `⨍_Q u` 之差拆成「截面振荡 + 截面均值的振荡」，
前者用归纳假设逐截面估计，后者用 `|h s - h t| ≤ ⨍_{Q'} ∫_I |∂_0 u|` 估计；
每一步的 `L` 因子恰好抵消。

* `bmoAe_scube`：标准方体 `[0,L]^n ⊆ (Fin n → ℝ)`，及其测度/紧性/体积；
* `bmoAe_setIntegral_scube_split`、`bmoAe_setIntegral_scube_swap`：方体上的 Fubini；
* `bmoAe_setAverage_mono`、`bmoAe_abs_setAverage_le`：平均的单调性与绝对值不等式；
* `bmoAe_abs_intervalIntegral_le_setIntegral_Icc`：区间积分被 `Icc` 上的集合积分控制；
* `bmoAe_cube_poincare_c1`：主定理。 -/

/-- 标准方体 `[0,L]^n ⊆ (Fin n → ℝ)`。 -/
def bmoAe_scube (n : ℕ) (L : ℝ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) L

theorem bmoAe_mem_scube {x : Fin n → ℝ} {L : ℝ} :
    x ∈ bmoAe_scube n L ↔ ∀ i, x i ∈ Set.Icc (0:ℝ) L := by
  rw [bmoAe_scube, Set.mem_pi]; simp

theorem bmoAe_mem_scube' {x : Fin n → ℝ} {L : ℝ} :
    x ∈ bmoAe_scube n L ↔ ∀ i, 0 ≤ x i ∧ x i ≤ L := by
  rw [bmoAe_mem_scube]; constructor
  · intro h i; exact Set.mem_Icc.mp (h i)
  · intro h i; exact Set.mem_Icc.mpr (h i)

theorem bmoAe_measurableSet_scube (L : ℝ) : MeasurableSet (bmoAe_scube n L) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc

theorem bmoAe_isCompact_scube (L : ℝ) : IsCompact (bmoAe_scube n L) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem bmoAe_volume_scube {L : ℝ} (hL : 0 ≤ L) : volume (bmoAe_scube n L) = ENNReal.ofReal (L ^ n) := by
  rw [bmoAe_scube, volume_pi_pi]
  have h : volume (Set.Icc (0:ℝ) L) = ENNReal.ofReal L := by
    rw [Real.volume_Icc, sub_zero]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hL]

theorem bmoAe_volume_scube_ne_zero {L : ℝ} (hL : 0 < L) : volume (bmoAe_scube n L) ≠ 0 := by
  rw [bmoAe_volume_scube hL.le]
  exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hL n)

theorem bmoAe_volume_scube_ne_top (L : ℝ) : volume (bmoAe_scube n L) ≠ ⊤ :=
  (bmoAe_isCompact_scube L).measure_lt_top.ne

theorem bmoAe_volumeReal_scube {L : ℝ} (hL : 0 ≤ L) : volume.real (bmoAe_scube n L) = L ^ n := by
  rw [measureReal_def, bmoAe_volume_scube hL, ENNReal.toReal_ofReal (pow_nonneg hL n)]

/-- `0 ∈ [0,L]^n`（`L ≥ 0`）。 -/
theorem bmoAe_zero_mem_scube {L : ℝ} (hL : 0 ≤ L) : (0 : Fin n → ℝ) ∈ bmoAe_scube n L := by
  rw [bmoAe_mem_scube']; intro i; exact ⟨le_rfl, hL⟩

theorem bmoAe_mem_scube_cons {L t : ℝ} {w : Fin n → ℝ} :
    at_fcons t w ∈ bmoAe_scube (n+1) L ↔ t ∈ Set.Icc (0:ℝ) L ∧ w ∈ bmoAe_scube n L := by
  rw [bmoAe_mem_scube, bmoAe_mem_scube, Set.mem_Icc]
  constructor
  · intro h
    exact ⟨⟨(h 0).1, (h 0).2⟩, fun j => ⟨(h j.succ).1, (h j.succ).2⟩⟩
  · rintro ⟨⟨h1, h2⟩, hw⟩ i
    obtain rfl | ⟨j, rfl⟩ := i.eq_zero_or_eq_succ
    · exact ⟨h1, h2⟩
    · exact ⟨(hw j).1, (hw j).2⟩

theorem at_cons_eta (x : Fin (n+1) → ℝ) : at_fcons (x 0) (fun j => x j.succ) = x := by
  funext k
  obtain rfl | ⟨j, rfl⟩ := k.eq_zero_or_eq_succ <;> simp

/-- `piFinSuccAbove` 的逆就是把第一个坐标插回去。 -/
theorem at_piFinSuccAbove_symm_apply_eq (p : ℝ × (Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p = at_fcons p.1 p.2 := by
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  change Fin.insertNth 0 p.1 p.2 = at_fcons p.1 p.2
  rw [Fin.insertNth_zero]
  rfl

theorem bmoAe_preimage_scube (L : ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm ⁻¹'
        bmoAe_scube (n+1) L = Set.Icc (0:ℝ) L ×ˢ bmoAe_scube n L := by
  ext p
  rw [Set.mem_preimage, at_piFinSuccAbove_symm_apply_eq, bmoAe_mem_scube_cons, Set.mem_prod]

/-- 方体上的 Fubini（沿第一坐标拆分）。 -/
theorem bmoAe_setIntegral_scube_split {L : ℝ} {F : ℝ → (Fin n → ℝ) → ℝ}
    (hF : IntegrableOn (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2)
      (Set.Icc (0:ℝ) L ×ˢ bmoAe_scube n L) (volume.prod volume)) :
    ∫ x in bmoAe_scube (n+1) L, F (x 0) (fun j => x j.succ)
      = ∫ t in Set.Icc (0:ℝ) L, ∫ w in bmoAe_scube n L, F t w := by
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm with he
  have hmp : MeasurePreserving (e : ℝ × (Fin n → ℝ) → (Fin (n+1) → ℝ)) volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have hmap : Measure.map (e : ℝ × (Fin n → ℝ) → (Fin (n+1) → ℝ)) (volume.prod volume)
      = volume := hmp.map_eq
  have h1 : ∀ p : ℝ × (Fin n → ℝ), e p = at_fcons p.1 p.2 := at_piFinSuccAbove_symm_apply_eq
  have step1 : ∫ x in bmoAe_scube (n+1) L, F (x 0) (fun j => x j.succ)
      = ∫ p in e ⁻¹' bmoAe_scube (n+1) L, F ((e p) 0) (fun j => (e p) j.succ)
          ∂(volume.prod volume) := by
    simpa only [hmap] using
      (setIntegral_map_equiv (μ := volume.prod volume) e
        (fun y : Fin (n+1) → ℝ => F (y 0) (fun j => y j.succ)) (bmoAe_scube (n+1) L))
  rw [step1, bmoAe_preimage_scube]
  simp only [h1, at_fcons_zero, at_fcons_succ]
  exact setIntegral_prod _ hF

/-- 连续的被积函数在「区间 × 方体」上可积。 -/
theorem bmoAe_integrableOn_prod_scube {L : ℝ} {F : ℝ → (Fin n → ℝ) → ℝ}
    (hF : Continuous fun p : ℝ × (Fin n → ℝ) => F p.1 p.2) :
    IntegrableOn (fun p : ℝ × (Fin n → ℝ) => F p.1 p.2)
      (Set.Icc (0:ℝ) L ×ˢ bmoAe_scube n L) (volume.prod volume) :=
  hF.continuousOn.integrableOn_compact (isCompact_Icc.prod (bmoAe_isCompact_scube L))

/-- 迭代积分（先对方体坐标积分）关于外层变量可积。 -/
theorem bmoAe_integrableOn_integral_scube {L : ℝ} {G : ℝ → (Fin n → ℝ) → ℝ}
    (hG : IntegrableOn (fun p : ℝ × (Fin n → ℝ) => G p.1 p.2)
      (Set.Icc (0:ℝ) L ×ˢ bmoAe_scube n L) (volume.prod volume)) :
    IntegrableOn (fun t => ∫ w in bmoAe_scube n L, G t w) (Set.Icc (0:ℝ) L) := by
  have hG' : Integrable (fun p : ℝ × (Fin n → ℝ) => G p.1 p.2)
      ((volume.restrict (Set.Icc (0:ℝ) L)).prod (volume.restrict (bmoAe_scube n L))) := by
    rw [Measure.prod_restrict]; exact hG
  exact hG'.integral_prod_left

/-- 迭代积分（先对区间坐标积分）关于方体变量可积。 -/
theorem bmoAe_integrableOn_integral_scube' {L : ℝ} {G : ℝ → (Fin n → ℝ) → ℝ}
    (hG : IntegrableOn (fun p : ℝ × (Fin n → ℝ) => G p.1 p.2)
      (Set.Icc (0:ℝ) L ×ˢ bmoAe_scube n L) (volume.prod volume)) :
    IntegrableOn (fun w => ∫ r in Set.Icc (0:ℝ) L, G r w) (bmoAe_scube n L) := by
  have hG' : Integrable (fun p : ℝ × (Fin n → ℝ) => G p.1 p.2)
      ((volume.restrict (Set.Icc (0:ℝ) L)).prod (volume.restrict (bmoAe_scube n L))) := by
    rw [Measure.prod_restrict]; exact hG
  exact hG'.integral_prod_right

/-- 方体上双重积分的交换（先对方体坐标、再对区间坐标）。 -/
theorem bmoAe_setIntegral_scube_swap {L : ℝ} {G : ℝ → (Fin n → ℝ) → ℝ}
    (hG : IntegrableOn (fun p : ℝ × (Fin n → ℝ) => G p.1 p.2)
      (Set.Icc (0:ℝ) L ×ˢ bmoAe_scube n L) (volume.prod volume)) :
    ∫ w in bmoAe_scube n L, ∫ r in Set.Icc (0:ℝ) L, G r w
      = ∫ r in Set.Icc (0:ℝ) L, ∫ w in bmoAe_scube n L, G r w := by
  have hG' : IntegrableOn (fun z : (Fin n → ℝ) × ℝ => G z.2 z.1)
      (bmoAe_scube n L ×ˢ Set.Icc (0:ℝ) L) (volume.prod volume) := hG.swap
  have e1 : ∫ w in bmoAe_scube n L, ∫ r in Set.Icc (0:ℝ) L, G r w
      = ∫ z in bmoAe_scube n L ×ˢ Set.Icc (0:ℝ) L, G z.2 z.1 ∂(volume.prod volume) :=
    (setIntegral_prod (f := fun z : (Fin n → ℝ) × ℝ => G z.2 z.1) hG').symm
  have e2 : ∫ z in bmoAe_scube n L ×ˢ Set.Icc (0:ℝ) L, G z.2 z.1 ∂(volume.prod volume)
      = ∫ z in Set.Icc (0:ℝ) L ×ˢ bmoAe_scube n L, G z.1 z.2 ∂(volume.prod volume) := by
    have h := setIntegral_prod_swap (μ := volume) (ν := volume)
      (s := Set.Icc (0:ℝ) L) (t := bmoAe_scube n L) (f := fun z : ℝ × (Fin n → ℝ) => G z.1 z.2)
    simpa [Prod.swap] using h
  exact e1.trans (e2.trans (setIntegral_prod (f := fun z : ℝ × (Fin n → ℝ) => G z.1 z.2) hG))

/-! ## 连续性与有界性 -/

/-- `(t,w) ↦ (t :: w)` 连续。 -/
theorem at_continuous_uncurry_at_fcons :
    Continuous fun p : ℝ × (Fin n → ℝ) => at_fcons p.1 p.2 := by
  have hEq : (fun p : ℝ × (Fin n → ℝ) => at_fcons p.1 p.2)
      = fun p => at_consL n p.2 + at_fcons p.1 (0 : Fin n → ℝ) := by
    funext p; exact congrFun (at_cons_eq_consL_add (n := n) p.1) p.2
  rw [hEq]
  exact ((at_consL n).continuous.comp continuous_snd).add
    ((at_continuous_fcons (0 : Fin n → ℝ)).comp continuous_fst)

/-- `(t,w) ↦ u (t :: w)` 连续。 -/
theorem at_continuous_uncurry_fcons {u : (Fin (n+1) → ℝ) → ℝ} (hu : Continuous u) :
    Continuous fun p : ℝ × (Fin n → ℝ) => u (at_fcons p.1 p.2) :=
  hu.comp at_continuous_uncurry_at_fcons

theorem at_continuous_uncurry_sect {u : (Fin (n+1) → ℝ) → ℝ} (hu : Continuous u) :
    Continuous fun p : ℝ × (Fin n → ℝ) => at_sect u p.1 p.2 :=
  at_continuous_uncurry_fcons hu

/-- `at_pd i u` 连续（`u` 为 `C¹`）。 -/
theorem at_continuous_pd {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) :
    Continuous fun x => at_pd i u x := by
  have hd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have h := hd.clm_apply (continuous_const : Continuous fun _ : Fin n → ℝ => Pi.single i (1:ℝ))
  simpa [at_pd] using h

/-- `(t,w) ↦ ∂_i u (t :: w)` 连续（`u` 为 `C¹`）。 -/
theorem at_continuous_uncurry_pd {u : (Fin (n+1) → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (i : Fin (n+1)) :
    Continuous fun p : ℝ × (Fin n → ℝ) => at_pd i u (at_fcons p.1 p.2) :=
  (at_continuous_pd hu i).comp at_continuous_uncurry_at_fcons

theorem bmoAe_integrableOn_scube_of_continuous {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) (L : ℝ) :
    IntegrableOn f (bmoAe_scube n L) :=
  hf.continuousOn.integrableOn_compact (bmoAe_isCompact_scube L)

/-- 连续函数在方体上有界。 -/
theorem bmoAe_exists_bound_scube {u : (Fin n → ℝ) → ℝ} (hu : Continuous u) {L : ℝ} (hL : 0 ≤ L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ bmoAe_scube n L, |u x| ≤ M := by
  obtain ⟨x₀, hx₀, hmax⟩ := (bmoAe_isCompact_scube L).exists_isMaxOn ⟨0, bmoAe_zero_mem_scube hL⟩
    hu.abs.continuousOn
  exact ⟨|u x₀|, abs_nonneg _, fun x hx => hmax hx⟩

/-! ## 平均的初等性质 -/

/-- 平均的单调性（几乎处处形式）。 -/
theorem bmoAe_setAverage_mono {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {s : Set α}
    {f g : α → ℝ} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (h : ∀ᵐ x ∂μ.restrict s, f x ≤ g x) :
    ⨍ x in s, f x ∂μ ≤ ⨍ x in s, g x ∂μ := by
  conv_lhs => rw [setAverage_eq]
  conv_rhs => rw [setAverage_eq]
  rw [smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hf hg h)
    (by rw [measureReal_def]; positivity)

/-- `|⨍ f| ≤ ⨍ |f|`。 -/
theorem bmoAe_abs_setAverage_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {s : Set α}
    {f : α → ℝ} (hf : IntegrableOn f s μ) :
    |⨍ x in s, f x ∂μ| ≤ ⨍ x in s, |f x| ∂μ := by
  conv_lhs => rw [setAverage_eq]
  conv_rhs => rw [setAverage_eq]
  rw [smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_nonneg (by rw [measureReal_def]; positivity)]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
    (by rw [measureReal_def]; positivity)

/-- 实值函数取绝对值仍几乎强可测。 -/
theorem bmoAe_aestronglyMeasurable_abs {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => |f x|) μ := by
  have h := hf.norm
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs]

/-- |a - b| ≤ |a| + |b|。 -/
theorem bmoAe_abs_sub_le_abs_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

/-! ## 区间积分与 `Icc` 上的集合积分 -/

theorem bmoAe_Ioc_ae_eq_Icc (L : ℝ) : Set.Ioc (0:ℝ) L =ᵐ[volume] Set.Icc (0:ℝ) L := by
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simpa using Real.volume_singleton (a := (0:ℝ))
  filter_upwards [h0] with x hx
  constructor
  · intro h; exact ⟨le_of_lt h.1, h.2⟩
  · intro h; exact ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩

theorem bmoAe_intervalIntegral_eq_setIntegral_Icc {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) :
    ∫ r in (0:ℝ)..L, f r = ∫ r in Set.Icc (0:ℝ) L, f r := by
  rw [intervalIntegral.integral_of_le hL]
  exact setIntegral_congr_set (μ := volume) (f := f) (bmoAe_Ioc_ae_eq_Icc L)

/-- 落在 `Icc 0 L` 内部的区间积分被 `Icc 0 L` 上的集合积分控制。 -/
theorem bmoAe_abs_intervalIntegral_le_setIntegral_Icc {f : ℝ → ℝ} (hf : Continuous f) {L : ℝ}
    (hL : 0 ≤ L) {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) L) (ht : t ∈ Set.Icc (0:ℝ) L) :
    |∫ r in s..t, f r| ≤ ∫ r in Set.Icc (0:ℝ) L, |f r| := by
  have key : ∀ a b : ℝ, a ≤ b → a ∈ Set.Icc (0:ℝ) L → b ∈ Set.Icc (0:ℝ) L →
      ∫ r in a..b, |f r| ≤ ∫ r in Set.Icc (0:ℝ) L, |f r| := by
    intro a b hab ha hb
    have h1 : ∫ r in a..b, |f r| ≤ ∫ r in (0:ℝ)..L, |f r| :=
      intervalIntegral.integral_mono_interval ha.1 hab hb.2
        (ae_of_all _ fun r => abs_nonneg (f r)) (hf.abs.intervalIntegrable _ _)
    rw [bmoAe_intervalIntegral_eq_setIntegral_Icc hL] at h1
    exact h1
  rcases le_total s t with hst | hst
  · exact (intervalIntegral.abs_integral_le_integral_abs hst).trans (key s t hst hs ht)
  · have h2 : ∫ r in s..t, f r = -∫ r in t..s, f r :=
      intervalIntegral.integral_symm (μ := volume) (a := t) (b := s)
    rw [h2, abs_neg]
    exact (intervalIntegral.abs_integral_le_integral_abs hst).trans (key t s hst ht hs)

/-! ## 基例：`n = 0` -/

theorem bmoAe_volume_scube_zero (L : ℝ) : volume (bmoAe_scube 0 L) = 1 := by
  have h : bmoAe_scube 0 L = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rw [bmoAe_mem_scube']
    intro i
    exact i.elim0
  rw [h]
  have hpi : volume (Set.pi Set.univ (fun _ : Fin 0 => (Set.univ : Set ℝ)))
      = ∏ i : Fin 0, volume (Set.univ : Set ℝ) := volume_pi_pi _
  simpa using hpi

set_option maxHeartbeats 2000000 in
/-- **方体强 Poincaré 不等式（`C¹` 情形）**：
`∫_Q |u - ⨍_Q u| ≤ L Σ_i ∫_Q |∂_i u|`，其中 `Q = [0,L]^n`。 -/
theorem bmoAe_cube_poincare_c1 (n : ℕ) :
    ∀ (u : (Fin n → ℝ) → ℝ) (L : ℝ), ContDiff ℝ 1 u → 0 ≤ L →
      ∫ x in bmoAe_scube n L, |u x - ⨍ y in bmoAe_scube n L, u y|
        ≤ L * ∑ i : Fin n, ∫ x in bmoAe_scube n L, |at_pd i u x| := by
  induction n with
  | zero =>
    intro u L hu hL
    haveI : Subsingleton (Fin 0 → ℝ) := ⟨fun a b => by funext i; exact i.elim0⟩
    have hvol : volume (bmoAe_scube 0 L) = 1 := bmoAe_volume_scube_zero L
    have hvol0 : volume (bmoAe_scube 0 L) ≠ 0 := by rw [hvol]; exact one_ne_zero
    have hvolT : volume (bmoAe_scube 0 L) ≠ ⊤ := by rw [hvol]; exact ENNReal.one_ne_top
    have havg : ∀ x : Fin 0 → ℝ, (⨍ y in bmoAe_scube 0 L, u y) = u x := by
      intro x
      have hcongr : ⨍ y in bmoAe_scube 0 L, u y = ⨍ y in bmoAe_scube 0 L, u x := by
        refine setAverage_congr_fun (bmoAe_measurableSet_scube L) ?_
        filter_upwards with y _
        exact congrArg u (Subsingleton.elim y x)
      rw [hcongr, setAverage_const hvol0 hvolT]
    have hzero : ∀ x : Fin 0 → ℝ, |u x - ⨍ y in bmoAe_scube 0 L, u y| = 0 := by
      intro x
      rw [havg x, sub_self, abs_zero]
    rw [show ∫ x in bmoAe_scube 0 L, |u x - ⨍ y in bmoAe_scube 0 L, u y| = 0 from by
      simp only [hzero]; simp]
    simp
  | succ n ih =>
    intro u L hu hL
    rcases eq_or_lt_of_le hL with hL0 | hLpos
    · obtain rfl := hL0
      have hvol : volume (bmoAe_scube (n+1) (0:ℝ)) = 0 := by
        rw [bmoAe_volume_scube le_rfl]
        simp
      have hleft : ∫ x in bmoAe_scube (n+1) (0:ℝ),
          |u x - ⨍ y in bmoAe_scube (n+1) (0:ℝ), u y| = 0 := by
        rw [Measure.restrict_eq_zero.mpr hvol]
        simp
      rw [hleft]
      simp
    · set h : ℝ → ℝ := fun t => ⨍ w in bmoAe_scube n L, at_sect u t w with hh
      set A : ℝ := ⨍ x in bmoAe_scube (n+1) L, u x with hA
      change ∫ x in bmoAe_scube (n+1) L, |u x - A|
        ≤ L * ∑ i : Fin (n+1), ∫ x in bmoAe_scube (n+1) L, |at_pd i u x|
      -- ## 预备事实
      have hcont_sect : Continuous fun p : ℝ × (Fin n → ℝ) => at_sect u p.1 p.2 :=
        at_continuous_uncurry_sect hu.continuous
      have hIvol : volume (Set.Icc (0:ℝ) L) = ENNReal.ofReal L := by
        rw [Real.volume_Icc, sub_zero]
      have hIreal : volume.real (Set.Icc (0:ℝ) L) = L := by
        rw [measureReal_def, hIvol, ENNReal.toReal_ofReal hL]
      have hIne0 : volume (Set.Icc (0:ℝ) L) ≠ 0 := by
        rw [hIvol]; exact ENNReal.ofReal_ne_zero_iff.mpr hLpos
      have hIneT : volume (Set.Icc (0:ℝ) L) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
      have hQreal : volume.real (bmoAe_scube (n+1) L) = L ^ (n+1) := bmoAe_volumeReal_scube hL
      have hQ'real : volume.real (bmoAe_scube n L) = L ^ n := bmoAe_volumeReal_scube hL
      have hQ'ne0 : volume (bmoAe_scube n L) ≠ 0 := bmoAe_volume_scube_ne_zero hLpos
      have hQ'neT : volume (bmoAe_scube n L) ≠ ⊤ := bmoAe_volume_scube_ne_top L
      have hQneT : volume (bmoAe_scube (n+1) L) ≠ ⊤ := bmoAe_volume_scube_ne_top L
      haveI : IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) L)) :=
        isFiniteMeasure_restrict.mpr hIneT
      haveI : IsFiniteMeasure (volume.restrict (bmoAe_scube (n+1) L)) :=
        isFiniteMeasure_restrict.mpr hQneT
      obtain ⟨M, hM0, hM⟩ := bmoAe_exists_bound_scube hu.continuous hL
      -- 截面平均可测
      have hh_meas : AEStronglyMeasurable h volume := by
        have h2 : AEStronglyMeasurable
            (fun t : ℝ => ∫ w, at_sect u t w ∂(volume.restrict (bmoAe_scube n L))) volume :=
          hcont_sect.aestronglyMeasurable.integral_prod_right'
        have h3 : AEStronglyMeasurable
            (fun t : ℝ => (volume.real (bmoAe_scube n L))⁻¹ *
              ∫ w, at_sect u t w ∂(volume.restrict (bmoAe_scube n L))) volume :=
          h2.const_mul _
        refine h3.congr ?_
        filter_upwards with t
        simp only [hh]
        rw [setAverage_eq (μ := volume) (f := fun w => at_sect u t w) (s := bmoAe_scube n L),
          smul_eq_mul]
      -- 截面平均的界
      have hh_bound : ∀ t ∈ Set.Icc (0:ℝ) L, |h t| ≤ M := by
        intro t ht
        have hconst : ∀ w ∈ bmoAe_scube n L, |at_sect u t w| ≤ M := by
          intro w hw
          exact hM (at_fcons t w) (bmoAe_mem_scube_cons.mpr ⟨ht, hw⟩)
        have hint1 : IntegrableOn (at_sect u t) (bmoAe_scube n L) :=
          bmoAe_integrableOn_scube_of_continuous (at_contDiff_sect hu t).continuous L
        have hae : ∀ᵐ w ∂volume.restrict (bmoAe_scube n L), |at_sect u t w| ≤ M :=
          ae_restrict_of_forall_mem (bmoAe_measurableSet_scube L) hconst
        have h1 : |h t| ≤ ⨍ w in bmoAe_scube n L, |at_sect u t w| := by
          have hEq : h t = ⨍ w in bmoAe_scube n L, at_sect u t w := congrFun hh t
          rw [hEq]
          exact bmoAe_abs_setAverage_le hint1
        have h2 : ⨍ w in bmoAe_scube n L, |at_sect u t w| ≤ M := by
          have h3 : ⨍ w in bmoAe_scube n L, |at_sect u t w|
              ≤ ⨍ w in bmoAe_scube n L, (fun _ : Fin n → ℝ => M) w :=
            bmoAe_setAverage_mono hint1.abs (integrableOn_const (C := M) hQ'neT) hae
          rwa [setAverage_const hQ'ne0 hQ'neT M] at h3
        exact h1.trans h2
      -- h 在 I 上可积
      have hh_int : IntegrableOn h (Set.Icc (0:ℝ) L) := by
        refine Integrable.mono' (integrable_const M) hh_meas.restrict ?_
        filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := L))] with t ht
        simpa [Real.norm_eq_abs] using hh_bound t ht
      -- 乘积被积函数的可积性
      have hprod : IntegrableOn
          (fun p : ℝ × (Fin n → ℝ) => |at_sect u p.1 p.2 - h p.1|)
          (Set.Icc (0:ℝ) L ×ˢ bmoAe_scube n L) (volume.prod volume) := by
        have hfin : (volume.prod volume) (Set.Icc (0:ℝ) L ×ˢ bmoAe_scube n L) ≠ ⊤ := by
          rw [Measure.prod_prod]
          exact ENNReal.mul_ne_top hIneT hQ'neT
        haveI : IsFiniteMeasure
            ((volume.prod volume).restrict (Set.Icc (0:ℝ) L ×ˢ bmoAe_scube n L)) :=
          isFiniteMeasure_restrict.mpr hfin
        have hmeas : AEStronglyMeasurable
            (fun p : ℝ × (Fin n → ℝ) => |at_sect u p.1 p.2 - h p.1|)
            (volume.prod volume) := by
          have h1 : AEStronglyMeasurable (fun p : ℝ × (Fin n → ℝ) => at_sect u p.1 p.2)
              (volume.prod volume) := hcont_sect.aestronglyMeasurable
          have h2 : AEStronglyMeasurable (fun p : ℝ × (Fin n → ℝ) => h p.1)
              (volume.prod volume) := hh_meas.comp_fst
          have h3 : AEStronglyMeasurable
              (fun p : ℝ × (Fin n → ℝ) => at_sect u p.1 p.2 - h p.1) (volume.prod volume) :=
            h1.sub h2
          exact bmoAe_aestronglyMeasurable_abs h3
        refine Integrable.mono' (integrable_const (2 * M)) hmeas.restrict ?_
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod (bmoAe_measurableSet_scube L))] with p hp
        have h1 : |at_sect u p.1 p.2| ≤ M := hM _ (bmoAe_mem_scube_cons.mpr ⟨hp.1, hp.2⟩)
        have h2 : |h p.1| ≤ M := hh_bound p.1 hp.1
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        calc |at_sect u p.1 p.2 - h p.1| ≤ |at_sect u p.1 p.2| + |h p.1| :=
              bmoAe_abs_sub_le_abs_add _ _
          _ ≤ 2 * M := by linarith
      -- A = ⨍_I h
      have hFub_u : ∫ x in bmoAe_scube (n+1) L, u x
          = ∫ t in Set.Icc (0:ℝ) L, ∫ w in bmoAe_scube n L, at_sect u t w := by
        have h := bmoAe_setIntegral_scube_split (n := n) (L := L)
          (F := fun t w => at_sect u t w)
          (bmoAe_integrableOn_prod_scube (n := n) (L := L) (F := fun t w => at_sect u t w) hcont_sect)
        simpa only [at_sect_apply, at_cons_eta] using h
      have hInt : ∫ x in bmoAe_scube (n+1) L, u x
          = volume.real (bmoAe_scube n L) * ∫ t in Set.Icc (0:ℝ) L, h t := by
        rw [hFub_u]
        have hterm : ∀ t, ∫ w in bmoAe_scube n L, at_sect u t w
            = volume.real (bmoAe_scube n L) * h t := by
          intro t
          have hEq : h t = ⨍ w in bmoAe_scube n L, at_sect u t w := congrFun hh t
          rw [hEq, setAverage_eq (μ := volume) (f := fun w => at_sect u t w) (s := bmoAe_scube n L),
            smul_eq_mul, hQ'real]
          have hne : (L ^ n : ℝ) ≠ 0 := pow_ne_zero n hLpos.ne'
          field_simp
        simp only [hterm]
        rw [integral_const_mul]
      have hA_eq : A = ⨍ t in Set.Icc (0:ℝ) L, h t := by
        have hMeans : ∫ t in Set.Icc (0:ℝ) L, h t
            = volume.real (Set.Icc (0:ℝ) L) * ⨍ t in Set.Icc (0:ℝ) L, h t := by
          rw [setAverage_eq (μ := volume) (f := h) (s := Set.Icc (0:ℝ) L), smul_eq_mul, hIreal]
          have hne : (L:ℝ) ≠ 0 := hLpos.ne'
          field_simp
        have hA' : A = (volume.real (bmoAe_scube (n+1) L))⁻¹ * ∫ x in bmoAe_scube (n+1) L, u x := by
          rw [hA, setAverage_eq (μ := volume) (f := u) (s := bmoAe_scube (n+1) L), smul_eq_mul]
        rw [hA', hInt, hMeans, hQreal, hQ'real, hIreal]
        rw [show L ^ (n+1) = L ^ n * L from pow_succ L n]
        have hLne : (L:ℝ) ≠ 0 := hLpos.ne'
        have hLn : (L ^ n : ℝ) ≠ 0 := pow_ne_zero n hLne
        field_simp
      -- ## I₁
      have hpdterm : ∀ j : Fin n, IntegrableOn
          (fun t => ∫ w in bmoAe_scube n L, |at_pd j (at_sect u t) w|) (Set.Icc (0:ℝ) L) := by
        intro j
        have heq : (fun t => ∫ w in bmoAe_scube n L, |at_pd j (at_sect u t) w|)
            = fun t => ∫ w in bmoAe_scube n L, |at_pd j.succ u (at_fcons t w)| := by
          funext t; simp only [at_pd_sect hu t]
        rw [heq]
        exact bmoAe_integrableOn_integral_scube
          (G := fun t w => |at_pd j.succ u (at_fcons t w)|)
          (bmoAe_integrableOn_prod_scube (n := n) (L := L)
            (F := fun t w => |at_pd j.succ u (at_fcons t w)|)
            (at_continuous_uncurry_pd hu j.succ).abs)
      have hI1 : ∫ x in bmoAe_scube (n+1) L, |u x - h (x 0)|
          ≤ L * ∑ j : Fin n, ∫ x in bmoAe_scube (n+1) L, |at_pd j.succ u x| := by
        have hFub : ∫ x in bmoAe_scube (n+1) L, |u x - h (x 0)|
            = ∫ t in Set.Icc (0:ℝ) L, ∫ w in bmoAe_scube n L, |at_sect u t w - h t| := by
          have h := bmoAe_setIntegral_scube_split (n := n) (L := L)
            (F := fun t w => |at_sect u t w - h t|) hprod
          simpa only [at_sect_apply, at_cons_eta] using h
        rw [hFub]
        have hpt : ∀ t, ∫ w in bmoAe_scube n L, |at_sect u t w - h t|
            ≤ L * ∑ j : Fin n, ∫ w in bmoAe_scube n L, |at_pd j (at_sect u t) w| := by
          intro t
          have h1 := ih (at_sect u t) L (at_contDiff_sect hu t) hL
          have h2 : (⨍ y in bmoAe_scube n L, at_sect u t y) = h t := (congrFun hh t).symm
          rw [h2] at h1
          exact h1
        have hright : IntegrableOn
            (fun t => L * ∑ j : Fin n, ∫ w in bmoAe_scube n L, |at_pd j (at_sect u t) w|)
            (Set.Icc (0:ℝ) L) := by
          have hsum : IntegrableOn
              (fun t => ∑ j : Fin n, ∫ w in bmoAe_scube n L, |at_pd j (at_sect u t) w|)
              (Set.Icc (0:ℝ) L) :=
            integrable_finsetSum (ε' := ℝ) (μ := volume.restrict (Set.Icc (0:ℝ) L))
              (f := fun j t => ∫ w in bmoAe_scube n L, |at_pd j (at_sect u t) w|) Finset.univ
              (fun j _ => hpdterm j)
          exact hsum.const_mul L
        have hstep : ∀ j : Fin n, ∫ t in Set.Icc (0:ℝ) L,
              ∫ w in bmoAe_scube n L, |at_pd j (at_sect u t) w|
            = ∫ x in bmoAe_scube (n+1) L, |at_pd j.succ u x| := by
          intro j
          have heq : (fun t => ∫ w in bmoAe_scube n L, |at_pd j (at_sect u t) w|)
              = fun t => ∫ w in bmoAe_scube n L, |at_pd j.succ u (at_fcons t w)| := by
            funext t; simp only [at_pd_sect hu t]
          rw [heq]
          rw [← bmoAe_setIntegral_scube_split (n := n) (L := L)
            (F := fun t w => |at_pd j.succ u (at_fcons t w)|)
            (bmoAe_integrableOn_prod_scube (n := n) (L := L)
              (F := fun t w => |at_pd j.succ u (at_fcons t w)|)
              (at_continuous_uncurry_pd hu j.succ).abs)]
          simp only [at_cons_eta]
        have hkey : ∫ t in Set.Icc (0:ℝ) L,
              ∑ j : Fin n, ∫ w in bmoAe_scube n L, |at_pd j (at_sect u t) w|
            = ∑ j : Fin n, ∫ x in bmoAe_scube (n+1) L, |at_pd j.succ u x| := by
          rw [integral_finsetSum (G := ℝ) (μ := volume.restrict (Set.Icc (0:ℝ) L))
            (f := fun j t => ∫ w in bmoAe_scube n L, |at_pd j (at_sect u t) w|) Finset.univ
            (fun j _ => hpdterm j)]
          exact Finset.sum_congr rfl (fun j _ => hstep j)
        have hmono := integral_mono
          (bmoAe_integrableOn_integral_scube (G := fun t w => |at_sect u t w - h t|) hprod) hright hpt
        rw [integral_const_mul] at hmono
        rw [hkey] at hmono
        exact hmono
      -- ## I₂
      set B : ℝ := ⨍ w in bmoAe_scube n L, ∫ r in Set.Icc (0:ℝ) L, |at_pd 0 u (at_fcons r w)| with hB
      have hB_int : IntegrableOn
          (fun w => ∫ r in Set.Icc (0:ℝ) L, |at_pd 0 u (at_fcons r w)|) (bmoAe_scube n L) :=
        bmoAe_integrableOn_integral_scube'
          (G := fun r w => |at_pd 0 u (at_fcons r w)|)
          (bmoAe_integrableOn_prod_scube (n := n) (L := L)
            (F := fun r w => |at_pd 0 u (at_fcons r w)|)
            (at_continuous_uncurry_pd hu 0).abs)
      have hlip : ∀ t ∈ Set.Icc (0:ℝ) L, ∀ s ∈ Set.Icc (0:ℝ) L, |h t - h s| ≤ B := by
        intro t ht s hs
        have ht' : IntegrableOn (at_sect u t) (bmoAe_scube n L) :=
          bmoAe_integrableOn_scube_of_continuous (at_contDiff_sect hu t).continuous L
        have hs' : IntegrableOn (at_sect u s) (bmoAe_scube n L) :=
          bmoAe_integrableOn_scube_of_continuous (at_contDiff_sect hu s).continuous L
        have hsub : h t - h s = ⨍ w in bmoAe_scube n L, (at_sect u t - at_sect u s) w := by
          have ht2 : h t = ⨍ w in bmoAe_scube n L, at_sect u t w := congrFun hh t
          have hs2 : h s = ⨍ w in bmoAe_scube n L, at_sect u s w := congrFun hh s
          rw [ht2, hs2, setAverage_sub ht' hs']
        rw [hsub]
        have hdiff : IntegrableOn (fun w => at_sect u t w - at_sect u s w) (bmoAe_scube n L) :=
          ht'.sub hs'
        have h1 : |⨍ w in bmoAe_scube n L, (at_sect u t w - at_sect u s w)|
            ≤ ⨍ w in bmoAe_scube n L, |at_sect u t w - at_sect u s w| :=
          bmoAe_abs_setAverage_le hdiff
        have h2 : ⨍ w in bmoAe_scube n L, |at_sect u t w - at_sect u s w|
            ≤ ⨍ w in bmoAe_scube n L, (fun w => ∫ r in Set.Icc (0:ℝ) L,
              |at_pd 0 u (at_fcons r w)|) w := by
          refine bmoAe_setAverage_mono hdiff.abs hB_int (ae_of_all _ fun w => ?_)
          rw [at_sect_sub_eq_integral hu s t w]
          exact bmoAe_abs_intervalIntegral_le_setIntegral_Icc
            ((at_continuous_pd hu 0).comp (at_continuous_fcons w)) hL hs ht
        have h3 : ⨍ w in bmoAe_scube n L, (fun w => ∫ r in Set.Icc (0:ℝ) L,
            |at_pd 0 u (at_fcons r w)|) w = B := hB.symm
        exact h1.trans (h2.trans h3.le)
      have hAt : ∀ t ∈ Set.Icc (0:ℝ) L, |h t - A| ≤ B := by
        intro t ht
        have hsub : h t - A = ⨍ s in Set.Icc (0:ℝ) L, ((fun _ : ℝ => h t) - h) s := by
          rw [hA_eq, setAverage_sub (f := fun _ : ℝ => h t) (g := h)
            (integrableOn_const (C := h t) hIneT) hh_int,
            setAverage_const hIne0 hIneT (h t)]
        rw [hsub]
        have hdiff : IntegrableOn (fun s => h t - h s) (Set.Icc (0:ℝ) L) :=
          (integrableOn_const (C := h t) hIneT).sub hh_int
        have h1 : |⨍ s in Set.Icc (0:ℝ) L, (h t - h s)|
            ≤ ⨍ s in Set.Icc (0:ℝ) L, |h t - h s| :=
          bmoAe_abs_setAverage_le hdiff
        have h2 : ⨍ s in Set.Icc (0:ℝ) L, |h t - h s| ≤ ⨍ s in Set.Icc (0:ℝ) L, B := by
          refine bmoAe_setAverage_mono hdiff.abs (integrableOn_const (C := B) hIneT) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := L))] with s hs
          exact hlip t ht s hs
        have h3 : ⨍ s in Set.Icc (0:ℝ) L, B = B := setAverage_const hIne0 hIneT B
        exact h1.trans (h2.trans h3.le)
      have hI2 : ∫ x in bmoAe_scube (n+1) L, |h (x 0) - A|
          ≤ L * ∫ x in bmoAe_scube (n+1) L, |at_pd 0 u x| := by
        have hb1 : ∫ x in bmoAe_scube (n+1) L, |h (x 0) - A| ≤ ∫ x in bmoAe_scube (n+1) L, B := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
            (integrableOn_const (C := B) hQneT) ?_
          filter_upwards [ae_restrict_mem (bmoAe_measurableSet_scube (n := n+1) L)] with x hx
          exact hAt (x 0) (bmoAe_mem_scube.mp hx 0)
        have hb2 : ∫ x in bmoAe_scube (n+1) L, B = B * volume.real (bmoAe_scube (n+1) L) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        have hBval : B * volume.real (bmoAe_scube (n+1) L)
            = L * ∫ x in bmoAe_scube (n+1) L, |at_pd 0 u x| := by
          have h1 : ∫ w in bmoAe_scube n L, ∫ r in Set.Icc (0:ℝ) L, |at_pd 0 u (at_fcons r w)|
              = ∫ x in bmoAe_scube (n+1) L, |at_pd 0 u x| := by
            rw [bmoAe_setIntegral_scube_swap (n := n) (L := L)
              (G := fun r w => |at_pd 0 u (at_fcons r w)|)
              (bmoAe_integrableOn_prod_scube (n := n) (L := L)
                (F := fun r w => |at_pd 0 u (at_fcons r w)|)
                (at_continuous_uncurry_pd hu 0).abs)]
            rw [← bmoAe_setIntegral_scube_split (n := n) (L := L)
              (F := fun r w => |at_pd 0 u (at_fcons r w)|)
              (bmoAe_integrableOn_prod_scube (n := n) (L := L)
                (F := fun r w => |at_pd 0 u (at_fcons r w)|)
                (at_continuous_uncurry_pd hu 0).abs)]
            simp only [at_cons_eta]
          have h2 : B = (volume.real (bmoAe_scube n L))⁻¹ * ∫ x in bmoAe_scube (n+1) L, |at_pd 0 u x| := by
            rw [hB, setAverage_eq (μ := volume)
              (f := fun w => ∫ r in Set.Icc (0:ℝ) L, |at_pd 0 u (at_fcons r w)|)
              (s := bmoAe_scube n L), smul_eq_mul, h1]
          rw [h2, hQ'real, hQreal]
          rw [show L ^ (n+1) = L ^ n * L from pow_succ L n]
          have hLne : (L:ℝ) ≠ 0 := hLpos.ne'
          have hLn : (L ^ n : ℝ) ≠ 0 := pow_ne_zero n hLne
          field_simp
        exact hb1.trans (hb2.trans_le hBval.le)
      -- ## 组装
      have hint_uh : IntegrableOn (fun x : Fin (n+1) → ℝ => |u x - h (x 0)|)
          (bmoAe_scube (n+1) L) := by
        have hmeas : AEStronglyMeasurable (fun x : Fin (n+1) → ℝ => |u x - h (x 0)|)
            volume := by
          have h1 : AEStronglyMeasurable (fun x : Fin (n+1) → ℝ => u x) volume :=
            hu.continuous.aestronglyMeasurable
          have hqmp : QuasiMeasurePreserving (fun x : Fin (n+1) → ℝ => x 0) volume volume :=
            MeasureTheory.Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin (n+1) => (volume : Measure ℝ))
              (0 : Fin (n+1))
          have h2 : AEStronglyMeasurable (fun x : Fin (n+1) → ℝ => h (x 0)) volume :=
            hh_meas.comp_quasiMeasurePreserving hqmp
          have h3 : AEStronglyMeasurable
              (fun x : Fin (n+1) → ℝ => u x - h (x 0)) volume := h1.sub h2
          exact bmoAe_aestronglyMeasurable_abs h3
        refine Integrable.mono' (integrable_const (2 * M)) hmeas.restrict ?_
        filter_upwards [ae_restrict_mem (bmoAe_measurableSet_scube (n := n+1) L)] with x hx
        have hx0 : x 0 ∈ Set.Icc (0:ℝ) L := bmoAe_mem_scube.mp hx 0
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        calc |u x - h (x 0)| ≤ |u x| + |h (x 0)| := bmoAe_abs_sub_le_abs_add _ _
          _ ≤ 2 * M := by linarith [hM x hx, hh_bound (x 0) hx0]
      have hint_h : IntegrableOn (fun x : Fin (n+1) → ℝ => |h (x 0) - A|)
          (bmoAe_scube (n+1) L) := by
        have hmeas : AEStronglyMeasurable (fun x : Fin (n+1) → ℝ => |h (x 0) - A|) volume := by
          have hqmp : QuasiMeasurePreserving (fun x : Fin (n+1) → ℝ => x 0) volume volume :=
            MeasureTheory.Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin (n+1) => (volume : Measure ℝ))
              (0 : Fin (n+1))
          have h2 : AEStronglyMeasurable (fun x : Fin (n+1) → ℝ => h (x 0)) volume :=
            hh_meas.comp_quasiMeasurePreserving hqmp
          have h3 : AEStronglyMeasurable (fun x : Fin (n+1) → ℝ => h (x 0) - A) volume :=
            h2.sub aestronglyMeasurable_const
          exact bmoAe_aestronglyMeasurable_abs h3
        refine Integrable.mono' (integrable_const (M + |A|)) hmeas.restrict ?_
        filter_upwards [ae_restrict_mem (bmoAe_measurableSet_scube (n := n+1) L)] with x hx
        have hx0 : x 0 ∈ Set.Icc (0:ℝ) L := bmoAe_mem_scube.mp hx 0
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        calc |h (x 0) - A| ≤ |h (x 0)| + |A| := bmoAe_abs_sub_le_abs_add _ _
          _ ≤ M + |A| := by linarith [hh_bound (x 0) hx0]
      have htri : ∫ x in bmoAe_scube (n+1) L, |u x - A|
          ≤ (L * ∑ j : Fin n, ∫ x in bmoAe_scube (n+1) L, |at_pd j.succ u x|)
            + L * ∫ x in bmoAe_scube (n+1) L, |at_pd 0 u x| := by
        have h1 : ∫ x in bmoAe_scube (n+1) L, |u x - A|
            ≤ ∫ x in bmoAe_scube (n+1) L, (|u x - h (x 0)| + |h (x 0) - A|) := by
          refine integral_mono ?_ ?_ (fun x => ?_)
          · exact bmoAe_integrableOn_scube_of_continuous ((hu.continuous.sub continuous_const)).abs L
          · exact hint_uh.add hint_h
          · have e : u x - A = (u x - h (x 0)) + (h (x 0) - A) := by ring
            rw [e]
            exact abs_add_le _ _
        have h2 : ∫ x in bmoAe_scube (n+1) L, (|u x - h (x 0)| + |h (x 0) - A|)
            = (∫ x in bmoAe_scube (n+1) L, |u x - h (x 0)|)
              + ∫ x in bmoAe_scube (n+1) L, |h (x 0) - A| := by
          rw [integral_add hint_uh hint_h]
        rw [h2] at h1
        exact h1.trans (add_le_add hI1 hI2)
      have hsum : L * ∑ i : Fin (n+1), ∫ x in bmoAe_scube (n+1) L, |at_pd i u x|
          = (L * ∑ j : Fin n, ∫ x in bmoAe_scube (n+1) L, |at_pd j.succ u x|)
            + L * ∫ x in bmoAe_scube (n+1) L, |at_pd 0 u x| := by
        rw [Fin.sum_univ_succ]
        ring
      rw [hsum]
      exact htri

/-! ## §5.8 步骤 1：把方体强 Poincaré 不等式搬到 `EuclideanSpace ℝ (Fin n)`

`bmoAe_cube_poincare_c1` 是在 `(Fin n → ℝ)` 上的乘积测度中陈述的。本节用测度等价
`bmoAe_etoLp = MeasurableEquiv.toLp 2 (Fin n → ℝ)`（`PiLp.volume_preserving_toLp` 保证它
保持 `volume`）把该不等式搬到 `EuclideanSpace ℝ (Fin n)` 中的方体
`bmoAe_ecube n L = toLp '' [0,L]^n` 上：

* `bmoAe_measurePreserving_etoLp`：`toLp` 测度保持；
* `bmoAe_volume_ecube`：`|toLp '' [0,L]^n| = L^n`；
* `bmoAe_setAverage_ecube`：`⨍` 在该测度等价下不变（`setAverage_eq` + `setIntegral_image_emb`）；
* `bmoAe_pd_comp_toLp`：链式法则 `∂_i (w ∘ toLp) = (∂_i w) ∘ toLp`，其中
  `toLp (Pi.single i 1) = EuclideanSpace.single i 1`（`bmoAe_clm_single`）；
* `bmoAe_cube_poincare_euclid`：搬到 `EuclideanSpace` 后的方体强 Poincaré 不等式。 -/

/-- 测度等价 `(Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n)`（即 `PiLp.toLp 2`）。 -/
noncomputable def bmoAe_etoLp (n : ℕ) : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
  MeasurableEquiv.toLp 2 (Fin n → ℝ)

theorem bmoAe_etoLp_apply (x : Fin n → ℝ) :
    bmoAe_etoLp n x = WithLp.toLp 2 x := rfl

/-- `bmoAe_etoLp` 是测度保持的。 -/
theorem bmoAe_measurePreserving_etoLp (n : ℕ) :
    MeasurePreserving (bmoAe_etoLp n) volume volume := by
  simpa only [bmoAe_etoLp, MeasurableEquiv.coe_toLp] using PiLp.volume_preserving_toLp (Fin n)

/-- `bmoAe_etoLp` 作为连续线性等价的名称。 -/
noncomputable def bmoAe_etoLpCLM (n : ℕ) :
    (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

theorem bmoAe_etoLp_eq_clm (n : ℕ) :
    (bmoAe_etoLp n : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) = bmoAe_etoLpCLM n := rfl

/-- `bmoAe_etoLp` 光滑。 -/
theorem bmoAe_contDiff_etoLp (n : ℕ) : ContDiff ℝ 1 (bmoAe_etoLp n) := by
  rw [bmoAe_etoLp_eq_clm]
  exact (bmoAe_etoLpCLM n).contDiff

/-- `bmoAe_etoLpCLM` 把 `Pi.single i 1` 送到 `EuclideanSpace.single i 1`。 -/
theorem bmoAe_clm_single (i : Fin n) :
    bmoAe_etoLpCLM n (Pi.single i 1) = EuclideanSpace.single i 1 := rfl

/-- `EuclideanSpace ℝ (Fin n)` 中的方体 `toLp '' [0,L]^n`。 -/
noncomputable def bmoAe_ecube (n : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  bmoAe_etoLp n '' bmoAe_scube n L

theorem bmoAe_measurableSet_ecube (L : ℝ) :
    MeasurableSet (bmoAe_etoLp n '' bmoAe_scube n L) :=
  (bmoAe_etoLp n).measurableEmbedding.measurableSet_image.mpr
    (bmoAe_measurableSet_scube (n := n) L)

/-- 方体的测度在 `bmoAe_etoLp` 下不变。 -/
theorem bmoAe_volume_ecube_eq (L : ℝ) :
    volume (bmoAe_ecube n L) = volume (bmoAe_scube n L) := by
  have hmp := bmoAe_measurePreserving_etoLp n
  conv_lhs => rw [bmoAe_ecube, ← hmp.map_eq]
  rw [Measure.map_apply (bmoAe_etoLp n).measurable (bmoAe_measurableSet_ecube (n := n) L),
    Set.preimage_image_eq _ (bmoAe_etoLp n).injective]

theorem bmoAe_volume_ecube {L : ℝ} (hL : 0 ≤ L) :
    volume (bmoAe_ecube n L) = ENNReal.ofReal (L ^ n) := by
  rw [bmoAe_volume_ecube_eq, bmoAe_volume_scube (n := n) hL]

theorem bmoAe_volumeReal_ecube {L : ℝ} (hL : 0 ≤ L) :
    volume.real (bmoAe_ecube n L) = L ^ n := by
  rw [measureReal_def, bmoAe_volume_ecube (n := n) hL, ENNReal.toReal_ofReal (pow_nonneg hL n)]

/-- `⨍` 在 `bmoAe_etoLp` 下的不变性。 -/
theorem bmoAe_setAverage_ecube {w : EuclideanSpace ℝ (Fin n) → ℝ} (L : ℝ) :
    ⨍ y in bmoAe_ecube n L, w y = ⨍ y in bmoAe_scube n L, w (bmoAe_etoLp n y) := by
  rw [setAverage_eq, setAverage_eq]
  congr 1
  · rw [measureReal_def, measureReal_def, bmoAe_volume_ecube_eq]
  · exact MeasurePreserving.setIntegral_image_emb (bmoAe_measurePreserving_etoLp n)
      (bmoAe_etoLp n).measurableEmbedding w (bmoAe_scube n L)

/-- 链式法则：`∂_i (w ∘ toLp) = (∂_i w) ∘ toLp`。 -/
theorem bmoAe_pd_comp_toLp {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 1 w)
    (i : Fin n) (x : Fin n → ℝ) :
    at_pd i (w ∘ (bmoAe_etoLp n)) x = iterDeriv w [i] (bmoAe_etoLp n x) := by
  have hd : DifferentiableAt ℝ w ((bmoAe_etoLp n) x) := (hw.differentiable (by simp)).differentiableAt
  have he : HasFDerivAt (bmoAe_etoLp n) (bmoAe_etoLpCLM n) x := by
    rw [bmoAe_etoLp_eq_clm]
    exact (bmoAe_etoLpCLM n).hasFDerivAt
  have hcomp := hd.hasFDerivAt.comp x he
  rw [at_pd, hcomp.fderiv, ContinuousLinearMap.comp_apply, bmoAe_clm_single]
  rfl

/-- 单项积分在 `bmoAe_etoLp` 下的不变性。 -/
theorem bmoAe_setIntegral_ecube_iterDeriv {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiff ℝ 1 w) (i : Fin n) (L : ℝ) :
    ∫ x in bmoAe_ecube n L, |iterDeriv w [i] x|
      = ∫ x in bmoAe_scube n L, |at_pd i (w ∘ (bmoAe_etoLp n)) x| := by
  rw [bmoAe_ecube]
  rw [MeasurePreserving.setIntegral_image_emb (bmoAe_measurePreserving_etoLp n)
    (bmoAe_etoLp n).measurableEmbedding (fun y => |iterDeriv w [i] y|) (bmoAe_scube n L)]
  exact setIntegral_congr_fun (bmoAe_measurableSet_scube (n := n) L)
    (fun x _ => by rw [bmoAe_pd_comp_toLp hw i x])

/-- **步骤 1 交付**：方体强 Poincaré 不等式（`EuclideanSpace` 版本，`C¹` 函数）。
`K = toLp '' [0,L]^n`。 -/
theorem bmoAe_cube_poincare_euclid (n : ℕ) :
    ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ), ContDiff ℝ 1 w → 0 ≤ L →
      ∫ x in bmoAe_ecube n L, |w x - ⨍ y in bmoAe_ecube n L, w y|
        ≤ L * ∑ i : Fin n, ∫ x in bmoAe_ecube n L, |iterDeriv w [i] x| := by
  intro w L hw hL
  set v : (Fin n → ℝ) → ℝ := w ∘ (bmoAe_etoLp n) with hv
  have hvcd : ContDiff ℝ 1 v := hw.comp (bmoAe_contDiff_etoLp n)
  have hP := bmoAe_cube_poincare_c1 n v L hvcd hL
  have havg : ⨍ y in bmoAe_ecube n L, w y = ⨍ y in bmoAe_scube n L, v y := by
    rw [bmoAe_setAverage_ecube L]
    rfl
  have hleft : ∫ x in bmoAe_ecube n L, |w x - ⨍ y in bmoAe_ecube n L, w y|
      = ∫ x in bmoAe_scube n L, |v x - ⨍ y in bmoAe_scube n L, v y| := by
    rw [havg, bmoAe_ecube]
    rw [MeasurePreserving.setIntegral_image_emb (bmoAe_measurePreserving_etoLp n)
      (bmoAe_etoLp n).measurableEmbedding
      (fun y => |w y - ⨍ y_1 in bmoAe_scube n L, v y_1|)
      (bmoAe_scube n L)]
    rfl
  have hsum : (∑ i : Fin n, ∫ x in bmoAe_scube n L, |at_pd i v x|)
      = ∑ i : Fin n, ∫ x in bmoAe_ecube n L, |iterDeriv w [i] x| :=
    Finset.sum_congr rfl (fun i _ => (bmoAe_setIntegral_ecube_iterDeriv (n := n) hw i L).symm)
  calc ∫ x in bmoAe_ecube n L, |w x - ⨍ y in bmoAe_ecube n L, w y|
      = ∫ x in bmoAe_scube n L, |v x - ⨍ y in bmoAe_scube n L, v y| := hleft
    _ ≤ L * ∑ i : Fin n, ∫ x in bmoAe_scube n L, |at_pd i v x| := hP
    _ = L * ∑ i : Fin n, ∫ x in bmoAe_ecube n L, |iterDeriv w [i] x| := by rw [hsum]


/-! ## §5.8 步骤 2：从 `C¹` 取极限到 `W^{1,n}`

把 `bmoAe_cube_poincare_euclid` 沿 `Approximation.exists_contDiffOn_approx_memWkp` 给出的
逼近序列 `uₘ → u`（`L^n(ℝⁿ)`）取极限，得到 `W^{1,n}` 情形的方体强 Poincaré 不等式
`bmoAe_cube_poincare_wn`：

`∫_K |u - (u)_K| ≤ L Σ_i ∫_K |g_i|`，`K = toLp '' [0,L]^n`，
`g_i = bmoAe_wnGrad hu i` 是 `u` 在方向 `i` 上**固定选定**的弱导数（`Classical.choose`，
与 `L` 无关；这一点对最后 `MemBMO` 中常数与 `r` 无关是必需的）。

关键工具：
* `bmoAe_lintegral_enorm_le_eLpNorm`：有限测度集合上 `L¹ ≤ L^n` 的插值
  `∫⁻_s ‖f‖ ≤ ‖f‖_{L^n} |s|^{1-1/n}`（由 `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`）；
* `bmoAe_setIntegral_abs_le_eLpNorm`：上式的实数形式（步骤 3 的 Hölder 也用它）；
* `bmoAe_tendsto_setIntegral_abs_of_eLpNorm`：`L^n` 收敛 ⟹ 方体上的 `L¹` 收敛；
* `bmoAe_tendsto_setIntegral_abs_of_tendsto_sub`：`∫_s |F m - G| → 0` ⟹ `∫_s |F m| → ∫_s |G|`；
* `bmoAe_tendsto_setIntegral_abs_sub_setAverage`：`∫_K |F m - (F m)_K| → ∫_K |G - (G)_K|`
  （用 `|(F m)_K - (G)_K| ≤ ⍍_K |F m - G|` 与 `bmoAe_abs_setAverage_le`）。 -/

open Filter

/-- `1 ≤ n` 时 `0 ≤ 1 - 1/n`。 -/
theorem bmoAe_one_sub_inv_nat_nonneg [NeZero n] : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have h2 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn0]; linarith
  linarith

/-- `1 ≤ n` 时 `1 ≤ ofReal n`（在 `ℝ≥0∞` 中）。 -/
theorem bmoAe_one_le_ofReal_nat [NeZero n] : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (n : ℝ) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))

/-- `u m → 0` 且 `C ≠ ⊤` 时 `u m * C → 0`（`ℝ≥0∞`）。 -/
theorem bmoAe_tendsto_mul_const_zero {u : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hu : Tendsto u atTop (nhds 0))
    (hC : C ≠ ⊤) : Tendsto (fun m => u m * C) atTop (nhds 0) := by
  have hu' : Tendsto (fun m => (u m).toReal) atTop (nhds 0) := by
    have h := (ENNReal.tendsto_toReal (a := (0 : ℝ≥0∞)) ENNReal.zero_ne_top).comp hu
    simpa [Function.comp_def] using h
  have h2 : Tendsto (fun m => (u m).toReal * C.toReal) atTop (nhds 0) := by
    have h := hu'.mul_const C.toReal
    simpa using h
  have h3 : Tendsto (fun m => ENNReal.ofReal ((u m).toReal * C.toReal)) atTop (nhds 0) := by
    have h := ENNReal.tendsto_ofReal h2
    simpa using h
  refine h3.congr' ?_
  have hev : ∀ᶠ m in atTop, u m ≠ ⊤ := by
    have h1 : ∀ᶠ m in atTop, u m < 1 := hu.eventually (Iio_mem_nhds one_pos)
    filter_upwards [h1] with m hm
    exact ne_top_of_lt hm
  filter_upwards [hev] with m hm
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hm, ENNReal.ofReal_toReal hC]

/-- `L¹` 范数被 `L^n` 范数控制（有限测度集合上，`1 ≤ n`）：`∫⁻_s ‖f‖ ≤ ‖f‖_{L^n} |s|^{1-1/n}`。 -/
theorem bmoAe_lintegral_enorm_le_eLpNorm [NeZero n]
    {s : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict s)) :
    ∫⁻ x in s, ‖f x‖ₑ ≤ eLpNorm f (ENNReal.ofReal n) volume * (volume s) ^ (1 - 1 / (n : ℝ)) := by
  have hn1 := bmoAe_one_le_ofReal_nat (n := n)
  have h1 : (∫⁻ x in s, ‖f x‖ₑ) = eLpNorm f 1 (volume.restrict s) :=
    (eLpNorm_one_eq_lintegral_eNorm hf).symm
  rw [h1]
  have hbase := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict s) (f := f)
    (p := 1) (q := ENNReal.ofReal (n : ℝ)) hn1 hf
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal (n : ℝ)).toReal = 1 - 1 / (n : ℝ) := by
    simp
  rw [hexp, Measure.restrict_apply_univ] at hbase
  have hmono : eLpNorm f (ENNReal.ofReal (n : ℝ)) (volume.restrict s)
      ≤ eLpNorm f (ENNReal.ofReal (n : ℝ)) volume :=
    eLpNorm_mono_measure f Measure.restrict_le_self
  exact hbase.trans (mul_le_mul_of_nonneg_right hmono zero_le)

/-- 实数形式：`∫_s |f| ≤ ‖f‖_{L^n} |s|^{1-1/n}`（`f ∈ L^n`、`|s| < ⊤`）。 -/
theorem bmoAe_setIntegral_abs_le_eLpNorm [NeZero n]
    {s : Set (EuclideanSpace ℝ (Fin n))} (hst : volume s ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f (ENNReal.ofReal n) volume) :
    ∫ x in s, |f x| ≤ (eLpNorm f (ENNReal.ofReal n) volume).toReal *
      (volume s).toReal ^ (1 - 1 / (n : ℝ)) := by
  have hn1 := bmoAe_one_le_ofReal_nat (n := n)
  have hfin : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hst⟩
  haveI := hfin
  have hInt : IntegrableOn f s volume :=
    memLp_one_iff_integrable.mp ((MemLp.restrict s hf).mono_exponent hn1)
  have h1 : ENNReal.ofReal (∫ x in s, |f x|) = ∫⁻ x in s, ‖f x‖ₑ := by
    have h := ofReal_integral_norm_eq_lintegral_eNorm (μ := volume.restrict s) (f := f) hInt
    simpa [Real.norm_eq_abs] using h
  have h2 := bmoAe_lintegral_enorm_le_eLpNorm (n := n) (s := s) (f := f)
    hf.aestronglyMeasurable.restrict
  rw [← h1] at h2
  have hne_top : eLpNorm f (ENNReal.ofReal (n : ℝ)) volume * (volume s) ^ (1 - 1 / (n : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (bmoAe_one_sub_inv_nat_nonneg (n := n)) hst)
  have h3 := ENNReal.toReal_mono hne_top h2
  rw [ENNReal.toReal_ofReal (integral_nonneg fun x => abs_nonneg _), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow] at h3
  exact h3

/-- 从 `L^n` 的 `eLpNorm` 收敛推出集合上的 `L¹` 收敛。 -/
theorem bmoAe_tendsto_setIntegral_abs_of_eLpNorm [NeZero n]
    {s : Set (EuclideanSpace ℝ (Fin n))} (hst : volume s ≠ ⊤)
    {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ m, IntegrableOn (fun x => F m x - G x) s volume)
    (h : Tendsto (fun m => eLpNorm (fun x => F m x - G x) (ENNReal.ofReal n) volume)
      atTop (nhds 0)) :
    Tendsto (fun m => ∫ x in s, |F m x - G x|) atTop (nhds 0) := by
  have hbound : ∀ m, ENNReal.ofReal (∫ x in s, |F m x - G x|)
      ≤ eLpNorm (fun x => F m x - G x) (ENNReal.ofReal n) volume *
        (volume s) ^ (1 - 1 / (n : ℝ)) := by
    intro m
    have h1 : ENNReal.ofReal (∫ x in s, |F m x - G x|)
        = ∫⁻ x in s, ‖F m x - G x‖ₑ := by
      have hh := ofReal_integral_norm_eq_lintegral_eNorm (μ := volume.restrict s)
        (f := fun x => F m x - G x) (hF m)
      simpa [Real.norm_eq_abs] using hh
    rw [h1]
    exact bmoAe_lintegral_enorm_le_eLpNorm (n := n) (s := s) (hF m).aestronglyMeasurable
  have hlim : Tendsto (fun m => ENNReal.ofReal (∫ x in s, |F m x - G x|)) atTop (nhds 0) := by
    have h0 : Tendsto (fun m => eLpNorm (fun x => F m x - G x) (ENNReal.ofReal n) volume *
        (volume s) ^ (1 - 1 / (n : ℝ))) atTop (nhds 0) :=
      bmoAe_tendsto_mul_const_zero h
        (ENNReal.rpow_ne_top_of_nonneg (bmoAe_one_sub_inv_nat_nonneg (n := n)) hst)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun m => zero_le) hbound
  have hnonneg : ∀ m, 0 ≤ ∫ x in s, |F m x - G x| := fun m =>
    integral_nonneg fun x => abs_nonneg _
  have h2 : Tendsto (fun m => (ENNReal.ofReal (∫ x in s, |F m x - G x|)).toReal) atTop (nhds 0) := by
    have hc := (ENNReal.tendsto_toReal (a := (0 : ℝ≥0∞)) ENNReal.zero_ne_top).comp hlim
    simpa [Function.comp_def] using hc
  have h3 : (fun m => (ENNReal.ofReal (∫ x in s, |F m x - G x|)).toReal)
      = fun m => ∫ x in s, |F m x - G x| := by
    funext m
    exact ENNReal.toReal_ofReal (hnonneg m)
  rw [h3] at h2
  simpa using h2

/-- 平均在 `L¹` 意义下的连续性：若 `∫_K |F m - G| → 0`，则
`∫_K |F m - (F m)_K| → ∫_K |G - (G)_K|`。 -/
theorem bmoAe_tendsto_setIntegral_abs_sub_setAverage [NeZero n]
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKt : volume K ≠ ⊤) (hK0 : volume K ≠ 0)
    {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ m, IntegrableOn (F m) K volume) (hG : IntegrableOn G K volume)
    (hFG : ∀ m, IntegrableOn (fun x => F m x - G x) K volume)
    (h : Tendsto (fun m => ∫ x in K, |F m x - G x|) atTop (nhds 0)) :
    Tendsto (fun m => ∫ x in K, |F m x - ⨍ y in K, F m y|) atTop
      (nhds (∫ x in K, |G x - ⨍ y in K, G y|)) := by
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hKt⟩
  haveI := hfin
  have hKpos : 0 < volume.real K := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hK0 hKt
  -- 常数项的积分
  have hconst : ∀ c : ℝ, ∫ x in K, |c| = |c| * volume.real K := by
    intro c
    have h1 : ∫ x in K, |c| = (volume.real K) * |c| := by
      rw [integral_const, smul_eq_mul]
      simp [measureReal_def]
    rw [h1, mul_comm]
  have hconstInt : ∀ c : ℝ, IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => c) K volume :=
    fun c => integrableOn_const hKt
  -- 平均之差的 `L¹` 控制
  have hcabs : ∀ m, |(⨍ y in K, F m y) - (⨍ y in K, G y)|
      ≤ (volume.real K)⁻¹ * ∫ y in K, |F m y - G y| := by
    intro m
    have hsub : (⨍ y in K, F m y) - (⨍ y in K, G y) = ⨍ y in K, (F m y - G y) :=
      (setAverage_sub (hF m) hG).symm
    rw [hsub]
    refine (bmoAe_abs_setAverage_le (hFG m)).trans (le_of_eq ?_)
    rw [setAverage_eq, smul_eq_mul]
  -- 主估计
  have hmain : ∀ m, |(∫ x in K, |F m x - ⨍ y in K, F m y|)
      - (∫ x in K, |G x - ⨍ y in K, G y|)|
      ≤ 2 * ∫ x in K, |F m x - G x| := by
    intro m
    set cm := ⨍ y in K, F m y with hcm
    set c0 := ⨍ y in K, G y with hc0
    set d := ∫ x in K, |F m x - G x| with hd
    have hint1 : IntegrableOn (fun x => |F m x - cm|) K volume :=
      ((hF m).sub (hconstInt cm)).abs
    have hint2 : IntegrableOn (fun x => |G x - c0|) K volume :=
      (hG.sub (hconstInt c0)).abs
    have hint3 : IntegrableOn (fun x => |(F m x - G x) - (cm - c0)|) K volume :=
      ((hFG m).sub (hconstInt (cm - c0))).abs
    have hint4 : IntegrableOn (fun x => |F m x - G x| + |cm - c0|) K volume :=
      (hFG m).abs.add (hconstInt (|cm - c0|))
    have h1 : |(∫ x in K, |F m x - cm|) - (∫ x in K, |G x - c0|)|
        ≤ ∫ x in K, abs (|F m x - cm| - |G x - c0|) := by
      rw [← integral_sub hint1 hint2]
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x => |F m x - cm| - |G x - c0|)
    have h2 : ∫ x in K, abs (|F m x - cm| - |G x - c0|)
        ≤ ∫ x in K, |(F m x - G x) - (cm - c0)| := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _) hint3
        (Filter.Eventually.of_forall fun x => ?_)
      have h := abs_abs_sub_abs_le_abs_sub (F m x - cm) (G x - c0)
      have heq : (F m x - cm) - (G x - c0) = F m x - G x - (cm - c0) := by ring
      rwa [heq] at h
    have h3 : ∫ x in K, |(F m x - G x) - (cm - c0)|
        ≤ ∫ x in K, (|F m x - G x| + |cm - c0|) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _) hint4
        (Filter.Eventually.of_forall fun x => ?_)
      rw [abs_sub_le_iff]
      constructor
      · have h1 := le_abs_self (F m x - G x)
        have h2 := neg_abs_le (cm - c0)
        linarith
      · have h1 := neg_abs_le (F m x - G x)
        have h2 := le_abs_self (cm - c0)
        linarith
    have h4 : ∫ x in K, (|F m x - G x| + |cm - c0|) = d + |cm - c0| * volume.real K := by
      rw [integral_add (hFG m).abs (hconstInt (|cm - c0|)), hconst]
    have h5 : |cm - c0| * volume.real K ≤ d := by
      calc |cm - c0| * volume.real K
          ≤ ((volume.real K)⁻¹ * d) * volume.real K :=
            mul_le_mul_of_nonneg_right (hcabs m) hKpos.le
        _ = d := by
            field_simp
    calc |(∫ x in K, |F m x - cm|) - (∫ x in K, |G x - c0|)|
        ≤ ∫ x in K, abs (|F m x - cm| - |G x - c0|) := h1
      _ ≤ ∫ x in K, |(F m x - G x) - (cm - c0)| := h2
      _ ≤ ∫ x in K, (|F m x - G x| + |cm - c0|) := h3
      _ = d + |cm - c0| * volume.real K := h4
      _ ≤ d + d := by linarith
      _ = 2 * d := by ring
  have hzero : Tendsto (fun m => (∫ x in K, |F m x - ⨍ y in K, F m y|)
      - (∫ x in K, |G x - ⨍ y in K, G y|)) atTop (nhds 0) := by
    have hb : ∀ m, ‖(∫ x in K, |F m x - ⨍ y in K, F m y|)
        - (∫ x in K, |G x - ⨍ y in K, G y|)‖ ≤ 2 * ∫ x in K, |F m x - G x| := by
      intro m
      rw [Real.norm_eq_abs]
      exact hmain m
    have h2d : Tendsto (fun m => 2 * ∫ x in K, |F m x - G x|) atTop (nhds 0) := by
      have hc := h.const_mul 2
      simpa using hc
    exact squeeze_zero_norm hb h2d
  have hA : Tendsto (fun m => ((∫ x in K, |F m x - ⨍ y in K, F m y|)
      - (∫ x in K, |G x - ⨍ y in K, G y|)) + (∫ x in K, |G x - ⨍ y in K, G y|))
      atTop (nhds (0 + (∫ x in K, |G x - ⨍ y in K, G y|))) :=
    hzero.add tendsto_const_nhds
  simpa using hA


/-! ## §5.8 步骤 2：从 `C¹` 取极限到 `W^{1,n}`

本段把 `bmoAe_cube_poincare_euclid`（`C¹` 情形）沿 `Approximation.exists_contDiffOn_approx_memWkp`
给出的逼近序列取极限，得到 `W^{1,n}` 情形的方体强 Poincaré 不等式
`∫_K |u - (u)_K| ≤ L Σ_i ∫_K |g_i|`，其中 `g_i` 是 `u` 在方向 `i` 上固定选定的弱导数。
关键工具是 `L^n → L¹` 的插值（`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`，见
`bmoAe_lintegral_enorm_le_eLpNorm`）与平均的 `L¹` 连续性
（`bmoAe_tendsto_setIntegral_abs_sub_setAverage`）。 -/

/-- `u ∈ W^{1,n}(ℝⁿ)` 在方向 `i` 上固定选定的弱导数（`Classical.choose`，与 `L` 无关）。 -/
noncomputable def bmoAe_wnGrad {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn (ENNReal.ofReal n) 1 Set.univ u) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  Classical.choose (hu [i] (by simp))

theorem bmoAe_wnGrad_spec {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn (ENNReal.ofReal n) 1 Set.univ u) (i : Fin n) :
    HasWeakDerivMulti u [i] (bmoAe_wnGrad hu i) :=
  (Classical.choose_spec (hu [i] (by simp))).1

theorem bmoAe_wnGrad_memLp {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn (ENNReal.ofReal n) 1 Set.univ u) (i : Fin n) :
    MemLp (bmoAe_wnGrad hu i) (ENNReal.ofReal n) volume := by
  have h := (Classical.choose_spec (hu [i] (by simp))).2
  simpa only [bmoAe_wnGrad, Measure.restrict_univ] using h

/-- 有限和的极限。 -/
theorem bmoAe_tendsto_sum {ι : Type*} [Fintype ι] {X : ι → ℕ → ℝ} {a : ι → ℝ}
    (hX : ∀ i, Tendsto (fun m => X i m) atTop (nhds (a i))) :
    Tendsto (fun m => ∑ i, X i m) atTop (nhds (∑ i, a i)) := by
  classical
  have key : ∀ s : Finset ι, Tendsto (fun m => s.sum (fun i => X i m)) atTop (nhds (s.sum (fun i => a i))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert b s hb ih =>
        have h1 : (fun m => (insert b s).sum (fun i => X i m))
            = fun m => X b m + s.sum (fun i => X i m) := by
          funext m
          exact Finset.sum_insert hb
        rw [h1, Finset.sum_insert hb]
        exact (hX b).add ih
  simpa using key Finset.univ

/-- 若 `∫_s |F m - G| → 0`，则 `∫_s |F m| → ∫_s |G|`。 -/
theorem bmoAe_tendsto_setIntegral_abs_of_tendsto_sub [NeZero n]
    {s : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ m, IntegrableOn (F m) s volume) (hG : IntegrableOn G s volume)
    (hFG : ∀ m, IntegrableOn (fun x => F m x - G x) s volume)
    (h : Tendsto (fun m => ∫ x in s, |F m x - G x|) atTop (nhds 0)) :
    Tendsto (fun m => ∫ x in s, |F m x|) atTop (nhds (∫ x in s, |G x|)) := by
  have hmain : ∀ m, |(∫ x in s, |F m x|) - (∫ x in s, |G x|)|
      ≤ ∫ x in s, |F m x - G x| := by
    intro m
    have hint1 : IntegrableOn (fun x => |F m x|) s volume := (hF m).abs
    have hint2 : IntegrableOn (fun x => |G x|) s volume := hG.abs
    have hint3 : IntegrableOn (fun x => abs (|F m x| - |G x|)) s volume :=
      (hint1.sub hint2).abs
    calc |(∫ x in s, |F m x|) - (∫ x in s, |G x|)|
        ≤ ∫ x in s, abs (|F m x| - |G x|) := by
          rw [← integral_sub hint1 hint2]
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x => |F m x| - |G x|)
      _ ≤ ∫ x in s, |F m x - G x| :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
            (hFG m).abs
            (Filter.Eventually.of_forall fun x => abs_abs_sub_abs_le_abs_sub _ _)
  have hzero : Tendsto (fun m => (∫ x in s, |F m x|) - (∫ x in s, |G x|)) atTop (nhds 0) := by
    have hb : ∀ m, ‖(∫ x in s, |F m x|) - (∫ x in s, |G x|)‖ ≤ ∫ x in s, |F m x - G x| := by
      intro m
      rw [Real.norm_eq_abs]
      exact hmain m
    exact squeeze_zero_norm hb h
  have hA : Tendsto (fun m => ((∫ x in s, |F m x|) - (∫ x in s, |G x|)) + (∫ x in s, |G x|))
      atTop (nhds (0 + (∫ x in s, |G x|))) := hzero.add tendsto_const_nhds
  simpa using hA

/-- **步骤 2 的一般形式**：任意有限非零测度集合 `K` 上的 `W^{1,n}` 强 Poincaré。

以同一 `K` 上、常数 `C` 的 `C¹` 估计为假设（`hC1`），其余极限机器（`L^n → L¹` 插值、
均值的 `L¹` 连续性、有限和与常数倍的极限）与方体情形完全相同。取
`K = bmoAe_ecube n L`、`C = L` 即得 `bmoAe_cube_poincare_wn`；取
`K = bmoAe_tcube n c (2r)`、`C = 2r` 即得平移方体版本（步骤 3 的球估计所需）。 -/
theorem bmoAe_set_poincare_wn [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKt : volume K ≠ ⊤) (hK0 : volume K ≠ 0)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkpOn (ENNReal.ofReal n) 1 Set.univ u)
    {C : ℝ}
    (hC1 : ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 w →
      ∫ x in K, |w x - ⨍ y in K, w y| ≤ C * ∑ i : Fin n, ∫ x in K, |iterDeriv w [i] x|) :
    ∫ x in K, |u x - ⨍ y in K, u y|
      ≤ C * ∑ i : Fin n, ∫ x in K, |bmoAe_wnGrad hu i x| := by
  classical
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (n : ℝ) := bmoAe_one_le_ofReal_nat (n := n)
  have hptop : ENNReal.ofReal (n : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨uₘ, hum_smooth, hum_memLp, hum_conv⟩ :=
    exists_contDiffOn_approx_memWkp (p := ENNReal.ofReal (n : ℝ)) (k := 1) (Ω := Set.univ)
      hp1 hptop isOpen_univ hu
  have hum_cd : ∀ m, ContDiff ℝ 1 (uₘ m) := fun m =>
    (contDiffOn_univ.mp (hum_smooth m)).of_le (by simp)
  have huLp : MemLp u (ENNReal.ofReal n) volume := by
    obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
    have hgu : g = u := hg
    rw [hgu] at hgm
    simpa using hgm
  have humLp : ∀ m, MemLp (uₘ m) (ENNReal.ofReal n) volume := fun m => by
    have h := hum_memLp m [] (by simp)
    simpa using h
  have hconv_u : Tendsto (fun m => eLpNorm (fun x => uₘ m x - u x) (ENNReal.ofReal n) volume)
      atTop (nhds 0) := by
    obtain ⟨g, hg, hgt⟩ := hum_conv [] (by simp)
    have hgu : g = u := hg
    rw [hgu] at hgt
    simpa using hgt
  have hconv_i : ∀ i : Fin n, Tendsto (fun m =>
      eLpNorm (fun x => iterDeriv (uₘ m) [i] x - bmoAe_wnGrad hu i x)
        (ENNReal.ofReal n) volume) atTop (nhds 0) := by
    intro i
    obtain ⟨g, hg, hgt⟩ := hum_conv [i] (by simp)
    have hae : g =ᵐ[volume] bmoAe_wnGrad hu i :=
      HasWeakDerivMulti.ae_eq hg (bmoAe_wnGrad_spec hu i)
    have hAg : (fun m => eLpNorm (fun x => iterDeriv (uₘ m) [i] x - bmoAe_wnGrad hu i x)
        (ENNReal.ofReal n) volume)
        = fun m => eLpNorm (fun x => iterDeriv (uₘ m) [i] x - g x)
            (ENNReal.ofReal n) volume := by
      funext m
      refine eLpNorm_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    rw [hAg]
    simpa using hgt
  have hfinK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hKt⟩
  haveI := hfinK
  have hIntOn : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), MemLp f (ENNReal.ofReal n) volume →
      IntegrableOn f K volume := by
    intro f hf
    exact memLp_one_iff_integrable.mp ((MemLp.restrict K hf).mono_exponent hp1)
  have hLHS : Tendsto (fun m => ∫ x in K, |uₘ m x - ⨍ y in K, uₘ m y|) atTop
      (nhds (∫ x in K, |u x - ⨍ y in K, u y|)) :=
    bmoAe_tendsto_setIntegral_abs_sub_setAverage hKt hK0
      (fun m => hIntOn _ (humLp m)) (hIntOn u huLp)
      (fun m => (hIntOn _ (humLp m)).sub (hIntOn u huLp))
      (bmoAe_tendsto_setIntegral_abs_of_eLpNorm hKt
        (fun m => (hIntOn _ (humLp m)).sub (hIntOn u huLp)) hconv_u)
  have hRHS : ∀ i : Fin n, Tendsto (fun m => ∫ x in K, |iterDeriv (uₘ m) [i] x|) atTop
      (nhds (∫ x in K, |bmoAe_wnGrad hu i x|)) := by
    intro i
    have hwLp : MemLp (bmoAe_wnGrad hu i) (ENNReal.ofReal n) volume := bmoAe_wnGrad_memLp hu i
    have hmem : ∀ m, MemLp (iterDeriv (uₘ m) [i]) (ENNReal.ofReal n) volume := fun m => by
      have h := hum_memLp m [i] (by simp)
      simpa using h
    exact bmoAe_tendsto_setIntegral_abs_of_tendsto_sub
      (fun m => hIntOn _ (hmem m)) (hIntOn _ hwLp)
      (fun m => (hIntOn _ (hmem m)).sub (hIntOn _ hwLp))
      (bmoAe_tendsto_setIntegral_abs_of_eLpNorm hKt
        (fun m => (hIntOn _ (hmem m)).sub (hIntOn _ hwLp)) (hconv_i i))
  have hsumT : Tendsto (fun m => ∑ i : Fin n, ∫ x in K, |iterDeriv (uₘ m) [i] x|) atTop
      (nhds (∑ i : Fin n, ∫ x in K, |bmoAe_wnGrad hu i x|)) :=
    bmoAe_tendsto_sum (fun i => hRHS i)
  have hbddT : Tendsto (fun m => C * ∑ i : Fin n, ∫ x in K, |iterDeriv (uₘ m) [i] x|) atTop
      (nhds (C * ∑ i : Fin n, ∫ x in K, |bmoAe_wnGrad hu i x|)) :=
    hsumT.const_mul C
  refine le_of_tendsto_of_tendsto' hLHS hbddT (fun m => ?_)
  exact hC1 (uₘ m) (hum_cd m)

/-- **步骤 2 交付**：`W^{1,n}` 情形的方体强 Poincaré 不等式。
`K = toLp '' [0,L]^n`，`g_i = bmoAe_wnGrad hu i` 是固定选定的弱导数。 -/
theorem bmoAe_cube_poincare_wn [NeZero n] (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : MemWkpOn (ENNReal.ofReal n) 1 Set.univ u) {L : ℝ} (hL : 0 < L) :
    ∫ x in bmoAe_ecube n L, |u x - ⨍ y in bmoAe_ecube n L, u y|
      ≤ L * ∑ i : Fin n, ∫ x in bmoAe_ecube n L, |bmoAe_wnGrad hu i x| := by
  have hKt : volume (bmoAe_ecube n L) ≠ ⊤ := by
    rw [bmoAe_volume_ecube (n := n) hL.le]
    exact ENNReal.ofReal_ne_top
  have hK0 : volume (bmoAe_ecube n L) ≠ 0 := by
    rw [bmoAe_volume_ecube (n := n) hL.le]
    exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hL n)
  exact bmoAe_set_poincare_wn hKt hK0 u hu
    (fun w hw => bmoAe_cube_poincare_euclid n w L hw hL.le)


/-! ## §5.8 步骤 3：从方体到球，`W^{1,n} ↪ BMO`

本段把 `bmoAe_cube_poincare_wn`（原点方体、边长 `L`）搬到**任意位置**、边长为 `2r`
的方体上，再取包含球 `B(x,r)` 的方体，得到 `MemBMO` 所需的一致估计。要点：

* `bmoAe_set_poincare_wn`：任意有限非零测度集合 `K` 上的 `W^{1,n}` 强 Poincaré
  （步骤 2 的极限机器原样复用，`C¹` 估计作为假设传入）；
* `bmoAe_vecConst`、`bmoAe_tcube`：常值向量 `(t,…,t)` 与平移方体
  `c + (toLp '' [0,L]^n)`；
* `bmoAe_measurePreserving_addLeft`：左平移 `y ↦ c + y` 保测。Mathlib v4.36 只有
  `volume.IsAddLeftInvariant`（即 `map (c + ·) volume = volume`），没有现成的
  `MeasurePreserving` 版本，故在此显式构造；
* `bmoAe_volume_tcube`、`bmoAe_setAverage_tcube`：平移方体的体积与均值不变性
  （`MeasurePreserving.setIntegral_image_emb`）；
* `bmoAe_iterDeriv_comp_addLeft`：链式法则
  `iterDeriv (w ∘ (c + ·)) [i] y = iterDeriv w [i] (c + y)`；
* `bmoAe_cube_poincare_tcube`：平移方体上的 `C¹` 强 Poincaré；
* `bmoAe_ball_subset_tcube`：`B(x,r) ⊆ (x - r·1) + [0,2r]^n`；
* `bmoAe_ball_volume`：`|B(x,r)| = r^n ω_n`，`ω_n = √π^n/Γ(n/2+1)`。

主定理 `memBMO_of_memW1n` 的常数：取 `a = ⨍_K u`（`K` 为包含 `B(x,r)` 的边长 `2r`
方体，**不取** `⨍_B u`，因为 `MemBMO` 只要求存在某个 `a`），则
`∫_B |u - a| ≤ ∫_K |u - (u)_K| ≤ 2r Σ_i ∫_K |g_i| ≤ 2r |K|^{1-1/n} Σ_i ‖g_i‖_{L^n}`，
而 `2r |K|^{1-1/n} = 2r (2r)^{n-1} = 2^n r^n = (2^n/ω_n)|B(x,r)|`，故
`C = 2^n Σ_i ‖g_i‖_{L^n}/ω_n`，与 `r` 无关。 -/

/-- 常值向量 `(t,…,t) ∈ ℝⁿ`，用于表示平移方体的中心 `x - r·1`。 -/
noncomputable def bmoAe_vecConst (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n => t)

@[simp] theorem bmoAe_vecConst_apply (t : ℝ) (i : Fin n) : bmoAe_vecConst n t i = t := rfl

/-- 平移方体 `c + (toLp '' [0,L]^n)`（`c` 是方体的「左下角」，边长 `L`）。 -/
noncomputable def bmoAe_tcube (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (fun y => c + y) '' bmoAe_ecube n L

theorem bmoAe_measurableSet_tcube (c : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    MeasurableSet (bmoAe_tcube n c L) := by
  rw [bmoAe_tcube]
  exact (MeasurableEquiv.addLeft c).measurableEmbedding.measurableSet_image.mpr
    (bmoAe_measurableSet_ecube (n := n) L)

/-- 左平移 `y ↦ c + y` 保 `volume`（由 `volume.IsAddLeftInvariant` 与
`MeasurableEquiv.addLeft` 得到；Mathlib v4.36 没有 `measurePreserving_add_left`）。 -/
theorem bmoAe_measurePreserving_addLeft (c : EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin n) => c + y) volume volume := by
  have h : MeasurePreserving (MeasurableEquiv.addLeft c) volume volume :=
    ⟨(MeasurableEquiv.addLeft c).measurable, by
      simpa [MeasurableEquiv.coe_addLeft] using
        (MeasureTheory.Measure.IsAddLeftInvariant.map_add_left_eq_self
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) c)⟩
  simpa only [MeasurableEquiv.coe_addLeft] using h

theorem bmoAe_measurableEmbedding_addLeft (c : EuclideanSpace ℝ (Fin n)) :
    MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin n) => c + y) := by
  simpa only [MeasurableEquiv.coe_addLeft] using (MeasurableEquiv.addLeft c).measurableEmbedding

/-- 平移方体的体积不变。 -/
theorem bmoAe_volume_tcube (c : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    volume (bmoAe_tcube n c L) = volume (bmoAe_ecube n L) := by
  rw [bmoAe_tcube]
  have hmp := bmoAe_measurePreserving_addLeft (n := n) c
  have hme := bmoAe_measurableEmbedding_addLeft (n := n) c
  have h := hmp.measure_preimage_emb hme
    ((fun y : EuclideanSpace ℝ (Fin n) => c + y) '' bmoAe_ecube n L)
  have hinj : Function.Injective (fun y : EuclideanSpace ℝ (Fin n) => c + y) := by
    intro a b hab
    simpa using hab
  rw [Set.preimage_image_eq _ hinj] at h
  exact h.symm

/-- `⨍` 在左平移下的不变性。 -/
theorem bmoAe_setAverage_tcube {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (c : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    ⨍ y in bmoAe_tcube n c L, w y = ⨍ y in bmoAe_ecube n L, w (c + y) := by
  rw [setAverage_eq, setAverage_eq]
  congr 1
  · rw [measureReal_def, measureReal_def, bmoAe_volume_tcube]
  · exact MeasurePreserving.setIntegral_image_emb (bmoAe_measurePreserving_addLeft (n := n) c)
      (bmoAe_measurableEmbedding_addLeft (n := n) c) w (bmoAe_ecube n L)

/-- 平移下的链式法则：`iterDeriv (w ∘ (c + ·)) [i] y = iterDeriv w [i] (c + y)`。 -/
theorem bmoAe_iterDeriv_comp_addLeft {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 1 w)
    (c y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    iterDeriv (fun y => w (c + y)) [i] y = iterDeriv w [i] (c + y) := by
  have hw' : DifferentiableAt ℝ w (c + y) :=
    (hw.differentiable (by simp)).differentiableAt
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => c + y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y := by
    simpa using (hasFDerivAt_id (x := y) (𝕜 := ℝ)).const_add c
  have hcomp := hw'.hasFDerivAt.comp y hd
  have hfd : fderiv ℝ (fun y => w (c + y)) y = fderiv ℝ w (c + y) := by
    simpa [Function.comp_def] using hcomp.fderiv
  simp only [iterDeriv]
  rw [hfd]

/-- 平移方体上的 `C¹` 强 Poincaré：把 `bmoAe_cube_poincare_euclid` 用于
`w ∘ (c + ·)`，再用平移不变性与链式法则搬回。 -/
theorem bmoAe_cube_poincare_tcube (c : EuclideanSpace ℝ (Fin n)) :
    ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ), ContDiff ℝ 1 w → 0 ≤ L →
      ∫ x in bmoAe_tcube n c L, |w x - ⨍ y in bmoAe_tcube n c L, w y|
        ≤ L * ∑ i : Fin n, ∫ x in bmoAe_tcube n c L, |iterDeriv w [i] x| := by
  intro w L hw hL
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun y => w (c + y) with hv
  have hcd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => c + y) := by fun_prop
  have hvcd : ContDiff ℝ 1 v := hw.comp hcd
  have hP := bmoAe_cube_poincare_euclid n v L hvcd hL
  have havg : ⨍ y in bmoAe_tcube n c L, w y = ⨍ y in bmoAe_ecube n L, v y :=
    bmoAe_setAverage_tcube c L
  have hleft : ∫ x in bmoAe_tcube n c L, |w x - ⨍ y in bmoAe_tcube n c L, w y|
      = ∫ x in bmoAe_ecube n L, |v x - ⨍ y in bmoAe_ecube n L, v y| := by
    rw [havg, bmoAe_tcube]
    rw [MeasurePreserving.setIntegral_image_emb (bmoAe_measurePreserving_addLeft (n := n) c)
      (bmoAe_measurableEmbedding_addLeft (n := n) c)
      (fun y => |w y - ⨍ y_1 in bmoAe_ecube n L, v y_1|) (bmoAe_ecube n L)]
  have hsum : (∑ i : Fin n, ∫ x in bmoAe_ecube n L, |iterDeriv v [i] x|)
      = ∑ i : Fin n, ∫ x in bmoAe_tcube n c L, |iterDeriv w [i] x| := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : ∫ x in bmoAe_ecube n L, |iterDeriv v [i] x|
        = ∫ x in bmoAe_ecube n L, |iterDeriv w [i] (c + x)| := by
      refine setIntegral_congr_fun (bmoAe_measurableSet_ecube (n := n) L) (fun x _ => ?_)
      rw [hv]
      exact congrArg abs (bmoAe_iterDeriv_comp_addLeft hw c x i)
    have h2 : ∫ y in bmoAe_tcube n c L, |iterDeriv w [i] y|
        = ∫ x in bmoAe_ecube n L, |iterDeriv w [i] (c + x)| :=
      MeasurePreserving.setIntegral_image_emb (bmoAe_measurePreserving_addLeft (n := n) c)
        (bmoAe_measurableEmbedding_addLeft (n := n) c) (fun y => |iterDeriv w [i] y|)
        (bmoAe_ecube n L)
    rw [h1, ← h2]
  calc ∫ x in bmoAe_tcube n c L, |w x - ⨍ y in bmoAe_tcube n c L, w y|
      = ∫ x in bmoAe_ecube n L, |v x - ⨍ y in bmoAe_ecube n L, v y| := hleft
    _ ≤ L * ∑ i : Fin n, ∫ x in bmoAe_ecube n L, |iterDeriv v [i] x| := hP
    _ = L * ∑ i : Fin n, ∫ x in bmoAe_tcube n c L, |iterDeriv w [i] x| := by rw [hsum]

/-- 球包含于平移方体：`B(x,r) ⊆ (x - r·1) + [0,2r]^n`（逐坐标 `|y_i - x_i| < r`）。 -/
theorem bmoAe_ball_subset_tcube {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (_hr : 0 < r) :
    Metric.ball x r ⊆ bmoAe_tcube n (x - bmoAe_vecConst n r) (2 * r) := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  refine ⟨WithLp.toLp 2 (fun i => y i - x i + r), ?_, ?_⟩
  · refine ⟨fun i => y i - x i + r, ?_, rfl⟩
    rw [bmoAe_scube, Set.mem_pi]
    intro i _
    have hcoord : |y i - x i| ≤ ‖y - x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (x := y - x) i
    constructor <;>
      linarith [neg_le_abs (y i - x i), le_abs_self (y i - x i), hcoord]
  · ext i
    simp [bmoAe_vecConst]

/-- 球的体积：`|B(x,r)| = r^n ω_n`，`ω_n = √π^n / Γ(n/2+1)`
（`EuclideanSpace.volume_ball` 的 `ENNReal` 形式）。 -/
theorem bmoAe_ball_volume [NeZero n] (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ n *
      (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1))) := by
  rw [EuclideanSpace.volume_ball, Fintype.card_fin,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]

set_option maxHeartbeats 2000000 in
/-- **`W^{1,n}` 嵌入 `BMO`**（`theorem:W1n嵌入BMO`）。

**状态（2026-11-27）**：**已闭合**。原缺口只有**一条**引理，即球上
「带均值、右端只含 `Du`」的强 Poincaré 不等式；实现见 §5.8「步骤 3」。

`∫_B |u - (u)_B| ≤ C r ∫_B |Du|`（`B = B(x,r)`，常数与 `r` 无关）。

**为什么不需要 John–Nirenberg**：`MemBMO` 只要求 `∃ a, ∫⁻_B |u - a| ≤ C|B|`，取
`a = (u)_B`（实现中取 `a = (u)_K`，`K ⊇ B` 为边长 `2r` 的方体）即可。由强 Poincaré 与 Hölder
`∫_B |Du| ≤ |B|^{1-1/n} (∫_B |Du|^n)^{1/n}` 得

`∫_B |u - (u)_B| ≤ C r |B|^{1-1/n} ‖Du‖_{L^n} = (C/ω_n^{1/n}) |B| ‖Du‖_{L^n(ℝⁿ)}`，

其中用了 `r |B|^{1-1/n} = r (ω_n r^n)^{(n-1)/n} = ω_n^{(n-1)/n} r^n = |B|/ω_n^{1/n}`，
指数恰好抵消（这一步是 `W^{1,n} ↪ BMO` 的全部算术内容）。右端对一切 `r` 一致，
故 `MemBMO` 成立，**无需** `L log L`、John–Nirenberg 或 Calderón–Zygmund 分解。

**为什么已有的两条 Poincaré 都不够**：
* `poincareInequality_ball` 是**弱形式**：右端是完整 `wkpENorm`（含
  `‖u‖_{L^p(B)}`）且常数是 `2`（见该定理文档）。由此只能得
  `‖u-(u)_B‖_{L^n(B)} ≤ 2(‖u‖_{L^n(B)} + ‖Du‖_{L^n(B)})`，其中 `‖u‖_{L^n(B)}` 项
  在 `r → 0` 时不衰减，无法给出 `⨍_B|u-(u)_B| ≤ C‖Du‖_{L^n}`。
* `poincareInequality_sharp` 要求 `u ∈ W^{1,p}_0(U)`（零边界），球上减去均值的
  `u - (u)_B` 不满足。

**强形式的可行路线**（所需砖块已全部就绪）：对 `x, y ∈ B`，沿「阶梯路径」
（逐坐标从 `x` 走到 `y`）用 ACL 线段公式
`LineIntegral.lineIntegral_sub_eq_integral_of_hasWeakDeriv` 得

`|u(x) - u(y)| ≤ Σ_i ∫_{seg_i} |g_i|`（`g_i` 为沿方向 `i` 的弱导数）。

把 `|u(x)-u(y)|` 在 `B × B` 上积分，并对每个方向 `i` 作「混合坐标」换元
（第 `i` 段的坐标是 `(y_1,…,y_{i-1}, t, x_{i+1},…,x_n)`）：该换元下每点的多重度
只有 `(2r)²`（`t` 与 `y_i` 各贡献一个长度 `≤ 2r` 的区间），于是

`∫_B∫_B |u(x)-u(y)| ≤ 4r² Σ_i ∫_{B(x,2r)} |g_i|`，

再由 `|B| = ω_n r^n` 得 `⨍_B|u-(u)_B| ≤ (1/|B|)∫_B∫_B|u(x)-u(y)| ≤ C r ⨍_{B(x,2r)}Σ_i|g_i|` ✓。
**2026-11-27 路线改进（重要，比上面的 `B × B` 更省）**：`2n` 维的变量代换
（多重度 `L^{n+2}/3` 之类）完全**不必要**。改用经典的“**逐坐标取平均**”路线：取边长 `L = 2r` 的方体 `Q ⊇ B`，令

`u_k(x) := ⦀_{z ∈ Q_{>k}} u(x_1,…,x_k,z_{k+1},…,z_n) dz`（对最后 `n-k` 个坐标取平均），

则 `u_0 = (u)_Q`、`u_n = u`，且

`|u_k(x) - u_{k+1}(x)| ≤ ∫_{I_k} |∂_k u_{k+1}(x_{<k}, t)| dt`，

其中 `∂_k u_{k+1}` 是 `g_k` 在后续坐标上的平均。对 `x ∈ Q` 积分并用**迭代的一维 Fubini**（而非
`2n` 维变量代换）可得（每一步的 `L` 因子恰好抵消）

`∫_Q |u_k - u_{k+1}| ≤ L ∫_Q |g_k|`， 故 `∫_Q |u - (u)_Q| ≤ L ∫_Q |Du|`。

于是 `∫_B|u-(u)_B| ≤ 2∫_B|u-(u)_Q| ≤ 2∫_Q|u-(u)_Q| ≤ 2L∫_{B(x,2r)}|Du|`（`Q ⊆ B(x,2r)`），
再用 Hölder 得 `≤ (4/\u03c9_n^{1/n})|B|‖Du‖_{L^n}`。常数比 `B × B` 方案更小，且只需
`Fin n → ℝ` 上方体的迭代 Fubini 与 `u_k` 的可测性，不需任何变量代换定理。
尚需：（i）方体上的迭代 Fubini（`MeasureTheory.Measure.pi` 与 `lintegral_prod`）；
（ii）先对黑拉克平滑的 `u^ε`（此时可用 `lineIntegral_contDiff_sub_eq_integral`，
无需连续代表元）证明，再用 `approx_…mollify` 与 `L^1_loc` 收敛取极限；
（iii）`∑_i‖g_i‖_{L^n}` 与 `weakGradENorm`/Λ的对齐。因此仍不属于“几行装配”。

**2026-11-27 复查结论（两个已核实的技术点）**：

* **不能绕道已有的 Morrey 局部估计**。`sobolevIneq.morrey_local`
  的前提是 `(n : ℝ) < p`，在临界指数 `p = n` 处**不可用**；
  即使形式上代入 `p = n`，`γ = morreyExponent n n = 0`，得到的也只是
  “球内 a.e. 有界”，不含平均值，不能直接给出 `⼍_B|u-(u)_B|` 的界。
  因此本定理确实需要上面的**一维方向估计**，而不是
  `p > n` 的逐点 Hölder 论证。
* **`EuclideanSpace` 与乘积测度的桥梁已存在**。方体上的迭代
  Fubini 需要先把 `EuclideanSpace ℝ (Fin n)` 上的 `volume` 换成
  `Fin n → ℝ` 上的乘积测度；mathlib 已有
  `PiLp.volume_preserving_toLp (ι)`（`MeasurePreserving (@toLp 2 (ι → ℝ))`，见
  `MeasureTheory/Measure/Haar/InnerProductSpace.lean`）与 `volume_pi`、
  `volume_pi_pi`、`volume_pi_Icc`、`lintegral_prod`、`lintegral_lintegral_swap`
  可用，故此点不是真正的阻塞，但需要一层测度保持的搬运。
  真正的工作量在于：（a）定义 `u_k` 并证明其可测与 `u_k → u`；
  （b）对每个 `k` 用一维牛顿–莱布尼兹与 Fubini 得
  `∫_Q |u_k - u_{k+1}| ≤ L ∫_Q |g_k|`；（c）磨光过渡与 `weakGradENorm` 对齐。
  工作量不小。

注意：**不需要**极坐标、余面积公式或 Riesz 势的精确形式，只需 `B × B` 上的 Fubini；
这正是 `p = n`（临界指数）下 `W^{1,n} ↪ BMO` 相对容易的一面的来源。当时剩下的
工作全是簿记：`B × B` 上的 Fubini、`u` 的弱导数代表的对齐（`HasWeakDerivMulti.ae_eq`）、
以及把 `Σ_i‖g_i‖_{L^n}` 换成 `weakGradENorm`/`wkpENorm` 那一侧的对齐。

**关于 `n = 1`**：结论为真，且有更粗的初等论证
（`|u(x)-u(y)| ≤ ∫_{[x,y]}|u'| ≤ ∫_B|u'|` 直接给 `⨍_B|u-(u)_B| ≤ ‖u'‖_{L¹}`），
故本条**不宜**判为假，也不需加 `Convex`/`IsConnected` 之类的额外假设。

另注：陈述中 `hu : MemWkpOn (ofReal n) 1 univ u` 是**全空间**假设（原先 `U` 外部
不受约束的版本为假，已修正）；上式右端用 `‖Du‖_{L^n(ℝⁿ)}`，故只需 `univ` 上的
`L^n` 控制，局部化不影响结论。

**实现方式（2026-11-27）**：没有用上面的 `B × B` 变量代换，而是用**方体强 Poincaré**
（步骤 2 的 `bmoAe_set_poincare_wn` 用于平移方体 `K = (x - r·1) + [0,2r]^n ⊇ B(x,r)`）。
在 `MemBMO` 中取 `a = (u)_K`（**不是** `(u)_B`，故不出现因子 `2`），得
`∫_B|u-(u)_K| ≤ 2r Σ_i ∫_K|g_i| ≤ 2r|K|^{1-1/n} Σ_i‖g_i‖_{L^n}
= 2^n r^n Σ_i‖g_i‖ = (2^n/ω_n)|B| Σ_i‖g_i‖`，
故 `C = 2^n Σ_i‖g_i‖_{L^n}/ω_n`（`ω_n = √π^n/Γ(n/2+1)`），与 `r` 无关。`n = 1` 亦适用。 -/
theorem memBMO_of_memW1n [NeZero n] {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn (ENNReal.ofReal n) 1 Set.univ u) :
    MemBMO u := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne n))).symm⟩
  set S : ℝ := ∑ i : Fin (m + 1),
    (eLpNorm (bmoAe_wnGrad hu i) (ENNReal.ofReal ((m + 1 : ℕ) : ℝ)) volume).toReal with hS
  set ω : ℝ := Real.sqrt Real.pi ^ (m + 1) /
    Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1) with hω
  have hωpos : 0 < ω := by
    rw [hω]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
      (Real.Gamma_pos_of_pos (by positivity))
  have hSnonneg : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg (fun i _ => ENNReal.toReal_nonneg)
  refine ⟨2 ^ (m + 1) * S / ω, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (by positivity) hSnonneg) hωpos.le
  · intro x r hr s hs
    subst hs
    set c : EuclideanSpace ℝ (Fin (m + 1)) := x - bmoAe_vecConst (m + 1) r with hc
    set K : Set (EuclideanSpace ℝ (Fin (m + 1))) := bmoAe_tcube (m + 1) c (2 * r) with hK
    have hr2 : (0 : ℝ) < 2 * r := by linarith
    have hsub : Metric.ball x r ⊆ K := by
      rw [hK, hc]
      exact bmoAe_ball_subset_tcube (n := m + 1) hr
    have hvolK : volume K = ENNReal.ofReal ((2 * r) ^ (m + 1)) := by
      rw [hK, bmoAe_volume_tcube, bmoAe_volume_ecube (n := m + 1) (by linarith)]
    have hKt : volume K ≠ ⊤ := by rw [hvolK]; exact ENNReal.ofReal_ne_top
    have hK0 : volume K ≠ 0 := by
      rw [hvolK]
      exact ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr2 _)
    have huLp : MemLp u (ENNReal.ofReal ((m + 1 : ℕ) : ℝ)) volume := by
      obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
      have hgu : g = u := hg
      rw [hgu] at hgm
      simpa using hgm
    have hfinK : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hKt⟩
    haveI := hfinK
    have huIntK : IntegrableOn u K volume :=
      memLp_one_iff_integrable.mp
        ((MemLp.restrict K huLp).mono_exponent (bmoAe_one_le_ofReal_nat (n := m + 1)))
    have hIntK : IntegrableOn (fun y => u y - ⨍ z in K, u z) K volume :=
      huIntK.sub (integrableOn_const (C := ⨍ z in K, u z) hKt)
    -- 强 Poincaré（一般集合版本）
    have hP : ∫ y in K, |u y - ⨍ z in K, u z|
        ≤ (2 * r) * ∑ i : Fin (m + 1), ∫ y in K, |bmoAe_wnGrad hu i y| :=
      bmoAe_set_poincare_wn hKt hK0 u hu (C := 2 * r)
        (fun w hw => bmoAe_cube_poincare_tcube c w (2 * r) hw (by linarith))
    -- Hölder 逐项
    have hpow : ((2 * r) ^ (m + 1) : ℝ) ^ (1 - 1 / ((m + 1 : ℕ) : ℝ)) = (2 * r) ^ m := by
      rw [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ 2 * r) (m + 1)
        (1 - 1 / ((m + 1 : ℕ) : ℝ)), ← Real.rpow_natCast (2 * r) m]
      congr 1
      have hc1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hc1]
      field_simp
      ring
    have hHolder : ∀ i : Fin (m + 1), ∫ y in K, |bmoAe_wnGrad hu i y| ≤
        (eLpNorm (bmoAe_wnGrad hu i) (ENNReal.ofReal ((m + 1 : ℕ) : ℝ)) volume).toReal
          * (2 * r) ^ m := by
      intro i
      have h := bmoAe_setIntegral_abs_le_eLpNorm (n := m + 1) hKt (bmoAe_wnGrad_memLp hu i)
      rw [hvolK, ENNReal.toReal_ofReal (pow_nonneg hr2.le _), hpow] at h
      exact h
    have hsumH : ∑ i : Fin (m + 1), ∫ y in K, |bmoAe_wnGrad hu i y| ≤ S * (2 * r) ^ m := by
      rw [hS, Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => hHolder i)
    -- 常数计算
    have hboundK : ∫ y in K, |u y - ⨍ z in K, u z|
        ≤ (2 ^ (m + 1) * S / ω) * (r ^ (m + 1) * ω) := by
      refine hP.trans ?_
      have h1 : (2 * r) * ∑ i : Fin (m + 1), ∫ y in K, |bmoAe_wnGrad hu i y|
          ≤ (2 * r) * (S * (2 * r) ^ m) :=
        mul_le_mul_of_nonneg_left hsumH (by linarith)
      refine h1.trans_eq ?_
      calc (2 * r) * (S * (2 * r) ^ m) = S * ((2 * r) * (2 * r) ^ m) := by ring
        _ = S * (2 * r) ^ (m + 1) := by rw [← pow_succ']
        _ = S * (2 ^ (m + 1) * r ^ (m + 1)) := by rw [mul_pow]
        _ = (2 ^ (m + 1) * S / ω) * (r ^ (m + 1) * ω) := by
            have hωne : ω ≠ 0 := hωpos.ne'
            field_simp
    -- 球体积
    have hvolB : volume (Metric.ball x r) = ENNReal.ofReal (r ^ (m + 1) * ω) := by
      rw [bmoAe_ball_volume (n := m + 1) x hr.le]
    -- 从 `∫⁻` 过渡
    have hone : ∫⁻ y in K, ENNReal.ofReal |u y - ⨍ z in K, u z|
        = ENNReal.ofReal (∫ y in K, |u y - ⨍ z in K, u z|) := by
      have h := ofReal_integral_norm_eq_lintegral_eNorm (μ := volume.restrict K)
        (f := fun y => u y - ⨍ z in K, u z) hIntK
      simpa only [← Real.norm_eq_abs, ofReal_norm] using h.symm
    refine ⟨⨍ z in K, u z, ?_⟩
    refine (lintegral_mono_set hsub).trans ?_
    rw [hone]
    calc ENNReal.ofReal (∫ y in K, |u y - ⨍ z in K, u z|)
        ≤ ENNReal.ofReal ((2 ^ (m + 1) * S / ω) * (r ^ (m + 1) * ω)) :=
          ENNReal.ofReal_le_ofReal hboundK
      _ = ENNReal.ofReal (2 ^ (m + 1) * S / ω) * ENNReal.ofReal (r ^ (m + 1) * ω) := by
          rw [ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (2 ^ (m + 1) * S / ω) * volume (Metric.ball x r) := by rw [hvolB]

/-! ## 几乎处处可微性 -/

/-- `u` 在 `x` 处可微（`definition:ch05-可微`）。 -/
def DifferentiableAtReal (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  DifferentiableAt ℝ u x

/-! ## `L^p` 的 Lebesgue 点定理（`ae_differentiable` 的第一个分析砖块）

`bmoAe_ae_tendsto_lintegral_abs_sub_pow`：`h ∈ L^p`（`p ≥ 1`）时，对 a.e. `x`，
`(|B(x,r)|)⁻¹ ∫⁻_{B(x,r)} |h y - h x|^p → 0`（`r ↓ 0`）。

这是「`W^{1,p}`（`p > n`）函数 a.e. 可微」的标准证明中把 Morrey 的
`r^γ` 估计与梯度的 `L^p` 衰减拼起来所需的**唯一**缺失砖块：
Morrey 局部估计（`sobolevIneq.morrey_local`）给出
`|v y - v x| ≤ C r^γ ‖Dv‖_{L^p(B(x,2r))}`，而本引理给出
`‖g - g x‖_{L^p(B(x,4ρ))} = o(ρ^{n/p})`，两者相乘
`ρ^γ · ρ^{n/p} = ρ`（`γ = 1 - n/p`）即得 `o(ρ)`。

证明思路：对每个有理数 `c`，`y ↦ ‖h y - c‖^p ∈ L¹`，由 Mathlib 的一阶
Lebesgue 点定理（`VitaliFamily.ae_tendsto_lintegral_eNorm_sub_div`，取自
`IsUnifLocDoublingMeasure.vitaliFamily`，沿闭球取极限用
`tendsto_closedBall_filterAt`）得 a.e. `x` 处
`(|B(x,r)|)⁻¹ ∫⁻_{B(x,r)} |‖h y-c‖^p - ‖h x-c‖^p| → 0`；
有理数可数，取可数交。在好的 `x` 处用有理数 `c` 逼近 `h x`，
由初等不等式 `|a-b|^p ≤ 2^p(|a-c|^p + |c-b|^p)` 与
`|a-c|^p ≤ |b-c|^p + |‖a-c‖^p - ‖b-c‖^p|` 把平均振荡压到 `3·2^p·δ`，
令 `δ → 0` 即得。**不需要**极大函数、Borel–Cantelli 或 `L^p` 可积性理论。 -/

set_option maxHeartbeats 1600000

open Filter
theorem bmoAe_div_le_of_le_mul {x y a : ℝ≥0∞} (hy0 : y ≠ 0) (hyt : y ≠ ⊤) (h : x ≤ a * y) :
    x / y ≤ a := by
  rw [ENNReal.div_eq_inv_mul]
  calc y⁻¹ * x ≤ y⁻¹ * (a * y) := by gcongr
    _ = a := by rw [mul_comm a y, ← mul_assoc, ENNReal.inv_mul_cancel hy0 hyt, one_mul]

theorem bmoAe_le_mul_of_div_le {x y a : ℝ≥0∞} (hy0 : y ≠ 0) (hyt : y ≠ ⊤) (h : x / y ≤ a) :
    x ≤ a * y := by
  have h1 : x = x / y * y := by
    rw [ENNReal.div_eq_inv_mul, mul_comm y⁻¹ x, mul_assoc, ENNReal.inv_mul_cancel hy0 hyt,
      mul_one]
  rw [h1]
  exact mul_le_mul_of_nonneg_right h (bot_le : (0 : ℝ≥0∞) ≤ y)

/-- `y ↦ |h y - c|^p` 局部可积（`h ∈ L^p`，`p > 0`）。 -/
theorem bmoAe_locallyIntegrable_abs_sub_pow {p : ℝ} (hp : 0 < p)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : MemLp h (ENNReal.ofReal p) volume) (c : ℝ) :
    LocallyIntegrable (fun y => |h y - c| ^ p) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have h2 : MemLp (fun y => h y - c) (ENNReal.ofReal p) (volume.restrict K) :=
    (hh.restrict K).sub (memLp_const c)
  have h3 := h2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top
  have h4 : Integrable (fun y => |h y - c| ^ p) (volume.restrict K) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using h3
  exact h4

/-- 逐点初等估计：`|a - b|^p ≤ 2^p (|a - c|^p + |c - b|^p)`（`p > 0`）。 -/
theorem bmoAe_abs_sub_pow_le {p : ℝ} (hp : 0 < p) (a b c : ℝ) :
    |a - b| ^ p ≤ 2 ^ p * (|a - c| ^ p + |c - b| ^ p) := by
  have ha : (0:ℝ) ≤ |a - c| + |c - b| := by positivity
  have h1 : |a - b| ≤ |a - c| + |c - b| := by
    have := abs_sub_le a c b
    linarith
  have h2 : |a - b| ^ p ≤ (|a - c| + |c - b|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 hp.le
  have h3 : (|a - c| + |c - b|) ^ p ≤ (2 * max |a - c| |c - b|) ^ p := by
    apply Real.rpow_le_rpow ha _ hp.le
    have h := le_max_left |a - c| |c - b|
    have h' := le_max_right |a - c| |c - b|
    linarith
  have h4 : (2 * max |a - c| |c - b|) ^ p = 2 ^ p * (max |a - c| |c - b|) ^ p :=
    Real.mul_rpow (by norm_num) (by positivity)
  have h5 : (max |a - c| |c - b|) ^ p ≤ |a - c| ^ p + |c - b| ^ p := by
    rcases le_total |a - c| |c - b| with h | h
    · rw [max_eq_right h]
      have h6 : (0:ℝ) ≤ |a - c| ^ p := Real.rpow_nonneg (abs_nonneg _) p
      linarith
    · rw [max_eq_left h]
      have h6 : (0:ℝ) ≤ |c - b| ^ p := Real.rpow_nonneg (abs_nonneg _) p
      linarith
  calc |a - b| ^ p ≤ (|a - c| + |c - b|) ^ p := h2
    _ ≤ (2 * max |a - c| |c - b|) ^ p := h3
    _ = 2 ^ p * (max |a - c| |c - b|) ^ p := h4
    _ ≤ 2 ^ p * (|a - c| ^ p + |c - b| ^ p) := by gcongr

/-- **`L^p` 的 Lebesgue 点定理**（`𝓛¹`-平均形式）。

`h ∈ L^p`（`p ≥ 1`）时，对几乎处处的 `x`，
`(|B(x,r)|)⁻¹ ∫⁻_{B(x,r)} |h y - h x|^p → 0`（`r ↓ 0`，闭球）。

证明：对每个有理数 `c`，`y ↦ ‖h y - c‖^p ∈ L¹`，由一阶 Lebesgue 点定理
（`VitaliFamily.ae_tendsto_lintegral_eNorm_sub_div`）a.e. `x` 处
`(|B(x,r)|)⁻¹ ∫⁻_{B(x,r)} |‖h y-c‖^p - ‖h x-c‖^p| → 0`。有理数可数，取可数交。
在好的 `x` 处，取有理数 `c` 逼近 `h x`，则
`|h y - h x|^p ≤ 2^p (|h y - c|^p + |c - h x|^p)` 且
`|h y - c|^p ≤ |h x - c|^p + |‖h y-c‖^p - ‖h x-c‖^p|`，
故平均后被 `3·2^p·δ` 控制，令 `δ → 0` 即得。 -/
theorem bmoAe_ae_tendsto_lintegral_abs_sub_pow {p : ℝ} (hp : 1 ≤ p)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : MemLp h (ENNReal.ofReal p) volume) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun r : ℝ =>
          (∫⁻ y in Metric.closedBall x r, ENNReal.ofReal (|h y - h x| ^ p)) /
            volume (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 0) := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have key : ∀ c : ℚ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun r : ℝ =>
          (∫⁻ y in Metric.closedBall x r,
            ENNReal.ofReal |(‖h y - (c : ℝ)‖ ^ p) - (‖h x - (c : ℝ)‖ ^ p)|) /
            volume (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 0) := by
    intro c
    have hloc : LocallyIntegrable (fun y => ‖h y - (c : ℝ)‖ ^ p) volume :=
      bmoAe_locallyIntegrable_abs_sub_pow hp0 hh (c : ℝ)
    have h1 := (IsUnifLocDoublingMeasure.vitaliFamily
      (volume : Measure (EuclideanSpace ℝ (Fin n))) 1).ae_tendsto_lintegral_eNorm_sub_div hloc
    filter_upwards [h1] with x hx
    have h2 : Tendsto (fun r : ℝ => Metric.closedBall x r) (𝓝[>] (0 : ℝ))
        ((IsUnifLocDoublingMeasure.vitaliFamily
          (volume : Measure (EuclideanSpace ℝ (Fin n))) 1).filterAt x) := by
      apply IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt (μ := volume) (K := 1)
        (fun _ => x) (fun r => r) tendsto_id
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp only [Metric.mem_closedBall, dist_self, one_mul]
      exact hr.le
    refine (hx.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Function.comp_apply, Real.eNorm_eq_ofReal_abs]
  filter_upwards [ae_all_iff.mpr key] with x hx
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  rcases eq_or_ne a ⊤ with rfl | hatop
  · exact Eventually.of_forall fun r => le_top
  have ha0 : 0 < a.toReal := ENNReal.toReal_pos ha.ne' hatop
  have h2p : (0:ℝ) < 2 ^ p := Real.rpow_pos_of_pos (by norm_num) p
  -- 目标阈值 `d = a.toReal / (12 * 2^p)`，取 `δ = d^{1/p}`，则 `δ^p = d`
  set d : ℝ := a.toReal / (12 * 2 ^ p) with hddef
  have hdpos : 0 < d := by positivity
  set δ : ℝ := d ^ (1 / p) with hδdef
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hdpos _
  have hδp : δ ^ p = d := by
    rw [hδdef, ← Real.rpow_mul hdpos.le, show (1 / p) * p = 1 by field_simp, Real.rpow_one]
  have hde : 3 * 2 ^ p * d ≤ a.toReal := by
    have h7 : d * (12 * 2 ^ p) = a.toReal := by
      rw [hddef]
      field_simp
    nlinarith [h7, h2p]
  obtain ⟨c, hc⟩ : ∃ c : ℚ, |h x - (c : ℝ)| < δ := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show h x - δ < h x + δ by linarith)
    refine ⟨q, ?_⟩
    rw [abs_lt]
    constructor <;> linarith
  have hcx : |(c : ℝ) - h x| < δ := by rw [abs_sub_comm]; exact hc
  have hcxp : |h x - (c : ℝ)| ^ p ≤ d := by
    rw [← hδp]
    exact Real.rpow_le_rpow (abs_nonneg _) hc.le hp0.le
  have hcxp' : |(c : ℝ) - h x| ^ p ≤ d := by
    rw [abs_sub_comm]; exact hcxp
  have hev := hx c
  rw [ENNReal.tendsto_nhds_zero] at hev
  filter_upwards [hev (ENNReal.ofReal d) (ENNReal.ofReal_pos.mpr hdpos), self_mem_nhdsWithin]
    with r hr hrpos
  set s : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x r with hsdef
  have hsfin : volume s < ⊤ := isCompact_closedBall x r |>.measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hsfin⟩
  have hs0 : volume s ≠ 0 := by
    rw [hsdef]
    exact (Metric.measure_closedBall_pos volume x hrpos).ne'
  have hstop : volume s ≠ ⊤ := hsfin.ne
  -- 把 `hr` 变成积分形式
  have hrmul : (∫⁻ y in s, ENNReal.ofReal
      |(‖h y - (c : ℝ)‖ ^ p) - (‖h x - (c : ℝ)‖ ^ p)|) ≤ ENNReal.ofReal d * volume s :=
    bmoAe_le_mul_of_div_le hs0 hstop (by simpa [hsdef] using hr)
  -- 可测性（在 `volume.restrict s` 上）
  have hbase : MemLp (fun y => h y - (c : ℝ)) (ENNReal.ofReal p) (volume.restrict s) :=
    (hh.restrict s).sub (memLp_const (μ := volume.restrict s) (p := ENNReal.ofReal p) (c : ℝ))
  have hpow : MemLp (fun y => ‖h y - (c : ℝ)‖ ^ p) 1 (volume.restrict s) := by
    have h3 := hbase.norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp0.le] using h3
  have hAEM : AEMeasurable (fun y => ENNReal.ofReal (|h y - (c : ℝ)| ^ p))
      (volume.restrict s) := hpow.aemeasurable.ennreal_ofReal
  -- 逐点估计
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (|h y - h x| ^ p) ≤
        ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (|h y - (c:ℝ)| ^ p) +
          ENNReal.ofReal (|(c:ℝ) - h x| ^ p)) := by
    intro y
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (le_of_lt h2p)]
    exact ENNReal.ofReal_le_ofReal (bmoAe_abs_sub_pow_le hp0 (h y) (h x) (c:ℝ))
  have hpt2 : ∀ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (|h y - (c:ℝ)| ^ p) ≤
        ENNReal.ofReal (|h x - (c:ℝ)| ^ p) +
          ENNReal.ofReal |(‖h y - (c : ℝ)‖ ^ p) - (‖h x - (c : ℝ)‖ ^ p)| := by
    intro y
    have h1 : |h y - (c:ℝ)| ^ p ≤ |h x - (c:ℝ)| ^ p +
        |(‖h y - (c : ℝ)‖ ^ p) - (‖h x - (c : ℝ)‖ ^ p)| := by
      have h2 : |h y - (c:ℝ)| ^ p - |h x - (c:ℝ)| ^ p ≤
          |(‖h y - (c : ℝ)‖ ^ p) - (‖h x - (c : ℝ)‖ ^ p)| := le_abs_self _
      linarith
    calc ENNReal.ofReal (|h y - (c:ℝ)| ^ p)
        ≤ ENNReal.ofReal (|h x - (c:ℝ)| ^ p +
            |(‖h y - (c : ℝ)‖ ^ p) - (‖h x - (c : ℝ)‖ ^ p)|) := ENNReal.ofReal_le_ofReal h1
      _ = _ := ENNReal.ofReal_add (by positivity) (by positivity)
  -- 积分链
  have hmain2 : (∫⁻ y in s, ENNReal.ofReal (|h y - (c:ℝ)| ^ p)) ≤
      ENNReal.ofReal (|h x - (c:ℝ)| ^ p) * volume s +
        ∫⁻ y in s, ENNReal.ofReal
          |(‖h y - (c : ℝ)‖ ^ p) - (‖h x - (c : ℝ)‖ ^ p)| := by
    calc (∫⁻ y in s, ENNReal.ofReal (|h y - (c:ℝ)| ^ p))
        ≤ ∫⁻ y in s, (ENNReal.ofReal (|h x - (c:ℝ)| ^ p) +
            ENNReal.ofReal |(‖h y - (c : ℝ)‖ ^ p) - (‖h x - (c : ℝ)‖ ^ p)|) :=
          lintegral_mono hpt2
      _ = (∫⁻ y in s, ENNReal.ofReal (|h x - (c:ℝ)| ^ p)) +
            ∫⁻ y in s, ENNReal.ofReal
              |(‖h y - (c : ℝ)‖ ^ p) - (‖h x - (c : ℝ)‖ ^ p)| :=
          lintegral_add_left' (μ := volume.restrict s) aemeasurable_const
            (fun y => ENNReal.ofReal
              |(‖h y - (c : ℝ)‖ ^ p) - (‖h x - (c : ℝ)‖ ^ p)|)
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hmain3 : (∫⁻ y in s, ENNReal.ofReal (|h y - h x| ^ p)) ≤
      ENNReal.ofReal (2 ^ p) * ((ENNReal.ofReal (|h x - (c:ℝ)| ^ p) * volume s +
        ∫⁻ y in s, ENNReal.ofReal
          |(‖h y - (c : ℝ)‖ ^ p) - (‖h x - (c : ℝ)‖ ^ p)|) +
        ENNReal.ofReal (|(c:ℝ) - h x| ^ p) * volume s) := by
    calc (∫⁻ y in s, ENNReal.ofReal (|h y - h x| ^ p))
        ≤ ∫⁻ y in s, ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (|h y - (c:ℝ)| ^ p) +
            ENNReal.ofReal (|(c:ℝ) - h x| ^ p)) := lintegral_mono hpt
      _ = ENNReal.ofReal (2 ^ p) * (∫⁻ y in s, (ENNReal.ofReal (|h y - (c:ℝ)| ^ p) +
            ENNReal.ofReal (|(c:ℝ) - h x| ^ p))) :=
          lintegral_const_mul'' (μ := volume.restrict s) (ENNReal.ofReal (2 ^ p))
            (hAEM.add aemeasurable_const)
      _ = ENNReal.ofReal (2 ^ p) * ((∫⁻ y in s, ENNReal.ofReal (|h y - (c:ℝ)| ^ p)) +
            (∫⁻ y in s, ENNReal.ofReal (|(c:ℝ) - h x| ^ p))) := by
          rw [lintegral_add_left' (μ := volume.restrict s) hAEM
            (fun _ => ENNReal.ofReal (|(c:ℝ) - h x| ^ p))]
      _ ≤ _ := by
          refine mul_le_mul_right (add_le_add hmain2 ?_) (ENNReal.ofReal (2 ^ p))
          rw [lintegral_const, Measure.restrict_apply_univ]
  -- 代入数值界
  have hbound : (∫⁻ y in s, ENNReal.ofReal (|h y - h x| ^ p)) ≤
      ENNReal.ofReal (3 * 2 ^ p * d) * volume s := by
    refine hmain3.trans ?_
    have h1 : ENNReal.ofReal (|h x - (c:ℝ)| ^ p) * volume s +
        ∫⁻ y in s, ENNReal.ofReal
          |(‖h y - (c : ℝ)‖ ^ p) - (‖h x - (c : ℝ)‖ ^ p)| ≤
        ENNReal.ofReal d * volume s + ENNReal.ofReal d * volume s :=
      add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcxp) (volume s)) hrmul
    have h2 : ENNReal.ofReal (|(c:ℝ) - h x| ^ p) * volume s ≤
        ENNReal.ofReal d * volume s :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hcxp') (volume s)
    have h3 : ENNReal.ofReal (2 ^ p) * ((ENNReal.ofReal (|h x - (c:ℝ)| ^ p) * volume s +
        ∫⁻ y in s, ENNReal.ofReal
          |(‖h y - (c : ℝ)‖ ^ p) - (‖h x - (c : ℝ)‖ ^ p)|) +
        ENNReal.ofReal (|(c:ℝ) - h x| ^ p) * volume s) ≤
        ENNReal.ofReal (2 ^ p) * ((ENNReal.ofReal d * volume s + ENNReal.ofReal d * volume s) +
          ENNReal.ofReal d * volume s) :=
      mul_le_mul_right (add_le_add h1 h2) (ENNReal.ofReal (2 ^ p))
    refine h3.trans ?_
    have h4 : (ENNReal.ofReal d * volume s + ENNReal.ofReal d * volume s) +
        ENNReal.ofReal d * volume s =
        ENNReal.ofReal (3 * d) * volume s := by
      have e1 : ENNReal.ofReal d * volume s + ENNReal.ofReal d * volume s =
          (ENNReal.ofReal d + ENNReal.ofReal d) * volume s := (add_mul _ _ _).symm
      have e2 : (ENNReal.ofReal d + ENNReal.ofReal d) * volume s +
          ENNReal.ofReal d * volume s =
          ((ENNReal.ofReal d + ENNReal.ofReal d) + ENNReal.ofReal d) * volume s :=
        (add_mul _ _ _).symm
      have e3 : ENNReal.ofReal d + ENNReal.ofReal d = ENNReal.ofReal (2 * d) := by
        rw [show (2:ℝ) * d = d + d by ring, ENNReal.ofReal_add hdpos.le hdpos.le]
      have e4 : ENNReal.ofReal (2 * d) + ENNReal.ofReal d = ENNReal.ofReal (3 * d) := by
        rw [show (3:ℝ) * d = 2 * d + d by ring, ENNReal.ofReal_add (by positivity) hdpos.le]
      rw [e1, e2, e3, e4]
    have heq : ENNReal.ofReal (2 ^ p) * ((ENNReal.ofReal d * volume s + ENNReal.ofReal d * volume s) +
          ENNReal.ofReal d * volume s) = ENNReal.ofReal (3 * 2 ^ p * d) * volume s := by
      calc ENNReal.ofReal (2 ^ p) * ((ENNReal.ofReal d * volume s + ENNReal.ofReal d * volume s) +
            ENNReal.ofReal d * volume s)
          = ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (3 * d) * volume s) := by rw [h4]
        _ = ENNReal.ofReal (2 ^ p * (3 * d)) * volume s := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt h2p)]
        _ = ENNReal.ofReal (3 * 2 ^ p * d) * volume s := by
            rw [show 2 ^ p * (3 * d) = 3 * 2 ^ p * d by ring]
    rw [heq]
  -- 收尾
  refine bmoAe_div_le_of_le_mul hs0 hstop ?_
  refine hbound.trans ?_
  rw [← ENNReal.ofReal_toReal hatop]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hde) (volume s)

/-! ### 装配用的技术引理（连续函数与球上 a.e. 闭条件） -/

/-- 连续函数在开球上 a.e. 满足的闭条件在球内处处成立。

若 `f` 连续、`f ≤ K` 在 `B(x,r)` 上 a.e. 成立，则 `f ≤ K` 在整个 `B(x,r)` 上成立
（否则 `{f > K} ∩ B(x,r)` 是非空开集，含正测度的小球）。 -/
theorem bmoAe_forall_le_of_ae {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hf : Continuous f)
    (h : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), f y ≤ K) :
    ∀ y ∈ Metric.ball x r, f y ≤ K := by
  intro y hy
  by_contra hcon
  push_neg at hcon
  have hopen : IsOpen ({z : EuclideanSpace ℝ (Fin n) | K < f z} ∩ Metric.ball x r) :=
    (isOpen_lt continuous_const hf).inter Metric.isOpen_ball
  have hmem : y ∈ ({z : EuclideanSpace ℝ (Fin n) | K < f z} ∩ Metric.ball x r) :=
    ⟨hcon, hy⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen y hmem
  have hzero : volume ({z : EuclideanSpace ℝ (Fin n) | K < f z} ∩ Metric.ball x r) = 0 := by
    have h1 := h
    rw [MeasureTheory.ae_iff] at h1
    rwa [show {z : EuclideanSpace ℝ (Fin n) | ¬ f z ≤ K} = {z | K < f z} from by
      ext z; exact not_le,
      Measure.restrict_apply (isOpen_lt continuous_const hf).measurableSet] at h1
  have hpos : 0 < volume (Metric.ball y δ) := Metric.measure_ball_pos volume y hδ
  have hle : volume (Metric.ball y δ) ≤
      volume ({z : EuclideanSpace ℝ (Fin n) | K < f z} ∩ Metric.ball x r) :=
    measure_mono hsub
  rw [hzero] at hle
  exact absurd hle (not_le.mpr hpos)

/-- **几乎处处可微性**（`theorem:ch05-a.e.可微`）。

**TODO(statement fixed)：原陈述按字面为假，已改为「存在 a.e. 相等的代表元几乎处处可微」。**

反例（原陈述 `∀ᵐ x, DifferentiableAt ℝ u x` 为假，任何 `p > n` 均可）：取
`N ⊆ ℝⁿ` 为稠密 `G_δ` 零测集（例如 `N = ⋂_k ⋃_{q ∈ ℚⁿ} B(q, ε_{k,q})`，
取 `Σ_q vol B(q, ε_{k,q}) < 1/k`；由 Baire 纲定理 `N` 稠密，且 `vol N = 0`），
令 `u = 1_N`。则
* `u` 是 Borel 可测、`0 ≤ u ≤ 1`，且 `u = 0` a.e.，故 `MemLp u p volume`；
* `u` 的弱导数可取为 `g = 0`：`HasWeakDeriv u 0 i` 的分部积分恒等式只依赖 `u` 的
  a.e. 值，而 `u = 0` a.e.；`LocallyIntegrable u` 由 `|u| ≤ 1` 得；
  于是 `MemWkpOn (ofReal p) 1 univ u` 成立（对任意 `p`，当然也 `p > n`）；
* 但 `N` 稠密、`Nᶜ` 有全测度从而也稠密，故 `u` 在**每一点**都不连续；
  不连续则不可微，所以 `u` **处处**不可微。
问题出在代表元：`MemWkpOn` 只约束 a.e. 等价类，而「可微」是逐点性质。

**原证明缺口（修复后陈述为真；下列两步当时缺失，后已补齐）**

**(1) 连续代表元。** `p > n` 时 `u` 有 `v =ᵐ u` 且 `v` 连续（实为 `C^{0,1-n/p}`）。
库内没有对 `Set.univ` 可直接调用的包装：`sobolevIneq.morrey` 只覆盖 `ContDiff` 的
`u`；`sobolevIneq.w1p_bounded_estimate` 需 `HasExtension p 1 U`，而它对 `U = univ`
为**假**（`W^{1,p}(ℝⁿ)` 含非紧支撑函数，见 `SobolevInequality.lean` 末的说明）；
`sobolevIneq.general_sobolev_gt`（`k = 1` 时正好给出 `MemCkGamma 0 γ univ v`）当时仍未证明。
**可在本文件内自建的路线**：取磨光 `v_ε = mollify u`（`C^∞`）；对差
`v_ε - v_δ` 用 `sobolevIneq.morrey` 的 `supNormOn` 估计
`‖v_ε-v_δ‖_{L^∞} ≤ C(‖v_ε-v_δ‖_{L^p} + ‖∇v_ε-∇v_δ‖_{L^p})`，
而右端 `→ 0`（磨光在 `W^{1,p}` 中收敛），故 `{v_ε}` 一致收敛，极限 `v` 连续且
`v =ᵐ u`。所需砖块：`mollify` 的 `C^∞` 性、`∇(mollify u) = mollify (∇u)`
（后者本库尚未包装）、以及 `gns.supNorm_le`。

**(2) 连续代表元本身的 a.e. 可微性。** 这一步**不能**由「偏导数 a.e. 存在」推出
（偏导数处处存在也不蕴含可微；`xy/√(x²+y²)` 在原点即为例），必须用 Morrey 的
**逐点**估计。已核对的最短路线：设 `g` 是 `v` 的弱梯度代表，取 `x` 为 `g` 的
Lebesgue 点（`VitaliFamily.ae_tendsto_average_norm_sub`，a.e. `x` 成立），对
`w = v - L_x`（`L_x(y) = v(x) + g(x)·(y-x)`，其弱梯度为 `g - g(x)`）用 Morrey 得

`|v(y) - v(x) - g(x)·(y-x)| ≤ C‖g-g(x)‖_{L^p(B(x,2|y-x|))}·|y-x|^γ`，

而 Lebesgue 点给 `‖g-g(x)‖_{L^p(B(x,ρ))} = o(1)·ρ^{n/p}`，又 `γ = 1 - n/p`，故
右端 `= o(1)·ρ^{n/p+γ} = o(ρ)` ✓ ——这正是 `p > n` 时 `W^{1,p}` 函数 a.e. 可微的
标准证明。所需砖块：弱导数对「减去仿射函数」的封闭性、`MemWkpOn` 从 `univ` 到球的
局部化、以及把已证的 `sobolevIneq.morrey_local`（给出的是**固定半径** `r^γ` 的球平均
估计）提升为「`r = 1/k` 可数交 + `v` 连续 ⟹ 对一切 `y` 的 `|y-x|^γ` 估计」。

注意：仅「a.e. 等于连续函数」**不能**推出「该代表元 a.e. 可微」（上面 `1_N` 的例子
就是 a.e. 等于 `0` 但处处不可微），故必须对连续代表元本身作上述 (2) 的论证。

**2026-11-27 状态更新：上述两个缺口已补齐。**

* 缺口 (1) **已消除**：`si_morrey_global`（`SobolevInequality.lean`，
  ）直接给出 `p > n`、`u ∈ W^{1,p}(ℝⁿ)` 时的连续代表元 `v =ᵐ u`
  与逐点 Hölder 估计，无需再走「磨光 + 一致收敛」路线。
* 缺口 (2) 的**关键砖块已在本文件证明**：`bmoAe_ae_tendsto_lintegral_abs_sub_pow`
  （`L^p` 的 Lebesgue 点定理：`⨍_{B(x,r)} |g y - g x|^p → 0`），
  由此得 `‖g - g x‖_{L^p(B(x,ρ))} = o(ρ^{n/p})`。
* **当时的剩余工作（无新的解析输入，只有簿记）**：
  (a) 把 `MemWkpOn` 从 `univ` 局部化到球（`MemWkpOn.mono_set`），
      并把「a.e. 相等」搬运过去（`HasWeakDeriv.congr`）；
  (b) 减去仿射函数 `L_x(y) = v x + g(x)·(y-x)`：其弱导数为常数 `g(x)`
      （`hasWeakDeriv_of_contDiff`），故 `w = v - L_x` 的弱导数为 `G_i - G_i(x)`；
  (c) 用 `HasWeakDeriv.ae_eq` 把 `sobolevIneq.weakGradENorm p (ball) w _` 换成
      `Σ_i ‖G_i - G_i(x)‖_{L^p(ball)}`；
  (d) 对二进半径 `r_k = 2^{-k}` 逐个用 `sobolevIneq.morrey_local`，得
      「对 a.e. `y ∈ B(x,r_k)`」的 `≤ C r_k^γ ‖Dw‖`；再用 `w` 的**连续性**把
      「a.e. `y`」提升为「`B(x,r_k)` 内一切 `y`」
      （零测集的补集在开球中稠密，故可用连续延拓）；
  (e) `ρ ∈ [2^{-k-1}, 2^{-k})` 时 `r_k^γ ≤ (2ρ)^γ`、`‖Dw‖ ≤ ε(2r_k)^{n/p} ≤ ε(4ρ)^{n/p}`，
      由 `γ + n/p = 1` 得 `|v y - v x - g(x)·(y-x)| = o(ρ)`，
      即 `HasFDerivAt v (∑ i, g_i(x) • dualBasis n i) x`（`hasFDerivAt_iff_isLittleO_nhds_zero`）。

**2026-11-27 已闭合**：上述 (a)–(e) 全部实现。实际实现比原计划更短：
不需要「二进半径 + 可数交」，直接对**每个**半径 `r = ρ` 用一次 `morrey_local`
（球 `B(x,2ρ)` 单调，故 `y ∈ B(x,ρ) ⊆ B(x,2ρ)` 时可直接取 `r = 2ρ`），
再用新增的 `bmoAe_forall_le_of_ae`（连续函数 + 开球上 a.e. 的闭条件 ⟹ 处处成立）
把 a.e. 提升为逐点；梯度衰减用「平均值 × 球体积」分解
`‖f‖_{L^p(B(x,s))} = (⨍_{B(x,s)}|f|^p)^{1/p} (sⁿω_n)^{1/p}` 与
`Q(s) := (∫⁻_{B(x,s)}|f|^p)/|B(x,s)| → 0` 的夹逼得到，不需要任何极坐标或余面积公式。 -/
theorem ae_differentiable [NeZero n] {p : ℝ} (hpn : (n : ℝ) < p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn (ENNReal.ofReal p) 1 Set.univ u) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      v =ᵐ[volume] u ∧ ∀ᵐ x ∂volume, DifferentiableAtReal v x := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp1 : 1 ≤ p := le_trans hn1 hpn.le
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  -- ① p > n 时的连续代表元
  obtain ⟨C, hC, hmor⟩ := si_morrey_global (n := n) (q := p) hn hpn
  obtain ⟨v, hvu, hvcont, hvsup, hvhol⟩ := hmor u hu
  refine ⟨v, hvu, ?_⟩
  -- ② u、v 的 L^p 及弱导数代表 G
  have hu_memLp : MemLp u (ENNReal.ofReal p) volume := by
    obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
    rw [show g = u from hg, Measure.restrict_univ] at hgm
    exact hgm
  have hv_memLp : MemLp v (ENNReal.ofReal p) volume := MemLp.ae_eq hvu.symm hu_memLp
  set G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i => Classical.choose (hu [i] (by simp)) with hGdef
  have hGspec : ∀ i : Fin n, HasWeakDerivMulti u [i] (G i) := fun i =>
    (Classical.choose_spec (hu [i] (by simp))).1
  have hGmem : ∀ i : Fin n, MemLp (G i) (ENNReal.ofReal p) volume := fun i => by
    have h : MemLp (G i) (ENNReal.ofReal p) (volume.restrict Set.univ) :=
      (Classical.choose_spec (hu [i] (by simp))).2
    rwa [Measure.restrict_univ] at h
  have hGu : ∀ i : Fin n, HasWeakDeriv u (G i) i := by
    intro i
    obtain ⟨h, hh, hw⟩ := hGspec i
    rw [show h = u from hh] at hw
    exact hw
  have hGv : ∀ i : Fin n, HasWeakDeriv v (G i) i := fun i =>
    (hGu i).congr hvu.symm (Filter.EventuallyEq.refl _ _)
  -- ③ a.e. 的 Lebesgue 点
  have hgood : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ∀ i : Fin n,
      Tendsto (fun r : ℝ =>
          (∫⁻ y in Metric.closedBall x r, ENNReal.ofReal (|G i y - G i x| ^ p)) /
            volume (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 0) := by
    rw [Filter.eventually_all]
    intro i
    exact bmoAe_ae_tendsto_lintegral_abs_sub_pow hp1 (hGmem i)
  filter_upwards [hgood] with x hLP
  set γ : ℝ := sobolevIneq.morreyExponent n p with hγdef
  have hγpos : 0 < γ := sobolevIneq.morreyExponent_pos hn0 hpn
  -- ④ 线性泛函 L 与仿射函数 w = v - L_x
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin n, G i x • dualBasis n i with hLdef
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun y => v y - v x - L (y - x) with hwdef
  have hwcont : Continuous w := by
    rw [hwdef]
    exact (hvcont.sub continuous_const).sub
      (L.continuous.comp (continuous_id.sub continuous_const))
  have hwx : w x = 0 := by
    simp [hwdef]
  have hLx : ∀ i : Fin n, L (EuclideanSpace.single i 1) = G i x := by
    intro i
    rw [hLdef, sum_dualBasis_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [PiLp.single_apply, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  -- ⑤ 仿射部分的弱导数
  have hlin : ∀ i : Fin n, HasWeakDeriv (fun y : EuclideanSpace ℝ (Fin n) => L y)
      (fun _ => L (EuclideanSpace.single i 1)) i := by
    intro i
    have h1 := hasWeakDeriv_of_contDiff (L.contDiff) i
    have h2 : (fun y : EuclideanSpace ℝ (Fin n) => (fderiv ℝ (fun y => L y) y)
        (EuclideanSpace.single i 1)) = fun _ => L (EuclideanSpace.single i 1) := by
      funext y
      rw [(ContinuousLinearMap.hasFDerivAt L).fderiv]
    simpa only [h2] using h1
  have hphi : ∀ i : Fin n, HasWeakDeriv (fun y : EuclideanSpace ℝ (Fin n) => L (y - x))
      (fun _ => G i x) i := by
    intro i
    have h1 : HasWeakDeriv ((fun y : EuclideanSpace ℝ (Fin n) => L y) - fun _ => L x)
        ((fun _ => L (EuclideanSpace.single i 1)) - 0) i :=
      (hlin i).sub (hasWeakDeriv_const (L x) i)
    have h2 : ((fun y : EuclideanSpace ℝ (Fin n) => L y) - fun _ => L x)
        = fun y => L (y - x) := by
      funext y
      simp
    have h3 : ((fun _ : EuclideanSpace ℝ (Fin n) => L (EuclideanSpace.single i 1)) - 0)
        = fun _ => G i x := by
      funext y
      simp [hLx i]
    rw [h2, h3] at h1
    exact h1
  have hGw : ∀ i : Fin n, HasWeakDeriv w (fun y => G i y - G i x) i := by
    intro i
    have h1 : HasWeakDeriv (fun y : EuclideanSpace ℝ (Fin n) => v y - v x) (G i) i := by
      have h0 := (hGv i).sub (hasWeakDeriv_const (v x) i)
      exact h0.congr (Filter.Eventually.of_forall fun y => by simp)
        (Filter.Eventually.of_forall fun y => by simp)
    have h2 : HasWeakDeriv (fun y : EuclideanSpace ℝ (Fin n) => v y - v x - L (y - x))
        (fun y => G i y - G i x) i := by
      have h0 := h1.sub (hphi i)
      exact h0.congr (Filter.Eventually.of_forall fun y => by simp)
        (Filter.Eventually.of_forall fun y => by simp)
    simpa only [hwdef] using h2
  -- ⑥ w 在球上的 W^{1,p} 与梯度半范数的对齐
  have hmem_ball : ∀ r : ℝ, 0 < r → MemLp (fun y : EuclideanSpace ℝ (Fin n) => L (y - x))
      (ENNReal.ofReal p) (volume.restrict (Metric.ball x (2 * r))) := by
    intro r hr
    haveI hfin : IsFiniteMeasure (volume.restrict (Metric.ball x (2 * r))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine MemLp.of_bound (by fun_prop) (‖L‖ * (2 * r)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_eq_abs]
    calc |L (y - x)| ≤ ‖L‖ * ‖y - x‖ := L.le_opNorm (y - x)
      _ ≤ ‖L‖ * (2 * r) := by
          gcongr
          have hd : ‖y - x‖ = dist y x := by rw [dist_eq_norm]
          rw [hd]
          exact le_of_lt hy
  have hwmem : ∀ r : ℝ, 0 < r → MemWkpOn (ENNReal.ofReal p) 1 (Metric.ball x (2 * r)) w := by
    intro r hr is his
    haveI hfin : IsFiniteMeasure (volume.restrict (Metric.ball x (2 * r))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    rcases is with _ | ⟨i, is'⟩
    · refine ⟨w, rfl, ?_⟩
      have hv1 : MemLp v (ENNReal.ofReal p) (volume.restrict (Metric.ball x (2 * r))) :=
        MemLp.restrict _ hv_memLp
      have h2 : MemLp (fun y : EuclideanSpace ℝ (Fin n) => v y - v x - L (y - x))
          (ENNReal.ofReal p) (volume.restrict (Metric.ball x (2 * r))) :=
        (hv1.sub (memLp_const (v x))).sub (hmem_ball r hr)
      simpa only [hwdef] using h2
    rcases is' with _ | ⟨j, is''⟩
    · refine ⟨fun y => G i y - G i x, ⟨w, rfl, hGw i⟩, ?_⟩
      exact (MemLp.mono_measure Measure.restrict_le_self (hGmem i)).sub
        (memLp_const (G i x))
    · simp at his
  have hwbdd : ∀ (r : ℝ) (hr : 0 < r),
      sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * r)) w (hwmem r hr) ≤
        ∑ i : Fin n, eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x (2 * r))) := by
    intro r hr
    refine Finset.sum_le_sum fun i _ => ?_
    have hchoose : HasWeakDerivMulti w [i]
        (Classical.choose (hwmem r hr [i] (by simp))) :=
      (Classical.choose_spec (hwmem r hr [i] (by simp))).1
    have hch : HasWeakDeriv w (Classical.choose (hwmem r hr [i] (by simp))) i := by
      obtain ⟨h, hh, hw'⟩ := hchoose
      rw [show h = w from hh] at hw'
      exact hw'
    exact le_of_eq (eLpNorm_congr_ae (ae_restrict_of_ae (hch.ae_eq (hGw i))))
  -- ⑦ Morrey 局部估计：梯度半范数有限
  obtain ⟨Cm, hCm, hmor⟩ := sobolevIneq.morrey_local (n := n) (p := p) hn hpn
  have hMtop : ∀ (r : ℝ) (hr : 0 < r),
      sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * r)) w (hwmem r hr) ≠ ⊤ := by
    intro r hr
    have hlt : (∑ i : Fin n, eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball x (2 * r)))) < ⊤ := by
      rw [ENNReal.sum_lt_top]
      intro i _
      haveI hfin : IsFiniteMeasure (volume.restrict (Metric.ball x (2 * r))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact ((MemLp.mono_measure Measure.restrict_le_self (hGmem i)).sub
        (memLp_const (G i x))).eLpNorm_lt_top
    exact ne_top_of_le_ne_top hlt.ne (hwbdd r hr)
  -- ⑧ 连续性把 Morrey 的 a.e. 估计提升为球内逐点估计
  have hpt : ∀ (r : ℝ) (hr : 0 < r), ∀ y ∈ Metric.ball x r,
      |w y| ≤ Cm * r ^ γ *
        (sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * r)) w (hwmem r hr)).toReal := by
    intro r hr
    set M := sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * r)) w (hwmem r hr)
    have hM : M ≠ ⊤ := hMtop r hr
    have h := hmor x r hr w (hwmem r hr) hwcont.continuousAt
    have hae : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), |w y| ≤ Cm * r ^ γ * M.toReal := by
      filter_upwards [h] with y hy
      rw [hwx, sub_zero] at hy
      rw [← hγdef] at hy
      have hB : 0 ≤ Cm * r ^ γ * M.toReal :=
        mul_nonneg (mul_nonneg hCm (Real.rpow_nonneg hr.le γ)) ENNReal.toReal_nonneg
      have h2 : ENNReal.ofReal (Cm * r ^ γ * M.toReal) = ENNReal.ofReal (Cm * r ^ γ) * M := by
        rw [ENNReal.ofReal_mul (mul_nonneg hCm (Real.rpow_nonneg hr.le γ)),
          ENNReal.ofReal_toReal hM]
      rw [← h2] at hy
      exact (ENNReal.ofReal_le_ofReal_iff hB).mp hy
    exact bmoAe_forall_le_of_ae (f := fun y => |w y|) hwcont.abs hae
  -- ⑨ 梯度 `L^p` 半范数除以 `s^{n/p}` 后趋于 0
  have hdecay : ∀ i : Fin n,
      Tendsto (fun s : ℝ => (eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x s))).toReal / s ^ ((n : ℝ) / p))
        (𝓝[>] 0) (𝓝 0) := by
    intro i
    set Q : ℝ → ℝ≥0∞ := fun s => (∫⁻ y in Metric.closedBall x s,
        ENNReal.ofReal (|G i y - G i x| ^ p)) / volume (Metric.closedBall x s) with hQdef
    have hQ : Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 0) := hLP i
    have hupper : Tendsto (fun s : ℝ => 2 ^ ((n:ℝ)/p) * (gns.ballConst n) ^ (1/p) *
        (Q s).toReal ^ (1 / p)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hQ1 : Tendsto (fun s : ℝ => (Q s).toReal) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have h := (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp hQ
        simpa [Function.comp_def] using h
      have hQ2 : Tendsto (fun s : ℝ => (Q s).toReal ^ (1 / p)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have h := (Real.continuousAt_rpow_const 0 (1 / p) (Or.inr (by positivity))).tendsto.comp
          hQ1
        rw [show (0:ℝ) ^ (1 / p) = 0 from Real.zero_rpow (by positivity)] at h
        simpa [Function.comp_def] using h
      have h := hQ2.const_mul (2 ^ ((n:ℝ)/p) * (gns.ballConst n) ^ (1/p))
      simpa using h
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_Ioi] at hs
      exact div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hs.le _)
    · filter_upwards [self_mem_nhdsWithin,
        hQ.eventually (Iio_mem_nhds (by simp : (0:ℝ≥0∞) < ⊤))] with s hs hQs
      simp only [Set.mem_Ioi] at hs
      have hQtop : Q s ≠ ⊤ := hQs.ne
      have hsne : s ^ ((n:ℝ)/p) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      have hbp : 0 < s ^ n * gns.ballConst n :=
        mul_pos (pow_pos hs n) (gns.ballConst_pos n)
      have hB0 : volume (Metric.ball x s) ≠ 0 := (Metric.measure_ball_pos volume x hs).ne'
      have hBt : volume (Metric.ball x s) ≠ ⊤ := measure_ball_lt_top.ne
      have hBc0 : volume (Metric.closedBall x s) ≠ 0 :=
        (Metric.measure_closedBall_pos volume x hs).ne'
      have hBct : volume (Metric.closedBall x s) ≠ ⊤ := measure_closedBall_lt_top.ne
      have hBreal : (volume (Metric.ball x s)).toReal = s ^ n * gns.ballConst n := by
        rw [gns.volume_ball_eq hn hs.le, ENNReal.toReal_ofReal hbp.le]
      haveI hfin : IsFiniteMeasure (volume.restrict (Metric.ball x s)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hAESM : AEStronglyMeasurable (fun y => G i y - G i x)
          (volume.restrict (Metric.ball x s)) :=
        ((MemLp.mono_measure Measure.restrict_le_self (hGmem i)).sub
          (memLp_const (G i x))).aestronglyMeasurable
      have hE1 : eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x s))
          = (∫⁻ y in Metric.ball x s,
              ENNReal.ofReal (|G i y - G i x| ^ p)) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
          ENNReal.ofReal_ne_top hAESM]
        simp only [ENNReal.toReal_ofReal hp0.le]
        congr 1
        exact lintegral_congr fun y => by
          rw [Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      have hsplit : (∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p))
          = ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
              volume (Metric.ball x s)) * volume (Metric.ball x s) := by
        rw [ENNReal.div_eq_inv_mul, mul_comm (volume (Metric.ball x s))⁻¹ _, mul_assoc,
          ENNReal.inv_mul_cancel hB0 hBt, mul_one]
      have hAtoR : (∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)).toReal
          = ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
              volume (Metric.ball x s)).toReal * (s ^ n * gns.ballConst n) := by
        conv_lhs => rw [hsplit]
        rw [ENNReal.toReal_mul, hBreal]
      have hBroot : (s ^ n * gns.ballConst n) ^ (1 / p)
          = s ^ ((n:ℝ)/p) * gns.ballConst n ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) (gns.ballConst_pos n).le]
        congr 1
        rw [show s ^ n = s ^ (n:ℝ) from (Real.rpow_natCast s n).symm, ← Real.rpow_mul hs.le]
        ring
      have hEnorm : (eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x s))).toReal
          = ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
              volume (Metric.ball x s)).toReal ^ (1 / p) *
              (s ^ ((n:ℝ)/p) * gns.ballConst n ^ (1 / p)) := by
        rw [hE1, ← ENNReal.toReal_rpow, hAtoR,
          Real.mul_rpow ENNReal.toReal_nonneg hbp.le, hBroot]
      have hcmp : ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
            volume (Metric.ball x s)) ≤ ENNReal.ofReal (2 ^ n) * Q s := by
        have hAB : (∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) ≤
            (∫⁻ y in Metric.closedBall x s, ENNReal.ofReal (|G i y - G i x| ^ p)) :=
          lintegral_mono' (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl) le_rfl
        have hVc : volume (Metric.closedBall x s) ≤
            ENNReal.ofReal (2 ^ n) * volume (Metric.ball x s) := by
          have hsub : Metric.closedBall x s ⊆ Metric.ball x (2 * s) := by
            intro y hy
            rw [Metric.mem_closedBall] at hy
            rw [Metric.mem_ball]
            calc dist y x ≤ s := hy
              _ < 2 * s := by linarith
          have h2 : volume (Metric.closedBall x s) ≤ volume (Metric.ball x (2 * s)) :=
            measure_mono hsub
          rw [gns.volume_ball_eq hn (by positivity : (0:ℝ) ≤ 2 * s)] at h2
          calc volume (Metric.closedBall x s)
              ≤ ENNReal.ofReal ((2 * s) ^ n * gns.ballConst n) := h2
            _ = ENNReal.ofReal (2 ^ n * (s ^ n * gns.ballConst n)) := by
                rw [show (2 * s) ^ n * gns.ballConst n = 2 ^ n * (s ^ n * gns.ballConst n) by
                  rw [mul_pow]; ring]
            _ = ENNReal.ofReal (2 ^ n) * ENNReal.ofReal (s ^ n * gns.ballConst n) :=
                ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 ^ n)
            _ = ENNReal.ofReal (2 ^ n) * volume (Metric.ball x s) := by
                rw [gns.volume_ball_eq hn hs.le]
        have hsplitB : (∫⁻ y in Metric.closedBall x s, ENNReal.ofReal (|G i y - G i x| ^ p))
            = ((∫⁻ y in Metric.closedBall x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
                volume (Metric.closedBall x s)) * volume (Metric.closedBall x s) := by
          rw [ENNReal.div_eq_inv_mul, mul_comm (volume (Metric.closedBall x s))⁻¹ _, mul_assoc,
            ENNReal.inv_mul_cancel hBc0 hBct, mul_one]
        refine bmoAe_div_le_of_le_mul hB0 hBt ?_
        calc (∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p))
            ≤ (∫⁻ y in Metric.closedBall x s, ENNReal.ofReal (|G i y - G i x| ^ p)) := hAB
          _ = ((∫⁻ y in Metric.closedBall x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
                volume (Metric.closedBall x s)) * volume (Metric.closedBall x s) := hsplitB
          _ ≤ ((∫⁻ y in Metric.closedBall x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
                volume (Metric.closedBall x s)) *
                (ENNReal.ofReal (2 ^ n) * volume (Metric.ball x s)) := by gcongr
          _ = (ENNReal.ofReal (2 ^ n) * ((∫⁻ y in Metric.closedBall x s,
                ENNReal.ofReal (|G i y - G i x| ^ p)) / volume (Metric.closedBall x s))) *
                volume (Metric.ball x s) := by ring
      have htoReal : ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
            volume (Metric.ball x s)).toReal ≤ 2 ^ n * (Q s).toReal := by
        have hfin2 : ENNReal.ofReal (2 ^ n) * Q s ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQtop
        have h := ENNReal.toReal_mono hfin2 hcmp
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2 ^ n)] at h
      have hmain : ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
            volume (Metric.ball x s)).toReal ^ (1 / p)
          ≤ 2 ^ ((n:ℝ)/p) * (Q s).toReal ^ (1 / p) := by
        calc ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
              volume (Metric.ball x s)).toReal ^ (1 / p)
            ≤ (2 ^ n * (Q s).toReal) ^ (1 / p) :=
              Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (by positivity)
          _ = 2 ^ ((n:ℝ)/p) * (Q s).toReal ^ (1 / p) := by
              rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
              congr 1
              rw [show (2:ℝ) ^ n = 2 ^ (n:ℝ) from (Real.rpow_natCast 2 n).symm,
                ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
              ring
      rw [hEnorm, mul_div_assoc, mul_div_cancel_left₀ _ hsne]
      calc ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
            volume (Metric.ball x s)).toReal ^ (1 / p) * gns.ballConst n ^ (1 / p)
          ≤ (2 ^ ((n:ℝ)/p) * (Q s).toReal ^ (1 / p)) * gns.ballConst n ^ (1 / p) :=
            mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg (gns.ballConst_pos n).le _)
        _ = 2 ^ ((n:ℝ)/p) * gns.ballConst n ^ (1 / p) * (Q s).toReal ^ (1 / p) := by ring
  -- ⑩ 装配：`w = o(‖y - x‖)`
  set S : ℝ → ℝ := fun s => (∑ i : Fin n, (eLpNorm (fun y => G i y - G i x)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball x s))).toReal) / s ^ ((n : ℝ) / p)
    with hSdef
  have hS : Tendsto S (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => ∑ i : Fin n, (eLpNorm (fun y => G i y - G i x)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball x s))).toReal / s ^ ((n : ℝ) / p))
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have h := tendsto_finsetSum Finset.univ (fun i _ => hdecay i)
      simpa using h
    refine h1.congr' ?_
    filter_upwards with s
    rw [hSdef]
    exact (Finset.sum_div _ _ _).symm
  set η : ℝ → ℝ := fun ρ => Cm * (2 ^ ((n:ℝ)/p) * 2) * S (2 * (2 * ρ)) with hηdef
  have hS4 : Tendsto (fun ρ : ℝ => S (2 * (2 * ρ))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h2 : Tendsto (fun ρ : ℝ => 2 * (2 * ρ)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : Continuous (fun ρ : ℝ => 2 * (2 * ρ)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with ρ hρ
        simp only [Set.mem_Ioi] at hρ
        show (0:ℝ) < 2 * (2 * ρ)
        linarith
    exact hS.comp h2
  have heta : Tendsto η (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [hηdef]
    have h := hS4.const_mul (Cm * (2 ^ ((n:ℝ)/p) * 2))
    simpa using h
  -- 逐点：`|w y| ≤ η ρ · ρ`（`ρ > 0`，`y ∈ B(x,2ρ)`）
  have hbound : ∀ (ρ : ℝ), 0 < ρ → ∀ y ∈ Metric.ball x (2 * ρ), |w y| ≤ η ρ * ρ := by
    intro ρ hρ y hy
    have hr : 0 < 2 * ρ := by positivity
    have h1 := hpt (2 * ρ) hr y hy
    have hne : 2 * (2 * ρ) ≠ 0 := by positivity
    have hsumtop : (∑ i : Fin n, eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball x (2 * (2 * ρ))))) < ⊤ := by
      rw [ENNReal.sum_lt_top]
      intro i _
      haveI hfin : IsFiniteMeasure (volume.restrict (Metric.ball x (2 * (2 * ρ)))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact ((MemLp.mono_measure Measure.restrict_le_self (hGmem i)).sub
        (memLp_const (G i x))).eLpNorm_lt_top
    have hMle : (sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * (2 * ρ)))
          w (hwmem (2 * ρ) hr)).toReal ≤
        (2 * (2 * ρ)) ^ ((n:ℝ)/p) * S (2 * (2 * ρ)) := by
      have h2 : (sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * (2 * ρ)))
            w (hwmem (2 * ρ) hr)).toReal ≤
          (∑ i : Fin n, eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (2 * (2 * ρ))))).toReal :=
        ENNReal.toReal_mono hsumtop.ne (hwbdd (2 * ρ) hr)
      have h3 : (∑ i : Fin n, eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (2 * (2 * ρ))))).toReal =
          ∑ i : Fin n, (eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (2 * (2 * ρ))))).toReal := by
        exact ENNReal.toReal_sum (fun i _ => by
          haveI hfin : IsFiniteMeasure (volume.restrict (Metric.ball x (2 * (2 * ρ)))) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
          exact ((MemLp.mono_measure Measure.restrict_le_self (hGmem i)).sub
            (memLp_const (G i x))).eLpNorm_lt_top.ne)
      have h4 : (∑ i : Fin n, (eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (2 * (2 * ρ))))).toReal)
          = S (2 * (2 * ρ)) * (2 * (2 * ρ)) ^ ((n:ℝ)/p) := by
        rw [hSdef]
        field_simp
      calc (sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * (2 * ρ)))
            w (hwmem (2 * ρ) hr)).toReal
          ≤ (∑ i : Fin n, eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (2 * (2 * ρ))))).toReal := h2
        _ = (∑ i : Fin n, (eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (2 * (2 * ρ))))).toReal) := h3
        _ = S (2 * (2 * ρ)) * (2 * (2 * ρ)) ^ ((n:ℝ)/p) := h4
        _ = (2 * (2 * ρ)) ^ ((n:ℝ)/p) * S (2 * (2 * ρ)) := by ring
    have hpow : (2 * ρ) ^ γ * (2 * (2 * ρ)) ^ ((n:ℝ)/p) = (2 ^ ((n:ℝ)/p) * 2) * ρ := by
      have hγval : γ = 1 - (n:ℝ)/p := by rw [hγdef, sobolevIneq.morreyExponent]
      have hA : (2 * ρ) ^ γ = 2 ^ γ * ρ ^ γ := Real.mul_rpow (by norm_num) hρ.le
      have hB : (2 * (2 * ρ)) ^ ((n:ℝ)/p) = 2 ^ (2 * ((n:ℝ)/p)) * ρ ^ ((n:ℝ)/p) := by
        rw [show (2 * (2 * ρ)) = (2:ℝ) ^ 2 * ρ by ring,
          Real.mul_rpow (by positivity) hρ.le]
        congr 1
        rw [show (2:ℝ) ^ 2 = (2:ℝ) ^ (2:ℝ) from (Real.rpow_natCast (2:ℝ) 2).symm,
          ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      have e1 : (2:ℝ) ^ (1 - (n:ℝ)/p) * (2:ℝ) ^ (2 * ((n:ℝ)/p)) =
          (2:ℝ) ^ (1 + (n:ℝ)/p) := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1
        ring
      have e2 : ρ ^ (1 - (n:ℝ)/p) * ρ ^ ((n:ℝ)/p) = ρ := by
        rw [← Real.rpow_add hρ, show 1 - (n:ℝ)/p + (n:ℝ)/p = 1 by ring, Real.rpow_one]
      have e3 : (2:ℝ) ^ (1 + (n:ℝ)/p) = (2:ℝ) ^ ((n:ℝ)/p) * 2 := by
        rw [show 1 + (n:ℝ)/p = (n:ℝ)/p + 1 by ring,
          Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
      rw [hA, hB, hγval]
      calc (2:ℝ) ^ (1 - (n:ℝ)/p) * ρ ^ (1 - (n:ℝ)/p) *
              ((2:ℝ) ^ (2 * ((n:ℝ)/p)) * ρ ^ ((n:ℝ)/p))
          = ((2:ℝ) ^ (1 - (n:ℝ)/p) * (2:ℝ) ^ (2 * ((n:ℝ)/p))) *
              (ρ ^ (1 - (n:ℝ)/p) * ρ ^ ((n:ℝ)/p)) := by ring
        _ = (2:ℝ) ^ (1 + (n:ℝ)/p) * ρ := by rw [e1, e2]
        _ = ((2:ℝ) ^ ((n:ℝ)/p) * 2) * ρ := by rw [e3]
    calc |w y| ≤ Cm * (2 * ρ) ^ γ *
          (sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * (2 * ρ)))
            w (hwmem (2 * ρ) hr)).toReal := h1
      _ ≤ Cm * (2 * ρ) ^ γ * ((2 * (2 * ρ)) ^ ((n:ℝ)/p) * S (2 * (2 * ρ))) := by gcongr
      _ = η ρ * ρ := by
          rw [hηdef]
          calc Cm * (2 * ρ) ^ γ * ((2 * (2 * ρ)) ^ ((n:ℝ)/p) * S (2 * (2 * ρ)))
              = Cm * ((2 * ρ) ^ γ * (2 * (2 * ρ)) ^ ((n:ℝ)/p)) * S (2 * (2 * ρ)) := by ring
            _ = Cm * ((2 ^ ((n:ℝ)/p) * 2) * ρ) * S (2 * (2 * ρ)) := by rw [hpow]
            _ = Cm * (2 ^ ((n:ℝ)/p) * 2) * S (2 * (2 * ρ)) * ρ := by ring
  refine ⟨L, ?_⟩
  refine (hasFDerivAt_iff_isLittleO_nhds_zero).mpr ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hev : ∀ᶠ ρ in 𝓝[>] (0:ℝ), η ρ ≤ c := heta.eventually (Iic_mem_nhds hc)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hev
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδpos, fun y hy => ?_⟩
  have hyδ : ‖y‖ < δ := by
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact hy
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · have hρ : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hη : η ‖y‖ ≤ c :=
      hδ (by rw [Metric.mem_ball, dist_zero_right]; simpa using hyδ) hρ
    have hmem : x + y ∈ Metric.ball x (2 * ‖y‖) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith
    have h1 := hbound ‖y‖ hρ (x + y) hmem
    have hweq : w (x + y) = v (x + y) - v x - L y := by
      rw [hwdef]
      simp
    calc ‖v (x + y) - v x - L y‖ = |w (x + y)| := by rw [hweq, Real.norm_eq_abs]
      _ ≤ η ‖y‖ * ‖y‖ := h1
      _ ≤ c * ‖y‖ := by gcongr




/-- **Rademacher 定理**（`theorem:ch05-Rademacher`）。

局部 Lipschitz 函数几乎处处可微。 -/
theorem rademacher [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LipschitzOn U u) :
    ∀ᵐ x ∂(volume.restrict U), DifferentiableAtReal u x := by
  obtain ⟨C, hC, hLip⟩ := hu
  have hLip' : LipschitzOnWith (Real.toNNReal C) u U :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC]
      exact hLip x hx y hy
  filter_upwards [LipschitzOnWith.ae_differentiableWithinAt (μ := volume) hLip'
      hUo.measurableSet, ae_restrict_mem hUo.measurableSet] with x hx hxU
  exact hx.differentiableAt (hUo.mem_nhds hxU)

/-! ## Hardy 不等式 -/

/-- **Hardy 不等式**（`theorem:ch05-Hardy`）。

`u ∈ W^{1,p}(B(0,1))`、`1 ≤ p < n`、`u ≥ 0` 时
`‖u/|x|‖_{L^p} ≤ C ‖Du‖_{L^p}`。

（右端是完整 `wkpENorm`，含 `‖u‖_{L^p}` 项；否则 `u ≡ 1` 即反例。）

**证明路线**：标准路线（Evans §5.8.2）分两步，都不需要极坐标：
1. **全空间 Hardy 不等式**：对 `u ∈ C_c^∞(ℝⁿ)`（`u ≥ 0`），在散度定理中取向量场
   `x|x|^{-p}`：`div(x|x|^{-p}) = (n-p)|x|^{-p}`，得
   `(n-p)∫ u^p |x|^{-p} = -∫ ∇(u^p)·x|x|^{-p} = -p∫ u^{p-1}|x|^{-p} x·∇u`，
   再对右端用 Hölder 得 `‖u/|·|‖_{L^p} ≤ p/(n-p)‖Du‖_{L^p}`。
2. **局部化到 `B(0,1)`**：取光滑截断 `χ`（在 `B(0,\frac{1}{2})` 上为 1、支在 `B(0,1)` 内），
   `χu ∈ W^{1,p}_0(B(0,1))`（用 `HasWeakDeriv.mul_left` 与 `MemWkp0On` 的逼近序列），
   对 `χu` 用第 1 步；在 `{|x| > \frac{1}{2}}` 上 `|x|^{-p} ≤ 2^p`，故
   `‖u/|x|‖_{L^p(B)} ≤ C(‖Du‖_{L^p} + ‖u‖_{L^p})`。
**当时的缺口（已由 `HardyGeneralP.lean` 关闭）**：第 1 步的散度定理/分部积分目前只有 `C¹`
版本（`BoundaryTools.bnd_halfspace_divergence`）；对 `W^{1,p}_0` 需先用试验函数逼近
（`MemWkp0On` 的定义即给逼近序列），再对权 `|x|^{-p}`（`p < n` 时在 `B` 上可积）
用控制收敛把分部积分过极限。此外还要 `u ≥ 0 ⟹ ∇(u^p)` 与弱导数的相容性
（`u^p` 的弱导数链式法则）。

当时复核出的阻塞（均已关闭，按重要性排序）：

* **`p = 2` 的全空间情形已经闭合**，见 `Exercises.exercise12_hardy`（`n ≥ 3`、
  `MemWkpOn 2 1 univ`、右端是 `(wkpENorm 2 1 univ u)²`）。但它的路线
  （`HEqualsW.hw_memWkp0On_of_memWkpOn_univ` 给 `H = W` → 试验函数逼近 →
  `Hardy.hardySharp_contDiff_of_hasCompactSupport` → Fatou）**不能搬到本题**：
  `MemWkpOn p 1 (ball 0 1) → MemWkp0On p 1 (ball 0 1)` 在带边区域上**不成立**
  （`H ≠ W`），而本题的 `u` 只给在球上、且没有边界消失条件。
* **`u^p` 的弱链式法则不能直接用 `ScalarChain.hasWeakDeriv_comp_scalar`**：
  该引理要求 `|F'|` 在整个 `ℝ` 上**一致有界**，而 `F(t) = t^p`（`p > 1`）的
  `F'(t) = p t^{p-1}` 在 `t → +∞` 时无界。需要一个把「一致有界」换成
  「`u` 有界处局部有界 + `|F(u)|`、`|F'(u) g|` 均 `L^p`」的变体（或先截断 `u`，
  再对截断序列取极限）。
* **Hölder + Sobolev 嵌入的「廉价」路线恰在临界指数失效**：设 `q = p* = np/(n-p)`，
  则 `∫_B |u|^p|x|^{-p} ≤ ‖u‖_{p*}^p · (∫_B |x|^{-pq'})^{1/q'}` 需要
  `q' = n/p`，即 `p q' = n`，**不满足** `p q' < n`，故 `∫_B |x|^{-n} = ∞`。
  正确的收尾必须是弱型 Hölder（`|·|^{-1} ∈ L^{n,∞}`、`‖u/|·|‖_p ≲ ‖u‖_{p*}`），
  本库没有 Lorentz/弱 `L^p` 空间理论。
* 向量场 `x|x|^{-p}` 在 `x = 0` 奇异，需挖去 `{|x| < ε}` 并证球面通量 `→ 0`
  （球面通量估计本库尚无）。

**2026-11-28 复核（新增 `HardyGeneralP.lean`）**：确认「已有 `L²` 引擎推不出 `p > 2`」，
并交付两块与 `p` 无关的散度定理砖块（`HardyGeneralP.lean`）：

* `hardyP_integral_fderiv_single_eq_zero`：**全空间散度定理** `∫ ∂ᵢf = 0`（`f ∈ C_c^∞(ℝⁿ)`），
  **去掉了** `Hardy.integral_fderiv_single_eq_zero` 中的 `hδ`（「`f` 在原点附近为零」）假设，
  因而可直接用于带正则化权 `(‖x‖²+ε²)^{-p/2}` 的向量场（该权在 `0` 处不为零）。
* `hardyP_hasFDerivAt_weight`、`hardyP_weight_fderiv_apply_self`：正则化权
  `φ_ε(x) = (‖x‖²+ε²)^{-p/2}`（`ε > 0`）的导数
  `Dφ_ε(x) = (-p(‖x‖²+ε²)^{-p/2-1}) • innerSL x` 与沿径向的取值
  `Dφ_ε(x)(x) = -p‖x‖²(‖x‖²+ε²)^{-p/2-1}`；
  另有 `hardyPWeight_contDiff`、`hardyPWeight_pos`。

**为什么不能只用已有 `p = 2` 引擎（精确计算，已核实）**：把 `v = u^{p/2}` 代入
`hardySharp_contDiff_of_hasCompactSupport` 只能得到
`∫u^p|x|^{-2} ≤ (2/(n-2))²(p/2)²∫u^{p-2}|Du|²`；而在 `|x| ≤ 1`、`p ≥ 2` 时
`|x|^{-p} ≥ |x|^{-2}`（因 `|x|^{-p}/|x|^{-2} = |x|^{2-p} ≥ 1`），故该式**不能**控制目标左端的
`∫u^p|x|^{-p}`。改用带权 `w = u^{p/2}|x|^{1-p/2}`（使 `w²|x|^{-2} = u^p|x|^{-p}`）代入，得自指不等式
`A ≤ c₁A^{(p-2)/p}B^{2/p} + c₂A`（`A = ∫u^p|x|^{-p}`、`B = ∫|Du|^p`、`c₂ = 2(p-2)²/(n-2)²`），
仅在 `(p-2)² < (n-2)²/2` 时可解出 `A ≲ A+B`，**不覆盖** `2 ≤ p < n` 全域。
若 `1 ≤ p < 2`，则 `W^{1,p}_0 ⊄ H¹`（故 `u^{p/2} ∉ H¹` 一般成立），且
`∫(u/|x|)^{p-2}|Du|²`（`p-2 < 0`）所需的是**反向** Hölder，不成立。
**结论**：`1 ≤ p < n` 全域只能走 `x|x|^{-p}` 散度定理路线（下述三步）。

**当时定位的缺口（精确）（已于 2026-11-28 全部关闭）**：

1. `V_i = u^p φ_ε x_i` 的 Leibniz 法则与散度恒等式
   `∑ᵢ∂ᵢVᵢ = p u^{p-1}(x·Du)φ_ε + u^p((n-p)‖x‖² + nε²)(‖x‖²+ε²)^{-p/2-1}`；
   关键是实指数 `u^p` 的 `fderiv`（`Real.rpow` 链式法则，`u = 0` 处分情形：`p > 1` 时导数为 `0`）。
2. 由 1 与 `hardyP_integral_fderiv_single_eq_zero` 得散度恒等式
   `(n-p)∫u^p(|x|²+ε²)^{-p/2} ≤ p∫(u(|x|²+ε²)^{-\frac{1}{2}})^{p-1}|Du|`，
   再令 `ε → 0`（左端单调收敛、右端控制收敛）得 `(n-p)∫u^p|x|^{-p} ≤ p∫(u/|x|)^{p-1}|Du|`，
   最后 Hölder + Young 收尾得 `‖u/|x|‖_{L^p} ≲ ‖u‖_{W^{1,p}}`。
3. 由 `C_c^∞(B)` 过渡到 `MemWkpOn p 1 (B(0,1))`：取截断 `χ`（`χ ≡ 1` 于 `B(0,\frac{1}{2})`、
   `tsupport χ ⊆ B(0,1)`），`χu ∈ W^{1,p}_0(B)`（`Hardy.hardySharp_memWkp0On_of_hasCompactSupport`），
   再用 `MemWkp0On.exists_testFunction_approx` + Fatou；`{|x| ≥ \frac{1}{2}}` 上用 `|x|^{-p} ≤ 2^p`。

**2026-11-28 已闭合**：上述缺口全部清除，实现见 `HardyInequalityP.lean`
（主定理 `hardyP_hardyInequality`，只依赖
`propext, Classical.choice, Quot.sound`）。四步分别对应
`hardyP_eps_limit`（`ε → 0`）、`hardyP_holder_step` + `hardyP_fullspace_contDiff`
（Hölder + 除法）、`hardyP_fullspace_memWkp`（磨光 + Fatou）、
`hardyP_ball_inequality`（截断 + 局部化）。第 1 步的标量计算量最大；
第 2、3 步的路线与 `exercise12_hardy`（`p = 2`、全空间）同构。 -/
theorem hardyInequality [NeZero n] {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn (ENNReal.ofReal p) 1 (Metric.ball 0 1) u) (hpos : ∀ x, 0 ≤ u x) :
    ∃ C : ℝ, 0 ≤ C ∧
      eLpNorm (fun x => u x * ‖x‖⁻¹) (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 1)) ≤
        ENNReal.ofReal C * wkpENorm (ENNReal.ofReal p) 1 (Metric.ball 0 1) u hu := by
  exact hardyP_hardyInequality hp1 hpn hu hpos

/-! ## Fourier 变换刻画 `H^k` -/

/-! ## Fourier 变换刻画 `H^k`

`H^k` 的 Fourier 刻画需要 Fourier 变换的 Plancherel 理论。本库不重建 Fourier 分析，
而是把 Fourier 变换作为一个**参数** `𝓕` 传入，并把「`𝓕` 是 Fourier 变换」这件事
编码为它满足的条件 `IsFourierTransform 𝓕`（Plancherel 恒等式）。
这样 `H^k` 的刻画就是一个条件定理，其证明只用到 `𝓕` 的 Plancherel 性质。
-/

/-- `𝓕` 是（归一化的）Fourier 变换：满足 Plancherel 恒等式。 -/
def IsFourierTransform (𝓕 : (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ)) :
    Prop :=
  (∀ u v : EuclideanSpace ℝ (Fin n) → ℝ,
    ∫ x, 𝓕 u x * 𝓕 v x = ∫ x, u x * v x) ∧
  (∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ∀ (x : EuclideanSpace ℝ (Fin n)), 𝓕 (𝓕 u) x = u (-x))

section Fourier

variable (𝓕 : (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ))

/-! **TODO(statement fixed)：改用 Mathlib 的 `MemSobolev` 框架。**

mathlib v4.36 自带 `Mathlib/Analysis/Distribution/Sobolev.lean` 的 Bessel 位势 Sobolev 空间
（`TemperedDistribution.besselPotential`、`TemperedDistribution.MemSobolev`、
`MemSobolev.lineDerivOp`、`MemSobolev.fourierMultiplierCLM_of_bounded` 等），因此下面这个
以参数 `𝓕` 和公理化的 `IsFourierTransform` 陈述的版本应当替换为 `MemSobolev` 版本。
已在 `FourierSobolev.lean` 中严格证明的部分：

* 弱导数 ↔ 分布导数的桥接：
  `FourierSobolev.hasWeakDeriv_iff_lineDerivOp`，
  即 `HasWeakDeriv u g i ↔ ∂_{eᵢ} (u : 𝓢') = (g : 𝓢')`（`u, g ∈ L²`）；
  核心引理 `fs_integral_iff_lineDerivOp`（分部积分恒等式 ⟺ 分布导数相等）。
* 迭代分布导数 `fsIterDeriv` 与 `MemSobolev` 的相容性：
  `fs_memSobolev_iterDeriv`、`fs_memSobolev_iterDeriv_exists_lp`。
* `H^k` 的 Fourier 刻画的 **(⇐) 方向**：
  `fs_memSobolev_implies_memWkpOn`，即 `MemSobolev k 2 (u : 𝓢') → MemWkpOn 2 k univ u`。

两个方向均已在 `FourierSobolev.lean` 中证明（`fourierCharacterizationHk`）。 -/

/-! **`H^k` 的 Fourier 刻画（已迁移到 `FourierSobolev.lean`）**

原陈述以参数 `𝓕` 与公理化的 `IsFourierTransform` 为框架，无法与 mathlib 的
`TemperedDistribution.MemSobolev` 对接。现按上面的 `TODO(statement fixed)` 改用
`MemSobolev` 框架重述并证明，见 `FourierSobolev.fourierCharacterizationHk`：
`u ∈ W^{k,2}(ℝⁿ) ↔ TemperedDistribution.MemSobolev k 2 (u : 𝓢')`
（两个方向均已严格证明）。 -/


/-- **`H^k` 与多项式权**（`lemma:多项式等价`）：权函数 `(1+|ξ|²)^{k/2}` 与
`(1+|ξ|)^k` 互相控制（常数 `c = 2^{-k}`、`C = 2^{k/2}`）。 -/
theorem poly_weight_equiv {k : ℕ} (hk : 1 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
      c * (1 + ‖ξ‖) ^ k ≤ (1 + ‖ξ‖ ^ (2 : ℝ)) ^ ((k : ℝ) / 2) ∧
        (1 + ‖ξ‖ ^ (2 : ℝ)) ^ ((k : ℝ) / 2) ≤ C * (1 + ‖ξ‖) ^ k := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  have hpow_eq : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ ((k : ℝ) / 2) = x ^ k := by
    intro x hx
    have h2 : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_two x
    rw [← h2, ← Real.rpow_mul hx (2 : ℝ) ((k : ℝ) / 2), ← Real.rpow_natCast x k]
    congr 1
    ring
  refine ⟨(1 / 2 : ℝ) ^ k, 2 ^ ((k : ℝ) / 2), by positivity,
    Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  intro ξ
  have ht : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have hbase2 : (1 + ‖ξ‖ ^ (2 : ℝ)) = 1 + ‖ξ‖ ^ 2 := by rw [Real.rpow_two]
  constructor
  · -- 下界：`2^{-k}(1+t)^k ≤ (1+t²)^{k/2}`
    have hb : (0 : ℝ) ≤ (1 + ‖ξ‖) / 2 := by linarith
    have hq : ((1 + ‖ξ‖) / 2) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
      nlinarith [sq_nonneg ‖ξ‖, sq_nonneg (1 - ‖ξ‖)]
    have hhalf : (1 / 2 : ℝ) * (1 + ‖ξ‖) = (1 + ‖ξ‖) / 2 := by ring
    rw [hbase2, ← mul_pow, hhalf, ← hpow_eq ((1 + ‖ξ‖) / 2) hb]
    exact Real.rpow_le_rpow (by positivity) hq hk0
  · -- 上界：`(1+t²)^{k/2} ≤ 2^{k/2}(1+t)^k`
    have hb : (0 : ℝ) ≤ 1 + ‖ξ‖ := by linarith
    have hq : 1 + ‖ξ‖ ^ 2 ≤ 2 * (1 + ‖ξ‖) ^ 2 := by
      nlinarith [sq_nonneg ‖ξ‖, sq_nonneg (1 + ‖ξ‖)]
    rw [hbase2]
    calc (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2)
        ≤ (2 * (1 + ‖ξ‖) ^ 2) ^ ((k : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hq hk0
      _ = 2 ^ ((k : ℝ) / 2) * ((1 + ‖ξ‖) ^ 2) ^ ((k : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = 2 ^ ((k : ℝ) / 2) * (1 + ‖ξ‖) ^ k := by rw [hpow_eq _ hb]

/-- **`H^s(ℝⁿ)`**（`definition:ch05-Hs`）：`s ∈ ℝ`，
`u ∈ H^s` 当且仅当 `(1+|ξ|²)^{s/2} 𝓕u ∈ L²`。 -/
def MemHs [NeZero n] (s : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp (fun ξ => (1 + ‖ξ‖ ^ (2 : ℝ)) ^ (s / 2) * 𝓕 u ξ) 2 volume

/-- **`H^s` 对指数单调**（`s' ≤ s` 时 `H^s ⊆ H^{s'}`；即原陈述「`H^k ⊆ H^s`，`s ≤ k`」）。（`s' ≤ s` 时 `H^s ⊆ H^{s'}`）。

证明只是一点逐点估计：因为 `1 + ‖ξ‖² ≥ 1`，权函数
`w_s(ξ) = (1+‖ξ‖²)^{s/2}` 关于 `s` 单调不减，故 `‖w_{s'} ξ · 𝓕u ξ‖ ≤ ‖w_s ξ · 𝓕u ξ‖`；
`𝓕u` 本身的可测性由 `h` 中「`w_s · 𝓕u ∈ L²`」与 `w_s` 处处非零（`w_s⁻¹` 可测）反解得到。 -/
theorem MemHs.mono [NeZero n] {s s' : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hss' : s' ≤ s) (h : MemHs 𝓕 s u) : MemHs 𝓕 s' u := by
  unfold MemHs at *
  set W : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ => (1 + ‖ξ‖ ^ (2 : ℝ)) ^ (s / 2) with hW
  set W' : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ => (1 + ‖ξ‖ ^ (2 : ℝ)) ^ (s' / 2) with hW'
  have hbase_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) => 1 + ‖ξ‖ ^ (2 : ℝ)) :=
    continuous_const.add (continuous_norm.rpow_const (fun _ => Or.inr (by norm_num)))
  have hWmeas : Measurable W :=
    (hbase_cont.rpow_const (fun ξ => Or.inl (by positivity))).measurable
  have hW'meas : Measurable W' :=
    (hbase_cont.rpow_const (fun ξ => Or.inl (by positivity))).measurable
  have hWpos : ∀ ξ, 0 < W ξ := fun ξ =>
    Real.rpow_pos_of_pos (by positivity : (0:ℝ) < 1 + ‖ξ‖ ^ (2 : ℝ)) _
  have h' : MemLp (fun ξ => W ξ * 𝓕 u ξ) 2 volume := by simpa only [hW] using h
  have hFu : AEStronglyMeasurable (fun ξ => 𝓕 u ξ) volume := by
    have h1 : AEStronglyMeasurable (fun ξ => (W ξ)⁻¹ * (W ξ * 𝓕 u ξ)) volume :=
      (hWmeas.inv.aestronglyMeasurable).mul h'.aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards with ξ
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (hWpos ξ)), one_mul]
  have hgoal : MemLp (fun ξ => W' ξ * 𝓕 u ξ) 2 volume := by
    refine h'.of_le ((hW'meas.aestronglyMeasurable).mul hFu) ?_
    filter_upwards with ξ
    rw [norm_mul, norm_mul]
    have hbase : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ (2 : ℝ) := by
      have : (0:ℝ) ≤ ‖ξ‖ ^ (2 : ℝ) := by positivity
      linarith
    have hexp : s' / 2 ≤ s / 2 := by linarith
    have hle : W' ξ ≤ W ξ := Real.rpow_le_rpow_of_exponent_le hbase hexp
    have hW'nn : 0 ≤ W' ξ := (Real.rpow_pos_of_pos (by positivity) _).le
    have hWnn : 0 ≤ W ξ := (hWpos ξ).le
    have hW'abs : ‖W' ξ‖ = W' ξ := by rw [Real.norm_eq_abs, abs_of_nonneg hW'nn]
    have hWabs : ‖W ξ‖ = W ξ := by rw [Real.norm_eq_abs, abs_of_nonneg hWnn]
    rw [hW'abs, hWabs]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  simpa only [hW'] using hgoal

end Fourier

end LeanProject.PDE
