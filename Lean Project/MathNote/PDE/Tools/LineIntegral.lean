import Mathlib
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.Trace.BoundaryTools
import MathNote.PDE.WeakDeriv.Product
import MathNote.PDE.WeakDeriv.Uniqueness

/-!
# 一维积分基础：坐标切片、微积分基本定理与线段公式

对应 LaTeX：`Chapter-05/section-05.tex`（Sobolev 不等式）、`Chapter-05/section-06.tex`（GNS）。

Sobolev 不等式（GNS、迹定理、Morrey）的全部证明都归结为**一维**的事实：函数沿一条
平行于坐标轴的直线做微积分基本定理。本文件把这些一维砖块单独抽出来：

* `sliceAt i x`：沿第 `i` 个坐标方向过点 `x` 的直线（仿射映射 `t ↦ x + (t - xᵢ)eᵢ`）；
* 一维微积分基本定理，绝对连续版本（`lineIntegral_integral_deriv_eq_sub`）；
* 光滑函数沿直线的线段公式（`lineIntegral_contDiff_sub_eq_integral`）；
* 紧支撑函数在直线远处的取零性（`lineIntegral_exists_sliceAt_eq_zero`）；
* 由线段公式导出的点值估计 `lineIntegral_abs_le_lintegral`——这正是 GNS 证明中
  `|u(x)| ≤ ∫ |Dᵢu|` 那一步；
* **弱导数沿 a.e. 直线的切片恒等式** `lineIntegral_ae_slice_hasWeakDeriv`（**已证明**）：
  对 a.e. `x` 与**一切** `ψ ∈ C_c^∞` 有 `∫ u(sliceAt i x t) ψ'(t) = -∫ g(sliceAt i x t) ψ(t)`；
  其证明所需的可数 `C¹` 稠密试验函数族在第 6' 节构造：
  `polyAnti`（多项式原函数）、`cutAt`/`testFamily`（`ContDiffBump` 截断族）、
  `exists_rat_poly_near`（有理系数逼近）、`exists_testFamily_near`（`C¹` 稠密性）、
  `abs_integral_mul_le`（加权积分界）、`ae_slice_eq_of_ae_eq`（切片传递）；
* Sobolev 线段公式（连续代表元 + 弱导数）`lineIntegral_sub_eq_integral_of_hasWeakDeriv`
  （**已证明**，见第 9 节；docstring 的缺口 (a)–(d) 全部补齐。关键砖块：
  `exists_contDiff_deriv_eq_of_integral_eq_zero`（零积分试验函数的原函数）、
  `ae_eq_const_of_forall_integral_mul_deriv_eq_zero`（一维变分引理）、
  `eq_const_of_ae_eq_const`（连续 + a.e. 常数 ⟹ 常数）、
  `ae_of_ae_bndParam`（`bndParam` 方向到 `x` 方向的 a.e. 搬运））。

## 记号约定

底空间固定为 `EuclideanSpace ℝ (Fin n)`，第 `i` 个方向向量是
`EuclideanSpace.single i 1`，它是单位向量（`‖single i 1‖ = 1`）。

沿直线 `sliceAt i x` 的导数用 `deriv`（一维）或 `(fderiv ℝ u y) (single i 1)`（高维）。

## 关于「点值 vs 几乎处处」

弱导数只决定函数**几乎处处**的取值，因此「u 沿某条直线的线段公式」对任意代表元
**不成立**（可以在零测集上改动 u 而不改变弱导数）。本文件中：

* 对 `C¹` 函数（`ContDiff ℝ 1 u`）线段公式对**一切** `x, a, b` 成立，
  见 `lineIntegral_contDiff_sub_eq_integral`；
* 对弱导数情形，正确的陈述必须带「几乎处处」或「绝对连续」假设，
  见 `lineIntegral_sub_eq_integral_of_hasDerivAt_ae` 与
  `lineIntegral_ae_slice_hasWeakDeriv`（**已证明**，见第 6'、8 节）。
-/

open MeasureTheory
open Set
open scoped Topology ENNReal Convolution

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 坐标切片 `sliceAt` -/

/-- 沿第 `i` 个坐标方向过点 `x` 的直线（参数化）。

`sliceAt i x t = x + (t - x i) • eᵢ`，其中 `eᵢ = EuclideanSpace.single i 1`。
它满足 `sliceAt i x (x i) = x`，且第 `i` 个坐标为 `t`、其余坐标与 `x` 相同。 -/
noncomputable def sliceAt (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ → EuclideanSpace ℝ (Fin n) :=
  fun t => x + (t - x i) • EuclideanSpace.single i 1

/-- `sliceAt` 的展开式（定义性等式）。 -/
theorem sliceAt_apply (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    sliceAt i x t = x + (t - x i) • EuclideanSpace.single i 1 := rfl

/-- 直线过点 `x`：参数取 `x i` 时回到 `x`。 -/
@[simp] theorem sliceAt_self (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    sliceAt i x (x i) = x := by
  simp [sliceAt]

/-- 直线上点的第 `i` 个坐标就是参数 `t`。 -/
@[simp] theorem sliceAt_coord (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (sliceAt i x t) i = t := by
  simp [sliceAt]

/-- 直线上点的其余坐标与 `x` 相同。 -/
theorem sliceAt_coord_of_ne {i j : Fin n} (h : j ≠ i) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (sliceAt i x t) j = x j := by
  simp [sliceAt, h]

/-- `sliceAt` 的连续性（关于参数 `t`）。 -/
theorem continuous_sliceAt (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (sliceAt i x) := by
  unfold sliceAt
  fun_prop

/-- `sliceAt` 的可测性。 -/
theorem measurable_sliceAt (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (sliceAt i x) :=
  (continuous_sliceAt i x).measurable

/-- `sliceAt` 作为 `ℝ → EuclideanSpace ℝ (Fin n)` 的导数是常向量 `eᵢ`。 -/
theorem hasDerivAt_sliceAt (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (sliceAt i x) (EuclideanSpace.single i 1) t := by
  unfold sliceAt
  have h : HasDerivAt (fun s : ℝ => x + (s - x i) • EuclideanSpace.single i 1)
      ((1 : ℝ) • EuclideanSpace.single i 1) t :=
    (hasDerivAt_id t).sub_const (x i) |>.smul_const _
      |>.const_add x
  simpa using h

/-- 不同的参数给出不同的点：`sliceAt i x` 是单射。 -/
theorem sliceAt_injective (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    Function.Injective (sliceAt i x) := by
  intro s t h
  have h' := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y i) h
  simpa using h'

/-- 沿同一条直线的两次切片可以合并：`sliceAt i (sliceAt i x t) s = sliceAt i x s`。 -/
theorem sliceAt_sliceAt (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    sliceAt i (sliceAt i x t) s = sliceAt i x s := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · rw [sliceAt_coord_of_ne hj, sliceAt_coord_of_ne hj, sliceAt_coord_of_ne hj]

/-- 直线上的点到基点 `x` 的距离恰好是参数的差：`dist (sliceAt i x t) x = |t - xᵢ|`。

这条引理把「直线上的远处」翻译成「参数远离 `x i`」，是紧支撑论证的关键。 -/
theorem dist_sliceAt (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    dist (sliceAt i x t) x = |t - x i| := by
  rw [dist_eq_norm]
  have hsub : sliceAt i x t - x = (t - x i) • EuclideanSpace.single i 1 := by
    rw [sliceAt_apply]
    abel
  rw [hsub, norm_smul]
  simp [Real.norm_eq_abs]

/-- 直线上的点到原点的距离下界（用于支撑集论证）。 -/
theorem norm_sliceAt_ge (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖sliceAt i x t‖ ≥ |t - x i| - ‖x‖ := by
  have h2 : |t - x i| ≤ ‖sliceAt i x t‖ + ‖x‖ := by
    calc |t - x i| = dist (sliceAt i x t) x := (dist_sliceAt i x t).symm
      _ ≤ dist (sliceAt i x t) 0 + dist 0 x := dist_triangle _ _ _
      _ = ‖sliceAt i x t‖ + ‖x‖ := by simp
  linarith

/-! ## 2. 一维微积分基本定理

Mathlib 已有一维 FTC 的两个层次：
* `intervalIntegral.integral_eq_sub_of_hasDerivAt`：导数处处存在且可积；
* `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`：`f` 绝对连续（更弱，
  只要求 `f'` 几乎处处存在且可积）。

下面把它们包装成本文件的命名，并给出 `L¹` 估计形式。 -/

/-- **一维微积分基本定理**（`HasDerivAt` 形式）。

若 `f` 在 `[a,b]` 上每点可导且导数由 `f'` 给出，且 `f'` 在 `[a,b]` 上可积，
则 `∫_a^b f' = f b - f a`。 -/
theorem lineIntegral_integral_eq_sub_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ t in a..b, f' t = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- **一维微积分基本定理**（绝对连续形式）。

这正是 Sobolev 语境下需要的版本：弱导数只给出「几乎处处等于某个可积函数」，
而绝对连续恰好是「弱导数可积」的一维等价刻画。 -/
theorem lineIntegral_integral_deriv_eq_sub {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∫ t in a..b, deriv f t = f b - f a :=
  hf.integral_deriv_eq_sub

/-- 绝对连续函数的增量被导数的 `L¹` 范数控制（GNS 中反复使用的估计）。 -/
theorem lineIntegral_abs_sub_le_integral_abs_deriv {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b) :
    |f b - f a| ≤ ∫ t in a..b, |deriv f t| := by
  rw [← hf.integral_deriv_eq_sub]
  exact intervalIntegral.abs_integral_le_integral_abs hab

/-- **「绝对连续 + 导数由 `G` 给出」形式的线段公式**。

若 `F` 在 `[a,b]` 上绝对连续，且 `F' = G` 几乎处处成立，则 `F b - F a = ∫_a^b G`。
这是把（弱）导数信息转成积分等式的标准桥梁：绝对连续性处理「几乎处处」的歧义，
因为绝对连续函数由它的导数几乎处处决定。 -/
theorem lineIntegral_sub_eq_integral_of_hasDerivAt_ae {F G : ℝ → ℝ} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hG : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIcc a b → HasDerivAt F (G t) t) :
    F b - F a = ∫ t in a..b, G t := by
  rw [← hF.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hG] with t ht hmem
  exact (ht (uIoc_subset_uIcc hmem)).deriv

/-! ## 3. 光滑函数沿直线的线段公式

这一段是线段公式的**无歧义**版本：`u` 是 `C¹` 函数时，沿直线的微积分基本定理
不需要任何假设（不需要紧支撑、不需要可积性，因为导数在紧区间上连续故可积）。
`C_c¹` 情形的线段公式就是 Evans 在 GNS 证明 Step 1 中使用的形式。 -/

/-- **光滑函数沿直线的线段公式**。

若 `u : EuclideanSpace ℝ (Fin n) → ℝ` 是 `C¹` 的，则对任意基点 `x`、任意方向 `i`
与任意 `a b : ℝ`，

`u (sliceAt i x b) - u (sliceAt i x a) = ∫_a^b (D u)(sliceAt i x t) · eᵢ dt`。

这是 Sobolev 线段公式的原型：对 `u ∈ C¹`，方向导数沿直线的积分就是函数值的增量。 -/
theorem lineIntegral_contDiff_sub_eq_integral {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    u (sliceAt i x b) - u (sliceAt i x a)
      = ∫ t in a..b, (fderiv ℝ u (sliceAt i x t)) (EuclideanSpace.single i 1) := by
  -- 一元函数 `t ↦ u (sliceAt i x t)` 的导数由链式法则给出。
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => u (sliceAt i x s))
      ((fderiv ℝ u (sliceAt i x t)) (EuclideanSpace.single i 1)) t := by
    intro t
    have h1 : HasDerivAt (sliceAt i x) (EuclideanSpace.single i 1) t :=
      hasDerivAt_sliceAt i x t
    have h2 : HasFDerivAt u (fderiv ℝ u (sliceAt i x t)) (sliceAt i x t) :=
      (hu.differentiable (by decide)).differentiableAt.hasFDerivAt
    exact h2.comp_hasDerivAt t h1
  -- 方向导数沿直线连续，故在紧区间上可积。
  have hcont : Continuous fun t : ℝ =>
      (fderiv ℝ u (sliceAt i x t)) (EuclideanSpace.single i 1) :=
    ((hu.continuous_fderiv (by simp)).comp (continuous_sliceAt i x)).clm_apply continuous_const
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hcont.intervalIntegrable a b)).symm

/-! ## 4. 紧支撑函数沿直线的远处取零

若 `u` 紧支撑，则沿任意直线，参数离开 `x i` 足够远之后 `u` 取零。这是把
`(-∞, +∞)` 上的积分截断到有限区间的依据。 -/

/-- 紧支撑函数沿直线的远处取零。

存在 `R ≥ 0`，使得当 `R < |t - x i|` 时 `u (sliceAt i x t) = 0`。 -/
theorem lineIntegral_exists_sliceAt_eq_zero {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HasCompactSupport u) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, R < |t - x i| → u (sliceAt i x t) = 0 := by
  -- 紧支撑的集合有界：存在 `r` 使 `tsupport u ⊆ closedBall 0 r`。
  obtain ⟨r, hr⟩ := hu.exists_bound_of_continuousOn (continuous_norm.continuousOn)
  refine ⟨|r| + ‖x‖, by positivity, fun t ht => ?_⟩
  have hnot : sliceAt i x t ∉ tsupport u := by
    intro hmem
    have hb : ‖sliceAt i x t‖ ≤ r := by simpa using hr _ hmem
    have hge : |t - x i| - ‖x‖ ≤ ‖sliceAt i x t‖ := norm_sliceAt_ge i x t
    have hle : r ≤ |r| := le_abs_self r
    linarith
  have hnot' : sliceAt i x t ∉ Function.support u :=
    fun h => hnot (subset_closure h)
  simpa [Function.mem_support] using hnot'

/-- 紧支撑函数沿直线的远处取零（`Icc` 形式：区间之外恒为零）。 -/
theorem lineIntegral_eq_zero_of_notMem_Icc {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HasCompactSupport u) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, t ∉ Set.Icc (x i - R) (x i + R) → u (sliceAt i x t) = 0 := by
  obtain ⟨R, hR0, hR⟩ := lineIntegral_exists_sliceAt_eq_zero hu i x
  refine ⟨R, hR0, fun t ht => hR t ?_⟩
  simp only [Set.mem_Icc, not_and_or, not_le] at ht
  rcases ht with h | h
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

/-! ## 5. 线段公式的推论：点值估计（GNS 用）

GNS 证明的第一步是：若 `u` 紧支撑且沿第 `i` 条直线的线段公式成立，则

`|u x| ≤ ∫ |Dᵢu|`（沿该直线）

本段先证明**带「端点取零」假设**的纯实值版本（无需紧支撑），
再结合第 4 段给出 `lintegral` 形式的整条直线估计。 -/

/-- **线段公式 + 端点取零 ⟹ 点值估计**（实值、有限区间形式）。

若沿第 `i` 条直线（基点 `x`）的线段公式成立，且 `u` 在参数 `a ≤ x i` 处取零，
则 `|u x|` 被 `|g|` 在 `[a, x i]` 上的积分控制。 -/
theorem lineIntegral_abs_le_integral_abs {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)}
    (hline : ∀ a b : ℝ,
      u (sliceAt i x b) - u (sliceAt i x a) = ∫ t in a..b, g (sliceAt i x t))
    {a : ℝ} (hax : a ≤ x i) (ha : u (sliceAt i x a) = 0) :
    |u x| ≤ ∫ t in a..(x i), |g (sliceAt i x t)| := by
  have h := hline a (x i)
  rw [sliceAt_self, ha, sub_zero] at h
  rw [h]
  exact intervalIntegral.abs_integral_le_integral_abs hax

/-- 非负实函数的区间积分被 `lintegral` 控制（无需可积性）。

这是把实值估计转成 `ℝ≥0∞` 估计的技术引理：可积时用
`ofReal_integral_eq_lintegral_ofReal`，不可积时左边为 `0`。 -/
theorem lineIntegral_ofReal_integral_le_lintegral_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : 0 ≤ᵐ[μ] f) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases h : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal h hf]
  · rw [integral_undef h, ENNReal.ofReal_zero]
    positivity

/-- `lineIntegral_ofReal_integral_le_lintegral_of_nonneg` 的区间版本。 -/
theorem lineIntegral_ofReal_integral_le_lintegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : 0 ≤ᵐ[(volume : Measure ℝ)] f) :
    ENNReal.ofReal (∫ t in a..b, f t) ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal (f t) := by
  rw [intervalIntegral.integral_of_le hab]
  by_cases h : Integrable f (volume.restrict (Ioc a b))
  · rw [ofReal_integral_eq_lintegral_ofReal h (MeasureTheory.ae_mono Measure.restrict_le_self hf)]
  · rw [integral_undef h, ENNReal.ofReal_zero]
    positivity

/-- **GNS 的点值估计（整条直线的 `lintegral` 形式）**。

设 `u` 紧支撑，`g` 是 `u` 沿方向 `i` 的弱导数，且沿过 `x` 的第 `i` 条直线线段公式成立。
则

`|u x| ≤ ∫ ‖g(sliceAt i x t)‖ dt`（整条直线上的 `lintegral`，即 `L¹` 范数）。

这正是 Evans 5.6.1（GNS）Step 1 中对每个 `i = 1,…,n` 所使用的不等式：
它把 `|u|` 的逐点值用 `|Dᵢu|` 沿直线的积分控制住，随后对 `i` 连乘即得 GNS。
用 `lintegral` 陈述避免了「`g` 不可积时实值积分为 `0`」的 Lean 约定陷阱。 -/
theorem lineIntegral_abs_le_lintegral {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)}
    (hline : ∀ a b : ℝ,
      u (sliceAt i x b) - u (sliceAt i x a) = ∫ t in a..b, g (sliceAt i x t))
    (hu : HasCompactSupport u) :
    ENNReal.ofReal |u x| ≤ ∫⁻ t, ENNReal.ofReal ‖g (sliceAt i x t)‖ := by
  -- 在紧支撑之外 `u` 沿直线取零，故可以把积分截断到 `[x i - (R+1), x i]`。
  obtain ⟨R, hR0, hR⟩ := lineIntegral_exists_sliceAt_eq_zero hu i x
  have hax : x i - (R + 1) ≤ x i := by linarith
  have hazero : u (sliceAt i x (x i - (R + 1))) = 0 := by
    apply hR
    have h1 : x i - (R + 1) - x i = -(R + 1) := by ring
    rw [h1, abs_neg, abs_of_pos (by linarith)]
    linarith
  have h1 : |u x| ≤ ∫ t in (x i - (R + 1))..(x i), |g (sliceAt i x t)| :=
    lineIntegral_abs_le_integral_abs hline hax hazero
  have h2 : ENNReal.ofReal |u x|
      ≤ ENNReal.ofReal (∫ t in (x i - (R + 1))..(x i), |g (sliceAt i x t)|) :=
    ENNReal.ofReal_le_ofReal h1
  have h3 : ENNReal.ofReal (∫ t in (x i - (R + 1))..(x i), |g (sliceAt i x t)|)
      ≤ ∫⁻ t in Ioc (x i - (R + 1)) (x i), ENNReal.ofReal |g (sliceAt i x t)| :=
    lineIntegral_ofReal_integral_le_lintegral hax
      (Filter.Eventually.of_forall fun t => abs_nonneg _)
  have h4 : ∫⁻ t in Ioc (x i - (R + 1)) (x i), ENNReal.ofReal |g (sliceAt i x t)|
      ≤ ∫⁻ t, ENNReal.ofReal |g (sliceAt i x t)| :=
    lintegral_mono' (μ := volume.restrict (Ioc (x i - (R + 1)) (x i))) (ν := volume)
      Measure.restrict_le_self le_rfl
  calc ENNReal.ofReal |u x|
      ≤ ENNReal.ofReal (∫ t in (x i - (R + 1))..(x i), |g (sliceAt i x t)|) := h2
    _ ≤ ∫⁻ t in Ioc (x i - (R + 1)) (x i), ENNReal.ofReal |g (sliceAt i x t)| := h3
    _ ≤ ∫⁻ t, ENNReal.ofReal |g (sliceAt i x t)| := h4
    _ = ∫⁻ t, ENNReal.ofReal ‖g (sliceAt i x t)‖ := by
        simp only [Real.norm_eq_abs]

/-! ## 5'. 光滑紧支撑情形：GNS 点值估计的无条件版本 -/

/-- **`C¹` 紧支撑函数的 GNS 点值估计**。

若 `u : EuclideanSpace ℝ (Fin n) → ℝ` 是 `C¹` 且有紧支撑，则对**每个** `x` 与每个方向 `i`，

`|u x| ≤ ∫ ‖Dᵢu (sliceAt i x t)‖ dt`（整条直线上的 `lintegral`）。

与 `lineIntegral_abs_le_lintegral` 相比，这里把「线段公式」从假设升级为定理
（`lineIntegral_contDiff_sub_eq_integral`），因此是**无条件**的。Evans 5.6.1（GNS）
Step 1 正是在 `C_c¹` 函数上使用这条不等式；补上 `C_c^∞` 在 `W^{1,p}_0` 中的稠密性后
即可推广到弱导数情形。 -/
theorem lineIntegral_contDiff_abs_le_lintegral {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal |u x|
      ≤ ∫⁻ t, ENNReal.ofReal ‖(fderiv ℝ u (sliceAt i x t)) (EuclideanSpace.single i 1)‖ :=
  lineIntegral_abs_le_lintegral
    (u := u) (g := fun y => (fderiv ℝ u y) (EuclideanSpace.single i 1)) (i := i) (x := x)
    (fun a b => lineIntegral_contDiff_sub_eq_integral hu i x a b) hc

/-- **`TestFunction` 版本（供 GNS 直接使用）**。

`TestFunction Ω φ`（`C_c^∞(Ω)`）的成员满足 `ContDiff ℝ ⊤`，故 `C¹` 点值估计直接可用；
这是 Evans 5.6.1 中对 `C_c^1(Ω)` 函数使用的形式。 -/
theorem lineIntegral_testFunction_abs_le_lintegral {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : TestFunction Ω φ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal |φ x|
      ≤ ∫⁻ t, ENNReal.ofReal ‖(fderiv ℝ φ (sliceAt i x t)) (EuclideanSpace.single i 1)‖ :=
  lineIntegral_contDiff_abs_le_lintegral
    (hφ.contDiff.of_le (by simp)) hφ.hasCompactSupport i x

/-- `C¹` 函数沿直线、在函数取零的两个端点之间的方向导数积分为零。

（Evans 中「紧支撑函数的导数积分为零」的一维局部形式。） -/
theorem lineIntegral_contDiff_integral_eq_zero {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) {a b : ℝ}
    (ha : u (sliceAt i x a) = 0) (hb : u (sliceAt i x b) = 0) :
    ∫ t in a..b, (fderiv ℝ u (sliceAt i x t)) (EuclideanSpace.single i 1) = 0 := by
  have h := lineIntegral_contDiff_sub_eq_integral hu i x a b
  rw [hb, ha, sub_zero] at h
  exact h.symm

/-! ## 6. Sobolev 线段公式（弱导数形式）

本段给出两个定理的**陈述**：

* `lineIntegral_ae_slice_hasWeakDeriv`：`u` 的一维切片弱导数就是 `g` 沿直线的限制
  （对 a.e. 的直线成立）——**已在第 6'、8 节证明**（第 6' 节建可数 `C¹` 稠密试验函数族，
  第 8 节完成 Fubini 组装与 a.e. 搬运）；
* `lineIntegral_sub_eq_integral_of_hasWeakDeriv`：连续代表元 + 弱导数时的线段公式
  （**已在第 9 节证明**；证明用到第 7 节的 Fubini 桥 `bndSplitEquiv'`，故其声明留在本节、
  证明放在文件末尾）。

第 9 节给出该证明所需的独立砖块：`exists_contDiff_deriv_eq_of_integral_eq_zero`
（零积分试验函数的原函数）、`ae_eq_const_of_forall_integral_mul_deriv_eq_zero`
（一维变分引理）、`eq_const_of_ae_eq_const`（连续 + 几乎处处常数 ⟹ 常数）、
`ae_of_ae_bndParam`（`bndParam` 方向到 `x` 方向的几乎处处搬运）。 -/


/- **Sobolev 线段公式**（连续代表元 + 弱导数形式）。

若 `u` 连续、`g` 是 `u` 沿方向 `i` 的弱导数，则对几乎处处的 `x`，函数
`t ↦ u (sliceAt i x t)` 绝对连续，且对**一切** `a b` 有线段公式

`u (sliceAt i x b) - u (sliceAt i x a) = ∫_a^b g (sliceAt i x t) dt`。

「对一切 `a b`」之所以可能，是因为 `u` 连续：绝对连续函数与连续函数若几乎处处相等
则处处相等。

**声明与证明分置两处**：证明需要第 7 节的 Fubini 桥（`bndSplitEquiv'`、`transCoord`），
而第 7 节在本节之后，故完整声明与证明放在文件末尾第 9 节。 -/
-- 声明见第 9 节：`lineIntegral_sub_eq_integral_of_hasWeakDeriv`

/-! ## 7. Fubini 桥：把 `EuclideanSpace ℝ (Fin (m+1))` 分解为「第 `i` 个坐标 × 横向坐标」

`lineIntegral_ae_slice_hasWeakDeriv` 的证明路线（见该定理的 docstring）第一步是把
高维弱导数恒等式沿第 `i` 个坐标做 Fubini 分解。本节补上所需的全部桥接：

* `transCoord`/`transCLM`：横向坐标 `x ↦ (x (i.succAbove j))_j`（连续线性）；
* `sliceAt_eq_bndPoint`：`sliceAt i x t = bndPoint i t (transCoord i x)`
  （把 `LineIntegral.sliceAt` 与 `BoundaryTools.bndPoint` 两个参数化对接）；
* `prodTest`：乘积型试验函数 `Φ(x) = ψ(xᵢ)·χ(x₋ᵢ)`，及其光滑性、紧支撑
  （用 `bndPoint` 的像集紧性）、方向导数公式 `∂ᵢΦ = ψ'(xᵢ)·χ(x₋ᵢ)`；
* `hasWeakDeriv_prodTest`：弱导数恒等式在乘积型试验函数上的形式；
* `fubini_prodTest_eq`：再用 `BoundaryTools.bnd_integral_split'`（保测度等价
  `bndSplitEquiv'` + `integral_prod`）把它化成横向变分形式

  `∫ y, (∫ t, u(t,y)ψ'(t)) χ(y) = -∫ y, (∫ t, g(t,y)ψ(t)) χ(y)`（对一切试验函数 `χ`）。

剩余缺口见 `lineIntegral_ae_slice_hasWeakDeriv` 的 docstring（a.e. 切片局部可积、
`A+B` 的局部可积性、C¹ 稠密的可数试验函数族、横向变分法基本引理）。 -/

section SliceFubini
variable {m : ℕ}


variable {m : ℕ}

noncomputable def transCoord (i : Fin (m + 1)) (x : traceRn (m + 1)) : bndParam m :=
  fun j => x (i.succAbove j)

noncomputable def ofLpCLM (n : ℕ) : traceRn n →L[ℝ] (Fin n → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap

noncomputable def coordCLM (i : Fin (m + 1)) : traceRn (m + 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (φ := fun _ : Fin (m + 1) => ℝ) i).comp (ofLpCLM (m + 1))

noncomputable def transCLM (i : Fin (m + 1)) : traceRn (m + 1) →L[ℝ] bndParam m :=
  (ContinuousLinearMap.pi (fun j =>
    ContinuousLinearMap.proj (φ := fun _ : Fin (m + 1) => ℝ) (i.succAbove j))).comp
    (ofLpCLM (m + 1))

theorem axis_coord (i : Fin (m + 1)) :
    (EuclideanSpace.single i (1 : ℝ) : traceRn (m + 1)) i = 1 := by
  show (PiLp.single (β := fun _ : Fin (m + 1) => ℝ) 2 i (1 : ℝ)).ofLp i = 1
  rw [PiLp.single_apply]
  simp

theorem axis_coord_succAbove (i : Fin (m + 1)) (j : Fin m) :
    (EuclideanSpace.single i (1 : ℝ) : traceRn (m + 1)) (i.succAbove j) = 0 := by
  show (PiLp.single (β := fun _ : Fin (m + 1) => ℝ) 2 i (1 : ℝ)).ofLp (i.succAbove j) = 0
  rw [PiLp.single_apply]
  simp

theorem coordCLM_axis (i : Fin (m + 1)) :
    coordCLM i (EuclideanSpace.single i (1 : ℝ)) = 1 := axis_coord i

theorem transCLM_axis (i : Fin (m + 1)) :
    transCLM i (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  funext j
  exact axis_coord_succAbove i j

theorem transCoord_bndPoint (i : Fin (m + 1)) (t : ℝ) (y : bndParam m) :
    transCoord i (bndPoint (n := m) i t y) = y := by
  funext j
  simp [transCoord]

theorem bndPoint_transCoord (i : Fin (m + 1)) (x : traceRn (m + 1)) :
    bndPoint (n := m) i (x i) (transCoord i x) = x := by
  apply PiLp.ext
  intro j
  rcases Fin.eq_self_or_eq_succAbove (p := i) j with h | ⟨k, hk⟩
  · rw [h]; simp
  · rw [hk]; simp [transCoord]

theorem sliceAt_eq_bndPoint (i : Fin (m + 1)) (x : traceRn (m + 1)) (t : ℝ) :
    sliceAt i x t = bndPoint (n := m) i t (transCoord i x) := by
  have h := bndPoint_eq_add (n := m) i (x i) t (transCoord i x)
  rw [bndPoint_transCoord] at h
  rw [sliceAt_apply, h]
  rfl

noncomputable def prodTest (i : Fin (m + 1)) (ψ : ℝ → ℝ) (χ : bndParam m → ℝ) :
    traceRn (m + 1) → ℝ :=
  fun x => ψ (x i) * χ (transCoord i x)

theorem prodTest_def (i : Fin (m + 1)) (ψ : ℝ → ℝ) (χ : bndParam m → ℝ) :
    prodTest i ψ χ = (fun x : traceRn (m + 1) => ψ (x i)) *
      (fun x => χ (transCoord i x)) := rfl

theorem contDiff_prodTest {ψ : ℝ → ℝ} {χ : bndParam m → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (i : Fin (m + 1)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (prodTest i ψ χ) := by
  rw [prodTest_def]
  exact (hψ.comp (by fun_prop : ContDiff ℝ (↑(⊤ : ℕ∞)) fun x : traceRn (m + 1) => x i)).mul
    (hχ.comp (by fun_prop : ContDiff ℝ (↑(⊤ : ℕ∞))
      fun x : traceRn (m + 1) => (fun j => x (i.succAbove j) : bndParam m)))

theorem continuous_prodTest {ψ : ℝ → ℝ} {χ : bndParam m → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (i : Fin (m + 1)) :
    Continuous (prodTest i ψ χ) :=
  (contDiff_prodTest hψ hχ i).continuous

theorem hasCompactSupport_prodTest {ψ : ℝ → ℝ} {χ : bndParam m → ℝ}
    (hψ : HasCompactSupport ψ) (hχ : HasCompactSupport χ) (i : Fin (m + 1)) :
    HasCompactSupport (prodTest i ψ χ) := by
  have hcont : Continuous fun p : ℝ × bndParam m => bndPoint (n := m) i p.1 p.2 := by
    simp only [bndPoint]
    fun_prop
  have hK : IsCompact ((fun p : ℝ × bndParam m => bndPoint (n := m) i p.1 p.2) ''
      (tsupport ψ ×ˢ tsupport χ)) := by
    have h₁ : IsCompact (tsupport ψ) := hψ
    have h₂ : IsCompact (tsupport χ) := hχ
    exact IsCompact.image (IsCompact.prod h₁ h₂) hcont
  refine IsCompact.of_isClosed_subset hK (isClosed_tsupport _) ?_
  refine closure_minimal ?_ hK.isClosed
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  have h1 : ψ (x i) ≠ 0 := fun h => hx (by rw [prodTest, h, zero_mul])
  have h2 : χ (transCoord i x) ≠ 0 := fun h => hx (by rw [prodTest, h, mul_zero])
  refine ⟨(x i, transCoord i x), ⟨subset_tsupport ψ (by simpa using h1),
    subset_tsupport χ (by simpa using h2)⟩, ?_⟩
  simpa using bndPoint_transCoord i x

theorem fderiv_prodTest_axis {ψ : ℝ → ℝ} {χ : bndParam m → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (i : Fin (m + 1)) (x : traceRn (m + 1)) :
    (fderiv ℝ (prodTest i ψ χ) x) (EuclideanSpace.single i 1)
      = deriv ψ (x i) * χ (transCoord i x) := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have h1 : HasFDerivAt (fun x : traceRn (m + 1) => ψ (x i))
      ((deriv ψ (x i)) • coordCLM i) x :=
    (hψd.differentiableAt.hasDerivAt).comp_hasFDerivAt x
      (ContinuousLinearMap.hasFDerivAt (coordCLM i))
  have h2 : HasFDerivAt (fun x : traceRn (m + 1) => χ (transCoord i x))
      ((fderiv ℝ χ (transCoord i x)).comp (transCLM i)) x :=
    (hχd.differentiableAt.hasFDerivAt).comp x
      (ContinuousLinearMap.hasFDerivAt (transCLM i))
  change (fderiv ℝ (fun y : traceRn (m + 1) => ψ (y i) * χ (transCoord i y)) x)
      (EuclideanSpace.single i 1) = deriv ψ (x i) * χ (transCoord i x)
  rw [fderiv_mul_apply_single (w := fun y : traceRn (m + 1) => ψ (y i))
    (φ := fun y : traceRn (m + 1) => χ (transCoord i y)) i
    h1.differentiableAt h2.differentiableAt]
  have e1 : (fderiv ℝ (fun y : traceRn (m + 1) => ψ (y i)) x)
      (EuclideanSpace.single i 1) = deriv ψ (x i) := by
    rw [h1.fderiv, smul_apply, smul_eq_mul]
    rw [show coordCLM i (EuclideanSpace.single i (1 : ℝ)) = 1 from coordCLM_axis i, mul_one]
  have e2 : (fderiv ℝ (fun y : traceRn (m + 1) => χ (transCoord i y)) x)
      (EuclideanSpace.single i 1) = 0 := by
    rw [h2.fderiv, ContinuousLinearMap.comp_apply,
      show transCLM i (EuclideanSpace.single i (1 : ℝ)) = 0 from transCLM_axis i, map_zero]
  rw [e1, e2]
  ring

theorem hasWeakDeriv_prodTest {u g : traceRn (m + 1) → ℝ} {i : Fin (m + 1)}
    (h : HasWeakDeriv u g i) {ψ : ℝ → ℝ} {χ : bndParam m → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hψc : HasCompactSupport ψ) (hχc : HasCompactSupport χ) :
    ∫ x, u x * (deriv ψ (x i) * χ (transCoord i x))
      = - ∫ x, g x * (ψ (x i) * χ (transCoord i x)) := by
  have hmain := h.integral_eq_neg (contDiff_prodTest hψ hχ i) (hasCompactSupport_prodTest hψc hχc i)
  have e1 : ∫ x, u x * (deriv ψ (x i) * χ (transCoord i x))
      = ∫ x, u x * (fderiv ℝ (prodTest i ψ χ) x) (EuclideanSpace.single i 1) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [fderiv_prodTest_axis hψ hχ]
  have e2 : (∫ x, g x * prodTest i ψ χ x)
      = ∫ x, g x * (ψ (x i) * χ (transCoord i x)) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [prodTest]
  rw [e1, hmain, e2]

theorem transCoord_eq (i : Fin (m + 1)) :
    transCoord i = fun x : traceRn (m + 1) => (fun j => x (i.succAbove j) : bndParam m) := rfl

theorem continuous_transCoord (i : Fin (m + 1)) : Continuous (transCoord i) := by
  rw [transCoord_eq]
  fun_prop

theorem continuous_coordFun (i : Fin (m + 1)) :
    Continuous fun x : traceRn (m + 1) => x i := by
  fun_prop

/-! ## Fubini：把乘积型恒等式化为横向变分形式 -/

theorem fubini_prodTest_eq {u g : traceRn (m + 1) → ℝ} {i : Fin (m + 1)}
    (h : HasWeakDeriv u g i) {ψ : ℝ → ℝ} {χ : bndParam m → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hψc : HasCompactSupport ψ) (hχc : HasCompactSupport χ) :
    ∫ y : bndParam m, (∫ t, u (bndPoint (n := m) i t y) * deriv ψ t) * χ y
      = - ∫ y : bndParam m, (∫ t, g (bndPoint (n := m) i t y) * ψ t) * χ y := by
  have hmain := hasWeakDeriv_prodTest h hψ hχ hψc hχc
  have hcd : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hcont₁ : Continuous fun x : traceRn (m + 1) => deriv ψ (x i) * χ (transCoord i x) :=
    (hcd.comp (continuous_coordFun i)).mul (hχ.continuous.comp (continuous_transCoord i))
  have hsupp₁ : HasCompactSupport fun x : traceRn (m + 1) =>
      deriv ψ (x i) * χ (transCoord i x) :=
    hasCompactSupport_prodTest hψc.deriv hχc i
  have hI₁ : Integrable (fun x : traceRn (m + 1) =>
      u x * (deriv ψ (x i) * χ (transCoord i x))) volume :=
    h.1.integrable_smul_right_of_hasCompactSupport hcont₁ hsupp₁
  have hcont₂ : Continuous fun x : traceRn (m + 1) => ψ (x i) * χ (transCoord i x) :=
    (hψ.continuous.comp (continuous_coordFun i)).mul
      (hχ.continuous.comp (continuous_transCoord i))
  have hsupp₂ : HasCompactSupport fun x : traceRn (m + 1) => ψ (x i) * χ (transCoord i x) :=
    hasCompactSupport_prodTest hψc hχc i
  have hI₂ : Integrable (fun x : traceRn (m + 1) =>
      g x * (ψ (x i) * χ (transCoord i x))) volume :=
    h.2.1.integrable_smul_right_of_hasCompactSupport hcont₂ hsupp₂
  have hF₁ : ∫ x, u x * (deriv ψ (x i) * χ (transCoord i x))
      = ∫ y : bndParam m, (∫ t, u (bndPoint (n := m) i t y) * deriv ψ t) * χ y := by
    rw [bnd_integral_split' (n := m) i
      (f := fun x => u x * (deriv ψ (x i) * χ (transCoord i x))) hI₁]
    apply integral_congr_ae
    filter_upwards with y
    rw [show (fun t => u (bndPoint (n := m) i t y) *
          (deriv ψ ((bndPoint (n := m) i t y) i) *
            χ (transCoord i (bndPoint (n := m) i t y))))
        = (fun t => (u (bndPoint (n := m) i t y) * deriv ψ t) * χ y) from by
      funext t
      rw [bndPoint_apply_same, transCoord_bndPoint]
      ring]
    exact integral_mul_const (χ y) _
  have hF₂ : ∫ x, g x * (ψ (x i) * χ (transCoord i x))
      = ∫ y : bndParam m, (∫ t, g (bndPoint (n := m) i t y) * ψ t) * χ y := by
    rw [bnd_integral_split' (n := m) i
      (f := fun x => g x * (ψ (x i) * χ (transCoord i x))) hI₂]
    apply integral_congr_ae
    filter_upwards with y
    rw [show (fun t => g (bndPoint (n := m) i t y) *
          (ψ ((bndPoint (n := m) i t y) i) * χ (transCoord i (bndPoint (n := m) i t y))))
        = (fun t => (g (bndPoint (n := m) i t y) * ψ t) * χ y) from by
      funext t
      rw [bndPoint_apply_same, transCoord_bndPoint]
      ring]
    exact integral_mul_const (χ y) _
  rw [← hF₁, ← hF₂]
  exact hmain


/-! ## 横向变分法基本引理（在 `bndParam m = Fin m → ℝ` 上） -/

/-- `Fin m → ℝ` 到 `EuclideanSpace ℝ (Fin m)` 的拓扑同构（即 `WithLp.toLp 2`）。 -/
noncomputable def homeoToLp (m : ℕ) : bndParam m ≃ₜ traceRn m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toHomeomorph

/-- 同一映射的可测等价（保测度，见 `measurePreserving_toLpEquiv`）。 -/
noncomputable def toLpEquiv (m : ℕ) : bndParam m ≃ᵐ traceRn m :=
  (homeoToLp m).toMeasurableEquiv

@[simp] theorem toLpEquiv_apply (m : ℕ) (y : bndParam m) :
    toLpEquiv m y = WithLp.toLp 2 y := rfl

@[simp] theorem homeoToLp_apply (m : ℕ) (y : bndParam m) :
    homeoToLp m y = WithLp.toLp 2 y := rfl

theorem measurePreserving_toLpEquiv (m : ℕ) :
    MeasurePreserving (toLpEquiv m) volume volume :=
  PiLp.volume_preserving_toLp (Fin m)

theorem contDiff_toLpEquiv (m : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (toLpEquiv m) := by
  have hclm : ContDiff ℝ (↑(⊤ : ℕ∞))
      ⇑(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (↑(⊤ : ℕ∞))) _
  exact hclm

/-- **横向变分法基本引理**：`Fin m → ℝ` 上，若局部可积函数对一切紧支撑光滑函数的
积分为零，则它几乎处处为零。由 `Uniqueness.ae_eq_zero_of_forall_integral_mul_eq_zero`
沿保测度等价 `toLpEquiv` 搬运得到。 -/
theorem ae_eq_zero_of_forall_integral_mul_eq_zero_fin {h : bndParam m → ℝ}
    (hloc : LocallyIntegrable h volume)
    (hint : ∀ χ : bndParam m → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) χ → HasCompactSupport χ →
      ∫ y, h y * χ y = 0) :
    h =ᵐ[volume] 0 := by
  classical
  have hmp : MeasurePreserving (toLpEquiv m) volume volume := measurePreserving_toLpEquiv m
  have hhemb : MeasurableEmbedding (toLpEquiv m) := (toLpEquiv m).measurableEmbedding
  -- 局部可积性沿 `toLp` 搬运
  have hlocH : LocallyIntegrable (fun z : traceRn m => h (WithLp.ofLp z)) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    have hK' : IsCompact (toLpEquiv m ⁻¹' K) := by
      have h := hK.image (homeoToLp m).symm.continuous
      have heq : ((homeoToLp m).symm '' K) = (homeoToLp m ⁻¹' K) := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨z, hz, rfl⟩
          simpa using hz
        · intro hy
          exact ⟨homeoToLp m y, hy, (homeoToLp m).symm_apply_apply y⟩
      rw [heq] at h
      exact h
    have h1 : IntegrableOn h (toLpEquiv m ⁻¹' K) volume := hloc.integrableOn_isCompact hK'
    have h1' : Integrable ((toLpEquiv m ⁻¹' K).indicator h) volume :=
      (integrable_indicator_iff hK'.measurableSet).mpr h1
    have h2 : Integrable
        ((K.indicator (fun z : traceRn m => h (WithLp.ofLp z))) ∘ (toLpEquiv m)) volume := by
      have h3 : ((K.indicator (fun z : traceRn m => h (WithLp.ofLp z))) ∘ (toLpEquiv m))
          = (toLpEquiv m ⁻¹' K).indicator h := by
        funext y
        rw [Function.comp_apply]
        by_cases hy : toLpEquiv m y ∈ K
        · rw [Set.indicator_of_mem hy,
            Set.indicator_of_mem (show y ∈ toLpEquiv m ⁻¹' K from hy)]
          simp
        · rw [Set.indicator_of_notMem hy,
            Set.indicator_of_notMem (show y ∉ toLpEquiv m ⁻¹' K from hy)]
      rw [h3]
      exact h1'
    have h4 : Integrable (K.indicator (fun z : traceRn m => h (WithLp.ofLp z))) volume :=
      (hmp.integrable_comp_emb hhemb).mp h2
    exact (integrable_indicator_iff hK.measurableSet).mp h4
  -- 试验函数积分恒等式
  have hintH : ∀ φ : traceRn m → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      ∫ z, (fun z : traceRn m => h (WithLp.ofLp z)) z * φ z = 0 := by
    intro φ hφ hφc
    have hχcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : bndParam m => φ (toLpEquiv m y)) := by
      have hclm : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : bndParam m => (toLpEquiv m y : traceRn m)) :=
        contDiff_toLpEquiv m
      exact hφ.comp hclm
    have hχc : HasCompactSupport (fun y : bndParam m => φ (toLpEquiv m y)) := hφc.comp_homeomorph (homeoToLp m)
    have h0 : ∫ y, h y * φ (toLpEquiv m y) = 0 := hint _ hχcd hχc
    have hcomp : ∫ z, (fun z : traceRn m => h (WithLp.ofLp z)) z * φ z
        = ∫ y, h y * φ (toLpEquiv m y) := by
      rw [← MeasurePreserving.integral_comp hmp hhemb
        (fun z => (fun z : traceRn m => h (WithLp.ofLp z)) z * φ z)]
      apply integral_congr_ae
      filter_upwards with y
      simp only [toLpEquiv_apply, WithLp.ofLp_toLp]
    rw [hcomp, h0]
  have hH0 : (fun z : traceRn m => h (WithLp.ofLp z)) =ᵐ[volume] 0 :=
    ae_eq_zero_of_forall_integral_mul_eq_zero hlocH hintH
  have hfin : ∀ᵐ y : bndParam m, h y = 0 := by
    have h2 := hmp.quasiMeasurePreserving.ae (p := fun z => h (WithLp.ofLp z) = 0) hH0
    filter_upwards [h2] with y hy
    simpa only [toLpEquiv_apply, WithLp.ofLp_toLp] using hy
  exact hfin

/-! ## a.e. 切片的局部可积性 -/

/-- 坐标盒 `{x | |xᵢ| ≤ N ∧ 所有横向坐标 ≤ N}`。 -/
def sliceBox (i : Fin (m + 1)) (N : ℝ) : Set (traceRn (m + 1)) :=
  {x | |x i| ≤ N ∧ ∀ j : Fin m, |x (i.succAbove j)| ≤ N}

theorem isClosed_sliceBox (i : Fin (m + 1)) (N : ℝ) : IsClosed (sliceBox i N) := by
  have h1 : IsClosed {x : traceRn (m + 1) | |x i| ≤ N} :=
    isClosed_le (continuous_abs.comp (continuous_coordFun i)) continuous_const
  have h2 : IsClosed {x : traceRn (m + 1) | ∀ j : Fin m, |x (i.succAbove j)| ≤ N} := by
    have h := isClosed_iInter (f := fun j => {x : traceRn (m + 1) | |x (i.succAbove j)| ≤ N})
      fun j => isClosed_le (continuous_abs.comp (continuous_coordFun (i.succAbove j)))
        continuous_const
    simpa only [Set.ofPred_forall] using h
  exact h1.inter h2

theorem norm_le_of_coord_bound {x : traceRn (m + 1)} {N : ℝ} (hN : 0 ≤ N)
    (h : ∀ k, |x k| ≤ N) : ‖x‖ ≤ ((m : ℝ) + 1) * N := by
  have hsq : ‖x‖ ^ 2 ≤ ((m : ℝ) + 1) * N ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ k : Fin (m + 1), x k ^ 2 ≤ ∑ _k : Fin (m + 1), N ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          nlinarith [h k, abs_nonneg (x k), sq_abs (x k), hN, neg_abs_le (x k)]
      _ = ((m : ℝ) + 1) * N ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have h2 : ((m : ℝ) + 1) * N ^ 2 ≤ (((m : ℝ) + 1) * N) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m, hN]
  have h3 : (0 : ℝ) ≤ ((m : ℝ) + 1) * N := by
    have : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    positivity
  have h4 : ‖x‖ ^ 2 ≤ (((m : ℝ) + 1) * N) ^ 2 := le_trans hsq h2
  have h5 := abs_le_of_sq_le_sq h4 h3
  simpa only [abs_of_nonneg (norm_nonneg x)] using h5

theorem isCompact_sliceBox (i : Fin (m + 1)) {N : ℝ} (hN : 0 ≤ N) :
    IsCompact (sliceBox (m := m) i N) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : traceRn (m + 1)) (((m : ℝ) + 1) * N))
    (isClosed_sliceBox i N) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  refine norm_le_of_coord_bound (m := m) hN fun k => ?_
  rcases Fin.eq_self_or_eq_succAbove (p := i) k with h | ⟨j, hj⟩
  · rw [h]; exact hx.1
  · rw [hj]; exact hx.2 j

/-- 切片盒包含关系：沿 `t ∈ Icc (-N) N`、横向点 `‖y‖ ≤ K`（`N ≤ M`、`K ≤ M`）的切片落在盒内。 -/
theorem bndPoint_mem_sliceBox (i : Fin (m + 1)) {N M K : ℝ} (hNM : N ≤ M) (hKM : K ≤ M)
    {y : bndParam m} (hy : ‖y‖ ≤ K) {t : ℝ} (ht : t ∈ Set.Icc (-N) N) :
    bndPoint (n := m) i t y ∈ sliceBox (m := m) i M := by
  constructor
  · rw [bndPoint_apply_same, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro j
    rw [bndPoint_apply_succAbove]
    calc |y j| ≤ ‖y‖ := by simpa using norm_le_pi_norm y j
      _ ≤ K := hy
      _ ≤ M := hKM

/-- **a.e. 切片的局部可积性**：若 `u` 局部可积且可测，则对几乎每个横向点 `y`，
`t ↦ u (bndPoint i t y)` 在每个紧区间 `Icc (-N) N` 上可积。 -/
theorem ae_slice_integrableOn_Icc {u : traceRn (m + 1) → ℝ} (hu : LocallyIntegrable u volume)
    (hmeas : Measurable u) (i : Fin (m + 1)) :
    ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ N : ℕ,
      IntegrableOn (fun t : ℝ => u (bndPoint (n := m) i t y)) (Set.Icc (-(N : ℝ)) (N : ℝ))
        volume := by
  -- 核心估计：盒参数 `max N K`、区间参数 `N`，对 a.e. `y`（`‖y‖ ≤ K`）切片在 `Icc (-N) N` 上可积
  have core : ∀ K N : ℕ, ∀ᵐ y ∂(volume : Measure (bndParam m)), ‖y‖ ≤ (K : ℝ) →
      IntegrableOn (fun t : ℝ => u (bndPoint (n := m) i t y)) (Set.Icc (-(N : ℝ)) (N : ℝ))
        volume := by
    intro K N
    set M : ℝ := max (N : ℝ) (K : ℝ) with hM
    have hM0 : (0 : ℝ) ≤ M := le_trans (Nat.cast_nonneg N) (le_max_left _ _)
    have hCcomp : IsCompact (sliceBox (m := m) i M) := isCompact_sliceBox i hM0
    have hCmeas : MeasurableSet (sliceBox (m := m) i M) := hCcomp.measurableSet
    -- 盒上的 `lintegral` 有限
    have hfinC : ∫⁻ x in sliceBox (m := m) i M, ENNReal.ofReal ‖u x‖ < ∞ := by
      have hInt : IntegrableOn u (sliceBox (m := m) i M) volume :=
        hu.integrableOn_isCompact hCcomp
      have h1 : ∫⁻ x, ‖u x‖ₑ ∂(volume.restrict (sliceBox (m := m) i M)) < ∞ := hInt.2
      simpa only [ofReal_norm] using h1
    -- Tonelli：盒指示函数在平板上的积分 = 横向积分
    have hg : Measurable fun x => (sliceBox (m := m) i M).indicator
        (fun x => ENNReal.ofReal ‖u x‖) x :=
      (hmeas.norm.ennreal_ofReal).indicator hCmeas
    have hT := bnd_lintegral_slab' (n := m) i (s := Set.Icc (-(N : ℝ)) (N : ℝ))
      measurableSet_Icc hg
    -- 左端 = 盒上的积分
    have hleft : ∫⁻ x in bndSlab (n := m) i (Set.Icc (-(N : ℝ)) (N : ℝ)),
        (sliceBox (m := m) i M).indicator (fun x => ENNReal.ofReal ‖u x‖) x
        = ∫⁻ x in (sliceBox (m := m) i M) ∩
            bndSlab (n := m) i (Set.Icc (-(N : ℝ)) (N : ℝ)), ENNReal.ofReal ‖u x‖ := by
      rw [← lintegral_indicator (measurableSet_bndSlab i measurableSet_Icc)]
      rw [← lintegral_indicator (hCmeas.inter (measurableSet_bndSlab i measurableSet_Icc))]
      refine lintegral_congr fun x => ?_
      rw [indicator_indicator, Set.inter_comm]
    have hleftfin : ∫⁻ x in (sliceBox (m := m) i M) ∩
        bndSlab (n := m) i (Set.Icc (-(N : ℝ)) (N : ℝ)), ENNReal.ofReal ‖u x‖ < ∞ :=
      lt_of_le_of_lt (lintegral_mono_set Set.inter_subset_left) hfinC
    -- 横向积分的可测性
    have hmeasF : Measurable fun y : bndParam m =>
        ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
          (sliceBox (m := m) i M).indicator (fun x => ENNReal.ofReal ‖u x‖)
            (bndPoint (n := m) i t y) := by
      have hcomp : Measurable fun p : bndParam m × ℝ => bndPoint (n := m) i p.2 p.1 := by
        have heq : (fun p : bndParam m × ℝ => bndPoint (n := m) i p.2 p.1)
            = ⇑(bndSplitEquiv' i).symm := by
          funext p
          exact (bndSplitEquiv'_symm_apply i p.1 p.2).symm
        rw [heq]
        exact (bndSplitEquiv' i).symm.measurable
      have hm2 : Measurable fun p : bndParam m × ℝ =>
          (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator
            (fun t => (sliceBox (m := m) i M).indicator
              (fun x => ENNReal.ofReal ‖u x‖) (bndPoint (n := m) i t p.1)) p.2 := by
        have h1 : Measurable fun p : bndParam m × ℝ =>
            (sliceBox (m := m) i M).indicator (fun x => ENNReal.ofReal ‖u x‖)
              (bndPoint (n := m) i p.2 p.1) := hg.comp hcomp
        have h2 : MeasurableSet (Prod.snd ⁻¹' (Set.Icc (-(N : ℝ)) (N : ℝ)) :
            Set (bndParam m × ℝ)) := measurableSet_Icc.preimage measurable_snd
        have h3 : (fun p : bndParam m × ℝ => (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator
              (fun t => (sliceBox (m := m) i M).indicator (fun x => ENNReal.ofReal ‖u x‖)
                (bndPoint (n := m) i t p.1)) p.2)
            = (Prod.snd ⁻¹' (Set.Icc (-(N : ℝ)) (N : ℝ))).indicator (fun p =>
                (sliceBox (m := m) i M).indicator (fun x => ENNReal.ofReal ‖u x‖)
                  (bndPoint (n := m) i p.2 p.1)) := by
          funext p
          by_cases hp : p.2 ∈ Set.Icc (-(N : ℝ)) (N : ℝ)
          · rw [Set.indicator_of_mem hp,
              Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' Set.Icc (-(N : ℝ)) (N : ℝ) from hp)]
          · rw [Set.indicator_of_notMem hp,
              Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' Set.Icc (-(N : ℝ)) (N : ℝ) from hp)]
        rw [h3]
        exact Measurable.indicator h1 h2
      have := hm2.lintegral_prod_right' (ν := volume)
      simpa only [lintegral_indicator measurableSet_Icc] using this
    have hfin_ae : ∀ᵐ y ∂(volume : Measure (bndParam m)),
        (∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
          (sliceBox (m := m) i M).indicator (fun x => ENNReal.ofReal ‖u x‖)
            (bndPoint (n := m) i t y)) < ∞ := by
      refine ae_lt_top hmeasF ?_
      rw [← hT, hleft]
      exact hleftfin.ne
    filter_upwards [hfin_ae] with y hy hyK
    -- 在 `y` 处把指示函数去掉
    have hinner : ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
        ENNReal.ofReal ‖u (bndPoint (n := m) i t y)‖ < ∞ := by
      have heq : ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
            ENNReal.ofReal ‖u (bndPoint (n := m) i t y)‖
          = ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
            (sliceBox (m := m) i M).indicator (fun x => ENNReal.ofReal ‖u x‖)
              (bndPoint (n := m) i t y) := by
        rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ Set.Icc (-(N : ℝ)) (N : ℝ)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht,
            Set.indicator_of_mem (show bndPoint (n := m) i t y ∈ sliceBox (m := m) i M from by
              rw [hM]
              exact bndPoint_mem_sliceBox (m := m) (i := i) (N := (N : ℝ))
                (M := max (N : ℝ) (K : ℝ)) (K := (K : ℝ))
                (le_max_left _ _) (le_max_right _ _) hyK ht)]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
      rw [heq]
      exact hy
    refine ⟨?_, ?_⟩
    · exact (hmeas.comp ((continuous_line i y).measurable)).aestronglyMeasurable
    · simpa only [ofReal_norm, MeasureTheory.HasFiniteIntegral] using hinner
  -- 组合：对 a.e. `y`，一切 `K, N`
  have hcomb : ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ K N : ℕ, ‖y‖ ≤ (K : ℝ) →
      IntegrableOn (fun t : ℝ => u (bndPoint (n := m) i t y)) (Set.Icc (-(N : ℝ)) (N : ℝ))
        volume := by
    rw [ae_all_iff]
    intro K
    rw [ae_all_iff]
    intro N
    filter_upwards [core K N] with y hy hyK
    exact hy hyK
  filter_upwards [hcomb] with y hy
  intro N
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, (N : ℝ) ≤ (K : ℝ) ∧ ‖y‖ ≤ (K : ℝ) := by
    refine ⟨N + ⌈‖y‖⌉₊, ?_, ?_⟩
    · exact_mod_cast Nat.le_add_right N (⌈‖y‖⌉₊)
    · calc ‖y‖ ≤ (⌈‖y‖⌉₊ : ℝ) := Nat.le_ceil ‖y‖
        _ ≤ ((N + ⌈‖y‖⌉₊ : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
  exact hy K N hK2

/-! ## 切片积分的局部可积性 -/

/-- 实值积分范数被 `lintegral` 控制（可积性不作要求；不可积时两端均为 0）。 -/
theorem ofReal_norm_integral_le_lintegral {f : ℝ → ℝ} :
    ENNReal.ofReal ‖∫ t, f t‖ ≤ ∫⁻ t, ENNReal.ofReal ‖f t‖ := by
  by_cases h : Integrable f volume
  · rw [← ofReal_integral_eq_lintegral_ofReal h.norm
      (ae_of_all _ fun t => norm_nonneg (f t))]
    exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm f)
  · rw [integral_undef h, norm_zero, ENNReal.ofReal_zero]
    exact bot_le

/-- 紧支撑函数的支撑包含在某个 `Icc (-N) N` 中（`N : ℕ`）。 -/
theorem exists_Icc_of_hasCompactSupport {φ : ℝ → ℝ} (hφc : HasCompactSupport φ) :
    ∃ N : ℕ, ∀ t : ℝ, t ∉ Set.Icc (-(N : ℝ)) (N : ℝ) → φ t = 0 := by
  obtain ⟨R, hR⟩ := hφc.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨⌈R⌉₊ + 1, fun t ht => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hmem => ht ?_
  have h1 : |t| ≤ R := by
    have h2 := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h2
    linarith
  rw [Set.mem_Icc]
  have h2 : (⌈R⌉₊ : ℝ) ≤ ((⌈R⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h3 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  constructor <;> linarith [neg_abs_le t, le_abs_self t]

/-- 联合可测性：`(y,t) ↦ bndPoint i t y` 可测。 -/
theorem measurable_bndPoint_pair (i : Fin (m + 1)) :
    Measurable fun p : bndParam m × ℝ => bndPoint (n := m) i p.2 p.1 := by
  have heq : (fun p : bndParam m × ℝ => bndPoint (n := m) i p.2 p.1)
      = ⇑(bndSplitEquiv' i).symm := by
    funext p
    exact (bndSplitEquiv'_symm_apply i p.1 p.2).symm
  rw [heq]
  exact (bndSplitEquiv' i).symm.measurable

/-- **切片积分的局部可积性**：`y ↦ ∫ t, u (bndPoint i t y) * φ t` 局部可积
（`u` 局部可积且可测、`φ` 连续紧支撑）。 -/
theorem locallyIntegrable_sliceIntegral {u : traceRn (m + 1) → ℝ} (hu : LocallyIntegrable u volume)
    (hmeas : Measurable u) (i : Fin (m + 1)) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    LocallyIntegrable (fun y : bndParam m => ∫ t, u (bndPoint (n := m) i t y) * φ t) volume := by
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuousOn hφ.continuousOn
  obtain ⟨N, hN⟩ := exists_Icc_of_hasCompactSupport hφc
  set C' : ℝ := max C 1 with hC'def
  have hC'0 : (0 : ℝ) ≤ C' := le_trans zero_le_one (le_max_right _ _)
  have hC'b : ∀ t : ℝ, ‖φ t‖ ≤ C' := by
    intro t
    by_cases ht : t ∈ tsupport φ
    · exact le_trans (hC t ht) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
      exact le_trans zero_le_one (le_max_right _ _)
  -- a.e. 强可测性
  have hAE : AEStronglyMeasurable (fun y : bndParam m =>
      ∫ t, u (bndPoint (n := m) i t y) * φ t) volume := by
    have hm : AEStronglyMeasurable (fun p : bndParam m × ℝ =>
        u (bndPoint (n := m) i p.2 p.1) * φ p.2) (volume.prod volume) :=
      ((hmeas.comp (measurable_bndPoint_pair i)).aestronglyMeasurable).mul
        ((hφ.measurable.comp measurable_snd).aestronglyMeasurable)
    have h := hm.integral_prod_right' (ν := volume)
    simpa using h
  -- 内层 `lintegral` 的 a.e. 可测性
  have hAEint : AEMeasurable (fun y : bndParam m =>
      ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
        ENNReal.ofReal ‖u (bndPoint (n := m) i t y)‖) volume := by
    have hm : Measurable fun p : bndParam m × ℝ =>
        (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator
          (fun t => ENNReal.ofReal ‖u (bndPoint (n := m) i t p.1)‖) p.2 := by
      have h1 : Measurable fun p : bndParam m × ℝ =>
          ENNReal.ofReal ‖u (bndPoint (n := m) i p.2 p.1)‖ :=
        (hmeas.comp (measurable_bndPoint_pair i)).norm.ennreal_ofReal
      have h2 : MeasurableSet (Prod.snd ⁻¹' (Set.Icc (-(N : ℝ)) (N : ℝ)) :
          Set (bndParam m × ℝ)) := measurableSet_Icc.preimage measurable_snd
      have h3 : (fun p : bndParam m × ℝ => (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator
            (fun t => ENNReal.ofReal ‖u (bndPoint (n := m) i t p.1)‖) p.2)
          = (Prod.snd ⁻¹' (Set.Icc (-(N : ℝ)) (N : ℝ))).indicator (fun p =>
              ENNReal.ofReal ‖u (bndPoint (n := m) i p.2 p.1)‖) := by
        funext p
        by_cases hp : p.2 ∈ Set.Icc (-(N : ℝ)) (N : ℝ)
        · rw [Set.indicator_of_mem hp,
            Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' Set.Icc (-(N : ℝ)) (N : ℝ) from hp)]
        · rw [Set.indicator_of_notMem hp,
            Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' Set.Icc (-(N : ℝ)) (N : ℝ) from hp)]
      rw [h3]
      exact Measurable.indicator h1 h2
    have h := hm.lintegral_prod_right' (ν := volume)
    simpa only [lintegral_indicator measurableSet_Icc] using h.aemeasurable
  -- 逐点界
  have hbound : ∀ y, ENNReal.ofReal ‖∫ t, u (bndPoint (n := m) i t y) * φ t‖
      ≤ ENNReal.ofReal C' * ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
          ENNReal.ofReal ‖u (bndPoint (n := m) i t y)‖ := by
    intro y
    refine le_trans (ofReal_norm_integral_le_lintegral (f := fun t =>
      u (bndPoint (n := m) i t y) * φ t)) ?_
    have hsupp : ∀ t : ℝ, t ∉ Set.Icc (-(N : ℝ)) (N : ℝ) →
        u (bndPoint (n := m) i t y) * φ t = 0 := by
      intro t ht
      rw [hN t ht, mul_zero]
    have h1 : ∫⁻ t, ENNReal.ofReal ‖u (bndPoint (n := m) i t y) * φ t‖
        = ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
            ENNReal.ofReal ‖u (bndPoint (n := m) i t y) * φ t‖ := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Set.Icc (-(N : ℝ)) (N : ℝ)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, hsupp t ht, norm_zero, ENNReal.ofReal_zero]
    rw [h1]
    have h2 : ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
          ENNReal.ofReal ‖u (bndPoint (n := m) i t y) * φ t‖
        ≤ ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
          ENNReal.ofReal C' * ENNReal.ofReal ‖u (bndPoint (n := m) i t y)‖ := by
      refine lintegral_mono fun t => ?_
      rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
      calc ENNReal.ofReal ‖u (bndPoint (n := m) i t y)‖ * ENNReal.ofReal ‖φ t‖
          ≤ ENNReal.ofReal ‖u (bndPoint (n := m) i t y)‖ * ENNReal.ofReal C' :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hC'b t))
        _ = ENNReal.ofReal C' * ENNReal.ofReal ‖u (bndPoint (n := m) i t y)‖ := mul_comm _ _
    refine le_trans h2 (le_of_eq (lintegral_const_mul'' _ ?_))
    exact ((hmeas.comp ((continuous_line i y).measurable)).norm.ennreal_ofReal).aemeasurable
  rw [locallyIntegrable_iff]
  intro K hK
  -- `K` 有界
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ y ∈ K, ‖y‖ ≤ R := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : bndParam m)
    exact ⟨r, fun y hy => by
      have h1 := hr hy
      rwa [Metric.mem_closedBall, dist_eq_norm, sub_zero] at h1⟩
  set M : ℝ := max (N : ℝ) R with hMdef
  have hM0 : (0 : ℝ) ≤ M := le_trans (Nat.cast_nonneg N) (le_max_left _ _)
  have hNM : (N : ℝ) ≤ M := le_max_left _ _
  have hRM : R ≤ M := le_max_right _ _
  have hbox : IsCompact (sliceBox (m := m) i M) := isCompact_sliceBox i hM0
  have hboxmeas : MeasurableSet (sliceBox (m := m) i M) := hbox.measurableSet
  have hboxfin : ∫⁻ x in sliceBox (m := m) i M, ENNReal.ofReal ‖u x‖ < ∞ := by
    have hInt : IntegrableOn u (sliceBox (m := m) i M) volume := hu.integrableOn_isCompact hbox
    have h1 : ∫⁻ x, ‖u x‖ₑ ∂(volume.restrict (sliceBox (m := m) i M)) < ∞ := hInt.2
    simpa only [ofReal_norm] using h1
  -- 双积分估计
  have hdouble : ∫⁻ y in K, ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
        ENNReal.ofReal ‖u (bndPoint (n := m) i t y)‖
      ≤ ∫⁻ x in sliceBox (m := m) i M, ENNReal.ofReal ‖u x‖ := by
    have hg : Measurable fun x => (sliceBox (m := m) i M).indicator
        (fun x => ENNReal.ofReal ‖u x‖) x :=
      (hmeas.norm.ennreal_ofReal).indicator hboxmeas
    have hT := bnd_lintegral_slab' (n := m) i (s := Set.Icc (-(N : ℝ)) (N : ℝ))
      measurableSet_Icc hg
    have hleft : ∫⁻ x in bndSlab (n := m) i (Set.Icc (-(N : ℝ)) (N : ℝ)),
        (sliceBox (m := m) i M).indicator (fun x => ENNReal.ofReal ‖u x‖) x
        = ∫⁻ x in (sliceBox (m := m) i M) ∩
            bndSlab (n := m) i (Set.Icc (-(N : ℝ)) (N : ℝ)), ENNReal.ofReal ‖u x‖ := by
      rw [← lintegral_indicator (measurableSet_bndSlab i measurableSet_Icc)]
      rw [← lintegral_indicator (hboxmeas.inter (measurableSet_bndSlab i measurableSet_Icc))]
      refine lintegral_congr fun x => ?_
      rw [indicator_indicator, Set.inter_comm]
    rw [← lintegral_indicator hK.measurableSet]
    calc ∫⁻ y, K.indicator (fun y => ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
            ENNReal.ofReal ‖u (bndPoint (n := m) i t y)‖) y
        ≤ ∫⁻ y, ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
            (sliceBox (m := m) i M).indicator (fun x => ENNReal.ofReal ‖u x‖)
              (bndPoint (n := m) i t y) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ K
          · rw [Set.indicator_of_mem hy]
            calc ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ), ENNReal.ofReal ‖u (bndPoint (n := m) i t y)‖
                = ∫⁻ t, (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator
                    (fun t => ENNReal.ofReal ‖u (bndPoint (n := m) i t y)‖) t :=
                  (lintegral_indicator measurableSet_Icc _).symm
              _ ≤ ∫⁻ t, (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator
                    (fun t => (sliceBox (m := m) i M).indicator (fun x => ENNReal.ofReal ‖u x‖)
                      (bndPoint (n := m) i t y)) t := by
                  refine lintegral_mono fun t => ?_
                  by_cases ht : t ∈ Set.Icc (-(N : ℝ)) (N : ℝ)
                  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht,
                      Set.indicator_of_mem (show bndPoint (n := m) i t y ∈
                        sliceBox (m := m) i M from by
                        rw [hMdef]
                        exact bndPoint_mem_sliceBox (m := m) (i := i) (N := (N : ℝ))
                          (M := max (N : ℝ) R) (K := R) hNM hRM (hR y hy) ht)]
                  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
              _ = ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
                    (sliceBox (m := m) i M).indicator (fun x => ENNReal.ofReal ‖u x‖)
                      (bndPoint (n := m) i t y) := lintegral_indicator measurableSet_Icc _
          · rw [Set.indicator_of_notMem hy]
            exact bot_le
      _ = ∫⁻ x in bndSlab (n := m) i (Set.Icc (-(N : ℝ)) (N : ℝ)),
            (sliceBox (m := m) i M).indicator (fun x => ENNReal.ofReal ‖u x‖) x := hT.symm
      _ = ∫⁻ x in (sliceBox (m := m) i M) ∩
            bndSlab (n := m) i (Set.Icc (-(N : ℝ)) (N : ℝ)), ENNReal.ofReal ‖u x‖ := hleft
      _ ≤ ∫⁻ x in sliceBox (m := m) i M, ENNReal.ofReal ‖u x‖ :=
          lintegral_mono_set Set.inter_subset_left
  refine ⟨hAE.mono_measure Measure.restrict_le_self, ?_⟩
  have h1 : ∫⁻ y in K, ENNReal.ofReal ‖∫ t, u (bndPoint (n := m) i t y) * φ t‖
      ≤ ENNReal.ofReal C' * ∫⁻ y in K, ∫⁻ t in Set.Icc (-(N : ℝ)) (N : ℝ),
          ENNReal.ofReal ‖u (bndPoint (n := m) i t y)‖ := by
    refine le_trans (lintegral_mono hbound) (le_of_eq (lintegral_const_mul'' _ ?_))
    exact hAEint.mono_measure Measure.restrict_le_self
  have hfin : ∫⁻ y in K, ENNReal.ofReal ‖∫ t, u (bndPoint (n := m) i t y) * φ t‖ < ∞ := by
    refine lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact lt_of_le_of_lt hdouble hboxfin
  simpa only [ofReal_norm, MeasureTheory.HasFiniteIntegral] using hfin

/-- **固定试验函数的切片弱导数恒等式**：对几乎每个横向点 `y`，

`∫ t, u (bndPoint i t y) ψ'(t) = -∫ t, g (bndPoint i t y) ψ(t)`。

证明：令 `A y, B y` 为两端的积分。由 `fubini_prodTest_eq` 得
`∫ y, A y χ(y) = -∫ y, B y χ(y)`（一切试验 `χ`）；由 `locallyIntegrable_sliceIntegral`
得 `A, B` 局部可积，故 `A+B` 局部可积；再用横向变分法基本引理
`ae_eq_zero_of_forall_integral_mul_eq_zero_fin` 得 `A + B =ᵐ 0`。 -/
theorem ae_slice_hasWeakDeriv_fixed {u g : traceRn (m + 1) → ℝ} {i : Fin (m + 1)}
    (h : HasWeakDeriv u g i) (hmeasu : Measurable u) (hmeasg : Measurable g)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ) :
    ∀ᵐ y ∂(volume : Measure (bndParam m)),
      (∫ t, u (bndPoint (n := m) i t y) * deriv ψ t)
        = -(∫ t, g (bndPoint (n := m) i t y) * ψ t) := by
  set A : bndParam m → ℝ := fun y => ∫ t, u (bndPoint (n := m) i t y) * deriv ψ t with hA
  set B : bndParam m → ℝ := fun y => ∫ t, g (bndPoint (n := m) i t y) * ψ t with hB
  have hcd : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hlocA : LocallyIntegrable A volume :=
    locallyIntegrable_sliceIntegral h.1 hmeasu i hcd hψc.deriv
  have hlocB : LocallyIntegrable B volume :=
    locallyIntegrable_sliceIntegral h.2.1 hmeasg i hψ.continuous hψc
  have hloc : LocallyIntegrable (fun y => A y + B y) volume := hlocA.add hlocB
  have hint : ∀ χ : bndParam m → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) χ → HasCompactSupport χ →
      ∫ y, (A y + B y) * χ y = 0 := by
    intro χ hχ hχc
    have hmain := fubini_prodTest_eq h hψ hχ hψc hχc
    have hIA : Integrable (fun y => A y * χ y) volume := by
      simpa only [smul_eq_mul] using
        hlocA.integrable_smul_right_of_hasCompactSupport hχ.continuous hχc
    have hIB : Integrable (fun y => B y * χ y) volume := by
      simpa only [smul_eq_mul] using
        hlocB.integrable_smul_right_of_hasCompactSupport hχ.continuous hχc
    have hsplit : (fun y => (A y + B y) * χ y)
        = fun y => A y * χ y + B y * χ y := by
      funext y
      ring
    rw [hsplit, integral_add hIA hIB, hmain]
    ring
  have hzero : (fun y => A y + B y) =ᵐ[volume] 0 :=
    ae_eq_zero_of_forall_integral_mul_eq_zero_fin hloc hint
  filter_upwards [hzero] with y hy
  have hy' : A y + B y = 0 := hy
  change A y = -B y
  linarith

end SliceFubini


/-! ## 6'. 可数 `C¹` 稠密试验函数族（`lineIntegral_ae_slice_hasWeakDeriv` 的准备）

这一段把 `lineIntegral_ae_slice_hasWeakDeriv` 的证明所需的全部工具造出来：

* `polyAnti`：多项式的原函数（`(polyAnti p).derivative = p`）；
* `cutAt R`：中心 `0`、内半径 `R`、外半径 `2R` 的光滑截断（`ContDiffBump`）；
* `testFamily M q c`：可数族成员 `t ↦ β_{M+1}(t) · ((polyAnti q)(t) + c)`（`q` 为有理系数多项式）；
* `exists_rat_poly_near`：实系数多项式在紧区间上可被有理系数多项式一致逼近；
* `exists_testFamily_near`：**稠密性**——任意紧支撑光滑 `ψ` 可被 `testFamily` 的成员在
  `C¹` 意义下（`‖ψ - φ‖_∞ < ε` 且 `‖ψ' - φ'‖_∞ < ε`）逼近，且支撑半径固定；
* `abs_integral_mul_le`：`|∫ F·H| ≤ C·∫_{[-R,R]} |F|`（`|H| ≤ C`、`H` 支在 `[-R,R]` 内）；
* `ae_slice_eq_of_ae_eq`：`v =ᵐ v'` ⟹ 几乎每个切片上 `v ∘ line =ᵐ v' ∘ line`。
-/

set_option maxHeartbeats 4000000

open scoped Polynomial
open Filter

/-! ## 多项式原函数 -/

/-- 多项式原函数。 -/
noncomputable def polyAnti (p : ℝ[X]) : ℝ[X] :=
  p.sum fun n a => Polynomial.C (a / (n + 1)) * Polynomial.X ^ (n + 1)

/-- 单项式的原函数的导数：`d/dt (a/(n+1))·t^{n+1} = a·t^n`。 -/
theorem derivative_mono_term (n : ℕ) (a : ℝ) :
    Polynomial.derivative (Polynomial.C (a / (n + 1)) * Polynomial.X ^ (n + 1))
      = Polynomial.C a * Polynomial.X ^ n := by
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  rw [show n + 1 - 1 = n from by omega]
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 1
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- 多项式写成系数与单项式之和：`∑_{n ∈ support} C (coeff n) * X^n = p`。 -/
theorem sum_C_coeff_eq (p : ℝ[X]) :
    (∑ n ∈ p.support, Polynomial.C (p.coeff n) * Polynomial.X ^ n) = p := by
  simpa only [Polynomial.sum_def] using Polynomial.sum_C_mul_X_pow_eq p

/-- **原函数确实是原函数**：`(polyAnti p).derivative = p`。 -/
theorem derivative_polyAnti (p : ℝ[X]) : (polyAnti p).derivative = p := by
  have h1 : (polyAnti p).derivative
      = ∑ n ∈ p.support, Polynomial.C (p.coeff n) * Polynomial.X ^ n := by
    rw [polyAnti, Polynomial.sum_def, Polynomial.derivative_sum]
    exact Finset.sum_congr rfl fun n _ => derivative_mono_term n (p.coeff n)
  rw [h1, sum_C_coeff_eq]

/-- `polyAnti p` 在 `t` 处的导数是 `p.eval t`。 -/
theorem hasDerivAt_polyAnti (p : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun s => (polyAnti p).eval s) (p.eval t) t := by
  have h := (polyAnti p).hasDerivAt t
  rwa [derivative_polyAnti] at h

/-- 多项式的原函数是 `C^∞` 的。 -/
theorem contDiff_polyAnti (p : ℝ[X]) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun s => (polyAnti p).eval s) := by
  have h := Polynomial.contDiff_aeval (𝕜 := ℝ) (f := polyAnti p) (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞))
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h

/-- 多项式的原函数连续。 -/
theorem continuous_polyAnti (p : ℝ[X]) : Continuous (fun s => (polyAnti p).eval s) :=
  (contDiff_polyAnti p).continuous

/-- 有理系数多项式提升为实系数多项式（沿 `ℚ → ℝ` 环同态取系数）。 -/
noncomputable def ratToReal (q : ℚ[X]) : ℝ[X] := q.map (algebraMap ℚ ℝ)

noncomputable def cutAt (R : ℝ) (hR : 0 < R) : ℝ → ℝ :=
  ⇑(⟨R, 2 * R, hR, by linarith⟩ : ContDiffBump (0 : ℝ))

/-- `cutAt R` 是 `C^∞` 的。 -/
theorem cutAt_contDiff (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (cutAt R hR) :=
  ContDiffBump.contDiff (f := ⟨R, 2 * R, hR, by linarith⟩) (n := ⊤)

/-- `cutAt R` 在内半径 `R` 上恒等于 `1`。 -/
theorem cutAt_one (R : ℝ) (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : cutAt R hR t = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, cutAt] using ht

/-- `cutAt R` 在外半径 `2R` 之外恒等于 `0`。 -/
theorem cutAt_zero (R : ℝ) (hR : 0 < R) {t : ℝ} (ht : 2 * R ≤ |t|) : cutAt R hR t = 0 := by
  apply ContDiffBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  exact ht

/-- `cutAt R` 非负。 -/
theorem cutAt_nonneg (R : ℝ) (hR : 0 < R) (t : ℝ) : 0 ≤ cutAt R hR t :=
  ContDiffBump.nonneg (f := ⟨R, 2 * R, hR, by linarith⟩) (x := t)

/-- `cutAt R` 不超过 `1`。 -/
theorem cutAt_le_one (R : ℝ) (hR : 0 < R) (t : ℝ) : cutAt R hR t ≤ 1 :=
  ContDiffBump.le_one (f := ⟨R, 2 * R, hR, by linarith⟩) (x := t)

/-- `cutAt R` 有紧支撑。 -/
theorem hasCompactSupport_cutAt (R : ℝ) (hR : 0 < R) : HasCompactSupport (cutAt R hR) :=
  ContDiffBump.hasCompactSupport (f := ⟨R, 2 * R, hR, by linarith⟩)

/-- `cutAt R` 的导数在外半径之外为零。 -/
theorem cutAt_deriv_zero (R : ℝ) (hR : 0 < R) {t : ℝ} (ht : 2 * R < |t|) :
    deriv (cutAt R hR) t = 0 := by
  have hopen : IsOpen {s : ℝ | 2 * R < |s|} := isOpen_lt continuous_const continuous_abs
  have h : (cutAt R hR) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact cutAt_zero R hR (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

/-- `cutAt R` 的导数在内半径之内为零（该处 `cutAt R ≡ 1`）。 -/
theorem cutAt_deriv_zero_of_lt (R : ℝ) (hR : 0 < R) {t : ℝ} (ht : |t| < R) :
    deriv (cutAt R hR) t = 0 := by
  have hball : Metric.ball (0 : ℝ) R ∈ 𝓝 t := by
    apply Metric.isOpen_ball.mem_nhds
    simpa [Metric.mem_ball, Real.dist_eq, dist_eq_norm] using ht
  have h : (cutAt R hR) =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
    filter_upwards [hball] with s hs
    refine cutAt_one R hR ?_
    have h1 : |s| < R := by simpa [Metric.mem_ball, Real.dist_eq, dist_eq_norm] using hs
    exact le_of_lt h1
  rw [h.deriv_eq, deriv_const]

/-- `cutAt R` 的导数有界。 -/
theorem exists_bound_deriv_cutAt (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |deriv (cutAt R hR) t| ≤ C := by
  have hcont : Continuous (deriv (cutAt R hR)) :=
    (cutAt_contDiff R hR).continuous_deriv (by simp)
  have hsupp : HasCompactSupport (deriv (cutAt R hR)) :=
    hasCompactSupport_cutAt R hR |>.deriv
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ tsupport (deriv (cutAt R hR))
  · have h1 : ‖deriv (cutAt R hR) t‖ ≤ C := hC t ht
    rw [Real.norm_eq_abs] at h1
    exact le_trans h1 (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
    exact le_max_right _ _

/-- 可数试验函数族的成员：`t ↦ β_{M+1}(t) · ((polyAnti q)(t) + c)`。 -/
noncomputable def testFamily (M : ℕ) (q : ℚ[X]) (c : ℚ) : ℝ → ℝ :=
  fun t => cutAt ((M : ℝ) + 1) (by positivity) t * ((polyAnti (ratToReal q)).eval t + (c : ℝ))

/-- 试验函数族成员是 `C^∞` 的。 -/
theorem contDiff_testFamily (M : ℕ) (q : ℚ[X]) (c : ℚ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (testFamily M q c) := by
  unfold testFamily
  exact (cutAt_contDiff _ _).mul ((contDiff_polyAnti _).add contDiff_const)

/-- 试验函数族成员有紧支撑。 -/
theorem hasCompactSupport_testFamily (M : ℕ) (q : ℚ[X]) (c : ℚ) :
    HasCompactSupport (testFamily M q c) := by
  have h1 : HasCompactSupport (cutAt ((M : ℝ) + 1) (by positivity)) :=
    hasCompactSupport_cutAt _ _
  unfold testFamily
  exact h1.mul_right

/-- `ℚ` 在 `ℝ` 中稠密（ε 形式）。 -/
theorem exists_rat_abs_sub_lt (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ, |x - (q : ℝ)| < δ := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
  exact ⟨q, by rw [abs_lt]; constructor <;> linarith⟩

/-- **有理系数多项式逼近**：实系数多项式在紧区间 `[-K,K]` 上可被有理系数多项式一致逼近。 -/
theorem exists_rat_poly_near (p : ℝ[X]) {K ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ[X], ∀ t : ℝ, |t| ≤ K → |p.eval t - (ratToReal q).eval t| < ε := by
  classical
  set T : ℝ := max 1 |K| with hT
  have hT1 : (1 : ℝ) ≤ T := le_max_left _ _
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT1
  set D : ℝ := (p.support.card : ℝ) * T ^ p.natDegree with hD
  have hD0 : (0 : ℝ) ≤ D := by positivity
  set δ : ℝ := ε / (2 * D + 2) with hδdef
  have hδ : 0 < δ := by positivity
  choose m hm using fun n : ℕ => exists_rat_abs_sub_lt (p.coeff n) hδ
  refine ⟨∑ n ∈ p.support, Polynomial.C (m n) * Polynomial.X ^ n, ?_⟩
  have hmap : ratToReal (∑ n ∈ p.support, Polynomial.C (m n) * Polynomial.X ^ n)
      = ∑ n ∈ p.support, Polynomial.C (m n : ℝ) * Polynomial.X ^ n := by
    simp [ratToReal, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]
  intro t ht
  have hpt : p.eval t = ∑ n ∈ p.support, p.coeff n * t ^ n := by
    conv_lhs => rw [← sum_C_coeff_eq p]
    rw [Polynomial.eval_finsetSum]
    simp
  have hqt : (ratToReal (∑ n ∈ p.support, Polynomial.C (m n) * Polynomial.X ^ n)).eval t
      = ∑ n ∈ p.support, (m n : ℝ) * t ^ n := by
    rw [hmap, Polynomial.eval_finsetSum]
    simp
  rw [hpt, hqt, ← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ p.support, |(p.coeff n * t ^ n - (m n : ℝ) * t ^ n)| ≤ δ * T ^ p.natDegree := by
    intro n hn
    have h1 : |p.coeff n * t ^ n - (m n : ℝ) * t ^ n| = |p.coeff n - (m n : ℝ)| * |t| ^ n := by
      rw [← sub_mul, abs_mul, abs_pow]
    have h2 : |p.coeff n - (m n : ℝ)| < δ := hm n
    have h3 : |t| ^ n ≤ T ^ p.natDegree := by
      have htT : |t| ≤ T := le_trans (le_trans ht (le_abs_self K)) (le_max_right _ _)
      have hnle : n ≤ p.natDegree := by
        by_contra h
        push_neg at h
        exact absurd (Polynomial.coeff_eq_zero_of_natDegree_lt h) (Polynomial.mem_support_iff.mp hn)
      calc |t| ^ n ≤ T ^ n := pow_le_pow_left₀ (abs_nonneg t) htT n
        _ ≤ T ^ p.natDegree := pow_le_pow_right₀ hT1 hnle
    rw [h1]
    exact mul_le_mul (le_of_lt h2) h3 (by positivity) (le_of_lt hδ)
  have hsum : |∑ n ∈ p.support, (p.coeff n * t ^ n - (m n : ℝ) * t ^ n)|
      ≤ ∑ n ∈ p.support, δ * T ^ p.natDegree := by
    calc |∑ n ∈ p.support, (p.coeff n * t ^ n - (m n : ℝ) * t ^ n)|
        ≤ ∑ n ∈ p.support, |p.coeff n * t ^ n - (m n : ℝ) * t ^ n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ p.support, δ * T ^ p.natDegree := Finset.sum_le_sum hterm
  have hcard : ∑ _n ∈ p.support, δ * T ^ p.natDegree = δ * D := by
    rw [Finset.sum_const, hD, nsmul_eq_mul]
    ring
  have hfin : δ * D ≤ ε / 2 := by
    rw [hδdef, div_mul_eq_mul_div]
    have h2D : (0 : ℝ) < 2 * D + 2 := by positivity
    field_simp
    nlinarith [hD0, hε.le]
  calc |∑ n ∈ p.support, (p.coeff n * t ^ n - (m n : ℝ) * t ^ n)|
      ≤ ∑ n ∈ p.support, δ * T ^ p.natDegree := hsum
    _ = δ * D := hcard
    _ ≤ ε / 2 := hfin
    _ < ε := by linarith

/-- 区间积分的基本界：`|∫_a^b f| ≤ C(b-a)`（当 `|f| ≤ C` 于 `[a,b]` 上）。 -/
theorem abs_intervalIntegral_le_of_bound {f : ℝ → ℝ} (hf : Continuous f) {a b C : ℝ}
    (hab : a ≤ b) (hC : ∀ s ∈ Set.Icc a b, |f s| ≤ C) :
    |∫ s in a..b, f s| ≤ C * (b - a) := by
  have h1 : |∫ s in a..b, f s| ≤ ∫ s in a..b, |f s| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have h2 : ∫ s in a..b, |f s| ≤ ∫ s in a..b, C := by
    refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const ?_
    · exact hf.abs.intervalIntegrable a b
    · intro x hx
      exact hC x hx
  have h3 : (∫ s in a..b, C) = C * (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  calc |∫ s in a..b, f s| ≤ ∫ s in a..b, |f s| := h1
    _ ≤ ∫ s in a..b, C := h2
    _ = C * (b - a) := h3

/-- `C¹` 逼近（固定支撑半径）。 -/
theorem exists_testFamily_near (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hψc : HasCompactSupport ψ) :
    ∃ M : ℕ,
      (∀ t, (M : ℝ) + 1 ≤ |t| → ψ t = 0) ∧
      (∀ t, (M : ℝ) + 1 ≤ |t| → deriv ψ t = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (q : ℚ[X]) (c : ℚ),
        (∀ t, |ψ t - testFamily M q c t| < ε) ∧
        (∀ t, |deriv ψ t - deriv (testFamily M q c) t| < ε) := by
  classical
  obtain ⟨Rb, hRb⟩ := hψc.isBounded.subset_closedBall (0 : ℝ)
  have hRb' : ∀ x : ℝ, x ∈ tsupport ψ → |x| ≤ Rb := by
    intro x hx
    have h1 := hRb hx
    simpa using h1
  set M : ℕ := ⌈max Rb 0⌉₊ + 1 with hMdef
  set r : ℝ := (M : ℝ) + 1 with hrdef
  have hMr : (M : ℝ) = r - 1 := by rw [hrdef]; ring
  have hr2 : (2 : ℝ) ≤ r := by
    have h1 : (0 : ℝ) ≤ (⌈max Rb 0⌉₊ : ℝ) := Nat.cast_nonneg _
    rw [hrdef, hMdef]
    push_cast
    linarith
  have hr0 : (0 : ℝ) < r := by linarith
  have hRr : Rb ≤ r - 2 := by
    have h1 : (⌈max Rb 0⌉₊ : ℝ) = r - 2 := by
      rw [hrdef, hMdef]; push_cast; ring
    have h2 : Rb ≤ (⌈max Rb 0⌉₊ : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
    linarith
  have hRr' : Rb < r := by linarith
  set β : ℝ → ℝ := cutAt r hr0 with hβ
  have hβ1 : ∀ t : ℝ, |t| ≤ r → β t = 1 := fun t ht => cutAt_one r hr0 ht
  have hβ0 : ∀ t : ℝ, 2 * r ≤ |t| → β t = 0 := fun t ht => cutAt_zero r hr0 ht
  have hψzero : ∀ t : ℝ, r ≤ |t| → ψ t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ tsupport ψ := subset_tsupport _ (by simpa [Function.mem_support] using hne)
    have h1 := hRb' t hmem
    linarith
  have hψderiv0 : ∀ t : ℝ, r ≤ |t| → deriv ψ t = 0 := by
    intro t ht
    have hmem : t ∉ tsupport ψ := by
      intro h
      have h1 := hRb' t h
      linarith
    have h : ψ =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen (tsupport ψ)ᶜ := isClosed_tsupport ψ |>.isOpen_compl
      filter_upwards [hopen.mem_nhds hmem] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    rw [h.deriv_eq, deriv_const]
  obtain ⟨Cb, hCb0, hCb⟩ := exists_bound_deriv_cutAt r hr0
  set K : ℝ := (1 + Cb) * (2 + 8 * r) + 1 with hKdef
  have hKC : 1 + Cb ≤ K := by
    rw [hKdef]
    nlinarith [hCb0, hr0, mul_nonneg hCb0 (by linarith : (0:ℝ) ≤ 2 + 8 * r)]
  have hKr : 2 + 8 * r ≤ K := by
    rw [hKdef]; nlinarith [hCb0, hr0, mul_nonneg hCb0 (by linarith : (0:ℝ) ≤ 2 + 8 * r)]
  have hKC2 : (1 + Cb) * (2 + 8 * r) ≤ K := by rw [hKdef]; linarith
  have hK2 : (2 : ℝ) ≤ K := by
    rw [hKdef]
    nlinarith [mul_nonneg hCb0 (by linarith : (0:ℝ) ≤ 2 + 8 * r), hr0]
  have hMr2 : (M : ℝ) + 1 = r := by rw [hrdef]
  refine ⟨M, ?_, ?_, fun ε hε => ?_⟩
  · intro t ht
    rw [hMr2] at ht
    exact hψzero t ht
  · intro t ht
    rw [hMr2] at ht
    exact hψderiv0 t ht
  set δ : ℝ := ε / (8 * K) with hδdef
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδK : δ * K = ε / 8 := by
    rw [hδdef]; field_simp
  have hcont : ContinuousOn (deriv ψ) (Set.Icc (-(2 * r)) (2 * r)) :=
    (hψ.continuous_deriv (by simp)).continuousOn
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-(2 * r)) (2 * r) (deriv ψ) hcont δ hδ
  obtain ⟨q, hq⟩ := exists_rat_poly_near p (K := 2 * r) hδ
  obtain ⟨c, hc⟩ := exists_rat_abs_sub_lt (ψ (-(2 * r)) - (polyAnti (ratToReal q)).eval (-(2 * r))) hδ
  refine ⟨q, c, ?_, ?_⟩
  · -- 值估计
    intro t
    have htf : testFamily M q c t = β t * ((polyAnti (ratToReal q)).eval t + (c : ℝ)) := by
      simp only [testFamily, hβ, ← hrdef]
    rw [htf]
    set Q : ℝ → ℝ := fun s => (polyAnti (ratToReal q)).eval s + (c : ℝ) with hQ
    have hQderiv : ∀ s : ℝ, HasDerivAt Q ((ratToReal q).eval s) s := by
      intro s
      exact (hasDerivAt_polyAnti _ s).add_const _
    have hQm : |Q (-(2 * r)) - ψ (-(2 * r))| < δ := by
      have h1 : |ψ (-(2 * r)) - (polyAnti (ratToReal q)).eval (-(2 * r)) - (c : ℝ)| < δ := hc
      have h2 : Q (-(2 * r)) - ψ (-(2 * r))
          = -(ψ (-(2 * r)) - (polyAnti (ratToReal q)).eval (-(2 * r)) - (c : ℝ)) := by
        simp only [hQ]; ring
      rw [h2, abs_neg]
      exact h1
    have hQdiff : ∀ s ∈ Set.Icc (-(2 * r)) (2 * r), |Q s - ψ s| ≤ δ * (2 + 8 * r) := by
      intro s hs
      have hGderiv : ∀ u : ℝ, HasDerivAt (fun x => Q x - ψ x) ((ratToReal q).eval u - deriv ψ u) u := by
        intro u
        exact (hQderiv u).sub ((hψ.differentiable (by simp)).differentiableAt.hasDerivAt)
      have hGcont : Continuous fun u : ℝ => (ratToReal q).eval u - deriv ψ u :=
        (Polynomial.continuous _).sub (hψ.continuous_deriv (by simp))
      have hFTC : (Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))
          = ∫ u in (-(2 * r))..s, ((ratToReal q).eval u - deriv ψ u) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hGderiv u)
          (hGcont.intervalIntegrable _ _)).symm
      have hs2 : -(2 * r) ≤ s := hs.1
      have hbound : ∀ u ∈ Set.Icc (-(2 * r)) s,
          |(ratToReal q).eval u - deriv ψ u| ≤ 2 * δ := by
        intro u hu
        have h1 : |p.eval u - deriv ψ u| < δ := hp u (by
          rw [Set.mem_Icc]; constructor <;> linarith [hu.1, hu.2, hs.1, hs.2])
        have h2 : |p.eval u - (ratToReal q).eval u| < δ := hq u (by
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hs.1, hs.2])
        have h3 : |(ratToReal q).eval u - deriv ψ u|
            ≤ |(ratToReal q).eval u - p.eval u| + |p.eval u - deriv ψ u| := by
          have := abs_add_le (α := ℝ) ((ratToReal q).eval u - p.eval u) (p.eval u - deriv ψ u)
          have heq : (ratToReal q).eval u - p.eval u + (p.eval u - deriv ψ u)
              = (ratToReal q).eval u - deriv ψ u := by ring
          rwa [heq] at this
        rw [abs_sub_comm (p.eval u)] at h2
        linarith
      have hint : |∫ u in (-(2 * r))..s, ((ratToReal q).eval u - deriv ψ u)|
          ≤ (2 * δ) * (s - (-(2 * r))) :=
        abs_intervalIntegral_le_of_bound hGcont hs2 hbound
      have h1 : |(Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))| ≤ (2 * δ) * (s - (-(2 * r))) := by
        rw [hFTC]; exact hint
      have hlen : s - (-(2 * r)) ≤ 4 * r := by linarith [hs.2]
      have h2 : |(Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))| ≤ δ * (1 + 8 * r) := by
        calc |(Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))| ≤ (2 * δ) * (s - (-(2 * r))) := h1
          _ ≤ (2 * δ) * (4 * r) := by nlinarith [hδ]
          _ = 8 * r * δ := by ring
          _ ≤ δ * (1 + 8 * r) := by nlinarith [hδ]
      have h3 : |Q (-(2 * r)) - ψ (-(2 * r))| < δ := hQm
      have habs : |Q s - ψ s| ≤ |(Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))|
          + |Q (-(2 * r)) - ψ (-(2 * r))| := by
        have hGG : Q s - ψ s = ((Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r))))
            + (Q (-(2 * r)) - ψ (-(2 * r))) := by ring
        rw [hGG]
        simpa [abs_neg] using abs_add_le (α := ℝ)
          ((Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))) (Q (-(2 * r)) - ψ (-(2 * r)))
      calc |Q s - ψ s| ≤ |(Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))|
            + |Q (-(2 * r)) - ψ (-(2 * r))| := habs
        _ ≤ δ * (1 + 8 * r) + δ := add_le_add h2 (le_of_lt h3)
        _ = δ * (2 + 8 * r) := by ring
    have h1 : ψ t - β t * Q t = (1 - β t) * ψ t + β t * (ψ t - Q t) := by ring
    rw [h1]
    have h2 : (1 - β t) * ψ t = 0 := by
      by_cases ht : |t| ≤ r
      · rw [hβ1 t ht]; ring
      · push_neg at ht
        rw [hψzero t (le_of_lt ht), mul_zero]
    rw [h2, zero_add]
    have h3 : |β t * (ψ t - Q t)| < ε := by
      by_cases ht : |t| ≤ 2 * r
      · have hb1 : |β t| ≤ 1 := by
          rw [abs_of_nonneg (cutAt_nonneg r hr0 t)]
          exact cutAt_le_one r hr0 t
        have h4 : |ψ t - Q t| ≤ δ * (2 + 8 * r) := by
          rw [abs_sub_comm]
          exact hQdiff t (by rw [Set.mem_Icc]; constructor <;> linarith [abs_le.mp ht])
        calc |β t * (ψ t - Q t)| = |β t| * |ψ t - Q t| := abs_mul _ _
          _ ≤ 1 * (δ * (2 + 8 * r)) := by gcongr
          _ = δ * (2 + 8 * r) := by ring
          _ ≤ δ * K := by nlinarith [hδ, hKr]
          _ = ε / 8 := hδK
          _ < ε := by linarith
      · push_neg at ht
        rw [hβ0 t (le_of_lt ht), zero_mul, abs_zero]
        exact hε
    exact h3
  · -- 导数估计
    intro t
    set Q : ℝ → ℝ := fun s => (polyAnti (ratToReal q)).eval s + (c : ℝ) with hQ
    have hQderiv : ∀ s : ℝ, HasDerivAt Q ((ratToReal q).eval s) s := by
      intro s
      exact (hasDerivAt_polyAnti _ s).add_const _
    have htf : testFamily M q c = fun s => β s * Q s := by
      funext s
      simp only [testFamily, hβ, hQ, ← hrdef]
    have hderivφ : deriv (testFamily M q c) t = deriv β t * Q t + β t * (ratToReal q).eval t := by
      rw [htf]
      have h1 : HasDerivAt β (deriv β t) t :=
        ((cutAt_contDiff r hr0).differentiable (by simp)).differentiableAt.hasDerivAt
      exact (h1.mul (hQderiv t)).deriv
    have hQdiff : ∀ s ∈ Set.Icc (-(2 * r)) (2 * r), |Q s - ψ s| ≤ δ * (2 + 8 * r) := by
      intro s hs
      have hGderiv : ∀ u : ℝ, HasDerivAt (fun x => Q x - ψ x) ((ratToReal q).eval u - deriv ψ u) u := by
        intro u
        exact (hQderiv u).sub ((hψ.differentiable (by simp)).differentiableAt.hasDerivAt)
      have hGcont : Continuous fun u : ℝ => (ratToReal q).eval u - deriv ψ u :=
        (Polynomial.continuous _).sub (hψ.continuous_deriv (by simp))
      have hFTC : (Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))
          = ∫ u in (-(2 * r))..s, ((ratToReal q).eval u - deriv ψ u) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hGderiv u)
          (hGcont.intervalIntegrable _ _)).symm
      have hs2 : -(2 * r) ≤ s := hs.1
      have hbound : ∀ u ∈ Set.Icc (-(2 * r)) s,
          |(ratToReal q).eval u - deriv ψ u| ≤ 2 * δ := by
        intro u hu
        have h1 : |p.eval u - deriv ψ u| < δ := hp u (by
          rw [Set.mem_Icc]; constructor <;> linarith [hu.1, hu.2, hs.1, hs.2])
        have h2 : |p.eval u - (ratToReal q).eval u| < δ := hq u (by
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hs.1, hs.2])
        have h3 : |(ratToReal q).eval u - deriv ψ u|
            ≤ |(ratToReal q).eval u - p.eval u| + |p.eval u - deriv ψ u| := by
          have := abs_add_le (α := ℝ) ((ratToReal q).eval u - p.eval u) (p.eval u - deriv ψ u)
          have heq : (ratToReal q).eval u - p.eval u + (p.eval u - deriv ψ u)
              = (ratToReal q).eval u - deriv ψ u := by ring
          rwa [heq] at this
        rw [abs_sub_comm (p.eval u)] at h2
        linarith
      have hint : |∫ u in (-(2 * r))..s, ((ratToReal q).eval u - deriv ψ u)|
          ≤ (2 * δ) * (s - (-(2 * r))) :=
        abs_intervalIntegral_le_of_bound hGcont hs2 hbound
      have h1 : |(Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))| ≤ (2 * δ) * (s - (-(2 * r))) := by
        rw [hFTC]; exact hint
      have hlen : s - (-(2 * r)) ≤ 4 * r := by linarith [hs.2]
      have h2 : |(Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))| ≤ δ * (1 + 8 * r) := by
        calc |(Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))| ≤ (2 * δ) * (s - (-(2 * r))) := h1
          _ ≤ (2 * δ) * (4 * r) := by nlinarith [hδ]
          _ = 8 * r * δ := by ring
          _ ≤ δ * (1 + 8 * r) := by nlinarith [hδ]
      have h3 : |Q (-(2 * r)) - ψ (-(2 * r))| < δ := by
        have h1 : |ψ (-(2 * r)) - (polyAnti (ratToReal q)).eval (-(2 * r)) - (c : ℝ)| < δ := hc
        have h2 : Q (-(2 * r)) - ψ (-(2 * r))
            = -(ψ (-(2 * r)) - (polyAnti (ratToReal q)).eval (-(2 * r)) - (c : ℝ)) := by
          simp only [hQ]; ring
        rw [h2, abs_neg]
        exact h1
      have habs : |Q s - ψ s| ≤ |(Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))|
          + |Q (-(2 * r)) - ψ (-(2 * r))| := by
        have hGG : Q s - ψ s = ((Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r))))
            + (Q (-(2 * r)) - ψ (-(2 * r))) := by ring
        rw [hGG]
        simpa [abs_neg] using abs_add_le (α := ℝ)
          ((Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))) (Q (-(2 * r)) - ψ (-(2 * r)))
      calc |Q s - ψ s| ≤ |(Q s - ψ s) - (Q (-(2 * r)) - ψ (-(2 * r)))|
            + |Q (-(2 * r)) - ψ (-(2 * r))| := habs
        _ ≤ δ * (1 + 8 * r) + δ := add_le_add h2 (le_of_lt h3)
        _ = δ * (2 + 8 * r) := by ring
    have h2 : (1 - β t) * deriv ψ t = 0 := by
      by_cases ht : |t| ≤ r
      · rw [hβ1 t ht]; ring
      · push_neg at ht
        rw [hψderiv0 t (le_of_lt ht), mul_zero]
    have h4 : deriv β t * ψ t = 0 := by
      by_cases ht : |t| < r
      · rw [cutAt_deriv_zero_of_lt r hr0 ht, zero_mul]
      · push_neg at ht
        rw [hψzero t ht, mul_zero]
    have h3 : |β t| * |deriv ψ t - (ratToReal q).eval t| ≤ 2 * δ := by
      by_cases ht : |t| ≤ 2 * r
      · have hb1 : |β t| ≤ 1 := by
          rw [abs_of_nonneg (cutAt_nonneg r hr0 t)]
          exact cutAt_le_one r hr0 t
        have h5 : |deriv ψ t - (ratToReal q).eval t| ≤ 2 * δ := by
          have h6 : |(ratToReal q).eval t - deriv ψ t| < 2 * δ := by
            have h1 : |p.eval t - deriv ψ t| < δ := hp t (by
              rw [Set.mem_Icc]; constructor <;> linarith [abs_le.mp ht])
            have h2 : |p.eval t - (ratToReal q).eval t| < δ := hq t ht
            have h3 : |(ratToReal q).eval t - deriv ψ t|
                ≤ |(ratToReal q).eval t - p.eval t| + |p.eval t - deriv ψ t| := by
              have := abs_add_le (α := ℝ) ((ratToReal q).eval t - p.eval t) (p.eval t - deriv ψ t)
              have heq : (ratToReal q).eval t - p.eval t + (p.eval t - deriv ψ t)
                  = (ratToReal q).eval t - deriv ψ t := by ring
              rwa [heq] at this
            rw [abs_sub_comm (p.eval t)] at h2
            linarith
          rw [abs_sub_comm]
          exact le_of_lt h6
        calc |β t| * |deriv ψ t - (ratToReal q).eval t| ≤ 1 * (2 * δ) := by gcongr
          _ = 2 * δ := by ring
      · push_neg at ht
        rw [hβ0 t (le_of_lt ht), abs_zero, zero_mul]
        positivity
    have h6 : |deriv β t| * |Q t - ψ t| ≤ Cb * (δ * (2 + 8 * r)) := by
      by_cases ht : |t| ≤ 2 * r
      · have h7 : |Q t - ψ t| ≤ δ * (2 + 8 * r) :=
          hQdiff t (by rw [Set.mem_Icc]; constructor <;> linarith [abs_le.mp ht])
        exact mul_le_mul (hCb t) h7 (abs_nonneg _) hCb0
      · push_neg at ht
        rw [cutAt_deriv_zero r hr0 ht, abs_zero, zero_mul]
        positivity
    have hsplit : deriv ψ t - deriv (testFamily M q c) t
        = (1 - β t) * deriv ψ t + β t * (deriv ψ t - (ratToReal q).eval t)
          - deriv β t * (Q t - ψ t) - deriv β t * ψ t := by
      rw [hderivφ]; ring
    have hmid : |β t * (deriv ψ t - (ratToReal q).eval t) - deriv β t * (Q t - ψ t)|
        ≤ |β t| * |deriv ψ t - (ratToReal q).eval t| + |deriv β t| * |Q t - ψ t| := by
      have h1 : |β t * (deriv ψ t - (ratToReal q).eval t) - deriv β t * (Q t - ψ t)|
          ≤ |β t * (deriv ψ t - (ratToReal q).eval t)| + |deriv β t * (Q t - ψ t)| := by
        have := abs_add_le (α := ℝ)
          (β t * (deriv ψ t - (ratToReal q).eval t)) (-(deriv β t * (Q t - ψ t)))
        simpa only [abs_neg, sub_eq_add_neg] using this
      simpa only [abs_mul] using h1
    rw [hsplit, h2, h4]
    have hsimp : (0 : ℝ) + β t * (deriv ψ t - (ratToReal q).eval t)
        - deriv β t * (Q t - ψ t) - 0
        = β t * (deriv ψ t - (ratToReal q).eval t) - deriv β t * (Q t - ψ t) := by ring
    rw [hsimp]
    refine lt_of_le_of_lt (le_trans hmid (add_le_add h3 h6)) ?_
    have heq : 2 * δ + Cb * (δ * (2 + 8 * r)) = δ * (2 + Cb * (2 + 8 * r)) := by ring
    rw [heq]
    have h8 : 2 + Cb * (2 + 8 * r) ≤ 2 * K := by
      have h9 : Cb * (2 + 8 * r) ≤ (1 + Cb) * (2 + 8 * r) := by
        nlinarith [hCb0, hr0]
      nlinarith [h9, hKC2, hK2]
    have h10 : δ * (2 + Cb * (2 + 8 * r)) ≤ δ * (2 * K) := by gcongr
    calc δ * (2 + Cb * (2 + 8 * r)) ≤ δ * (2 * K) := h10
      _ = 2 * (δ * K) := by ring
      _ = 2 * (ε / 8) := by rw [hδK]
      _ < ε := by linarith

/-! ## 主定理：弱导数沿几乎每条直线的切片公式 -/

/-- 与有界、支撑在 `[-R,R]` 内的函数相乘后积分的界。 -/
theorem abs_integral_mul_le {F H : ℝ → ℝ} {R C : ℝ} (hR : 0 ≤ R)
    (hH : ∀ t, |H t| ≤ C) (hH0 : ∀ t, R < |t| → H t = 0)
    (hHmeas : AEStronglyMeasurable H volume)
    (hF : IntegrableOn F (Set.Icc (-R) R) volume) :
    |∫ t, F t * H t| ≤ C * ∫ t in Set.Icc (-R) R, |F t| := by
  have h_eq : ∫ t, F t * H t = ∫ t in Set.Icc (-R) R, F t * H t := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have hz : H t = 0 := by
        apply hH0
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp only [hz, mul_zero]
  rw [h_eq]
  have hFH : IntegrableOn (fun t => F t * H t) (Set.Icc (-R) R) volume :=
    hF.mul_bdd (hHmeas.mono_measure Measure.restrict_le_self)
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hH t)
  have habs : IntegrableOn (fun t => |F t| * |H t|) (Set.Icc (-R) R) volume :=
    hFH.norm.congr (ae_of_all _ fun t => by simp only [Real.norm_eq_abs, abs_mul])
  have hFabs : IntegrableOn (fun t => |F t| * C) (Set.Icc (-R) R) volume :=
    hF.norm.mul_const C
  calc |∫ t in Set.Icc (-R) R, F t * H t|
      ≤ ∫ t in Set.Icc (-R) R, ‖F t * H t‖ := abs_integral_le_integral_abs
    _ = ∫ t in Set.Icc (-R) R, |F t| * |H t| := by
        refine setIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
        rw [Real.norm_eq_abs, abs_mul]
    _ ≤ ∫ t in Set.Icc (-R) R, |F t| * C := by
        refine setIntegral_mono_on_ae habs hFabs measurableSet_Icc ?_
        filter_upwards with t _
        exact mul_le_mul_of_nonneg_left (hH t) (abs_nonneg (F t))
    _ = C * ∫ t in Set.Icc (-R) R, |F t| := by
        rw [integral_mul_const]
        ring

/-- `testFamily` 的截断函数形式（把参数 `M` 换成任意满足 `r = M+1` 的半径 `r`）。 -/
theorem testFamily_eq_cut (M : ℕ) (q : ℚ[X]) (c : ℚ) {r : ℝ} (hr : 0 < r)
    (hrM : r = (M : ℝ) + 1) :
    testFamily M q c = fun s => cutAt r hr s * ((polyAnti (ratToReal q)).eval s + (c : ℝ)) := by
  funext s
  simp only [testFamily, ← hrM]

/-- **切片传递**：几乎处处相等的函数的切片也几乎处处相等。 -/
theorem ae_slice_eq_of_ae_eq {v v' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {i : Fin (m + 1)}
    (hv : v =ᵐ[volume] v') :
    ∀ᵐ y ∂(volume : Measure (bndParam m)),
      (fun t => v (bndPoint (n := m) i t y)) =ᵐ[volume] (fun t => v' (bndPoint (n := m) i t y)) := by
  obtain ⟨B, hBsub, hBmeas, hBnull⟩ :=
    exists_measurable_superset_of_null (show volume {x | v x ≠ v' x} = 0 from hv)
  have hmp : MeasurePreserving (bndSplitEquiv' i).symm (volume.prod volume) volume :=
    MeasurePreserving.symm (bndSplitEquiv' i) (bnd_measurePreserving_split' i)
  have hset : (volume.prod volume) {p : bndParam m × ℝ | bndPoint (n := m) i p.2 p.1 ∈ B} = 0 := by
    have heq : {p : bndParam m × ℝ | bndPoint (n := m) i p.2 p.1 ∈ B}
        = (bndSplitEquiv' i).symm ⁻¹' B := by
      ext p
      rw [Set.mem_setOf_eq, Set.mem_preimage, bndSplitEquiv'_symm_apply]
    rw [heq, hmp.measure_preimage hBmeas.nullMeasurableSet, hBnull]
  have h2 : ∀ᵐ p ∂(volume.prod volume),
      bndPoint (n := m) i p.2 p.1 ∉ B := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not] using hset
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with y hy
  filter_upwards [hy] with t ht
  by_contra hne
  exact ht (hBsub hne)

/-- **一维化：弱导数沿直线的限制**（**已证明**，零 `sorry`）。

若 `g` 是 `u` 沿方向 `i` 的弱导数，则对**几乎处处**的点 `x`，一元函数
`t ↦ u (sliceAt i x t)` 的弱导数就是 `t ↦ g (sliceAt i x t)`，即对**一切**试验函数
`ψ ∈ C_c^∞(ℝ)` 有

`∫ t, u (sliceAt i x t) · ψ'(t) = -∫ t, g (sliceAt i x t) · ψ(t)`。

证明结构（见第 6' 节与第 7 节）：

1. **固定 `ψ` 的版本**（第 7 节 `ae_slice_hasWeakDeriv_fixed`）：由弱导数定义取乘积型试验
   函数 `Φ(x) = ψ(xᵢ)·χ(x₋ᵢ)`，Fubini 分解（`bnd_integral_split'`）后再用**横向**变分法
   基本引理（`ae_eq_zero_of_forall_integral_mul_eq_zero_fin`）得到对 a.e. `y` 的等式。
2. **可数 `C¹` 稠密族**（第 6' 节）：可数族 `testFamily M q c`（`q ∈ ℚ[X]`，`c ∈ ℚ`，
   `β = ContDiffBump` 截断），配合 `polyAnti`（多项式原函数）、Weierstrass 逼近
   （`exists_polynomial_near_of_continuousOn`）与有理系数逼近（`exists_rat_poly_near`），
   得到**稠密性** `exists_testFamily_near`：任意紧支撑光滑 `ψ` 可被族成员在 `C¹` 意义下
   逼近，且**支撑半径固定**。
3. **可数交**：对可数族的每个成员用第 1 步，`ae_all_iff` 取公共零测集；再并入
   `ae_slice_integrableOn_Icc`（切片局部可积）与 `ae_slice_eq_of_ae_eq`（可测代表元的
   切片相等）。
4. **稠密性取极限**：在好的 `y` 处，用 `abs_integral_mul_le`
   得到 `|A_ψ + B_ψ| ≤ (C_u + C_g)·ε`（`ε` 任意小），故 `A_ψ = -B_ψ` 对**一切** `ψ` 成立。
5. **a.e. 搬运**：把 `y`-方向的「坏集」用可测零测超集控制，沿保测度等价
   `bndSplitEquiv'` 与 `Measure.prod_prod` 把集合 `s ×ˢ univ` 拉回到 `x`-方向；
   最后用 `sliceAt_eq_bndPoint` 换回 `sliceAt`。

数学注记：点值形式（去掉 `∀ᵐ x`）对任意代表元是**假的**，故陈述必须保留 `∀ᵐ x`；
本定理也不假设 `u` 连续。 -/
theorem lineIntegral_ae_slice_hasWeakDeriv {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
      ∫ t, u (sliceAt i x t) * deriv ψ t = -∫ t, g (sliceAt i x t) * ψ t := by
  classical
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hau : AEStronglyMeasurable u volume := h.1.aestronglyMeasurable
    have hag : AEStronglyMeasurable g volume := h.2.1.aestronglyMeasurable
    set u' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := hau.mk u with hu'def
    set g' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := hag.mk g with hg'def
    have hu'meas : Measurable u' := hau.stronglyMeasurable_mk.measurable
    have hg'meas : Measurable g' := hag.stronglyMeasurable_mk.measurable
    have hu'eq : u =ᵐ[volume] u' := hau.ae_eq_mk
    have hg'eq : g =ᵐ[volume] g' := hag.ae_eq_mk
    have h' : HasWeakDeriv u' g' i := h.congr hu'eq hg'eq
    -- (1) 可数族上的 a.e. 等式
    have hfamall : ∀ᵐ y ∂(volume : Measure (bndParam m)),
        ∀ p : ℕ × ℚ[X] × ℚ,
          (∫ t, u' (bndPoint (n := m) i t y) * deriv (testFamily p.1 p.2.1 p.2.2) t)
            = -(∫ t, g' (bndPoint (n := m) i t y) * testFamily p.1 p.2.1 p.2.2 t) := by
      rw [MeasureTheory.ae_all_iff]
      intro p
      exact ae_slice_hasWeakDeriv_fixed h' hu'meas hg'meas
        (contDiff_testFamily _ _ _) (hasCompactSupport_testFamily _ _ _)
    -- (2) 切片局部可积
    have hIntU : ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ N : ℕ,
        IntegrableOn (fun t => u' (bndPoint (n := m) i t y)) (Set.Icc (-(N : ℝ)) (N : ℝ)) volume :=
      ae_slice_integrableOn_Icc h'.1 hu'meas i
    have hIntG : ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ N : ℕ,
        IntegrableOn (fun t => g' (bndPoint (n := m) i t y)) (Set.Icc (-(N : ℝ)) (N : ℝ)) volume :=
      ae_slice_integrableOn_Icc h'.2.1 hg'meas i
    -- (3) 切片相等
    have hsliceU := ae_slice_eq_of_ae_eq (m := m) (i := i) hu'eq
    have hsliceG := ae_slice_eq_of_ae_eq (m := m) (i := i) hg'eq
    -- (4) 合并
    have hcomb : ∀ᵐ y ∂(volume : Measure (bndParam m)),
        (∀ p : ℕ × ℚ[X] × ℚ,
          (∫ t, u' (bndPoint (n := m) i t y) * deriv (testFamily p.1 p.2.1 p.2.2) t)
            = -(∫ t, g' (bndPoint (n := m) i t y) * testFamily p.1 p.2.1 p.2.2 t)) ∧
        (∀ N : ℕ, IntegrableOn (fun t => u' (bndPoint (n := m) i t y))
          (Set.Icc (-(N : ℝ)) (N : ℝ)) volume) ∧
        (∀ N : ℕ, IntegrableOn (fun t => g' (bndPoint (n := m) i t y))
          (Set.Icc (-(N : ℝ)) (N : ℝ)) volume) ∧
        ((fun t => u (bndPoint (n := m) i t y)) =ᵐ[volume]
          (fun t => u' (bndPoint (n := m) i t y))) ∧
        ((fun t => g (bndPoint (n := m) i t y)) =ᵐ[volume]
          (fun t => g' (bndPoint (n := m) i t y))) := by
      filter_upwards [hfamall, hIntU, hIntG, hsliceU, hsliceG] with y h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    -- (5) 逐点极限
    have hstep : ∀ᵐ y ∂(volume : Measure (bndParam m)),
        ∀ ψ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
          ∫ t, u (bndPoint (n := m) i t y) * deriv ψ t
            = -(∫ t, g (bndPoint (n := m) i t y) * ψ t) := by
      filter_upwards [hcomb] with y hy
      obtain ⟨hyfam, hyu, hyg, hysliceU, hysliceG⟩ := hy
      intro ψ hψ hψc
      -- 把 u, g 换成 u', g'
      have hredU : ∫ t, u (bndPoint (n := m) i t y) * deriv ψ t
          = ∫ t, u' (bndPoint (n := m) i t y) * deriv ψ t := by
        refine integral_congr_ae ?_
        filter_upwards [hysliceU] with t ht
        rw [ht]
      have hredG : ∫ t, g (bndPoint (n := m) i t y) * ψ t
          = ∫ t, g' (bndPoint (n := m) i t y) * ψ t := by
        refine integral_congr_ae ?_
        filter_upwards [hysliceG] with t ht
        rw [ht]
      rw [hredU, hredG]
      obtain ⟨M, hMzero, hMderiv0, hM⟩ := exists_testFamily_near ψ hψ hψc
      set r : ℝ := (M : ℝ) + 1 with hrdef
      have hr0 : 0 < r := by rw [hrdef]; positivity
      -- 固定的局部 `L¹` 常数
      obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * r ≤ (N : ℝ) := ⟨⌈2 * r⌉₊, Nat.le_ceil _⟩
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      set S : Set ℝ := Set.Icc (-(N : ℝ)) (N : ℝ) with hSdef
      have hSmeas : MeasurableSet S := measurableSet_Icc
      set F : ℝ → ℝ := fun t => u' (bndPoint (n := m) i t y) with hFdef
      set G : ℝ → ℝ := fun t => g' (bndPoint (n := m) i t y) with hGdef
      have hFint : IntegrableOn F S volume := hyu N
      have hGint : IntegrableOn G S volume := hyg N
      set Cu : ℝ := ∫ t in S, |F t| with hCudef
      set Cg : ℝ := ∫ t in S, |G t| with hCgdef
      have hCu0 : 0 ≤ Cu := integral_nonneg (fun t => abs_nonneg _)
      have hCg0 : 0 ≤ Cg := integral_nonneg (fun t => abs_nonneg _)
      -- 支撑界：`r ≤ |t|` 之外 ψ 及其导数消失；`2r ≤ N` 保证都落在 `S` 内
      have hsuppψ : ∀ t : ℝ, (N : ℝ) < |t| → ψ t = 0 := by
        intro t ht
        apply hMzero
        rw [hrdef]
        linarith
      have hsuppdψ : ∀ t : ℝ, (N : ℝ) < |t| → deriv ψ t = 0 := by
        intro t ht
        apply hMderiv0
        rw [hrdef]
        linarith
      -- 关键界
      have hkey : ∀ n : ℕ,
          |(∫ t, F t * deriv ψ t) + (∫ t, G t * ψ t)| ≤ (Cu + Cg) * (1 / ((n : ℝ) + 1)) := by
        intro n
        set ε : ℝ := 1 / ((n : ℝ) + 1) with hεdef
        have hε : 0 < ε := by rw [hεdef]; positivity
        obtain ⟨q, c, hqval, hqder⟩ := hM ε hε
        set φ : ℝ → ℝ := testFamily M q c with hφdef
        have hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := contDiff_testFamily M q c
        have hφcs : HasCompactSupport φ := hasCompactSupport_testFamily M q c
        -- 族成员的恒等式
        have hid : (∫ t, F t * deriv φ t) = -(∫ t, G t * φ t) := hyfam (M, q, c)
        -- 支撑
        have hsuppφ : ∀ t : ℝ, (N : ℝ) < |t| → φ t = 0 := by
          intro t ht
          have hφc : φ = fun s => cutAt r hr0 s * ((polyAnti (ratToReal q)).eval s + (c : ℝ)) := by
            rw [hφdef]
            exact testFamily_eq_cut M q c hr0 hrdef.symm
          rw [hφc]
          have h2 : 2 * r ≤ |t| := by linarith
          simp only [cutAt_zero r hr0 h2, zero_mul]
        have hsuppdφ : ∀ t : ℝ, (N : ℝ) < |t| → deriv φ t = 0 := by
          intro t ht
          have hlt : 2 * r < |t| := by linarith
          have hφc : φ = fun s => cutAt r hr0 s * ((polyAnti (ratToReal q)).eval s + (c : ℝ)) := by
            rw [hφdef]
            exact testFamily_eq_cut M q c hr0 hrdef.symm
          rw [hφc]
          have h1 : HasDerivAt (cutAt r hr0) 0 t := by
            have h2 : HasDerivAt (cutAt r hr0) (deriv (cutAt r hr0) t) t :=
              ((cutAt_contDiff r hr0).differentiable (by simp)).differentiableAt.hasDerivAt
            rwa [cutAt_deriv_zero r hr0 hlt] at h2
          have h3 : HasDerivAt (fun s => (polyAnti (ratToReal q)).eval s + (c : ℝ))
              ((ratToReal q).eval t) t := (hasDerivAt_polyAnti _ t).add_const _
          have h4 : deriv (fun s => cutAt r hr0 s * ((polyAnti (ratToReal q)).eval s + (c : ℝ))) t
              = 0 * ((polyAnti (ratToReal q)).eval t + (c : ℝ))
                + cutAt r hr0 t * ((ratToReal q).eval t) := (h1.mul h3).deriv
          rw [h4]
          simp only [cutAt_zero r hr0 (le_of_lt hlt), zero_mul, zero_add]
        -- 上界
        have hder : ∀ t, |deriv ψ t - deriv φ t| ≤ ε := fun t => le_of_lt (hqder t)
        have hval : ∀ t, |ψ t - φ t| ≤ ε := fun t => le_of_lt (hqval t)
        have hmeasd : AEStronglyMeasurable (fun t => deriv ψ t - deriv φ t) volume :=
          ((hψ.continuous_deriv (by simp)).sub (hφcd.continuous_deriv (by simp))).aestronglyMeasurable
        have hmeasv : AEStronglyMeasurable (fun t => ψ t - φ t) volume :=
          (hψ.continuous.sub hφcd.continuous).aestronglyMeasurable
        have hA : |∫ t, F t * (deriv ψ t - deriv φ t)| ≤ ε * Cu := by
          have h := abs_integral_mul_le (F := F) (H := fun t => deriv ψ t - deriv φ t)
            (R := (N : ℝ)) (C := ε) hN0 hder
            (fun t ht => by rw [hsuppdψ t ht, hsuppdφ t ht, sub_zero]) hmeasd hFint
          simpa only [hCudef] using h
        have hB : |∫ t, G t * (ψ t - φ t)| ≤ ε * Cg := by
          have h := abs_integral_mul_le (F := G) (H := fun t => ψ t - φ t)
            (R := (N : ℝ)) (C := ε) hN0 hval
            (fun t ht => by rw [hsuppψ t ht, hsuppφ t ht, sub_zero]) hmeasv hGint
          simpa only [hCgdef] using h
        -- 有界性常数
        obtain ⟨Cψ, hCψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hψ.continuous_deriv (by simp)).continuousOn (s := Set.Icc (-(N : ℝ)) (N : ℝ))
        obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hφcd.continuous_deriv (by simp)).continuousOn (s := Set.Icc (-(N : ℝ)) (N : ℝ))
        obtain ⟨Cψ0, hCψ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
          hψ.continuous.continuousOn (s := Set.Icc (-(N : ℝ)) (N : ℝ))
        obtain ⟨Cφ0, hCφ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
          hφcd.continuous.continuousOn (s := Set.Icc (-(N : ℝ)) (N : ℝ))
        -- 积分的可加性
        have hI1 : IntegrableOn (fun t => F t * deriv ψ t) S volume := by
          refine hFint.mul_bdd (c := Cψ) ((hψ.continuous_deriv (by simp)).aestronglyMeasurable
            |>.mono_measure Measure.restrict_le_self) ?_
          refine (ae_restrict_iff' hSmeas).mpr (ae_of_all _ fun t ht => ?_)
          rw [Real.norm_eq_abs]
          exact hCψ t ht
        have hI2 : IntegrableOn (fun t => F t * deriv φ t) S volume := by
          refine hFint.mul_bdd (c := Cφ) ((hφcd.continuous_deriv (by simp)).aestronglyMeasurable
            |>.mono_measure Measure.restrict_le_self) ?_
          refine (ae_restrict_iff' hSmeas).mpr (ae_of_all _ fun t ht => ?_)
          rw [Real.norm_eq_abs]
          exact hCφ t ht
        have hJ1 : IntegrableOn (fun t => G t * ψ t) S volume := by
          refine hGint.mul_bdd (c := Cψ0) (hψ.continuous.aestronglyMeasurable
            |>.mono_measure Measure.restrict_le_self) ?_
          refine (ae_restrict_iff' hSmeas).mpr (ae_of_all _ fun t ht => ?_)
          rw [Real.norm_eq_abs]
          exact hCψ0 t ht
        have hJ2 : IntegrableOn (fun t => G t * φ t) S volume := by
          refine hGint.mul_bdd (c := Cφ0) (hφcd.continuous.aestronglyMeasurable
            |>.mono_measure Measure.restrict_le_self) ?_
          refine (ae_restrict_iff' hSmeas).mpr (ae_of_all _ fun t ht => ?_)
          rw [Real.norm_eq_abs]
          exact hCφ0 t ht
        have hmain : (∫ t, F t * deriv ψ t) + (∫ t, G t * ψ t)
            = (∫ t, F t * (deriv ψ t - deriv φ t)) + (∫ t, G t * (ψ t - φ t)) := by
          have e1 : ∫ t, F t * deriv ψ t = ∫ t in S, F t * deriv ψ t := by
            rw [← integral_indicator hSmeas]
            refine integral_congr_ae (ae_of_all _ fun t => ?_)
            by_cases ht : t ∈ S
            · rw [Set.indicator_of_mem ht]
            · rw [Set.indicator_of_notMem ht]
              have h2 : (N : ℝ) < |t| := by
                rw [hSdef] at ht
                rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
                rcases ht with h | h
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              simp only [hsuppdψ t h2, mul_zero]
          have e2 : ∫ t, G t * ψ t = ∫ t in S, G t * ψ t := by
            rw [← integral_indicator hSmeas]
            refine integral_congr_ae (ae_of_all _ fun t => ?_)
            by_cases ht : t ∈ S
            · rw [Set.indicator_of_mem ht]
            · rw [Set.indicator_of_notMem ht]
              have h2 : (N : ℝ) < |t| := by
                rw [hSdef] at ht
                rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
                rcases ht with h | h
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              simp only [hsuppψ t h2, mul_zero]
          have e3 : ∫ t, F t * (deriv ψ t - deriv φ t)
              = ∫ t in S, F t * (deriv ψ t - deriv φ t) := by
            rw [← integral_indicator hSmeas]
            refine integral_congr_ae (ae_of_all _ fun t => ?_)
            by_cases ht : t ∈ S
            · rw [Set.indicator_of_mem ht]
            · rw [Set.indicator_of_notMem ht]
              have h2 : (N : ℝ) < |t| := by
                rw [hSdef] at ht
                rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
                rcases ht with h | h
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              simp only [hsuppdψ t h2, hsuppdφ t h2, sub_zero, mul_zero]
          have e4 : ∫ t, G t * (ψ t - φ t) = ∫ t in S, G t * (ψ t - φ t) := by
            rw [← integral_indicator hSmeas]
            refine integral_congr_ae (ae_of_all _ fun t => ?_)
            by_cases ht : t ∈ S
            · rw [Set.indicator_of_mem ht]
            · rw [Set.indicator_of_notMem ht]
              have h2 : (N : ℝ) < |t| := by
                rw [hSdef] at ht
                rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
                rcases ht with h | h
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              simp only [hsuppψ t h2, hsuppφ t h2, sub_zero, mul_zero]
          have e5 : ∫ t in S, F t * deriv φ t = -(∫ t in S, G t * φ t) := by
            have e6 : ∫ t, F t * deriv φ t = ∫ t in S, F t * deriv φ t := by
              rw [← integral_indicator hSmeas]
              refine integral_congr_ae (ae_of_all _ fun t => ?_)
              by_cases ht : t ∈ S
              · rw [Set.indicator_of_mem ht]
              · rw [Set.indicator_of_notMem ht]
                have h2 : (N : ℝ) < |t| := by
                  rw [hSdef] at ht
                  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
                  rcases ht with h | h
                  · rw [abs_of_neg (by linarith)]; linarith
                  · rw [abs_of_pos (by linarith)]; linarith
                simp only [hsuppdφ t h2, mul_zero]
            have e7 : ∫ t, G t * φ t = ∫ t in S, G t * φ t := by
              rw [← integral_indicator hSmeas]
              refine integral_congr_ae (ae_of_all _ fun t => ?_)
              by_cases ht : t ∈ S
              · rw [Set.indicator_of_mem ht]
              · rw [Set.indicator_of_notMem ht]
                have h2 : (N : ℝ) < |t| := by
                  rw [hSdef] at ht
                  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
                  rcases ht with h | h
                  · rw [abs_of_neg (by linarith)]; linarith
                  · rw [abs_of_pos (by linarith)]; linarith
                simp only [hsuppφ t h2, mul_zero]
            rw [← e6, ← e7, hid]
          have h1 : (∫ t in S, F t * deriv ψ t) - (∫ t in S, F t * deriv φ t)
              = ∫ t in S, F t * (deriv ψ t - deriv φ t) := by
            rw [← integral_sub hI1 hI2]
            exact integral_congr_ae (ae_of_all _ (fun t => by ring))
          have h2 : (∫ t in S, G t * ψ t) - (∫ t in S, G t * φ t)
              = ∫ t in S, G t * (ψ t - φ t) := by
            rw [← integral_sub hJ1 hJ2]
            exact integral_congr_ae (ae_of_all _ (fun t => by ring))
          rw [e1, e2, e3, e4, ← h1, ← h2]
          linarith [e5]
        rw [hmain]
        calc |(∫ t, F t * (deriv ψ t - deriv φ t)) + (∫ t, G t * (ψ t - φ t))|
            ≤ |∫ t, F t * (deriv ψ t - deriv φ t)| + |∫ t, G t * (ψ t - φ t)| := by
              have := abs_add_le (α := ℝ) (∫ t, F t * (deriv ψ t - deriv φ t))
                (∫ t, G t * (ψ t - φ t))
              exact this
          _ ≤ ε * Cu + ε * Cg := add_le_add hA hB
          _ = (Cu + Cg) * ε := by ring
          _ = (Cu + Cg) * (1 / ((n : ℝ) + 1)) := by rw [hεdef]
      -- 取极限
      have hzero : (∫ t, F t * deriv ψ t) + (∫ t, G t * ψ t) = 0 := by
        have hle : |(∫ t, F t * deriv ψ t) + (∫ t, G t * ψ t)| ≤ 0 := by
          refine le_of_forall_pos_le_add ?_
          intro δ hδ
          have hC : (0 : ℝ) < Cu + Cg + 1 := by linarith
          have hδ' : 0 < δ / (Cu + Cg + 1) := by positivity
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ'
          have h1 := hkey n
          have h2 : (Cu + Cg) * (1 / ((n : ℝ) + 1)) ≤ (Cu + Cg + 1) * (1 / ((n : ℝ) + 1)) := by
            have h3 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
            nlinarith
          have h4 : (Cu + Cg + 1) * (1 / ((n : ℝ) + 1)) < (Cu + Cg + 1) * (δ / (Cu + Cg + 1)) := by
            exact mul_lt_mul_of_pos_left hn hC
          have h5 : (Cu + Cg + 1) * (δ / (Cu + Cg + 1)) = δ := by field_simp
          linarith [h1, h2, h4, h5.le, h5.ge]
        exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      exact eq_neg_of_add_eq_zero_left hzero
    -- (6) 从 a.e. `y` 搬到 a.e. `x`
    have hnull : volume {y : bndParam m | ¬ (∀ ψ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ →
        HasCompactSupport ψ →
        ∫ t, u (bndPoint (n := m) i t y) * deriv ψ t
          = -(∫ t, g (bndPoint (n := m) i t y) * ψ t))} = 0 :=
      MeasureTheory.ae_iff.mp hstep
    obtain ⟨s, hsub, hsmeas, hsnull⟩ := exists_measurable_superset_of_null hnull
    have hmp : MeasurePreserving (bndSplitEquiv' i) volume (volume.prod volume) :=
      bnd_measurePreserving_split' i
    have hpre : volume ((bndSplitEquiv' i) ⁻¹' (s ×ˢ Set.univ)) = 0 := by
      rw [hmp.measure_preimage (hsmeas.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod, hsnull]
      simp
    have hx : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))),
        ∀ ψ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
          ∫ t, u (bndPoint (n := m) i t (transCoord i x)) * deriv ψ t
            = -(∫ t, g (bndPoint (n := m) i t (transCoord i x)) * ψ t) := by
      rw [MeasureTheory.ae_iff]
      refine measure_mono_null ?_ hpre
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      simp only [Set.mem_preimage, Set.mem_prod]
      rw [bndSplitEquiv'_apply]
      exact ⟨hsub hx, Set.mem_univ _⟩
    filter_upwards [hx] with x hx
    intro ψ hψ hψc
    have h1 : ∀ t : ℝ, sliceAt i x t = bndPoint (n := m) i t (transCoord i x) :=
      fun t => sliceAt_eq_bndPoint i x t
    simp only [h1]
    exact hx ψ hψ hψc




/-! ## 9. Sobolev 线段公式的证明（原函数 + 分部积分 + 一维变分引理）

本节的路线（即 `lineIntegral_sub_eq_integral_of_hasWeakDeriv` docstring 中记录的缺口 (a)–(d)）：

* 第 9.1 小节：**零积分试验函数的原函数** `exists_contDiff_deriv_eq_of_integral_eq_zero`
  ——缺口 (c) 缺失的那块砖；
* 第 9.2 小节：**一维变分引理** `ae_eq_const_of_forall_integral_mul_deriv_eq_zero`
  ——缺口 (c)；证明用「磨光核卷积恒为常数 + a.e. 磨光收敛」；
* 第 9.3 小节：**a.e. 搬运** `ae_of_ae_bndParam`（借用第 7 节的保测度等价
  `bndSplitEquiv'`）与「连续 + a.e. 常数 ⟹ 常数」`eq_const_of_ae_eq_const`——缺口 (d)；
* 第 9.4 小节：组装：原函数 `H t = ∫_0^t G` 绝对连续且 `H' = G` a.e.（缺口 (a)），
  分部积分得 `∫ H ψ' = -∫ G ψ`（缺口 (b)），于是 `∫ (F - H) ψ' = 0`，
  用第 9.2 小节的变分引理得 `F - H` 为常数，最后用区间积分恒等式
  `intervalIntegral.integral_interval_sub_left` 消去常数。 -/

/-! ### 9.1 零积分试验函数的原函数 -/


/-- **零积分试验函数的原函数**（一维）。

若 `φ` 是 `C^∞` 紧支撑函数且 `∫ φ = 0`，则存在 `C^∞` 紧支撑的 `ψ` 使 `ψ' = φ`。

这是「一维变分引理」缺失的那块砖：`∫ Φ ψ' = 0` 对一切试验函数 `ψ` 成立时，
用它可以把「任意零积分试验函数」写成某个试验函数的导数，从而应用变分法基本引理。 -/
theorem exists_contDiff_deriv_eq_of_integral_eq_zero {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) (h0 : ∫ t, φ t = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ ∧ HasCompactSupport ψ ∧
      ∀ t : ℝ, HasDerivAt ψ (φ t) t := by
  classical
  obtain ⟨N, hN⟩ := exists_Icc_of_hasCompactSupport hc
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  set A : ℝ := -((N : ℝ)) - 1 with hAdef
  have hA : A < -((N : ℝ)) := by rw [hAdef]; linarith
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t => ∫ s in A..t, φ s) (φ t) t := by
    intro t
    exact intervalIntegral.integral_hasDerivAt_right
      (hφ.continuous.intervalIntegrable A t) (hφ.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
      hφ.continuous.continuousAt
  refine ⟨fun t => ∫ s in A..t, φ s, ?_, ?_, hderiv⟩
  · -- 光滑性：`deriv ψ = φ`
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun t => (hderiv t).differentiableAt, by
      rw [show deriv (fun t => ∫ s in A..t, φ s) = φ from funext fun t => (hderiv t).deriv]
      exact hφ⟩
  · -- 紧支撑：`support ψ ⊆ Icc A N`
    have hsupp : Function.support (fun t => ∫ s in A..t, φ s) ⊆ Set.Icc A (N : ℝ) := by
      intro t ht
      simp only [Function.mem_support] at ht
      by_contra hmem
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with hlt | hgt
      · -- `t < A`：区间 `[t, A]` 上 `φ ≡ 0`
        refine ht ?_
        have hz : ∫ x in Set.Ioc t A, φ x = 0 := by
          rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0) (fun x hx => ?_)]
          · simp
          · rw [Set.mem_Ioc] at hx
            exact hN x (by rw [Set.mem_Icc]; intro h; linarith [h.1, hx.2, hA])
        rw [intervalIntegral.integral_of_ge hlt.le, hz, neg_zero]
      · -- `N < t`：区间 `[A, t]` 覆盖了 `φ` 的支撑
        refine ht ?_
        have hz : ∫ s in A..t, φ s = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => ?_), h0]
          rw [Set.mem_Ioc, not_and_or] at hs
          rcases hs with hs | hs
          · exact hN s (by rw [Set.mem_Icc]; intro h; linarith [h.1, not_lt.mp hs, hA])
          · exact hN s (by rw [Set.mem_Icc]; intro h; linarith [h.2, not_le.mp hs, hgt])
        exact hz
    show IsCompact (tsupport fun t => ∫ s in A..t, φ s)
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hsupp isClosed_Icc)


/-- 固定的标准磨光核（
In = 1、
Out = 2、∫ = 1）。 -/
noncomputable def liStdKernel : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

theorem liStdKernel_integral : ∫ t, liStdKernel.normed volume t = 1 :=
  liStdKernel.integral_normed


/-- ⋆[lsmul ℝ ℝ, volume] 展开为通常的积分。 -/
theorem convolution_lsmul_apply_eq_integral (f g : ℝ → ℝ) (x : ℝ) :
    (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = ∫ t, f t * g (x - t) := by
  simp only [MeasureTheory.convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- 对称化：卷积核平移与函数交换顺序。 -/
theorem convolution_normed_apply_eq (ρ : ContDiffBump (0 : ℝ)) (F : ℝ → ℝ) (x : ℝ) :
    (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) x
      = ∫ t, F t * ρ.normed volume (x - t) := by
  rw [convolution_lsmul_apply_eq_integral]
  have h2 : ∫ t, ρ.normed volume t * F (x - t) = ∫ t, F t * ρ.normed volume (x - t) := by
    have hsub := integral_sub_left_eq_self (fun z => F z * ρ.normed volume (x - z)) volume x
    have hleft : ∫ t, (fun z => F z * ρ.normed volume (x - z)) (x - t)
        = ∫ t, ρ.normed volume t * F (x - t) := by
      apply integral_congr_ae
      filter_upwards with t
      simp only [sub_sub_cancel]
      ring
    rw [hleft] at hsub
    exact hsub
  exact h2

/-- 磨光核族：
Out = 1/(m+1)、
In = 1/(2(m+1))。 -/
noncomputable def liMilBump (m : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / (2 * ((m : ℝ) + 1)), 1 / ((m : ℝ) + 1), by positivity, by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    field_simp
    linarith⟩

@[simp] theorem liMilBump_rOut (m : ℕ) : (liMilBump m).rOut = 1 / ((m : ℝ) + 1) := rfl

@[simp] theorem liMilBump_rIn (m : ℕ) : (liMilBump m).rIn = 1 / (2 * ((m : ℝ) + 1)) := rfl

/-- **一维变分引理**：若局部可积的 Φ : ℝ → ℝ 满足 ∫ Φ ψ' = 0 对一切紧支撑光滑
ψ 成立，则 Φ 几乎处处等于常数。 -/
theorem ae_eq_const_of_forall_integral_mul_deriv_eq_zero {Φ : ℝ → ℝ}
    (hΦ : LocallyIntegrable Φ volume)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
      ∫ t, Φ t * deriv ψ t = 0) :
    ∃ c : ℝ, Φ =ᵐ[volume] (fun _ => c) := by
  classical
  have hθ₀cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (liStdKernel.normed volume) := liStdKernel.contDiff_normed
  have hθ₀cs : HasCompactSupport (liStdKernel.normed volume) := liStdKernel.hasCompactSupport_normed
  have hθ₀int : ∫ t, liStdKernel.normed volume t = 1 := liStdKernel_integral
  have hI0 : Integrable (liStdKernel.normed volume) := liStdKernel.integrable_normed
  set c₀ : ℝ := ∫ t, Φ t * liStdKernel.normed volume t with hc₀
  have hIθ₀ : Integrable fun t => Φ t * liStdKernel.normed volume t := by
    simpa only [smul_eq_mul] using
      hΦ.integrable_smul_right_of_hasCompactSupport hθ₀cd.continuous hθ₀cs
  have hkey : ∀ θ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) θ → HasCompactSupport θ →
      ∫ t, Φ t * θ t = (∫ t, θ t) * c₀ := by
    intro θ hθ hθc
    have hIθ : Integrable fun t => Φ t * θ t := by
      simpa only [smul_eq_mul] using hΦ.integrable_smul_right_of_hasCompactSupport hθ.continuous hθc
    have hIθ' : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
    set m : ℝ := ∫ t, θ t with hm
    set θ₁ : ℝ → ℝ := fun t => θ t - m * liStdKernel.normed volume t with hθ₁
    have hθ₁eq : ∀ t, θ₁ t = θ t - m * liStdKernel.normed volume t := fun t => by rw [hθ₁]
    have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) θ₁ := by
      rw [hθ₁]
      exact hθ.sub (contDiff_const.mul hθ₀cd)
    have hcs : HasCompactSupport θ₁ := by
      rw [hθ₁]
      exact hθc.sub hθ₀cs.mul_left
    have hint0 : ∫ t, θ₁ t = 0 := by
      have h1 : Integrable fun t => m * liStdKernel.normed volume t := hI0.const_mul m
      have hpt : (fun t => θ₁ t) = fun t => θ t - m * liStdKernel.normed volume t := by
        funext t; exact hθ₁eq t
      rw [hpt, integral_sub hIθ' h1, integral_const_mul, hθ₀int, mul_one, hm, sub_self]
    obtain ⟨ψ, hψcd, hψcs, hψderiv⟩ := exists_contDiff_deriv_eq_of_integral_eq_zero hcd hcs hint0
    have hzero : ∫ t, Φ t * θ₁ t = 0 := by
      have hpt : (fun t => Φ t * θ₁ t) = fun t => Φ t * deriv ψ t := by
        funext t
        rw [← (hψderiv t).deriv]
      rw [hpt]
      exact h ψ hψcd hψcs
    have hsplit : ∫ t, Φ t * θ₁ t
        = (∫ t, Φ t * θ t) - m * (∫ t, Φ t * liStdKernel.normed volume t) := by
      have hpt : (fun t => Φ t * θ₁ t)
          = fun t => Φ t * θ t - m * (Φ t * liStdKernel.normed volume t) := by
        funext t; rw [hθ₁eq t]; ring
      rw [hpt, integral_sub hIθ (hIθ₀.const_mul m), integral_const_mul]
    rw [hsplit] at hzero
    have hEq : ∫ t, Φ t * θ t = m * (∫ t, Φ t * liStdKernel.normed volume t) := sub_eq_zero.mp hzero
    rw [hEq, hm, ← hc₀]
  have hconv : ∀ (ρ : ContDiffBump (0 : ℝ)) (x : ℝ),
      ∫ t, Φ t * ρ.normed volume (x - t) = c₀ := by
    intro ρ x
    have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => ρ.normed volume (x - t)) :=
      (ρ.contDiff_normed).comp (contDiff_const.sub contDiff_id)
    have hcs : HasCompactSupport (fun t => ρ.normed volume (x - t)) :=
      (ρ.hasCompactSupport_normed).comp_homeomorph
        ((Homeomorph.neg _).trans (Homeomorph.addLeft x))
    have hint : ∫ t, ρ.normed volume (x - t) = 1 := by
      rw [integral_sub_left_eq_self _ volume x, ρ.integral_normed]
    have h1 := hkey _ hcd hcs
    rw [hint, one_mul] at h1
    exact h1
  have hη : Filter.Tendsto (fun m => (liMilBump m).rOut) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hη' : ∀ᶠ m in Filter.atTop, (liMilBump m).rOut ≤ 2 * (liMilBump m).rIn := by
    filter_upwards with m
    simp only [liMilBump_rOut, liMilBump_rIn]
    field_simp
    linarith
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) (φ := liMilBump) (l := Filter.atTop) (K := 2) hη hη' hΦ
  refine ⟨c₀, ?_⟩
  filter_upwards [hlim] with x hx
  have hconvconst : ∀ m,
      ((liMilBump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) x = c₀ := by
    intro m
    rw [convolution_normed_apply_eq, hconv (liMilBump m) x]
  have h1 : (fun m => ((liMilBump m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) x)
      = fun _ => c₀ := funext hconvconst
  rw [h1] at hx
  exact tendsto_nhds_unique hx tendsto_const_nhds

/-- **从 `bndParam` 方向的几乎处处性搬运到 `x` 方向**（`bndSplitEquiv'` 保测度）。 -/
theorem ae_of_ae_bndParam {m : ℕ} {i : Fin (m + 1)} {P : bndParam m → Prop}
    (hP : ∀ᵐ y ∂(volume : Measure (bndParam m)), P y) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))), P (transCoord i x) := by
  obtain ⟨s, hsub, hsmeas, hsnull⟩ := exists_measurable_superset_of_null (MeasureTheory.ae_iff.mp hP)
  have hmp : MeasurePreserving (bndSplitEquiv' i) volume (volume.prod volume) :=
    bnd_measurePreserving_split' i
  have hpre : volume ((bndSplitEquiv' i) ⁻¹' (s ×ˢ Set.univ)) = 0 := by
    rw [hmp.measure_preimage (hsmeas.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, hsnull]
    simp
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null ?_ hpre
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Set.mem_preimage, Set.mem_prod, bndSplitEquiv'_apply]
  exact ⟨hsub hx, Set.mem_univ _⟩

/-- 连续函数若几乎处处等于常数，则处处等于该常数。 -/
theorem eq_const_of_ae_eq_const {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ}
    (h : f =ᵐ[volume] (fun _ => c)) : ∀ t : ℝ, f t = c := by
  have hnull : volume {t : ℝ | f t ≠ c} = 0 := h
  intro t
  by_contra hne
  have hmemb : t ∈ {s : ℝ | f s ≠ c} := hne
  have hopen : IsOpen {s : ℝ | f s ≠ c} :=
    (isClosed_singleton.preimage hf).isOpen_compl
  have hpos : 0 < volume {s : ℝ | f s ≠ c} := hopen.measure_pos volume ⟨t, hmemb⟩
  rw [hnull] at hpos
  exact lt_irrefl _ hpos

/-- **Sobolev 线段公式**（连续代表元 + 弱导数形式）。

若 `u` 连续、`g` 是 `u` 沿方向 `i` 的弱导数，则对几乎处处的 `x`，函数
`t ↦ u (sliceAt i x t)` 绝对连续，且对**一切** `a b` 有线段公式

`u (sliceAt i x b) - u (sliceAt i x a) = ∫_a^b g (sliceAt i x t) dt`。

## 证明

固定一个好的 `x`（弱恒等式 + 切片局部可积），记 `F = u ∘ sliceAt i x`、`G = g ∘ sliceAt i x`。

1. 原函数 `H t = ∫_0^t G` 绝对连续（`IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`）
   且 `H' = G` 几乎处处（`LocallyIntegrable.ae_hasDerivAt_integral`）；
2. 分部积分（`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`）给出
   `∫ H ψ' = -∫ G ψ` 对一切试验函数 `ψ`，故 `∫ (F - H) ψ' = 0`；
3. 一维变分引理 `ae_eq_const_of_forall_integral_mul_deriv_eq_zero` 给出 `F - H =ᵐ c`，
   再由 `F - H` 连续（`eq_const_of_ae_eq_const`）得 `F - H ≡ c`；
4. 对 `H` 用微积分基本定理（`lineIntegral_sub_eq_integral_of_hasDerivAt_ae`），
   常数 `c` 在 `F b - F a = H b - H a` 中消去。 -/
theorem lineIntegral_sub_eq_integral_of_hasWeakDeriv {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    {i : Fin n} (h : HasWeakDeriv u g i) (hcont : Continuous u) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ∀ a b : ℝ,
      u (sliceAt i x b) - u (sliceAt i x a) = ∫ t in a..b, g (sliceAt i x t) := by
  classical
  cases n with
  | zero => exact i.elim0
  | succ m =>
    -- 弱恒等式（a.e. 直线）
    have hweak : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))), ∀ ψ : ℝ → ℝ,
        ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
        ∫ t, u (sliceAt i x t) * deriv ψ t = -(∫ t, g (sliceAt i x t) * ψ t) :=
      lineIntegral_ae_slice_hasWeakDeriv h
    -- 切片的局部可积性（先在 `bndParam` 方向证，再搬运）
    have hgmeas : Measurable (h.2.1.aestronglyMeasurable.mk g) :=
      h.2.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hgeq : g =ᵐ[volume] h.2.1.aestronglyMeasurable.mk g :=
      h.2.1.aestronglyMeasurable.ae_eq_mk
    have hlocg' : LocallyIntegrable (h.2.1.aestronglyMeasurable.mk g) volume :=
      h.2.1.congr hgeq
    have hInt' : ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ N : ℕ,
        IntegrableOn (fun t : ℝ => h.2.1.aestronglyMeasurable.mk g
          (bndPoint (n := m) i t y)) (Set.Icc (-(N : ℝ)) (N : ℝ)) volume :=
      ae_slice_integrableOn_Icc hlocg' hgmeas i
    have hEq' : ∀ᵐ y ∂(volume : Measure (bndParam m)),
        (fun t => g (bndPoint (n := m) i t y)) =ᵐ[volume]
          (fun t => h.2.1.aestronglyMeasurable.mk g (bndPoint (n := m) i t y)) :=
      ae_slice_eq_of_ae_eq (m := m) (i := i) hgeq
    have hInty : ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ N : ℕ,
        IntegrableOn (fun t : ℝ => g (bndPoint (n := m) i t y))
          (Set.Icc (-(N : ℝ)) (N : ℝ)) volume := by
      filter_upwards [hInt', hEq'] with y h1 h2
      intro N
      exact (h1 N).congr (MeasureTheory.ae_mono Measure.restrict_le_self h2.symm)
    have hIntx : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))), ∀ N : ℕ,
        IntegrableOn (fun t : ℝ => g (sliceAt i x t)) (Set.Icc (-(N : ℝ)) (N : ℝ)) volume := by
      filter_upwards [ae_of_ae_bndParam (i := i) hInty] with x hx
      intro N
      have hfun : (fun t => g (sliceAt i x t))
          = fun t => g (bndPoint (n := m) i t (transCoord i x)) := by
        funext t
        rw [sliceAt_eq_bndPoint]
      rw [hfun]
      exact hx N
    filter_upwards [hweak, hIntx] with x hxweak hxGint
    -- 记号
    set F : ℝ → ℝ := fun t => u (sliceAt i x t) with hFdef
    set G : ℝ → ℝ := fun t => g (sliceAt i x t) with hGdef
    have hFcont : Continuous F := hcont.comp (continuous_sliceAt i x)
    -- `G` 的局部可积性
    have hGloc : LocallyIntegrable G volume := by
      rw [locallyIntegrable_iff]
      intro K hK
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
      obtain ⟨N, hN⟩ : ∃ N : ℕ, R ≤ (N : ℝ) := ⟨⌈R⌉₊, Nat.le_ceil R⟩
      refine (hxGint N).mono_set ?_
      intro t ht
      have h1 : |t| ≤ R := by
        have h2 := hR ht
        rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h2
      rw [abs_le] at h1
      rw [Set.mem_Icc]
      constructor <;> linarith [h1.1, h1.2]
    have hGII : ∀ a b : ℝ, IntervalIntegrable G volume a b := by
      intro a b
      rw [intervalIntegrable_iff]
      exact (hGloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
    -- 原函数及其导数
    have hHcont : Continuous fun t : ℝ => ∫ s in (0 : ℝ)..t, G s :=
      intervalIntegral.continuous_primitive hGII 0
    have hHderiv : ∀ᵐ t ∂(volume : Measure ℝ),
        HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, G s) (G t) t := by
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hGloc] with t ht
      exact ht 0
    -- 分部积分：`∫ H ψ' = -∫ G ψ`
    have hparts : ∀ ψ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
        ∫ t, (∫ s in (0 : ℝ)..t, G s) * deriv ψ t = -(∫ t, G t * ψ t) := by
      intro ψ hψ hψc
      obtain ⟨N, hN⟩ := exists_Icc_of_hasCompactSupport hψc
      have hNn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      set A : ℝ := -((N : ℝ)) - 1 with hAdef
      set B : ℝ := (N : ℝ) + 1 with hBdef
      have hA : A < -((N : ℝ)) := by rw [hAdef]; linarith
      have hB : (N : ℝ) < B := by rw [hBdef]; linarith
      have hAB : A ≤ B := by linarith
      have htsupp : tsupport ψ ⊆ Set.Icc (-(N : ℝ)) (N : ℝ) :=
        closure_minimal (fun t ht => by
          by_contra hmem
          exact (Function.mem_support.mp ht) (hN t hmem)) isClosed_Icc
      have hψA : ψ A = 0 := hN A (by rw [Set.mem_Icc]; intro hc; linarith [hc.1])
      have hψB : ψ B = 0 := hN B (by rw [Set.mem_Icc]; intro hc; linarith [hc.2])
      have h0mem : (0 : ℝ) ∈ Set.uIcc A B := by
        rw [Set.uIcc_of_le hAB]
        exact ⟨by linarith, by linarith⟩
      have hψC1 : ContDiffOn ℝ 1 ψ (Set.uIcc A B) := hψ.contDiffOn.of_le (by simp)
      have hψAC : AbsolutelyContinuousOnInterval ψ A B := hψC1.absolutelyContinuousOnInterval
      have hHAC : AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ s in (0 : ℝ)..t, G s) A B :=
        (hGII A B).absolutelyContinuousOnInterval_intervalIntegral (c := 0) h0mem
      have hIBP := hHAC.integral_mul_deriv_eq_deriv_mul hψAC
      have hderivcongr : ∫ x in A..B, deriv (fun t : ℝ => ∫ s in (0 : ℝ)..t, G s) x * ψ x
          = ∫ x in A..B, G x * ψ x := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hHderiv] with t ht _
        rw [ht.deriv]
      have hout : ∀ t : ℝ, t ∉ Set.Ioc A B → t ∉ Set.Icc (-(N : ℝ)) (N : ℝ) := by
        intro t ht
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rw [Set.mem_Icc, not_and_or, not_le, not_le]
        rcases ht with h' | h'
        · left; rw [hAdef] at h'; linarith
        · right; rw [hBdef] at h'; linarith
      have hsuppH : ∀ t : ℝ, t ∉ Set.Ioc A B → (∫ s in (0 : ℝ)..t, G s) * deriv ψ t = 0 := by
        intro t ht
        have hderiv0 : deriv ψ t = 0 :=
          deriv_of_notMem_tsupport (fun hc => hout t ht (htsupp hc))
        rw [hderiv0, mul_zero]
      have hsuppG : ∀ t : ℝ, t ∉ Set.Ioc A B → G t * ψ t = 0 := by
        intro t ht
        rw [hN t (hout t ht), mul_zero]
      have hglob1 : ∫ t, (∫ s in (0 : ℝ)..t, G s) * deriv ψ t
          = ∫ t in A..B, (∫ s in (0 : ℝ)..t, G s) * deriv ψ t := by
        rw [intervalIntegral.integral_of_le hAB,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero hsuppH]
      have hglob2 : ∫ t, G t * ψ t = ∫ t in A..B, G t * ψ t := by
        rw [intervalIntegral.integral_of_le hAB,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero hsuppG]
      rw [hglob1, hglob2, hIBP, hderivcongr, hψA, hψB, mul_zero, mul_zero]
      ring
    -- `F - H` 的「弱导数」为零
    have hPhi : ∀ ψ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
        ∫ t, (F t - ∫ s in (0 : ℝ)..t, G s) * deriv ψ t = 0 := by
      intro ψ hψ hψc
      have hψdcont : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
      have hψdcs : HasCompactSupport (deriv ψ) := hψc.deriv
      have h1 : Integrable fun t => F t * deriv ψ t :=
        (hFcont.mul hψdcont).integrable_of_hasCompactSupport hψdcs.mul_left
      have h2 : Integrable fun t => (∫ s in (0 : ℝ)..t, G s) * deriv ψ t :=
        (hHcont.mul hψdcont).integrable_of_hasCompactSupport hψdcs.mul_left
      have hsub : ∫ t, (F t - ∫ s in (0 : ℝ)..t, G s) * deriv ψ t
          = (∫ t, F t * deriv ψ t) - ∫ t, (∫ s in (0 : ℝ)..t, G s) * deriv ψ t := by
        rw [show (fun t => (F t - ∫ s in (0 : ℝ)..t, G s) * deriv ψ t)
            = fun t => F t * deriv ψ t - (∫ s in (0 : ℝ)..t, G s) * deriv ψ t from by
          funext t; ring]
        exact integral_sub h1 h2
      have hw : ∫ t, F t * deriv ψ t = -(∫ t, G t * ψ t) := by
        simpa only [hFdef, hGdef] using hxweak ψ hψ hψc
      rw [hsub, hw, hparts ψ hψ hψc]
      ring
    -- 一维变分引理
    have hPhicont : Continuous fun t => F t - ∫ s in (0 : ℝ)..t, G s := hFcont.sub hHcont
    obtain ⟨c, hc⟩ := ae_eq_const_of_forall_integral_mul_deriv_eq_zero
      hPhicont.locallyIntegrable hPhi
    have hconst : ∀ t : ℝ, F t - ∫ s in (0 : ℝ)..t, G s = c :=
      eq_const_of_ae_eq_const hPhicont hc
    -- 结论
    intro a b
    have key : (∫ s in (0 : ℝ)..b, G s) - (∫ s in (0 : ℝ)..a, G s) = ∫ t in a..b, G t :=
      intervalIntegral.integral_interval_sub_left (hGII 0 b) (hGII 0 a)
    have h1 : F b - ∫ s in (0 : ℝ)..b, G s = c := hconst b
    have h2 : F a - ∫ s in (0 : ℝ)..a, G s = c := hconst a
    linarith

end LeanProject.PDE
