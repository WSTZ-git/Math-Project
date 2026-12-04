import Mathlib
import MathNote.PDE.Tools.Mollifier
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.WeakDeriv.Completeness

/-!
# `L^p` 基础工具箱（Evans 第 5 章）

对应 Evans, *Partial Differential Equations*, §5.2–5.3。

本文件补齐第 5 章后半部分（`Approximation.lean`、`SobolevInequality.lean`、
`Trace.lean`、`DifferenceQuotient.lean`）所依赖、但 Mathlib v4.36 与本书此前文件
都还缺少的基础分析工具。

## 内容

* `lpTools_rpow_lintegral_mul_le`：**概率密度下的幂平均不等式**
  `(∫⁻ z, Φ z * a z) ^ r ≤ ∫⁻ z, Φ z * a z ^ r`（`r ≥ 1`，`∫⁻ Φ = 1`）。
  由 Hölder 不等式（`ENNReal.lintegral_mul_le_Lp_mul_Lq`）得到。
* `lpTools_eLpNorm_mollify_le`：**磨光是 `L^p` 压缩**，即 Jensen 型卷积估计
  `‖u^ε‖_{L^p} ≤ ‖u‖_{L^p}`（`1 ≤ p < ∞`）。
  供 `Approximation.lean` 的 `theorem:ch05-光滑函数的局部逼近定理`
  与 `SobolevInequality.lean` 的磨光逼近使用。
* `lpTools_tendsto_eLpNorm_sub_translation`：**平移在 `L^p` 中连续**，
  `t ↦ ‖f(· - t) - f‖_{L^p} → 0`。
  供 `DifferenceQuotient.lean`（差商的 `L^p` 估计）与 `Trace.lean` 使用。
* `mollify_tendsto_Lp'`：**磨光在 `L^p` 中逼近原函数**
  （`1 ≤ p < ∞`），供 `Approximation.lean`、`SobolevInequality.lean` 使用。
  其「子类型」形式 `lpTools_mollify_tendsto_Lp` 与 `Mollifier.lean` 中
  `mollify_tendsto_Lp` 的陈述完全一致，可直接用于替换后者的证明。

## 辅助引理

* `lpTools_eLpNorm_mollify_pointwise`：磨光的逐点 Jensen 型估计
* `lpTools_tendsto_eLpNorm_of_integral`：实积分收敛 ⟹ `eLpNorm` 收敛
* `lpTools_integrable_molKernel_mul(_of_bound)`：`η_ε(x - ·) * u` 可积
* `lpTools_mollify_sub`：磨光对减法线性（`L^p` 函数）
* `lpTools_mollify_sub_const_apply`：`g^ε(x) - g(x) = ∫ η_ε(x-y)(g(y)-g(x))`
* `lpTools_tendsto_eLpNorm_mollify_sub_of_continuous`：连续紧支撑情形的 `L^p` 收敛

## 尚未包含

**Minkowski 积分不等式** `‖∫ F(·,y) dν‖_{L^p} ≤ ∫ ‖F(·,y)‖_{L^p} dν`
（供 `Trace.lean` 使用）本文件尚未给出。瓶颈在于 `ℝ≥0∞` 中的「除法」步骤：
由 Tonelli + Hölder 只能得到
`S ≤ S ^ (1/q) * T`（`S = ∫⁻ x (∫⁻ y, F x y)^r`，`T = ∫⁻ y eLpNorm (F · y) p μ`），
要把 `S` 消去必须先知道 `S < ⊤`；而在 `T < ⊤`、`S = ⊤` 的边界情形下，
需要先用 `S_{n,s} = ∫⁻ x in s, (min (G x) n)^r`（`s` 取遍 σ-有限穷尽、
`n → ∞`）作双重单调极限，Mathlib v4.36 无现成的 `eLpNorm` 对偶刻画
（`eLpNorm = ⨆ ∫⁻ f * h`，`‖h‖_q ≤ 1`）可直接绕开该步骤。

## 实现说明

Mathlib 只有 Hölder 对偶形式的卷积估计 `eLpNorm_convolution_le`
（`L^p * L^q → L^∞`），没有 `L^1 * L^p → L^p` 的 Young 不等式，
也没有「平移在 `L^p` 中连续」这一结论，因此这些工具必须在本文件里重建。
核心手段是：把磨光写成 `u^ε(x) = ∫ z, η_ε(z) • u(x - z)`，
对**概率密度** `η_ε` 用幂平均（Hölder）不等式，再用 Tonelli 交换积分次序。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution Pointwise

namespace LeanProject.PDE

set_option maxHeartbeats 1200000

set_option linter.style.haveILetI false

variable {n : ℕ}

/-! ## 概率密度下的幂平均不等式 -/

/-- **概率密度下的幂平均不等式**。

设 `Φ : α → ℝ≥0∞` 是总质量 `1` 的密度（`∫⁻ z, Φ z = 1`），`a ≥ 0`，`r ≥ 1`。则
`(∫⁻ z, Φ z * a z) ^ r ≤ ∫⁻ z, Φ z * a z ^ r`。

这是 `t ↦ t ^ r` 的凸性（Jensen 不等式）在 `ℝ≥0∞` 值函数上的形式，
证明用 Hölder 不等式：把 `Φ * a` 拆成 `Φ ^ (1/r) * a` 与 `Φ ^ (1/q)`
（`q` 为 `r` 的共轭指数），对这对因子用 `ENNReal.lintegral_mul_le_Lp_mul_Lq`。 -/
theorem lpTools_rpow_lintegral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Φ a : α → ℝ≥0∞} (hΦ : AEMeasurable Φ μ) (ha : AEMeasurable a μ)
    (hΦ1 : ∫⁻ z, Φ z ∂μ = 1) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ z, Φ z * a z ∂μ) ^ r ≤ ∫⁻ z, Φ z * a z ^ r ∂μ := by
  rcases eq_or_lt_of_le hr with h | hr1
  · subst h
    simp
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  obtain ⟨hr_gt, hinv⟩ := Real.holderConjugate_iff.mp (Real.HolderConjugate.conjExponent hr1)
  have hq0 : 0 < r.conjExponent := by
    have h1 : 0 < r⁻¹ := inv_pos.mpr hr0
    have h1' : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
    have h2 : 0 < (r.conjExponent)⁻¹ := by linarith
    exact inv_pos.mp h2
  have h1r : (0 : ℝ) ≤ 1 / r := by positivity
  have h1q : (0 : ℝ) ≤ 1 / r.conjExponent := by positivity
  have hrq : 1 / r + 1 / r.conjExponent = 1 := by
    rw [one_div, one_div]
    exact hinv
  -- 两个 Hölder 因子
  set F : α → ℝ≥0∞ := fun z => Φ z ^ (1 / r) * a z with hF
  set G : α → ℝ≥0∞ := fun z => Φ z ^ (1 / r.conjExponent) with hG
  have hF_meas : AEMeasurable F μ := (hΦ.pow_const _).mul ha
  have hG_meas : AEMeasurable G μ := hΦ.pow_const _
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := μ) (p := r) (q := r.conjExponent)
    (Real.HolderConjugate.conjExponent hr1) hF_meas hG_meas
  -- 逐点的三个恒等式
  have key1 : ∀ z, F z * G z = Φ z * a z := by
    intro z
    simp only [hF, hG]
    rw [mul_assoc, mul_comm (a z) (Φ z ^ (1 / r.conjExponent)), ← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg (1 / r) (1 / r.conjExponent) h1r h1q, hrq,
      ENNReal.rpow_one]
  have h1r' : 1 / r * r = 1 := by
    rw [one_div, inv_mul_cancel₀ hr0.ne']
  have h1q' : 1 / r.conjExponent * r.conjExponent = 1 := by
    rw [one_div, inv_mul_cancel₀ hq0.ne']
  have key2 : ∀ z, F z ^ r = Φ z * a z ^ r := by
    intro z
    simp only [hF]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, h1r',
      ENNReal.rpow_one]
  have key3 : ∀ z, G z ^ r.conjExponent = Φ z := by
    intro z
    simp only [hG]
    rw [← ENNReal.rpow_mul, h1q', ENNReal.rpow_one]
  have hmain : ∫⁻ z, Φ z * a z ∂μ ≤ (∫⁻ z, Φ z * a z ^ r ∂μ) ^ (1 / r) := by
    calc ∫⁻ z, Φ z * a z ∂μ = ∫⁻ z, (F * G) z ∂μ := by
          apply lintegral_congr
          intro z
          simp only [Pi.mul_apply]
          exact (key1 z).symm
      _ ≤ (∫⁻ z, F z ^ r ∂μ) ^ (1 / r) *
            (∫⁻ z, G z ^ r.conjExponent ∂μ) ^ (1 / r.conjExponent) := hholder
      _ = (∫⁻ z, Φ z * a z ^ r ∂μ) ^ (1 / r) * (∫⁻ z, Φ z ∂μ) ^ (1 / r.conjExponent) := by
          rw [lintegral_congr key2, lintegral_congr key3]
      _ = (∫⁻ z, Φ z * a z ^ r ∂μ) ^ (1 / r) := by
          rw [hΦ1, ENNReal.one_rpow, mul_one]
  calc (∫⁻ z, Φ z * a z ∂μ) ^ r
      ≤ ((∫⁻ z, Φ z * a z ^ r ∂μ) ^ (1 / r)) ^ r := ENNReal.rpow_le_rpow hmain hr0.le
    _ = (∫⁻ z, Φ z * a z ^ r ∂μ) ^ (1 / r * r) := by rw [ENNReal.rpow_mul]
    _ = ∫⁻ z, Φ z * a z ^ r ∂μ := by rw [h1r', ENNReal.rpow_one]

/-! ## 磨光的逐点 Jensen 型估计 -/

/-- **磨光的逐点 Jensen 型估计**。

对 `1 ≤ p < ∞`、`f ∈ L^p`、`x : ℝⁿ`：
`‖u^ε(x)‖ ^ p ≤ ∫ η_ε(x - y) ‖u(y)‖ ^ p dy`（在 `ℝ≥0∞` 中）。

证明：`u^ε(x) = ∫ η_ε(x - y) u(y) dy`，于是
`‖u^ε(x)‖ ≤ ∫ η_ε(x - y) ‖u(y)‖ dy`；密度 `y ↦ η_ε(x - y)` 的总质量为
`1`（`lintegral_sub_left_eq_self` + `integral_molKernel`），
故可用幂平均不等式 `lpTools_rpow_lintegral_mul_le`。 -/
theorem lpTools_eLpNorm_mollify_pointwise
    (ε : ℝ) (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖mollify (n := n) ε hε f x‖ₑ ^ p.toReal ≤
      ∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖f y‖ₑ ^ p.toReal := by
  have hr : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hp_top hp
    simpa using h
  have hr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr
  have hker_cont : Continuous
      (fun y : EuclideanSpace ℝ (Fin n) => molKernel (n := n) ε hε (x - y)) :=
    (continuous_molKernel ε hε).comp (continuous_const.sub continuous_id)
  have hΦ_meas : AEMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (molKernel (n := n) ε hε (x - y))) volume :=
    hker_cont.aemeasurable.ennreal_ofReal
  have ha_meas : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) => ‖f y‖ₑ) volume :=
    hf.aestronglyMeasurable.aemeasurable.eNorm
  have hΦ1 : ∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) = 1 := by
    rw [lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (molKernel (n := n) ε hε z)) x,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_molKernel ε hε)
        (Eventually.of_forall (molKernel_nonneg ε hε)),
      integral_molKernel]
    simp
  have hstep : ‖mollify (n := n) ε hε f x‖ₑ ≤
      ∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖f y‖ₑ := by
    have h := eNorm_integral_le_lintegral_eNorm
      (fun y : EuclideanSpace ℝ (Fin n) => molKernel (n := n) ε hε (x - y) * f y) (μ := volume)
    simp only [mollify]
    refine h.trans_eq ?_
    apply lintegral_congr
    intro y
    rw [eNorm_mul, Real.eNorm_eq_ofReal (molKernel_nonneg ε hε (x - y)),
      Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
  calc ‖mollify (n := n) ε hε f x‖ₑ ^ p.toReal
      ≤ (∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖f y‖ₑ) ^ p.toReal :=
        ENNReal.rpow_le_rpow hstep hr0.le
    _ ≤ ∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖f y‖ₑ ^ p.toReal :=
        lpTools_rpow_lintegral_mul_le hΦ_meas ha_meas hΦ1 hr

/-- **磨光是 `L^p` 压缩**（Jensen 型卷积估计）。

对 `1 ≤ p < ∞`、`f ∈ L^p(ℝⁿ)`：`‖η_ε * f‖_{L^p} ≤ ‖f‖_{L^p}`。

证明：由 `lpTools_eLpNorm_mollify_pointwise` 逐点估计，再用 Tonelli 交换
`x` 与 `y` 的积分次序；内层 `∫⁻ x, η_ε(x - y)` 由平移不变性等于
`∫⁻ x, η_ε x = 1`（`lintegral_sub_right_eq_self`）。

这是 `Approximation.lean` 中磨光逼近定理以及 `SobolevInequality.lean`
中 `W^{1,p}` 磨光估计的核心工具。 -/
theorem lpTools_eLpNorm_mollify_le (ε : ℝ) (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume) :
    eLpNorm (mollify (n := n) ε hε f) p volume ≤ eLpNorm f p volume := by
  have hr : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hp_top hp
    simpa using h
  have hr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hloc : LocallyIntegrable f volume := hf.locallyIntegrable hp
  have hmeas : AEStronglyMeasurable (mollify (n := n) ε hε f) volume :=
    (mollify_contDiff hloc ε hε).continuous.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ?_ (le_of_lt (one_div_pos.mpr hr0))
  have hAEM : AEMeasurable (Function.uncurry (fun x y : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖f y‖ₑ ^ p.toReal))
      (volume.prod volume) := by
    have h1 : AEMeasurable (Function.uncurry (fun x y : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (molKernel (n := n) ε hε (x - y)))) (volume.prod volume) := by
      have hc : Continuous (fun pq : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          molKernel (n := n) ε hε (pq.1 - pq.2)) :=
        (continuous_molKernel ε hε).comp (continuous_fst.sub continuous_snd)
      exact (hc.aemeasurable (μ := volume.prod volume)).ennreal_ofReal
    have h2 : AEMeasurable (Function.uncurry (fun x y : EuclideanSpace ℝ (Fin n) =>
        ‖f y‖ₑ ^ p.toReal)) (volume.prod volume) := by
      have hc : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) => ‖f y‖ₑ ^ p.toReal) volume :=
        (hf.aestronglyMeasurable.aemeasurable.eNorm).pow_const _
      exact hc.comp_snd
    exact h1.mul h2
  have hinner : ∀ y : EuclideanSpace ℝ (Fin n),
      ∫⁻ x, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) = 1 := by
    intro y
    rw [lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (molKernel (n := n) ε hε z)) y,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_molKernel ε hε)
        (Eventually.of_forall (molKernel_nonneg ε hε)),
      integral_molKernel]
    simp
  calc ∫⁻ x, ‖mollify (n := n) ε hε f x‖ₑ ^ p.toReal
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖f y‖ₑ ^ p.toReal := by
        apply lintegral_mono
        intro x
        exact lpTools_eLpNorm_mollify_pointwise ε hε hp hp_top hf x
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖f y‖ₑ ^ p.toReal :=
        lintegral_lintegral_swap hAEM
    _ = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (molKernel (n := n) ε hε (x - y))) * ‖f y‖ₑ ^ p.toReal := by
        apply lintegral_congr
        intro y
        have hker_meas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
            ENNReal.ofReal (molKernel (n := n) ε hε (x - y))) volume :=
          ((continuous_molKernel ε hε).comp
            (continuous_id.sub continuous_const)).aemeasurable.ennreal_ofReal
        exact lintegral_mul_const'' _ hker_meas
    _ = ∫⁻ y, ‖f y‖ₑ ^ p.toReal := by
        simp only [hinner, one_mul]

/-! ## 由实积分的收敛推出 `eLpNorm` 的收敛 -/

/-- **由实积分的收敛推出 `eLpNorm` 的收敛**。

若 `∫ x, ‖h t x‖ ^ r → 0`（`r = p.toReal`），且每个 `‖h t ·‖ ^ r` 可积，
则 `‖h t‖_{L^p} → 0`。证明用 `‖h t‖_{L^p} = (∫ ‖h t‖ ^ r) ^ (1/r)`。 -/
theorem lpTools_tendsto_eLpNorm_of_integral {ι : Type*} {l : Filter ι}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {h : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hmeas : ∀ᶠ t in l, AEStronglyMeasurable (h t) volume)
    (hint : ∀ᶠ t in l, Integrable (fun x => ‖h t x‖ ^ p.toReal) volume)
    (hconv : Tendsto (fun t => ∫ x, ‖h t x‖ ^ p.toReal) l (nhds 0)) :
    Tendsto (fun t => eLpNorm (h t) p volume) l (nhds 0) := by
  have hr : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hp_top hp
    simpa using h
  have hr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  obtain ⟨δ, hδ0, hδa⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ a := by
    rcases eq_or_ne a ⊤ with htop | htop
    · exact ⟨1, one_pos, by rw [htop]; exact le_top⟩
    · exact ⟨a.toReal, ENNReal.toReal_pos ha.ne' htop,
        le_of_eq (ENNReal.ofReal_toReal htop)⟩
  have hpos : 0 < δ ^ p.toReal := Real.rpow_pos_of_pos hδ0 _
  filter_upwards [hmeas, hint, (tendsto_order.1 hconv).2 (δ ^ p.toReal) hpos]
    with t hmt hit hlt
  have hA0 : 0 ≤ ∫ x, ‖h t x‖ ^ p.toReal :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hmul : p.toReal * (1 / p.toReal) = 1 := by field_simp
  have hlint : ∫⁻ x, ‖h t x‖ₑ ^ p.toReal = ENNReal.ofReal (∫ x, ‖h t x‖ ^ p.toReal) := by
    have hcongr : ∫⁻ x, ‖h t x‖ₑ ^ p.toReal
        = ∫⁻ x, ENNReal.ofReal (‖h t x‖ ^ p.toReal) := by
      apply lintegral_congr
      intro x
      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
    rw [hcongr]
    exact (ofReal_integral_eq_lintegral_ofReal hit
      (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)).symm
  have hEq : eLpNorm (h t) p volume
      = ENNReal.ofReal ((∫ x, ‖h t x‖ ^ p.toReal) ^ (1 / p.toReal)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmt, hlint,
      ← ENNReal.ofReal_rpow_of_nonneg hA0
        (le_of_lt (by positivity : (0 : ℝ) < 1 / p.toReal))]
  rw [hEq]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hδa
  calc (∫ x, ‖h t x‖ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (δ ^ p.toReal) ^ (1 / p.toReal) := Real.rpow_le_rpow hA0 hlt.le (by positivity)
    _ = δ := by rw [← Real.rpow_mul hδ0.le, hmul, Real.rpow_one]

/-! ## 连续紧支撑函数的平移在 `L^p` 中连续 -/

/-- **连续紧支撑函数的平移在 `L^p` 中连续**。

设 `g` 连续且具紧支撑。则 `‖g(· - t) - g‖_{L^p} → 0`（`t → 0`）。

证明：取支配函数 `(2C)^p · 1_{K + B(0,1)}`（`C = sup ‖g‖`，`K = tsupport g`），
用控制收敛定理证明 `∫ ‖g(x - t) - g x‖^p → 0`，再用
`lpTools_tendsto_eLpNorm_of_integral` 转回 `eLpNorm`。
这是 `Trace.lean` 中「边界附近平移不改变 `L^p` 范数」论证的基础。 -/
theorem lpTools_tendsto_eLpNorm_sub_translation_of_continuous
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hgc : Continuous g) (hgk : HasCompactSupport g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    Tendsto (fun t : EuclideanSpace ℝ (Fin n) => eLpNorm (fun x => g (x - t) - g x) p volume)
      (nhds 0) (nhds 0) := by
  have hr : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hp_top hp
    simpa using h
  have hr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨C, hC⟩ := hgk.exists_bound_of_continuous hgc
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (g 0)) (hC 0)
  set K₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    tsupport g + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 with hK₁eq
  have hK₁c : IsCompact K₁ := hK₁eq ▸ hgk.isCompact.add (isCompact_closedBall 0 1)
  have hK₁fin : volume K₁ ≠ ⊤ := hK₁c.measure_lt_top.ne
  have hK₁meas : MeasurableSet K₁ := hK₁c.isClosed.measurableSet
  let bound : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => (2 * C) ^ p.toReal * K₁.indicator (fun _ => (1 : ℝ)) x
  have hbound_eq : ∀ x, bound x
      = (2 * C) ^ p.toReal * K₁.indicator (fun _ => (1 : ℝ)) x := fun _ => rfl
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (K₁.indicator (fun _ => (1 : ℝ))) volume := by
      rw [integrable_indicator_iff hK₁meas]
      exact integrableOn_const hK₁fin (by simp)
    exact h1.const_mul _
  -- 在 `K₁` 之外 `g(· - t)` 与 `g` 都为零
  have hsupp : ∀ (t : EuclideanSpace ℝ (Fin n)), ‖t‖ ≤ 1 →
      ∀ x, x ∉ K₁ → g (x - t) - g x = 0 := by
    intro t ht x hx
    have hx' : x ∉ tsupport g + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [hK₁eq] at hx
      exact hx
    have htmem : t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ht
    have hx1 : g x = 0 := by
      by_contra hne
      have hmem : x ∈ tsupport g := subset_tsupport g (Function.mem_support.mpr hne)
      have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 1 := by simp
      exact hx' (by simpa using Set.add_mem_add hmem h0)
    have hx2 : g (x - t) = 0 := by
      by_contra hne
      have hmem : x - t ∈ tsupport g := subset_tsupport g (Function.mem_support.mpr hne)
      exact hx' (by simpa using Set.add_mem_add hmem htmem)
    rw [hx2, hx1, sub_zero]
  -- 每个 `t`（`‖t‖ ≤ 1`）下 `‖g(x - t) - g x‖ ^ r` 都被 `bound` 控制
  have hkey : ∀ (t : EuclideanSpace ℝ (Fin n)), ‖t‖ ≤ 1 →
      ∀ x, ‖‖g (x - t) - g x‖ ^ p.toReal‖ ≤ bound x := by
    intro t ht x
    by_cases hx : x ∈ K₁
    · have h1 : ‖g (x - t) - g x‖ ≤ 2 * C := by
        calc ‖g (x - t) - g x‖ ≤ ‖g (x - t)‖ + ‖g x‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add (hC _) (hC _)
          _ = 2 * C := by ring
      rw [hbound_eq, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Set.indicator_of_mem hx, mul_one]
      exact Real.rpow_le_rpow (norm_nonneg _) h1 hr0.le
    · have h0 : g (x - t) - g x = 0 := hsupp t ht x hx
      rw [hbound_eq, h0, Set.indicator_of_notMem hx, mul_zero]
      simp [Real.zero_rpow hr0.ne']
  -- 控制收敛
  have hA : Tendsto (fun t : EuclideanSpace ℝ (Fin n) => ∫ x, ‖g (x - t) - g x‖ ^ p.toReal)
      (nhds 0) (nhds 0) := by
    have hcont : ∀ t : EuclideanSpace ℝ (Fin n),
        Continuous (fun x : EuclideanSpace ℝ (Fin n) => ‖g (x - t) - g x‖ ^ p.toReal) :=
      fun t => by fun_prop
    have hmain := tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := nhds (0 : EuclideanSpace ℝ (Fin n)))
      (F := fun t x => ‖g (x - t) - g x‖ ^ p.toReal) (f := fun _ => (0 : ℝ)) bound
      (Filter.Eventually.of_forall fun t => (hcont t).aestronglyMeasurable)
      (by
        filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one]
          with t ht
        filter_upwards with x
        exact hkey t (by simpa [Metric.mem_closedBall, dist_eq_norm] using ht) x)
      hbound_int
      (by
        filter_upwards with x
        have hcont_x : Continuous (fun t : EuclideanSpace ℝ (Fin n) => g (x - t)) :=
          hgc.comp (continuous_const.sub continuous_id)
        have h1 : Tendsto (fun t : EuclideanSpace ℝ (Fin n) => g (x - t) - g x)
            (nhds 0) (nhds 0) := by
          have h0 : Tendsto (fun t : EuclideanSpace ℝ (Fin n) => g (x - t)) (nhds 0) (nhds (g x)) := by
            simpa using hcont_x.tendsto 0
          have h2 : Tendsto (fun _ : EuclideanSpace ℝ (Fin n) => g x) (nhds 0) (nhds (g x)) :=
            tendsto_const_nhds
          simpa using h0.sub h2
        have h2 : Tendsto (fun t : EuclideanSpace ℝ (Fin n) => ‖g (x - t) - g x‖)
            (nhds 0) (nhds 0) := by
          simpa using h1.norm
        have h3 : Tendsto (fun t : EuclideanSpace ℝ (Fin n) => ‖g (x - t) - g x‖ ^ p.toReal)
            (nhds 0) (nhds (0 ^ p.toReal)) :=
          ((Real.continuous_rpow_const hr0.le).tendsto 0).comp h2
        simpa [Real.zero_rpow hr0.ne'] using h3)
    simpa using hmain
  refine lpTools_tendsto_eLpNorm_of_integral hp hp_top ?_ ?_ hA
  · filter_upwards with t
    exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) => g (x - t) - g x).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one]
      with t ht
    refine Integrable.mono' hbound_int
      (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        ‖g (x - t) - g x‖ ^ p.toReal)).aestronglyMeasurable ?_
    filter_upwards with x
    exact hkey t (by simpa [Metric.closedBall, dist_eq_norm] using ht) x

/-! ## 平移在 `L^p` 中连续 -/

/-- **平移在 `L^p` 中连续**（`1 ≤ p < ∞`）。

对 `f ∈ L^p(ℝⁿ)`：`‖f(· - t) - f‖_{L^p} → 0`（`t → 0`）。

证明：ε 论证。取连续紧支撑 `g` 使 `‖f - g‖_{L^p}` 任意小；
由平移的测度不变性，`‖f(· - t) - f‖ ≤ 2‖f - g‖ + ‖g(· - t) - g‖`，
最后一项由 `lpTools_tendsto_eLpNorm_sub_translation_of_continuous` 趋于零。

供 `DifferenceQuotient.lean`（差商估计）与 `Trace.lean` 使用。 -/
theorem lpTools_tendsto_eLpNorm_sub_translation {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun t : EuclideanSpace ℝ (Fin n) => eLpNorm (fun x => f (x - t) - f x) p volume)
      (nhds 0) (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  obtain ⟨δ, hδ0, hδa⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ a := by
    rcases eq_or_ne a ⊤ with htop | htop
    · exact ⟨1, one_pos, by rw [htop]; exact le_top⟩
    · exact ⟨a.toReal, ENNReal.toReal_pos ha.ne' htop,
        le_of_eq (ENNReal.ofReal_toReal htop)⟩
  obtain ⟨g, hgk, hgfg, hgc, hgm⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (p := p) hp_top
      (ε := ENNReal.ofReal (δ / 4)) (by positivity)
  have hgt : Tendsto (fun t : EuclideanSpace ℝ (Fin n) => eLpNorm (fun x => g (x - t) - g x) p volume)
      (nhds 0) (nhds 0) :=
    lpTools_tendsto_eLpNorm_sub_translation_of_continuous hgc hgk hp hp_top
  rw [ENNReal.tendsto_nhds_zero] at hgt
  filter_upwards [hgt (ENNReal.ofReal (δ / 2)) (by positivity)] with t ht
  have hdecomp : (fun x => f (x - t) - f x) =
      fun x => (f (x - t) - g (x - t)) + (g (x - t) - g x) + (g x - f x) := by
    funext x
    ring
  have hEq1 : eLpNorm (fun x => f (x - t) - g (x - t)) p volume
      = eLpNorm (fun x => f x - g x) p volume := by
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => x - t) volume volume :=
      measurePreserving_sub_right volume t
    have h := eLpNorm_comp_measurePreserving (p := p) (μ := volume) (ν := volume)
      (f := fun x : EuclideanSpace ℝ (Fin n) => x - t) (g := fun x => f x - g x)
      (hf.aestronglyMeasurable.sub hgm.aestronglyMeasurable) hmp
    simpa only [Function.comp_def] using h
  have hEq2 : eLpNorm (fun x => g x - f x) p volume = eLpNorm (fun x => f x - g x) p volume :=
    eLpNorm_sub_comm (fun x => g x) (fun x => f x) p volume
  have harith : ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 4)
      = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hdecomp]
  calc eLpNorm (fun x => (f (x - t) - g (x - t)) + (g (x - t) - g x) + (g x - f x)) p volume
      ≤ eLpNorm (fun x => (f (x - t) - g (x - t)) + (g (x - t) - g x)) p volume
        + eLpNorm (fun x => g x - f x) p volume := eLpNorm_add_le hp
    _ ≤ (eLpNorm (fun x => f (x - t) - g (x - t)) p volume
        + eLpNorm (fun x => g (x - t) - g x) p volume)
        + eLpNorm (fun x => g x - f x) p volume := by
        gcongr
        exact eLpNorm_add_le hp
    _ = eLpNorm (fun x => f x - g x) p volume + eLpNorm (fun x => g (x - t) - g x) p volume
        + eLpNorm (fun x => f x - g x) p volume := by rw [hEq1, hEq2]
    _ ≤ ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 4) := by
        refine add_le_add (add_le_add ?_ ht) ?_
        · exact hgfg
        · exact hgfg
    _ = ENNReal.ofReal δ := harith
    _ ≤ a := hδa

/-! ## 磨光在 `L^p` 中逼近原函数 -/

/-- 把磨光延拓到 `ε ≤ 0`（取零函数），以便用 `nhdsWithin 0 (Set.Ioi 0)`
书写「`ε → 0⁺`」的极限。在 `0 < ε` 时它与 `mollify ε hε u` 相同
（`lpToolsMollify_of_pos`）。 -/
noncomputable def lpToolsMollify (ε : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  if h : 0 < ε then mollify (n := n) ε h u else 0

theorem lpToolsMollify_of_pos {ε : ℝ} (h : 0 < ε)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    lpToolsMollify (n := n) ε u = mollify (n := n) ε h u := dite_eq_left h

/-- **磨光核（平移后）与有界连续函数之积可积**。

`η_ε(x - ·)` 支撑在紧集 `closedBall x (2ε)` 内且一致有界，
故乘积在该紧集上被常数控制；紧集外乘积为零，于是整体可积。 -/
theorem lpTools_integrable_molKernel_mul_of_bound {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : Continuous v) {Cv : ℝ} (hvC : ∀ y, ‖v y‖ ≤ Cv)
    (ε : ℝ) (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y => molKernel (n := n) ε hε (x - y) * v y) volume := by
  obtain ⟨C, hC⟩ := (hasCompactSupport_molKernel (n := n) ε hε).exists_bound_of_continuous
    (continuous_molKernel (n := n) ε hε)
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (molKernel (n := n) ε hε 0)) (hC 0)
  have hCv0 : 0 ≤ Cv := le_trans (norm_nonneg (v 0)) (hvC 0)
  set K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x (2 * ε) with hK
  have hKc : IsCompact K := isCompact_closedBall x (2 * ε)
  have hsupp : ∀ y, y ∉ K → molKernel (n := n) ε hε (x - y) = 0 := by
    intro y hy
    rw [hK, Metric.mem_closedBall, not_le, dist_eq_norm] at hy
    exact molKernel_eq_zero_of_le_dist ε hε (le_of_lt (by rwa [norm_sub_rev] at hy))
  have hfinK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  haveI := hfinK
  have hcont : Continuous (fun y => molKernel (n := n) ε hε (x - y) * v y) :=
    ((continuous_molKernel ε hε).comp (continuous_const.sub continuous_id)).mul hv
  have h1 : Integrable (fun y => molKernel (n := n) ε hε (x - y) * v y)
      (volume.restrict K) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (C * Cv) ?_
    filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (molKernel_nonneg ε hε (x - y))]
    have hCy : molKernel (n := n) ε hε (x - y) ≤ C := by
      have h := hC (x - y)
      rwa [Real.norm_of_nonneg (molKernel_nonneg ε hε (x - y))] at h
    exact mul_le_mul hCy (hvC y) (norm_nonneg _) hC0
  have h2 : IntegrableOn (fun y => molKernel (n := n) ε hε (x - y) * v y) K volume := h1
  rw [integrableOn_iff_integrable_of_support_subset (s := K)] at h2
  · exact h2
  · intro y hy
    rw [Function.mem_support] at hy
    by_contra hcon
    exact hy (by rw [hsupp y hcon, zero_mul])

/-- **磨光核（平移后）与 `L^p` 函数之积可积**。

`η_ε(x - ·)` 支撑在紧集 `closedBall x (2ε)` 内且一致有界，
而 `u ∈ L^p` 局部可积，故 `u` 在该紧集上可积，乘积因而可积。 -/
theorem lpTools_integrable_molKernel_mul {p : ℝ≥0∞} (hp : 1 ≤ p) (_hp_top : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u p volume)
    (ε : ℝ) (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y => molKernel (n := n) ε hε (x - y) * u y) volume := by
  obtain ⟨C, hC⟩ := (hasCompactSupport_molKernel (n := n) ε hε).exists_bound_of_continuous
    (continuous_molKernel (n := n) ε hε)
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (molKernel (n := n) ε hε 0)) (hC 0)
  set K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x (2 * ε) with hK
  have hKc : IsCompact K := isCompact_closedBall x (2 * ε)
  have hsupp : ∀ y, y ∉ K → molKernel (n := n) ε hε (x - y) = 0 := by
    intro y hy
    rw [hK, Metric.mem_closedBall, not_le, dist_eq_norm] at hy
    exact molKernel_eq_zero_of_le_dist ε hε (le_of_lt (by rwa [norm_sub_rev] at hy))
  have hloc : IntegrableOn u K volume := hu.locallyIntegrable hp |>.integrableOn_isCompact hKc
  have hfinK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  haveI := hfinK
  have hmeas : AEStronglyMeasurable (fun y => molKernel (n := n) ε hε (x - y) * u y)
      (volume.restrict K) :=
    (((continuous_molKernel ε hε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hu.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  have h1 : Integrable (fun y => molKernel (n := n) ε hε (x - y) * u y)
      (volume.restrict K) := by
    refine Integrable.mono' (hloc.norm.const_mul C) hmeas ?_
    filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (molKernel_nonneg ε hε (x - y))]
    have hCy : molKernel (n := n) ε hε (x - y) ≤ C := by
      have h := hC (x - y)
      rwa [Real.norm_of_nonneg (molKernel_nonneg ε hε (x - y))] at h
    exact mul_le_mul_of_nonneg_right hCy (norm_nonneg _)
  have h2 : IntegrableOn (fun y => molKernel (n := n) ε hε (x - y) * u y) K volume := h1
  rw [integrableOn_iff_integrable_of_support_subset (s := K)] at h2
  · exact h2
  · intro y hy
    rw [Function.mem_support] at hy
    by_contra hcon
    exact hy (by rw [hsupp y hcon, zero_mul])

/-- **磨光对减法线性**（`u, v ∈ L^p`，`1 ≤ p < ∞`）：`(u - v)^ε = u^ε - v^ε`。 -/
theorem lpTools_mollify_sub (ε : ℝ) (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u p volume) (hv : MemLp v p volume) :
    mollify (n := n) ε hε (u - v)
      = mollify (n := n) ε hε u - mollify (n := n) ε hε v := by
  funext x
  have hu' := lpTools_integrable_molKernel_mul hp hp_top hu ε hε x
  have hv' := lpTools_integrable_molKernel_mul hp hp_top hv ε hε x
  show (∫ y, molKernel (n := n) ε hε (x - y) * (u y - v y)) =
    (∫ y, molKernel (n := n) ε hε (x - y) * u y)
      - (∫ y, molKernel (n := n) ε hε (x - y) * v y)
  rw [show (∫ y, molKernel (n := n) ε hε (x - y) * (u y - v y))
      = ∫ y, (molKernel (n := n) ε hε (x - y) * u y
          - molKernel (n := n) ε hε (x - y) * v y) from by
        apply integral_congr_ae
        filter_upwards with y
        ring]
  exact integral_sub hu' hv'

/-- **磨光减去常数的积分表示**（连续紧支撑 `g`）：
`g^ε(x) - g(x) = ∫ η_ε(x - y) (g(y) - g(x)) dy`。 -/
theorem lpTools_mollify_sub_const_apply {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hgc : Continuous g) (hgk : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    mollify (n := n) ε hε g x - g x
      = ∫ y, molKernel (n := n) ε hε (x - y) * (g y - g x) := by
  obtain ⟨Cg, hCg⟩ := hgk.exists_bound_of_continuous hgc
  have hi1 : Integrable (fun y => molKernel (n := n) ε hε (x - y) * g y) volume :=
    lpTools_integrable_molKernel_mul_of_bound hgc hCg ε hε x
  have hi2 : Integrable (fun y => molKernel (n := n) ε hε (x - y) * g x) volume :=
    ((integrable_molKernel ε hε).comp_sub_left x).mul_const _
  calc mollify (n := n) ε hε g x - g x
      = (∫ y, molKernel (n := n) ε hε (x - y) * g y) - g x := rfl
    _ = (∫ y, molKernel (n := n) ε hε (x - y) * g y)
          - ∫ y, molKernel (n := n) ε hε (x - y) * g x := by
        rw [integral_mul_const, integral_molKernel_sub, one_mul]
    _ = ∫ y, (molKernel (n := n) ε hε (x - y) * g y
          - molKernel (n := n) ε hε (x - y) * g x) := (integral_sub hi1 hi2).symm
    _ = ∫ y, molKernel (n := n) ε hε (x - y) * (g y - g x) := by
        apply integral_congr_ae
        filter_upwards with y
        ring

/-- **连续紧支撑函数：磨光在 `L^p` 中收敛到自身**（`ε → 0⁺`）。

由 `lpTools_mollify_sub_const_apply`，`g^ε` 逐点收敛到 `g`；所有 `g^ε - g`
的支撑都在固定紧集 `tsupport g + B(0,1)` 内且一致有界，
用控制收敛定理得 `∫ ‖g^ε - g‖^p → 0`，
再由 `lpTools_tendsto_eLpNorm_of_integral` 转成 `eLpNorm → 0`。 -/
theorem lpTools_tendsto_eLpNorm_mollify_sub_of_continuous
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hgc : Continuous g) (hgk : HasCompactSupport g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    Tendsto (fun ε : ℝ => eLpNorm (fun x => lpToolsMollify (n := n) ε g x - g x) p volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hr : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hp_top hp
    simpa using h
  have hr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨C, hC⟩ := hgk.exists_bound_of_continuous hgc
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hgm : MemLp g p volume :=
    memLp_of_bounded_of_hasCompactSupport hC0 hgc.aestronglyMeasurable hC hgk
  set K' : Set (EuclideanSpace ℝ (Fin n)) :=
    tsupport g + Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 with hK'
  have hK'c : IsCompact K' := hgk.isCompact.add (isCompact_closedBall 0 1)
  have hK'meas : MeasurableSet K' := hK'c.isClosed.measurableSet
  -- 支撑包含
  have hsupp : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ x, x ∉ K' →
      lpToolsMollify (n := n) ε g x - g x = 0 := by
    intro ε hε hε2 x hx
    have hx1 : g x = 0 := by
      by_contra hne
      have hmem : x ∈ tsupport g := subset_tsupport g (Function.mem_support.mpr hne)
      have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 1 := by simp
      exact hx (by simpa [hK'] using Set.add_mem_add hmem h0)
    have hzero : mollify (n := n) ε hε g x = 0 := by
      refine mollify_eq_zero_of_eq_zero_on_ball hε ?_
      intro y hy
      by_contra hne
      have hmem : y ∈ tsupport g := subset_tsupport g (Function.mem_support.mpr hne)
      have hdist : ‖x - y‖ ≤ 1 := by
        have h2 : ‖x - y‖ < 2 * ε := hy
        nlinarith
      have ht : x - y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hdist
      exact hx (by simpa [hK'] using Set.add_mem_add hmem ht)
    rw [lpToolsMollify_of_pos hε, hzero, hx1, sub_zero]
  -- 一致界
  have hbound : ∀ ε : ℝ, 0 < ε → ∀ x,
      ‖lpToolsMollify (n := n) ε g x - g x‖ ≤ 2 * C := by
    intro ε hε x
    rw [lpToolsMollify_of_pos hε]
    have hmg : ‖mollify (n := n) ε hε g x‖ ≤ C := by
      have hInt1 : Integrable (fun y => molKernel (n := n) ε hε (x - y) * g y) volume :=
        lpTools_integrable_molKernel_mul_of_bound hgc hC ε hε x
      have hInt2 : Integrable (fun y => molKernel (n := n) ε hε (x - y) * ‖g y‖) volume :=
        lpTools_integrable_molKernel_mul_of_bound hgc.norm
          (fun y => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hC y) ε hε x
      have hInt3 : Integrable (fun y => molKernel (n := n) ε hε (x - y) * C) volume :=
        ((integrable_molKernel ε hε).comp_sub_left x).mul_const C
      rw [show mollify (n := n) ε hε g x
          = ∫ y, molKernel (n := n) ε hε (x - y) * g y from rfl]
      calc ‖∫ y, molKernel (n := n) ε hε (x - y) * g y‖
          ≤ ∫ y, ‖molKernel (n := n) ε hε (x - y) * g y‖ := norm_integral_le_integral_norm _
        _ = ∫ y, molKernel (n := n) ε hε (x - y) * ‖g y‖ := by
            apply integral_congr_ae
            filter_upwards with y
            rw [norm_mul, Real.norm_of_nonneg (molKernel_nonneg ε hε (x - y))]
        _ ≤ ∫ y, molKernel (n := n) ε hε (x - y) * C := by
            refine integral_mono hInt2 hInt3 (fun y => ?_)
            exact mul_le_mul_of_nonneg_left (hC y) (molKernel_nonneg ε hε (x - y))
        _ = C := by
            rw [integral_mul_const, integral_molKernel_sub, one_mul]
    calc ‖mollify (n := n) ε hε g x - g x‖
        ≤ ‖mollify (n := n) ε hε g x‖ + ‖g x‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add hmg (hC x)
      _ = 2 * C := by ring
  -- 逐点收敛
  have hlim : ∀ x : EuclideanSpace ℝ (Fin n),
      Tendsto (fun ε : ℝ => lpToolsMollify (n := n) ε g x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) := by
    intro x
    rw [Metric.tendsto_nhds]
    intro η hη
    have hcontx : ContinuousAt g x := hgc.continuousAt
    rw [Metric.continuousAt_iff] at hcontx
    obtain ⟨δ, hδ0, hδ⟩ := hcontx (η / 2) (by positivity)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))]
      with ε hε hεδ
    rw [dist_eq_norm, lpToolsMollify_of_pos hε, lpTools_mollify_sub_const_apply hgc hgk hε x]
    have hInt4 : Integrable (fun y => molKernel (n := n) ε hε (x - y) * ‖g y - g x‖) volume :=
      lpTools_integrable_molKernel_mul_of_bound (hgc.sub continuous_const).norm
        (Cv := 2 * C) (fun y => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖g y - g x‖ ≤ ‖g y‖ + ‖g x‖ := norm_sub_le _ _
            _ ≤ C + C := add_le_add (hC y) (hC x)
            _ = 2 * C := by ring) ε hε x
    have hInt5 : Integrable (fun y => molKernel (n := n) ε hε (x - y) * (η / 2)) volume :=
      ((integrable_molKernel ε hε).comp_sub_left x).mul_const _
    have hεδ' : ε < δ / 2 := hεδ
    have hpt : ∀ y, molKernel (n := n) ε hε (x - y) * ‖g y - g x‖
        ≤ molKernel (n := n) ε hε (x - y) * (η / 2) := by
      intro y
      by_cases hφ : molKernel (n := n) ε hε (x - y) = 0
      · rw [hφ, zero_mul, zero_mul]
      · have hlt : ‖g y - g x‖ < η / 2 := by
          have hφ2 : ‖x - y‖ < 2 * ε := by
            by_contra hcon
            exact hφ (molKernel_eq_zero_of_le_dist ε hε (le_of_not_gt hcon))
          have hd : dist y x < δ := by
            rw [dist_eq_norm, norm_sub_rev]
            linarith
          have hd' := hδ hd
          rwa [dist_eq_norm] at hd'
        exact mul_le_mul_of_nonneg_left hlt.le (molKernel_nonneg ε hε (x - y))
    calc ‖∫ y, molKernel (n := n) ε hε (x - y) * (g y - g x)‖
        ≤ ∫ y, ‖molKernel (n := n) ε hε (x - y) * (g y - g x)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ y, molKernel (n := n) ε hε (x - y) * ‖g y - g x‖ := by
          apply integral_congr_ae
          filter_upwards with y
          rw [norm_mul, Real.norm_of_nonneg (molKernel_nonneg ε hε (x - y))]
      _ ≤ ∫ y, molKernel (n := n) ε hε (x - y) * (η / 2) := integral_mono hInt4 hInt5 hpt
      _ = η / 2 := by rw [integral_mul_const, integral_molKernel_sub, one_mul]
      _ < η := by linarith
  -- 控制收敛
  have hcontOn : ∀ ε : ℝ, 0 < ε → Continuous
      (fun x : EuclideanSpace ℝ (Fin n) => lpToolsMollify (n := n) ε g x - g x) := by
    intro ε hε
    rw [lpToolsMollify_of_pos hε]
    exact ((mollify_contDiff (hgm.locallyIntegrable hp) ε hε).continuous).sub hgc
  have hmain : Tendsto (fun ε : ℝ => ∫ x, ‖lpToolsMollify (n := n) ε g x - g x‖ ^ p.toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hbound_int : Integrable (fun x => (2 * C) ^ p.toReal *
        K'.indicator (fun _ => (1 : ℝ)) x) volume := by
      have h1 : Integrable (K'.indicator (fun _ => (1 : ℝ))) volume := by
        rw [integrable_indicator_iff hK'meas]
        exact integrableOn_const hK'c.measure_lt_top.ne (by simp)
      exact h1.const_mul _
    have hF_meas : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        AEStronglyMeasurable
          (fun x => ‖lpToolsMollify (n := n) ε g x - g x‖ ^ p.toReal) volume := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
          lpToolsMollify (n := n) ε g x - g x) := hcontOn ε hε
      exact (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        ‖lpToolsMollify (n := n) ε g x - g x‖ ^ p.toReal)).aestronglyMeasurable
    have hF_bound : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∀ᵐ x ∂volume, ‖‖lpToolsMollify (n := n) ε g x - g x‖ ^ p.toReal‖
          ≤ (2 * C) ^ p.toReal * K'.indicator (fun _ => (1 : ℝ)) x := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
        with ε hε hε2
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      by_cases hx : x ∈ K'
      · rw [Set.indicator_of_mem hx, mul_one]
        exact Real.rpow_le_rpow (norm_nonneg _) (hbound ε hε x) hr0.le
      · rw [hsupp ε hε hε2.le x hx, Set.indicator_of_notMem hx, mul_zero]
        simp [Real.zero_rpow hr0.ne']
    have hF_lim : ∀ᵐ x ∂volume, Tendsto
        (fun ε : ℝ => ‖lpToolsMollify (n := n) ε g x - g x‖ ^ p.toReal)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      filter_upwards with x
      have h1 : Tendsto (fun ε : ℝ => lpToolsMollify (n := n) ε g x - g x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h0 : Tendsto (fun _ : ℝ => g x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (g x)) :=
          tendsto_const_nhds
        simpa using (hlim x).sub h0
      have h2 : Tendsto (fun ε : ℝ => ‖lpToolsMollify (n := n) ε g x - g x‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using h1.norm
      have h3 : Tendsto (fun ε : ℝ => ‖lpToolsMollify (n := n) ε g x - g x‖ ^ p.toReal)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ p.toReal)) :=
        ((Real.continuous_rpow_const hr0.le).tendsto 0).comp h2
      simpa [Real.zero_rpow hr0.ne'] using h3
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (F := fun ε x => ‖lpToolsMollify (n := n) ε g x - g x‖ ^ p.toReal)
      (f := fun _ => (0 : ℝ))
      (fun x => (2 * C) ^ p.toReal * K'.indicator (fun _ => (1 : ℝ)) x)
      hF_meas hF_bound hbound_int hF_lim
    simpa using h
  refine lpTools_tendsto_eLpNorm_of_integral hp hp_top ?_ ?_ hmain
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hcontOn ε hε).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
      with ε hε hε2
    have hbound_int : Integrable (fun x => (2 * C) ^ p.toReal *
        K'.indicator (fun _ => (1 : ℝ)) x) volume := by
      have h1 : Integrable (K'.indicator (fun _ => (1 : ℝ))) volume := by
        rw [integrable_indicator_iff hK'meas]
        exact integrableOn_const hK'c.measure_lt_top.ne (by simp)
      exact h1.const_mul _
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        lpToolsMollify (n := n) ε g x - g x) := hcontOn ε hε
    refine Integrable.mono' hbound_int
      (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        ‖lpToolsMollify (n := n) ε g x - g x‖ ^ p.toReal)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hx : x ∈ K'
    · rw [Set.indicator_of_mem hx, mul_one]
      exact Real.rpow_le_rpow (norm_nonneg _) (hbound ε hε x) hr0.le
    · rw [hsupp ε hε hε2.le x hx, Set.indicator_of_notMem hx, mul_zero]
      simp [Real.zero_rpow hr0.ne']

/-- **磨光在 `L^p` 中逼近原函数**（`1 ≤ p < ∞`，`ε → 0⁺`）。

即 `‖u^ε - u‖_{L^p} → 0`。这是 Evans §5.3.1「光滑函数的局部逼近定理」的
`L^p` 核心，供 `Approximation.lean` 与 `SobolevInequality.lean`
（`W^{1,p}` 的磨光逼近）使用。

证明：ε/3 论证。取连续紧支撑 `g` 使 `‖f - g‖_{L^p}` 小；
`‖f^ε - f‖ ≤ ‖f^ε - g^ε‖ + ‖g^ε - g‖ + ‖g - f‖`，
其中 `f^ε - g^ε = (f - g)^ε`（`lpTools_mollify_sub`），
故第一项由 `lpTools_eLpNorm_mollify_le` 控制，第二项由
`lpTools_tendsto_eLpNorm_mollify_sub_of_continuous` 趋于零。 -/
theorem mollify_tendsto_Lp' {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hf : MemLp f p volume) :
    Tendsto (fun ε : ℝ => eLpNorm (fun x => lpToolsMollify (n := n) ε f x - f x) p volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  obtain ⟨δ, hδ0, hδa⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ a := by
    rcases eq_or_ne a ⊤ with htop | htop
    · exact ⟨1, one_pos, by rw [htop]; exact le_top⟩
    · exact ⟨a.toReal, ENNReal.toReal_pos ha.ne' htop,
        le_of_eq (ENNReal.ofReal_toReal htop)⟩
  obtain ⟨g, hgk, hgfg, hgc, hgm⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (p := p) hp_top
      (ε := ENNReal.ofReal (δ / 4)) (by positivity)
  have hgt := lpTools_tendsto_eLpNorm_mollify_sub_of_continuous hgc hgk hp hp_top
  rw [ENNReal.tendsto_nhds_zero] at hgt
  filter_upwards [self_mem_nhdsWithin, hgt (ENNReal.ofReal (δ / 2)) (by positivity)]
    with ε hε hεhalf
  have hε0 : 0 < ε := hε
  have hlin : (fun x => lpToolsMollify (n := n) ε f x - lpToolsMollify (n := n) ε g x)
      = mollify (n := n) ε hε0 (f - g) := by
    rw [show (fun x => lpToolsMollify (n := n) ε f x - lpToolsMollify (n := n) ε g x)
        = lpToolsMollify (n := n) ε f - lpToolsMollify (n := n) ε g from rfl,
      lpToolsMollify_of_pos hε0, lpToolsMollify_of_pos hε0,
      lpTools_mollify_sub ε hε0 hp hp_top hf hgm]
  have harith : ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 4)
      = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hdecomp : (fun x => lpToolsMollify (n := n) ε f x - f x) =
      fun x => (lpToolsMollify (n := n) ε f x - lpToolsMollify (n := n) ε g x)
        + (lpToolsMollify (n := n) ε g x - g x) + (g x - f x) := by
    funext x
    ring
  rw [hdecomp]
  calc eLpNorm (fun x => (lpToolsMollify (n := n) ε f x - lpToolsMollify (n := n) ε g x)
        + (lpToolsMollify (n := n) ε g x - g x) + (g x - f x)) p volume
      ≤ eLpNorm (fun x => (lpToolsMollify (n := n) ε f x - lpToolsMollify (n := n) ε g x)
          + (lpToolsMollify (n := n) ε g x - g x)) p volume
        + eLpNorm (fun x => g x - f x) p volume := eLpNorm_add_le hp
    _ ≤ (eLpNorm (fun x => lpToolsMollify (n := n) ε f x
            - lpToolsMollify (n := n) ε g x) p volume
        + eLpNorm (fun x => lpToolsMollify (n := n) ε g x - g x) p volume)
        + eLpNorm (fun x => g x - f x) p volume := by
        gcongr
        exact eLpNorm_add_le hp
    _ ≤ ENNReal.ofReal δ := by
        have h1 : eLpNorm (fun x => lpToolsMollify (n := n) ε f x
            - lpToolsMollify (n := n) ε g x) p volume ≤ ENNReal.ofReal (δ / 4) := by
          rw [hlin]
          exact (lpTools_eLpNorm_mollify_le ε hε0 hp hp_top (hf.sub hgm)).trans hgfg
        have h3 : eLpNorm (fun x => g x - f x) p volume ≤ ENNReal.ofReal (δ / 4) := by
          rw [show (fun x => g x - f x) = (fun x => g x) - (fun x => f x) from rfl,
            eLpNorm_sub_comm]
          exact hgfg
        exact (add_le_add (add_le_add h1 hεhalf) h3).trans (le_of_eq harith)
    _ ≤ a := hδa


/-- **`ε → 0⁺` 的「子类型」形式**：与 `Mollifier.lean` 中的
`mollify_tendsto_Lp` 陈述完全一致（`atBot` 在 `{ε // 0 < ε}` 上即 `ε → 0⁺`），
可直接替换该处尚未完成的证明。 -/
theorem lpTools_mollify_tendsto_Lp {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hu : MemLp u p volume) :
    Tendsto (fun ε : {ε : ℝ // 0 < ε} =>
        eLpNorm (fun x => mollify (n := n) ε.1 ε.2 u x - u x) p volume)
      (atBot ⊓ principal {ε : {ε : ℝ // 0 < ε} | ε.1 < 1}) (nhds 0) := by
  have hsub : Tendsto (fun ε : {ε : ℝ // 0 < ε} => ε.1)
      (atBot ⊓ principal {ε : {ε : ℝ // 0 < ε} | ε.1 < 1}) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun ε => ε.2⟩
    rw [Metric.tendsto_nhds]
    intro η hη
    have hmem : ∀ᶠ ε : {ε : ℝ // 0 < ε} in atBot, dist (ε.1) (0 : ℝ) < η := by
      rw [eventually_atBot]
      refine ⟨⟨η / 2, by positivity⟩, ?_⟩
      intro b hb
      have hle : b.1 ≤ η / 2 := hb
      rw [Real.dist_eq, sub_zero, abs_of_pos b.2]
      linarith
    exact Filter.Eventually.filter_mono inf_le_left hmem
  have hcomp := (mollify_tendsto_Lp' hp hp_top hu).comp hsub
  refine hcomp.congr' ?_
  filter_upwards with ε
  simp only [Function.comp_apply]
  rw [lpToolsMollify_of_pos ε.2]


end LeanProject.PDE