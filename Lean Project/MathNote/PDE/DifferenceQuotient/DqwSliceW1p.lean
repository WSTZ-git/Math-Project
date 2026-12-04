import MathNote.PDE.DifferenceQuotient.DqwW1pAe
import MathNote.PDE.Tools.LineIntegral
import MathNote.PDE.Tools.LpTools
import MathNote.PDE.Tools.Mollifier

/-!
# 差商沿直线的切片：对接引理与逐线 Jensen 界

本文件为 `memW1p_of_diffQuot_bounded`（`DifferenceQuotientW1p.lean`）收尾路线
（模块 docstring 第 4.4 节的「磨光 + liminf」）准备**前两块**基础部件。

## 1. 切片与差商的对接

沿 `eᵢ` 方向过点 `x` 的直线参数化为 `sliceAt i x`，平移一个步长 `h` 就是
`translate i h`（`sliceAt_add_vec`）。由此
`diffQuot i h u (sliceAt i x t) = dqwDQ1 h (fun s => u (sliceAt i x s)) t`
（`diffQuot_sliceAt`）：`ℝⁿ` 上的差商沿直线就是该切片函数的 `dqwDQ1`。

这条对接是全部逐线论证的入口：`DqwAC.lean` / `DqwAC2.lean` 的一维定理
（`dqw_exists_ac_of_diffQuot_bounded`）正是关于 `dqwDQ1` 的陈述。

## 2. 逐线 Jensen 界（本文件的核心）

**陈述**（`dqw_jensen_slice`）：若 `u` 是 `C¹` 的、`h > 0`、`r ≥ 1`，则

`∫⁻ t, ‖D^h u (sliceAt i x t)‖ₑ ^ r ≤ ∫⁻ t, ‖∂ᵢ u (sliceAt i x t)‖ₑ ^ r`

即**光滑函数的差商被导数控制**（`Lʳ` 范数意义下）。这是路线图第 3 步
「逐 `y` 的 Jensen 界」的原型；把 `u` 取成磨光后的 `u^ε` 即得
「`‖D^h u^ε_y‖_{Lʳ(dt)} ≤ ‖∂ᵢ u^ε_y‖_{Lʳ(dt)}`」。

**证明路线**（避开 Mathlib 缺失的 `Lʳ` 值 Minkowski 不等式，全程只用幂平均）：

* `D^h v t = (1/h) ∫_t^{t+h} v'`（一维微积分基本定理）；
* `‖∫_t^{t+h} v'‖ₑ ≤ ∫⁻ s in Ioc t (t+h), ‖v' s‖ₑ`（`eNorm_integral_le_lintegral_eNorm`）；
* 幂平均不等式（`lpTools_rpow_lintegral_mul_le`，取密度 `1/h`，它在 `Ioc t (t+h)`
  上的总质量为 `1`）：`(∫⁻ (1/h) · a)^r ≤ ∫⁻ (1/h) · a^r`；
* Tonelli 交换 `t` 与 `s` 的积分次序；内层 `t ∈ Ico (s-h) s` 的长度为 `h`，故
  `∫⁻ t in Ico (s-h) s, 1/h = 1`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. `sliceAt` 沿法向的平移与差商对接 -/

/-- **沿 `eᵢ` 方向平移与直线参数对接**：
`sliceAt i x (t+h) = sliceAt i x t + h • eᵢ = translate i h (sliceAt i x t)`。 -/
theorem sliceAt_add_vec (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t h : ℝ) :
    sliceAt i x (t + h) = translate i h (sliceAt i x t) := by
  simp only [sliceAt_apply, translate, shiftVec]
  rw [show t + h - x i = (t - x i) + h by ring, add_smul]
  abel

/-- **差商沿直线 = 切片函数的 `dqwDQ1`**。 -/
theorem diffQuot_sliceAt (i : Fin n) (h : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    diffQuot i h u (sliceAt i x t) = dqwDQ1 h (fun s => u (sliceAt i x s)) t := by
  simp only [diffQuot_def, dqwDQ1, sliceAt_add_vec, translate]

/-- 切片函数在 `t` 处的导数：`d/dt (u ∘ sliceAt i x) t = ∂ᵢu (sliceAt i x t)`。 -/
theorem hasDerivAt_slice {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Differentiable ℝ u)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s => u (sliceAt i x s))
      ((fderiv ℝ u (sliceAt i x t)) (EuclideanSpace.single i 1)) t :=
  ((hu (sliceAt i x t)).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_sliceAt i x t)

/-- 切片方向导数关于 `t` 连续（`u` 为 `C¹` 时）。 -/
theorem continuous_slice_fderiv {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous fun t : ℝ => (fderiv ℝ u (sliceAt i x t)) (EuclideanSpace.single i 1) :=
  ((hu.continuous_fderiv (by simp)).comp (continuous_sliceAt i x)).clm_apply continuous_const

/-! ## 2. 逐线 Jensen 界 -/

/-- **`eNorm` 形式的三角不等式**（区间积分版本，`h > 0`）。

`‖∫_t^{t+h} v'‖ₑ ≤ ∫⁻ s in Ioc t (t+h), ‖v' s‖ₑ`。 -/
theorem dqw_eNorm_intervalIntegral_le {v' : ℝ → ℝ} {t h : ℝ} (hh : 0 < h) :
    ‖∫ s in t..(t + h), v' s‖ₑ ≤ ∫⁻ s in Set.Ioc t (t + h), ‖v' s‖ₑ := by
  rw [intervalIntegral.integral_of_le (le_of_lt (by linarith : t < t + h))]
  exact eNorm_integral_le_lintegral_eNorm (fun s => v' s)
    (μ := volume.restrict (Set.Ioc t (t + h)))

/-- **幂平均（密度为常数 `1/h`）**。

对 `h > 0`、`r ≥ 1`、`a : ℝ → ℝ≥0∞`：
`(h⁻¹ * ∫⁻ s in Ioc t (t+h), a s) ^ r ≤ h⁻¹ * ∫⁻ s in Ioc t (t+h), (a s) ^ r`。 -/
theorem dqw_rpow_interval_laverage_le {a : ℝ → ℝ≥0∞} (ha : AEMeasurable a volume)
    {r : ℝ} (hr : 1 ≤ r) {t h : ℝ} (hh : 0 < h) :
    ((ENNReal.ofReal h)⁻¹ * ∫⁻ s in Set.Ioc t (t + h), a s) ^ r
      ≤ (ENNReal.ofReal h)⁻¹ * ∫⁻ s in Set.Ioc t (t + h), (a s) ^ r := by
  have hH : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.mpr hh).ne'
  have hHt : ENNReal.ofReal h ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμ : ∫⁻ _s in Set.Ioc t (t + h), (ENNReal.ofReal h)⁻¹ = 1 := by
    rw [setLIntegral_const, Real.volume_Ioc, show t + h - t = h by ring,
      ENNReal.inv_mul_cancel hH hHt]
  have key := lpTools_rpow_lintegral_mul_le (μ := volume.restrict (Set.Ioc t (t + h)))
    (Φ := fun _ : ℝ => (ENNReal.ofReal h)⁻¹) (a := a) aemeasurable_const
    ha.restrict hμ hr
  rwa [lintegral_const_mul' (μ := volume.restrict (Set.Ioc t (t + h))) _ _
      (ENNReal.inv_ne_top.mpr hH),
    lintegral_const_mul' (μ := volume.restrict (Set.Ioc t (t + h))) _ _
      (ENNReal.inv_ne_top.mpr hH)] at key

/-- **逐线 Jensen 界**（光滑函数的差商被导数控制）。

设 `v` 处处可微、`v'` 连续且 `∀ t, HasDerivAt v (v' t) t`，`h > 0`，`r ≥ 1`。则
`∫⁻ t, ‖D^h v t‖ₑ ^ r ≤ ∫⁻ t, ‖v' t‖ₑ ^ r`。 -/
theorem dqw_jensen_diffQuot_le_pos {v v' : ℝ → ℝ}
    (hv : ∀ t : ℝ, HasDerivAt v (v' t) t) (hv' : Continuous v')
    {r : ℝ} (hr : 1 ≤ r) {h : ℝ} (hh : 0 < h) :
    ∫⁻ t, ‖dqwDQ1 h v t‖ₑ ^ r ≤ ∫⁻ t, ‖v' t‖ₑ ^ r := by
  have hv'int : ∀ a b : ℝ, IntervalIntegrable v' volume a b := fun a b =>
    hv'.intervalIntegrable a b
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le zero_lt_one hr
  have hH : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.mpr hh).ne'
  have hHt : ENNReal.ofReal h ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : (ENNReal.ofReal h)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hH
  -- `‖v' s‖ₑ` 的 `ofReal` 形式与可测性
  have hEqe : (fun s : ℝ => ‖v' s‖ₑ) = fun s => ENNReal.ofReal ‖v' s‖ := by
    funext s
    rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  have hbv : AEMeasurable (fun s : ℝ => ‖v' s‖ₑ) volume := by
    rw [hEqe]
    exact hv'.aemeasurable.norm.ennreal_ofReal
  have hbm : Measurable (fun s : ℝ => ‖v' s‖ₑ ^ r) := by
    have h1 : Measurable (fun s : ℝ => ‖v' s‖ₑ) := by
      rw [hEqe]
      exact hv'.measurable.norm.ennreal_ofReal
    exact h1.pow_const r
  -- 第一步：逐点 `‖D^h v t‖ₑ ^ r ≤ h⁻¹ ∫⁻ s in Ioc t (t+h), ‖v' s‖ₑ ^ r`
  have hpoint : ∀ t : ℝ,
      ‖dqwDQ1 h v t‖ₑ ^ r ≤ (ENNReal.ofReal h)⁻¹ * ∫⁻ s in Set.Ioc t (t + h), ‖v' s‖ₑ ^ r := by
    intro t
    have hFTC : dqwDQ1 h v t = (1 / h) * ∫ s in t..(t + h), v' s := by
      rw [dqwDQ1, lineIntegral_integral_eq_sub_of_hasDerivAt (fun s _ => hv s) (hv'int t (t + h))]
      field_simp
    have hconst : ‖(1 / h : ℝ)‖ₑ = (ENNReal.ofReal h)⁻¹ := by
      rw [Real.eNorm_eq_ofReal (by positivity : (0 : ℝ) ≤ 1 / h),
        ← ENNReal.ofReal_inv_of_pos hh]
      norm_num
    have hstep1 : ‖dqwDQ1 h v t‖ₑ
        ≤ (ENNReal.ofReal h)⁻¹ * ∫⁻ s in Set.Ioc t (t + h), ‖v' s‖ₑ := by
      rw [hFTC, eNorm_mul, hconst]
      exact mul_le_mul_right (dqw_eNorm_intervalIntegral_le hh) _
    exact (ENNReal.rpow_le_rpow hstep1 hr0.le).trans
      (dqw_rpow_interval_laverage_le hbv hr hh)
  -- 第二步：Tonelli
  have hmeas : AEMeasurable
      (Function.uncurry fun t s : ℝ =>
        (ENNReal.ofReal h)⁻¹ * (Set.Ioc t (t + h)).indicator (fun u => ‖v' u‖ₑ ^ r) s)
      (volume.prod volume) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ p.1 + h} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const h))
    have hfun : (fun p : ℝ × ℝ => (ENNReal.ofReal h)⁻¹ *
          (Set.Ioc p.1 (p.1 + h)).indicator (fun u => ‖v' u‖ₑ ^ r) p.2)
        = fun p : ℝ × ℝ => (ENNReal.ofReal h)⁻¹ *
            ({q : ℝ × ℝ | q.1 < q.2 ∧ q.2 ≤ q.1 + h}.indicator
              (fun q : ℝ × ℝ => ‖v' q.2‖ₑ ^ r) p) := by
      funext p
      by_cases hp : p.1 < p.2 ∧ p.2 ≤ p.1 + h
      · rw [Set.indicator_of_mem (show p.2 ∈ Set.Ioc p.1 (p.1 + h) from hp),
          Set.indicator_of_mem (show p ∈ {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 ≤ q.1 + h} from hp)]
      · rw [Set.indicator_of_notMem (show p.2 ∉ Set.Ioc p.1 (p.1 + h) from hp),
          Set.indicator_of_notMem (show p ∉ {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 ≤ q.1 + h} from hp),
          mul_zero]
    have h2 : Measurable (fun p : ℝ × ℝ => (ENNReal.ofReal h)⁻¹ *
        ({q : ℝ × ℝ | q.1 < q.2 ∧ q.2 ≤ q.1 + h}.indicator
          (fun q : ℝ × ℝ => ‖v' q.2‖ₑ ^ r) p)) :=
      measurable_const.mul ((hbm.comp measurable_snd).indicator hset)
    show AEMeasurable (fun p : ℝ × ℝ => (ENNReal.ofReal h)⁻¹ *
        (Set.Ioc p.1 (p.1 + h)).indicator (fun u => ‖v' u‖ₑ ^ r) p.2) (volume.prod volume)
    rw [hfun]
    exact h2.aemeasurable
  have hswap : ∫⁻ t, (ENNReal.ofReal h)⁻¹ * ∫⁻ s in Set.Ioc t (t + h), ‖v' s‖ₑ ^ r
      = ∫⁻ s, ‖v' s‖ₑ ^ r := by
    have e1 : ∀ t : ℝ, ∫⁻ s in Set.Ioc t (t + h), ‖v' s‖ₑ ^ r
        = ∫⁻ s, (Set.Ioc t (t + h)).indicator (fun u => ‖v' u‖ₑ ^ r) s := by
      intro t
      rw [lintegral_indicator measurableSet_Ioc]
    simp only [e1]
    have e2 : ∀ t : ℝ, (ENNReal.ofReal h)⁻¹ *
        ∫⁻ s, (Set.Ioc t (t + h)).indicator (fun u => ‖v' u‖ₑ ^ r) s
        = ∫⁻ s, (ENNReal.ofReal h)⁻¹ *
            (Set.Ioc t (t + h)).indicator (fun u => ‖v' u‖ₑ ^ r) s := by
      intro t
      rw [lintegral_const_mul' _ _ hinv]
    simp only [e2]
    rw [lintegral_lintegral_swap hmeas]
    refine lintegral_congr fun s => ?_
    have hiff : ∀ t : ℝ, s ∈ Set.Ioc t (t + h) ↔ t ∈ Set.Ico (s - h) s := by
      intro t
      simp only [Set.mem_Ioc, Set.mem_Ico]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have e3 : ∀ t : ℝ, (ENNReal.ofReal h)⁻¹ *
        (Set.Ioc t (t + h)).indicator (fun u => ‖v' u‖ₑ ^ r) s
        = (Set.Ico (s - h) s).indicator
            (fun _ => (ENNReal.ofReal h)⁻¹ * ‖v' s‖ₑ ^ r) t := by
      intro t
      by_cases ht : t ∈ Set.Ico (s - h) s
      · rw [Set.indicator_of_mem ((hiff t).mpr ht), Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem (fun hc => ht ((hiff t).mp hc)),
          Set.indicator_of_notMem ht, mul_zero]
    simp only [e3]
    rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
      show s - (s - h) = h by ring]
    rw [mul_assoc, mul_comm (‖v' s‖ₑ ^ r) (ENNReal.ofReal h), ← mul_assoc,
      ENNReal.inv_mul_cancel hH hHt, one_mul]
  calc ∫⁻ t, ‖dqwDQ1 h v t‖ₑ ^ r
      ≤ ∫⁻ t, (ENNReal.ofReal h)⁻¹ * ∫⁻ s in Set.Ioc t (t + h), ‖v' s‖ₑ ^ r :=
        lintegral_mono hpoint
    _ = ∫⁻ s, ‖v' s‖ₑ ^ r := hswap

/-- **逐线 Jensen 界（切片形式）**：`C¹` 函数 `u` 沿 `eᵢ` 方向过 `x` 的直线，

`∫⁻ t, ‖D^h u (sliceAt i x t)‖ₑ ^ r ≤ ∫⁻ t, ‖∂ᵢ u (sliceAt i x t)‖ₑ ^ r`（`h > 0`，`r ≥ 1`）。 -/
theorem dqw_jensen_slice {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 1 ≤ r) {h : ℝ} (hh : 0 < h) :
    ∫⁻ t, ‖diffQuot i h u (sliceAt i x t)‖ₑ ^ r
      ≤ ∫⁻ t, ‖(fderiv ℝ u (sliceAt i x t)) (EuclideanSpace.single i 1)‖ₑ ^ r := by
  simp only [diffQuot_sliceAt]
  exact dqw_jensen_diffQuot_le_pos (fun t => hasDerivAt_slice (hu.differentiable (by simp)) i x t)
    (continuous_slice_fderiv hu i x) hr hh

end LeanProject.PDE
