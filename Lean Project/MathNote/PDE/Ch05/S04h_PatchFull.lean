import MathNote.PDE.Ch05.S04g_PatchFlatten
import MathNote.PDE.Ch05.S00_Carrier

/-!
# 第 5 章 §4 `lemma:ch05-片状Wkp`：`n` 维组装

对应 LaTeX：`Chapter-05/section-04.tex`，`\label{lemma:ch05-片状Wkp}`（L1406–1940）。

笔记陈述：设 `B = B(0,r) ⊆ ℝⁿ`、`k ≥ 1`、`1 ≤ p ≤ ∞`，
`B⁺ = B ∩ {x_n > 0}`、`B⁻ = B ∩ {x_n < 0}`、`B⁰ = B ∩ {x_n = 0}`。
若 `f ∈ C^{k-1}(B)` 且 `f|_{B^±} ∈ W^{k,p}(B^±)`，则 `f ∈ W^{k,p}(B)`，且对每个
`|α| ≤ k`，`D^α f` 在 `B^±` 上分别等于 `D^α(f|_{B^±})`。

本文件在 `extMemWkpOnLoc`（笔记载体）上完成组装。上一轮
（`S04g_PatchFlatten.lean`）已交付一维换元 `t = s/c`、内层极限、
法向伸缩 `x_n ↦ x_n / c` 与切向投影。

## 证明结构

* `k = 1`：切向方向 `i ≠ n` 不需要边界层（Step 2／3，Step 5）；法向方向 `i = n`
  的边界项 `∫_{B⁺} f θ_ε' φ` 与 `B⁻` 侧的相反项**相加后**用反射 `x ↦ (x', -x_n)`
  配对成 `∫ (F - F∘R) θ_ε'`，再用上一轮的法向伸缩把它化为
  `∫ A(y', y_n/c) σ'(y_n - 1) dy`。极限中 `A(y',0) = 0`（因为 `R` 固定界面），
  故两项**自动相消**，无需算出 `∫ σ' = 1`，也无需两次曲面测度极限。
* `k > 1`：对 `|β| = k-1` 用 `k = 1` 的结果作用于 `g = D^β f`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ} [NeZero n]

/-! ## 1. 片状区域 `B`、`B⁺`、`B⁻`、`B⁰` -/

/-- 球 `B = B(0,r)`。 -/
noncomputable def extPatchBall (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 r

/-- `B⁺ = B ∩ {x_n > 0}`。 -/
noncomputable def extPatchPlus (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  extPatchBall (n := n) r ∩ {x | 0 < x (lastCoord (n := n))}

/-- `B⁻ = B ∩ {x_n < 0}`。 -/
noncomputable def extPatchMinus (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  extPatchBall (n := n) r ∩ {x | x (lastCoord (n := n)) < 0}

/-- `B⁰ = B ∩ {x_n = 0}`。 -/
noncomputable def extPatchZero (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  extPatchBall (n := n) r ∩ {x | x (lastCoord (n := n)) = 0}

/-- 上半空间 `{x | 0 < x_n}`。 -/
noncomputable def extUpperHalf (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < x (lastCoord (n := n))}

/-- 下半空间 `{x | x_n < 0}`。 -/
noncomputable def extLowerHalf (n : ℕ) [NeZero n] : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x (lastCoord (n := n)) < 0}

theorem measurableSet_extUpperHalf : MeasurableSet (extUpperHalf n) :=
  measurableSet_lt measurable_const (by fun_prop)

theorem measurableSet_extLowerHalf : MeasurableSet (extLowerHalf n) :=
  measurableSet_lt (by fun_prop) measurable_const

theorem measurableSet_extPatchPlus (r : ℝ) : MeasurableSet (extPatchPlus (n := n) r) :=
  measurableSet_ball.inter measurableSet_extUpperHalf

theorem measurableSet_extPatchMinus (r : ℝ) : MeasurableSet (extPatchMinus (n := n) r) :=
  measurableSet_ball.inter measurableSet_extLowerHalf

theorem isOpen_extUpperHalf : IsOpen (extUpperHalf n) :=
  isOpen_lt continuous_const (by fun_prop)

theorem isOpen_extLowerHalf : IsOpen (extLowerHalf n) :=
  isOpen_lt (by fun_prop) continuous_const

theorem isOpen_extPatchPlus {r : ℝ} (hr : 0 < r) : IsOpen (extPatchPlus (n := n) r) :=
  Metric.isOpen_ball.inter isOpen_extUpperHalf

theorem isOpen_extPatchMinus {r : ℝ} (hr : 0 < r) : IsOpen (extPatchMinus (n := n) r) :=
  Metric.isOpen_ball.inter isOpen_extLowerHalf

theorem extPatchPlus_subset_upper (r : ℝ) :
    extPatchPlus (n := n) r ⊆ extUpperHalf n := Set.inter_subset_right

theorem extPatchMinus_subset_lower (r : ℝ) :
    extPatchMinus (n := n) r ⊆ extLowerHalf n := Set.inter_subset_right

theorem extPatchPlus_subset_ball (r : ℝ) :
    extPatchPlus (n := n) r ⊆ extPatchBall (n := n) r := Set.inter_subset_left

theorem extPatchMinus_subset_ball (r : ℝ) :
    extPatchMinus (n := n) r ⊆ extPatchBall (n := n) r := Set.inter_subset_left

theorem extPatchPlus_subset_upperHalf (r : ℝ) :
    extPatchPlus (n := n) r ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} :=
  Set.inter_subset_right

theorem extPatchMinus_subset_lowerHalf (r : ℝ) :
    extPatchMinus (n := n) r ⊆ {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} :=
  Set.inter_subset_right

/-- `B = B⁺ ∪ B⁻ ∪ B⁰`（按法向坐标的正、负、零三分）。 -/
theorem extPatchBall_eq_union (r : ℝ) :
    extPatchBall (n := n) r
      = extPatchPlus (n := n) r ∪ extPatchMinus (n := n) r ∪ extPatchZero (n := n) r := by
  ext x
  simp only [extPatchBall, extPatchPlus, extPatchMinus, extPatchZero, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · intro hx
    rcases lt_trichotomy (x (lastCoord (n := n))) 0 with h | h | h
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl (Or.inl ⟨hx, h⟩)
  · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx

/-- `B⁰` 是零测集。 -/
theorem volume_extPatchZero (r : ℝ) : volume (extPatchZero (n := n) r) = 0 :=
  measure_mono_null Set.inter_subset_right
    (volume_coordHyperplane_eq_zero (lastCoord (n := n)))

theorem isBounded_extPatchPlus (r : ℝ) : Bornology.IsBounded (extPatchPlus (n := n) r) :=
  Metric.isBounded_ball.subset (extPatchPlus_subset_ball r)

theorem isBounded_extPatchMinus (r : ℝ) : Bornology.IsBounded (extPatchMinus (n := n) r) :=
  Metric.isBounded_ball.subset (extPatchMinus_subset_ball r)

theorem volume_extPatchPlus_lt_top (r : ℝ) : volume (extPatchPlus (n := n) r) < ∞ :=
  (isBounded_extPatchPlus r).measure_lt_top

theorem volume_extPatchMinus_lt_top (r : ℝ) : volume (extPatchMinus (n := n) r) < ∞ :=
  (isBounded_extPatchMinus r).measure_lt_top

instance isFiniteMeasure_extPatchPlus_restrict (r : ℝ) :
    IsFiniteMeasure (volume.restrict (extPatchPlus (n := n) r)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_extPatchPlus_lt_top r⟩

instance isFiniteMeasure_extPatchMinus_restrict (r : ℝ) :
    IsFiniteMeasure (volume.restrict (extPatchMinus (n := n) r)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_extPatchMinus_lt_top r⟩

/-- **限制测度的三分分解**：`volume|_{B} = volume|_{B⁺} + volume|_{B⁻}`（`B⁰` 零测）。 -/
theorem ext_restrict_ball_eq (r : ℝ) :
    volume.restrict (extPatchBall (n := n) r)
      = volume.restrict (extPatchPlus (n := n) r)
        + volume.restrict (extPatchMinus (n := n) r) := by
  have hcm : MeasurableSet (extPatchMinus (n := n) r) := measurableSet_extPatchMinus r
  have hdisj : Disjoint (extPatchPlus (n := n) r) (extPatchMinus (n := n) r) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    simp only [extPatchPlus, extPatchMinus, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx hx'
    linarith [hx.2, hx'.2]
  have hZ : volume (extPatchZero (n := n) r) = 0 := volume_extPatchZero r
  have hcongr : volume.restrict
        (extPatchPlus (n := n) r ∪ (extPatchMinus (n := n) r ∪ extPatchZero (n := n) r))
      = volume.restrict (extPatchPlus (n := n) r ∪ extPatchMinus (n := n) r) := by
    refine Measure.restrict_congr_set ?_
    have hZ' : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ∉ extPatchZero (n := n) r := by
      rw [MeasureTheory.ae_iff]
      simpa using hZ
    filter_upwards [hZ'] with x hx
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hx
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  rw [extPatchBall_eq_union, Set.union_assoc, hcongr, Measure.restrict_union hdisj hcm]

/-! ## 2. 负半轴的移位截断极限

上一轮在 `WeakDerivOn.lean` §7 交付了正半轴版
`ext_tendsto_integral_smoothTransition_shift_mul`：
`∫ Φ·σ(k x_n − 1) → ∫_{0 ≤ x_n} Φ`。`B⁻` 侧需要对应的负半轴版
`∫ Φ·σ(−k x_n − 1) → ∫_{x_n ≤ 0} Φ`，证明逐字相同（只把最终趋于 `1` 的条件换成
`x_n < 0`）。 -/

/-- **负半轴移位截断的截面极限**：对可积的 `Φ`，
`∫ Φ · σ(−k x_n − 1) → ∫_{x_n ≤ 0} Φ`。 -/
theorem ext_tendsto_integral_smoothTransition_shift_neg_mul
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : Integrable Φ) :
    Tendsto
      (fun k : ℕ => ∫ x, Φ x * Real.smoothTransition (-((k : ℝ) * x (lastCoord (n := n))) - 1))
      atTop
      (𝓝 (∫ x in {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) ≤ 0}, Φ x)) := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | x (lastCoord (n := n)) ≤ 0} with hH
  have hHmeas : MeasurableSet H := by
    rw [hH]
    exact measurableSet_le (by fun_prop) measurable_const
  have hnull : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x (lastCoord (n := n)) ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simpa using volume_coordHyperplane_eq_zero (lastCoord (n := n))
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) =>
        Φ x * Real.smoothTransition (-((k : ℝ) * x (lastCoord (n := n))) - 1)) volume := by
    intro k
    exact hΦ.aestronglyMeasurable.mul
      ((Real.smoothTransition.continuous.comp (by fun_prop)).aestronglyMeasurable)
  have hbdd : ∀ k : ℕ, ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      ‖Φ x * Real.smoothTransition (-((k : ℝ) * x (lastCoord (n := n))) - 1)‖ ≤ ‖Φ x‖ := by
    intro k
    filter_upwards with x
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc ‖Φ x‖ * Real.smoothTransition (-((k : ℝ) * x (lastCoord (n := n))) - 1)
        ≤ ‖Φ x‖ * 1 := by
          gcongr
          exact Real.smoothTransition.le_one _
      _ = ‖Φ x‖ := by ring
  have hlim : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      Tendsto
        (fun k : ℕ => Φ x * Real.smoothTransition (-((k : ℝ) * x (lastCoord (n := n))) - 1))
        atTop (𝓝 (H.indicator Φ x)) := by
    filter_upwards [hnull] with x hx
    have hη : Tendsto
        (fun k : ℕ => Real.smoothTransition (-((k : ℝ) * x (lastCoord (n := n))) - 1))
        atTop (𝓝 (if x (lastCoord (n := n)) < 0 then 1 else 0)) := by
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · have hpos' : (0 : ℝ) < -x (lastCoord (n := n)) := by linarith
        have hmul : Tendsto (fun k : ℕ => (k : ℝ) * (-x (lastCoord (n := n))))
            atTop atTop := by
          simpa [mul_comm] using
            (Tendsto.const_mul_atTop (f := fun k : ℕ => (k : ℝ)) hpos'
              tendsto_natCast_atTop_atTop)
        have hev : ∀ᶠ k : ℕ in atTop,
            1 ≤ -((k : ℝ) * x (lastCoord (n := n))) - 1 := by
          refine (hmul.eventually (Filter.eventually_atTop.2 ⟨2, fun b hb => hb⟩)).mono ?_
          intro k hk
          have h2 : -((k : ℝ) * x (lastCoord (n := n)))
              = (k : ℝ) * (-x (lastCoord (n := n))) := by ring
          rw [h2]; linarith
        rw [if_pos hneg]
        exact tendsto_const_nhds.congr'
          (hev.mono fun k hk => (Real.smoothTransition.one_of_one_le hk).symm)
      · have hzero : ∀ k : ℕ,
            Real.smoothTransition (-((k : ℝ) * x (lastCoord (n := n))) - 1) = 0 := by
          intro k
          exact Real.smoothTransition.zero_of_nonpos (by
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith)
        rw [if_neg (not_lt.mpr hpos.le)]
        exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k => (hzero k).symm)
    by_cases hpos : x (lastCoord (n := n)) < 0
    · rw [Set.indicator_of_mem (show x ∈ H from by rw [hH]; exact hpos.le)]
      rw [if_pos hpos] at hη
      have h1 : Tendsto
          (fun k : ℕ =>
            Real.smoothTransition (-((k : ℝ) * x (lastCoord (n := n))) - 1) * Φ x)
          atTop (𝓝 (1 * Φ x)) := hη.mul_const (Φ x)
      rw [one_mul] at h1
      refine h1.congr' (Filter.Eventually.of_forall fun k => ?_)
      ring
    · have hpos' : 0 < x (lastCoord (n := n)) := lt_of_le_of_ne (le_of_not_gt hpos) (Ne.symm hx)
      rw [Set.indicator_of_notMem (show x ∉ H from by rw [hH]; exact not_le.mpr hpos')]
      rw [if_neg hpos] at hη
      have h1 : Tendsto
          (fun k : ℕ =>
            Real.smoothTransition (-((k : ℝ) * x (lastCoord (n := n))) - 1) * Φ x)
          atTop (𝓝 (0 * Φ x)) := hη.mul_const (Φ x)
      rw [zero_mul] at h1
      refine h1.congr' (Filter.Eventually.of_forall fun k => ?_)
      ring
  have := tendsto_integral_of_dominated_convergence (fun x : EuclideanSpace ℝ (Fin n) => ‖Φ x‖)
    hmeas hΦ.norm hbdd hlim
  rwa [integral_indicator hHmeas] at this

/-! ## 3. 法向伸缩的积分换元（全空间版）

上一轮给了剪切 `extShear a`（`x_n ↦ -a x_n`，其余坐标不变，`det = -a`）及其
**半空间版**换元。本节补**全空间版**：`∫ G(extShear a ·) = |a|⁻¹ ∫ G`。
取 `a = -(c⁻¹)` 即得 `∫ G(y', y_n/c) = c ∫ G`，这正是法向伸缩 `x_n = s/c`
所需的雅可比因子（与 `c σ'(c x_n − 1)` 中的 `c` 相消）。 -/

/-- **剪切的积分换元（全空间版）**：`∫ G (extShear a ·) = |a|⁻¹ ∫ G`。 -/
theorem ext_integral_comp_extShear_univ {a : ℝ} (ha : a ≠ 0)
    {G : EuclideanSpace ℝ (Fin n) → ℝ} (hG : Integrable G) :
    ∫ y, G (extShear a y) = |a|⁻¹ * ∫ y, G y := by
  classical
  set A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := extShearEquiv ha with hAdef
  have hAfun : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = extShear a := rfl
  have hAemb : MeasurableEmbedding (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hAmeas : Measurable (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    hAemb.measurable
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    (LinearEquiv.isUnit_det' A).ne_zero
  have hdetval : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      = -a := by
    rw [hAdef]
    exact extShear_det (n := n) a
  have hmap : Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) volume
      = ENNReal.ofReal |a|⁻¹ • volume := by
    have h0 := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hdet
    rw [hdetval] at h0
    rw [show (⇑(A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = ⇑A from rfl] at h0
    rw [h0]
    congr 1
    simp [abs_inv]
  have hG' : AEStronglyMeasurable G (Measure.map
      (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) volume) := by
    rw [hmap]
    exact hG.aestronglyMeasurable.smul_measure _
  have hmain : ∫ y, G (A y) = ∫ y, G y ∂(ENNReal.ofReal |a|⁻¹ • volume) := by
    rw [← hmap]
    exact (integral_map hAmeas.aemeasurable hG').symm
  rw [show ∫ y, G (extShear a y) = ∫ y, G (A y) from rfl, hmain, integral_smul_measure,
    ENNReal.toReal_ofReal (le_of_lt (inv_pos.mpr (abs_pos.mpr ha))), smul_eq_mul]

/-- **法向伸缩 `s ↦ s/c` 的定量形式**：`c > 0` 时
`c · ∫ G = ∫ y, G(y', y_n/c)`。 -/
theorem ext_integral_comp_extNormalScale {c : ℝ} (hc : 0 < c)
    {G : EuclideanSpace ℝ (Fin n) → ℝ} (hG : Integrable G) :
    c * ∫ x, G x = ∫ y, G (extShear (-(c⁻¹)) y) := by
  have hne : -(c⁻¹) ≠ 0 := by
    simp [hc.ne']
  rw [ext_integral_comp_extShear_univ hne hG, abs_neg, abs_inv, abs_of_pos hc]
  field_simp

/-- 法向伸缩在法向坐标上的作用：`(extShear (-(c⁻¹)) y)_n = y_n / c`。 -/
theorem extShear_neg_inv_last (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    extShear (-(c⁻¹)) y (lastCoord (n := n)) = y (lastCoord (n := n)) / c := by
  rw [extShear_self_coord]
  ring

/-- 法向伸缩不动切向坐标。 -/
theorem extShear_neg_inv_of_ne {c : ℝ} {j : Fin n} (hj : j ≠ lastCoord (n := n))
    (y : EuclideanSpace ℝ (Fin n)) : extShear (-(c⁻¹)) y j = y j :=
  extShear_coord_of_ne _ _ hj

/-- 法向伸缩在界面上是恒等。 -/
theorem extShear_neg_inv_eq_self_of_coord_zero {c : ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y (lastCoord (n := n)) = 0) : extShear (-(c⁻¹)) y = y :=
  extShear_eq_of_coord_zero _ hy

/-! ## 4. 法向移位截断 `η_k`、`η⁻_k` 及其方向导数 -/

/-- 正半轴法向截断 `η_k(x) = σ(c_k x_n − 1)`，`c_k = k+1`。 -/
noncomputable def extPatchEta (k : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => Real.smoothTransition (extCutoffScale k * x (lastCoord (n := n)) - 1)

/-- 负半轴法向截断 `η⁻_k(x) = σ(−c_k x_n − 1)`。 -/
noncomputable def extPatchEtaNeg (k : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => Real.smoothTransition (-(extCutoffScale k * x (lastCoord (n := n))) - 1)

theorem contDiff_extPatchEta (k : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (extPatchEta (n := n) k) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    (((contDiff_const.mul (by fun_prop : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x : EuclideanSpace ℝ (Fin n) => x (lastCoord (n := n))))).sub contDiff_const))

theorem contDiff_extPatchEtaNeg (k : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (extPatchEtaNeg (n := n) k) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    (((contDiff_const.mul (by fun_prop : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x : EuclideanSpace ℝ (Fin n) => x (lastCoord (n := n))))).neg.sub contDiff_const))

/-- `η_k` 的支撑含于开上半空间。 -/
theorem tsupport_extPatchEta_subset (k : ℕ) :
    tsupport (extPatchEta (n := n) k) ⊆ extUpperHalf n := by
  have hk0 : (0 : ℝ) < extCutoffScale k := extCutoffScale_pos k
  have hsupp : Function.support (extPatchEta (n := n) k) ⊆
      {y : EuclideanSpace ℝ (Fin n) | (extCutoffScale k)⁻¹ ≤ y (lastCoord (n := n))} := by
    intro y hy
    simp only [Function.mem_support] at hy
    by_contra hcon
    have hylt : y (lastCoord (n := n)) < (extCutoffScale k)⁻¹ := lt_of_not_ge hcon
    have hmul : extCutoffScale k * y (lastCoord (n := n))
        < extCutoffScale k * (extCutoffScale k)⁻¹ := mul_lt_mul_of_pos_left hylt hk0
    rw [mul_inv_cancel₀ hk0.ne'] at hmul
    exact hy (Real.smoothTransition.zero_of_nonpos (by linarith))
  refine (closure_mono hsupp).trans ?_
  have hclosed : IsClosed
      {y : EuclideanSpace ℝ (Fin n) | (extCutoffScale k)⁻¹ ≤ y (lastCoord (n := n))} :=
    isClosed_le continuous_const (by fun_prop)
  rw [hclosed.closure_eq]
  intro y hy
  show 0 < y (lastCoord (n := n))
  have hy' : (extCutoffScale k)⁻¹ ≤ y (lastCoord (n := n)) := hy
  have hpos : (0 : ℝ) < (extCutoffScale k)⁻¹ := inv_pos.mpr hk0
  linarith

/-- `η⁻_k` 的支撑含于开下半空间。 -/
theorem tsupport_extPatchEtaNeg_subset (k : ℕ) :
    tsupport (extPatchEtaNeg (n := n) k) ⊆ extLowerHalf n := by
  have hk0 : (0 : ℝ) < extCutoffScale k := extCutoffScale_pos k
  have hsupp : Function.support (extPatchEtaNeg (n := n) k) ⊆
      {y : EuclideanSpace ℝ (Fin n) | y (lastCoord (n := n)) ≤ -(extCutoffScale k)⁻¹} := by
    intro y hy
    simp only [Function.mem_support] at hy
    by_contra hcon
    have hgt : -(extCutoffScale k)⁻¹ < y (lastCoord (n := n)) := lt_of_not_ge hcon
    have hmul : extCutoffScale k * (-(extCutoffScale k)⁻¹)
        < extCutoffScale k * y (lastCoord (n := n)) := mul_lt_mul_of_pos_left hgt hk0
    rw [mul_neg, mul_inv_cancel₀ hk0.ne'] at hmul
    exact hy (Real.smoothTransition.zero_of_nonpos (by linarith))
  refine (closure_mono hsupp).trans ?_
  have hclosed : IsClosed
      {y : EuclideanSpace ℝ (Fin n) | y (lastCoord (n := n)) ≤ -(extCutoffScale k)⁻¹} :=
    isClosed_le (by fun_prop) continuous_const
  rw [hclosed.closure_eq]
  intro y hy
  show y (lastCoord (n := n)) < 0
  have hy' : y (lastCoord (n := n)) ≤ -(extCutoffScale k)⁻¹ := hy
  have hpos : (0 : ℝ) < (extCutoffScale k)⁻¹ := inv_pos.mpr hk0
  linarith

/-- `η_k` 沿方向 `i` 的方向导数：只有法向 `i = n` 时非零。 -/
theorem fderiv_extPatchEta (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (extPatchEta (n := n) k) x) (EuclideanSpace.single i 1) =
      if i = lastCoord (n := n) then
        extCutoffScale k * deriv Real.smoothTransition
          (extCutoffScale k * x (lastCoord (n := n)) - 1)
      else 0 := by
  have hP : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y (lastCoord (n := n)))
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n))) x := by
    have h1 := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n))) (x := x)
    simpa [PiLp.proj_apply] using h1
  have hL : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) => extCutoffScale k * y (lastCoord (n := n)) - 1)
      ((extCutoffScale k) •
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n)))) x := by
    have h2 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) => extCutoffScale k * y (lastCoord (n := n)))
        ((extCutoffScale k) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n)))) x := by
      have h3 := hP.const_mul (extCutoffScale k)
      simpa using h3
    have h4 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) 0 x :=
      hasFDerivAt_one (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) x
    have h5 : HasFDerivAt
        ((fun y : EuclideanSpace ℝ (Fin n) => extCutoffScale k * y (lastCoord (n := n)))
          - fun _ => (1 : ℝ))
        ((extCutoffScale k) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n)))) x := by
      simpa only [sub_zero] using h2.sub h4
    have h6 : ((fun y : EuclideanSpace ℝ (Fin n) => extCutoffScale k * y (lastCoord (n := n)))
        - fun _ => (1 : ℝ))
        = fun y : EuclideanSpace ℝ (Fin n) =>
            extCutoffScale k * y (lastCoord (n := n)) - 1 := rfl
    rw [h6] at h5
    exact h5
  have hηd : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (extCutoffScale k * x (lastCoord (n := n)) - 1))
      (extCutoffScale k * x (lastCoord (n := n)) - 1) :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
      Real.smoothTransition (extCutoffScale k * y (lastCoord (n := n)) - 1))
      ((deriv Real.smoothTransition (extCutoffScale k * x (lastCoord (n := n)) - 1)) •
        ((extCutoffScale k) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n))))) x := by
    have h3 := hηd.comp_hasFDerivAt x hL
    simpa [Function.comp_def] using h3
  have hfd : fderiv ℝ (extPatchEta (n := n) k) x
      = (deriv Real.smoothTransition (extCutoffScale k * x (lastCoord (n := n)) - 1)) •
        ((extCutoffScale k) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n)))) :=
    hcomp.fderiv
  rw [hfd]
  have hsingle : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)).ofLp
      (lastCoord (n := n)) = if i = lastCoord (n := n) then 1 else 0 := by
    rw [show (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)).ofLp
        (lastCoord (n := n)) = (if lastCoord (n := n) = i then (1 : ℝ) else 0) by simp]
    by_cases hi : i = lastCoord (n := n)
    · rw [if_pos hi.symm, if_pos hi]
    · rw [if_neg (Ne.symm hi), if_neg hi]
  simp only [ContinuousLinearMap.smul_apply, PiLp.proj_apply, hsingle, smul_eq_mul]
  by_cases hi : i = lastCoord (n := n)
  · rw [if_pos hi, if_pos hi]; ring
  · rw [if_neg hi, if_neg hi]; ring

/-- `η⁻_k` 沿方向 `i` 的方向导数。 -/
theorem fderiv_extPatchEtaNeg (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (extPatchEtaNeg (n := n) k) x) (EuclideanSpace.single i 1) =
      if i = lastCoord (n := n) then
        (-(extCutoffScale k)) * deriv Real.smoothTransition
          (-(extCutoffScale k * x (lastCoord (n := n))) - 1)
      else 0 := by
  have hP : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y (lastCoord (n := n)))
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n))) x := by
    have h1 := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n))) (x := x)
    simpa [PiLp.proj_apply] using h1
  have h2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) => -(extCutoffScale k * y (lastCoord (n := n))))
      ((-(extCutoffScale k)) •
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n)))) x := by
    have h3 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) => extCutoffScale k * y (lastCoord (n := n)))
        ((extCutoffScale k) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n)))) x := by
      simpa using hP.const_mul (extCutoffScale k)
    have hneg := HasFDerivAt.neg h3
    rw [show (-fun y : EuclideanSpace ℝ (Fin n) => extCutoffScale k * y (lastCoord (n := n)))
        = fun y : EuclideanSpace ℝ (Fin n) => -(extCutoffScale k * y (lastCoord (n := n)))
        from rfl, ← neg_smul] at hneg
    exact hneg
  have hL : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) => -(extCutoffScale k * y (lastCoord (n := n))) - 1)
      ((-(extCutoffScale k)) •
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n)))) x := by
    have h4 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) 0 x :=
      hasFDerivAt_one (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) x
    have h5 : HasFDerivAt
        ((fun y : EuclideanSpace ℝ (Fin n) => -(extCutoffScale k * y (lastCoord (n := n))))
          - fun _ => (1 : ℝ))
        ((-(extCutoffScale k)) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n)))) x := by
      simpa only [sub_zero] using h2.sub h4
    have h6 : ((fun y : EuclideanSpace ℝ (Fin n) => -(extCutoffScale k * y (lastCoord (n := n))))
        - fun _ => (1 : ℝ))
        = fun y : EuclideanSpace ℝ (Fin n) =>
            -(extCutoffScale k * y (lastCoord (n := n))) - 1 := rfl
    rw [h6] at h5
    exact h5
  have hηd : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (-(extCutoffScale k * x (lastCoord (n := n))) - 1))
      (-(extCutoffScale k * x (lastCoord (n := n))) - 1) :=
    ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) =>
      Real.smoothTransition (-(extCutoffScale k * y (lastCoord (n := n))) - 1))
      ((deriv Real.smoothTransition (-(extCutoffScale k * x (lastCoord (n := n))) - 1)) •
        ((-(extCutoffScale k)) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n))))) x := by
    have h3 := hηd.comp_hasFDerivAt x hL
    simpa [Function.comp_def] using h3
  have hfd : fderiv ℝ (extPatchEtaNeg (n := n) k) x
      = (deriv Real.smoothTransition (-(extCutoffScale k * x (lastCoord (n := n))) - 1)) •
        ((-(extCutoffScale k)) •
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (lastCoord (n := n)))) :=
    hcomp.fderiv
  rw [hfd]
  have hsingle : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)).ofLp
      (lastCoord (n := n)) = if i = lastCoord (n := n) then 1 else 0 := by
    rw [show (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)).ofLp
        (lastCoord (n := n)) = (if lastCoord (n := n) = i then (1 : ℝ) else 0) by simp]
    by_cases hi : i = lastCoord (n := n)
    · rw [if_pos hi.symm, if_pos hi]
    · rw [if_neg (Ne.symm hi), if_neg hi]
  simp only [ContinuousLinearMap.smul_apply, PiLp.proj_apply, hsingle, smul_eq_mul]
  by_cases hi : i = lastCoord (n := n)
  · rw [if_pos hi, if_pos hi]; ring
  · rw [if_neg hi, if_neg hi]; ring

/-- 乘积的方向导数展开（`η_k · φ`）。 -/
theorem fderiv_extPatchEta_mul {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (fun y => extPatchEta (n := n) k y * φ y) x) (EuclideanSpace.single i 1) =
      extPatchEta (n := n) k x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) +
        φ x * (fderiv ℝ (extPatchEta (n := n) k) x) (EuclideanSpace.single i 1) := by
  have h1 : DifferentiableAt ℝ (extPatchEta (n := n) k) x :=
    (contDiff_extPatchEta k).differentiable (by simp) x
  have h2 : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have hmul : HasFDerivAt (fun y => extPatchEta (n := n) k y * φ y)
      (extPatchEta (n := n) k x • fderiv ℝ φ x
        + φ x • fderiv ℝ (extPatchEta (n := n) k) x) x :=
    h1.hasFDerivAt.mul h2.hasFDerivAt
  rw [hmul.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- 乘积的方向导数展开（`η⁻_k · φ`）。 -/
theorem fderiv_extPatchEtaNeg_mul {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (fun y => extPatchEtaNeg (n := n) k y * φ y) x) (EuclideanSpace.single i 1) =
      extPatchEtaNeg (n := n) k x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) +
        φ x * (fderiv ℝ (extPatchEtaNeg (n := n) k) x) (EuclideanSpace.single i 1) := by
  have h1 : DifferentiableAt ℝ (extPatchEtaNeg (n := n) k) x :=
    (contDiff_extPatchEtaNeg k).differentiable (by simp) x
  have h2 : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have hmul : HasFDerivAt (fun y => extPatchEtaNeg (n := n) k y * φ y)
      (extPatchEtaNeg (n := n) k x • fderiv ℝ φ x
        + φ x • fderiv ℝ (extPatchEtaNeg (n := n) k) x) x :=
    h1.hasFDerivAt.mul h2.hasFDerivAt
  rw [hmul.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-! ## 5. 法向边界层两项相消

`L⁺_k = ∫ F · c_k σ'(c_k x_n − 1)` 与 `L⁻_k = ∫ F · (−c_k σ'(−c_k x_n − 1))` 之和，
经反射 `x ↦ (x', −x_n)` 配对为 `∫ (F − F∘R) · c_k σ'(c_k x_n − 1)`，
再经法向伸缩 `x_n = s/c_k` 化为 `∫ A(y', y_n/c_k) σ'(y_n − 1) dy`。
因 `R` 固定界面 `{y_n = 0}`，`A(y', 0) = 0`；于是极限为 `0`，
**无需算出 `∫ σ' = 1`**，也不需要两次曲面测度极限。 -/

/-- 反射 `R x = (x', −x_n) = extShear 1 x` 是自身的逆。 -/
theorem extShear_one_involutive (y : EuclideanSpace ℝ (Fin n)) :
    extShear (1 : ℝ) (extShear (1 : ℝ) y) = y := by
  simpa using extShear_extShear_inv (n := n) (a := (1 : ℝ)) one_ne_zero y

/-- **边界层两项相消**：`F` 连续紧支撑时，
`∫ (F − F∘R) · c_k σ'(c_k x_n − 1) → 0`。 -/
theorem ext_tendsto_boundary_pair {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFc : Continuous F) (hFb : HasCompactSupport F) {M : ℝ} (hM : ∀ y, |F y| ≤ M) :
    Tendsto (fun k : ℕ => ∫ y, (F y - F (extShear (1 : ℝ) y)) *
        (extCutoffScale k * deriv Real.smoothTransition
          (extCutoffScale k * y (lastCoord (n := n)) - 1)))
      atTop (𝓝 0) := by
  classical
  set A : EuclideanSpace ℝ (Fin n) → ℝ := fun y => F y - F (extShear (1 : ℝ) y) with hA
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hAc : Continuous A := hFc.sub (hFc.comp (extShear (1 : ℝ)).continuous)
  have hAb : HasCompactSupport A := by
    refine HasCompactSupport.intro
      (hFb.isCompact.union (hFb.isCompact.image (extShear (1 : ℝ)).continuous)) ?_
    intro y hy
    have h1 : F y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hy (Set.mem_union_left _ h)
    have h2 : F (extShear (1 : ℝ) y) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => hy (Set.mem_union_right _ ?_)
      exact ⟨extShear (1 : ℝ) y, h, extShear_one_involutive y⟩
    simp only [hA, h1, h2, sub_zero]
  have hAbdd : ∀ y, |A y| ≤ 2 * M := by
    intro y
    have h3 : |A y| ≤ |F y| + |F (extShear (1 : ℝ) y)| := by
      have h4 := abs_add_le (F y) (-(F (extShear (1 : ℝ) y)))
      simpa [hA, sub_eq_add_neg, abs_neg] using h4
    linarith [hM y, hM (extShear (1 : ℝ) y)]
  obtain ⟨R, hR⟩ := hAb.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set R₀ : ℝ := max R 0 with hR₀
  have hR₀0 : 0 ≤ R₀ := le_max_right _ _
  have hR' : tsupport A ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀ :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hnorm_single :
      ‖(EuclideanSpace.single (lastCoord (n := n)) (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    simpa using PiLp.norm_single (p := 2) (β := fun _ : Fin n => ℝ)
      (lastCoord (n := n)) (1 : ℝ)
  have hsuppK : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin n)),
      y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R₀ + 2) →
      A (extShear (-((extCutoffScale k)⁻¹)) y) *
        deriv Real.smoothTransition (y (lastCoord (n := n)) - 1) = 0 := by
    intro k y hy
    have hyn : R₀ + 2 < ‖y‖ := by
      have h1 : ¬ (dist y (0 : EuclideanSpace ℝ (Fin n)) ≤ R₀ + 2) :=
        fun h => hy (Metric.mem_closedBall.mpr h)
      rw [dist_zero_right] at h1
      linarith [not_le.mp h1]
    by_cases hcase : y (lastCoord (n := n)) ∈ Set.Icc (1 : ℝ) 2
    · have hkc : (0 : ℝ) < extCutoffScale k := extCutoffScale_pos k
      have hinv1 : (extCutoffScale k)⁻¹ ≤ 1 := (inv_le_one₀ hkc).mpr (extCutoffScale_one_le k)
      have hpos : (0 : ℝ) < (extCutoffScale k)⁻¹ := inv_pos.mpr hkc
      have habs : |1 - (extCutoffScale k)⁻¹| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have hyn2 : |y (lastCoord (n := n))| ≤ 2 := by
        rw [abs_le]
        exact ⟨by linarith [hcase.1], hcase.2⟩
      have hdist : ‖extShear (-((extCutoffScale k)⁻¹)) y - y‖ ≤ 2 := by
        have hrewrite : extShear (-((extCutoffScale k)⁻¹)) y - y
            = -(((1 - (extCutoffScale k)⁻¹) * y (lastCoord (n := n))) •
                EuclideanSpace.single (lastCoord (n := n)) 1) := by
          rw [extShear_apply, sub_eq_add_neg]
          abel
        rw [hrewrite, norm_neg, norm_smul, Real.norm_eq_abs, hnorm_single, mul_one, abs_mul]
        calc |1 - (extCutoffScale k)⁻¹| * |y (lastCoord (n := n))|
            ≤ 1 * 2 := mul_le_mul habs hyn2 (abs_nonneg _) (by norm_num)
          _ = 2 := by norm_num
      have hnormT : R₀ < ‖extShear (-((extCutoffScale k)⁻¹)) y‖ := by
        have h2 := norm_sub_norm_le y (extShear (-((extCutoffScale k)⁻¹)) y)
        rw [show y - extShear (-((extCutoffScale k)⁻¹)) y
            = -(extShear (-((extCutoffScale k)⁻¹)) y - y) from by abel, norm_neg] at h2
        linarith
      have hAzero : A (extShear (-((extCutoffScale k)⁻¹)) y) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
        have hmem' : extShear (-((extCutoffScale k)⁻¹)) y
            ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀ := hR' hmem
        rw [Metric.mem_closedBall, dist_zero_right] at hmem'
        linarith
      rw [hAzero, zero_mul]
    · rw [ext_deriv_smoothTransition_eq_zero_of_notMem hcase, mul_zero]
  have key : ∀ k : ℕ, (∫ y, A y * (extCutoffScale k * deriv Real.smoothTransition
        (extCutoffScale k * y (lastCoord (n := n)) - 1)))
      = ∫ y, A (extShear (-((extCutoffScale k)⁻¹)) y) *
          deriv Real.smoothTransition (y (lastCoord (n := n)) - 1) := by
    intro k
    have hc : 0 < extCutoffScale k := extCutoffScale_pos k
    have hcont1 : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        A y * deriv Real.smoothTransition (extCutoffScale k * y (lastCoord (n := n)) - 1)) :=
      hAc.mul (((Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)).comp
        (by fun_prop))
    have hcpt1 : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) =>
        A y * deriv Real.smoothTransition (extCutoffScale k * y (lastCoord (n := n)) - 1)) :=
      HasCompactSupport.intro hAb.isCompact fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    have hG : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        A y * deriv Real.smoothTransition (extCutoffScale k * y (lastCoord (n := n)) - 1)) :=
      hcont1.integrable_of_hasCompactSupport hcpt1
    have hstep : (∫ y, A y * (extCutoffScale k * deriv Real.smoothTransition
          (extCutoffScale k * y (lastCoord (n := n)) - 1)))
        = extCutoffScale k * ∫ y, A y * deriv Real.smoothTransition
            (extCutoffScale k * y (lastCoord (n := n)) - 1) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
    rw [hstep, ext_integral_comp_extNormalScale hc hG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [extShear_neg_inv_last]
    have hcc : extCutoffScale k * (y (lastCoord (n := n)) / extCutoffScale k)
        = y (lastCoord (n := n)) := by
      field_simp
    rw [hcc]
  have hlim : Tendsto (fun k : ℕ => ∫ y, A (extShear (-((extCutoffScale k)⁻¹)) y) *
      deriv Real.smoothTransition (y (lastCoord (n := n)) - 1)) atTop (𝓝 0) := by
    set K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (R₀ + 2) with hK
    have hKc : IsCompact K := isCompact_closedBall _ _
    haveI : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
    obtain ⟨S, hS⟩ := ext_exists_bound_deriv_smoothTransition
    have hS0 : 0 ≤ S := le_trans (abs_nonneg _) (hS 0)
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin n) => A (extShear (-((extCutoffScale k)⁻¹)) y) *
          deriv Real.smoothTransition (y (lastCoord (n := n)) - 1))
        (volume.restrict K) := by
      intro k
      exact ((hAc.comp (extShear (-((extCutoffScale k)⁻¹))).continuous).mul
        (((Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)).comp
          (by fun_prop))).aestronglyMeasurable.restrict
    have hbound : ∀ k : ℕ, ∀ᵐ y ∂(volume.restrict K),
        ‖A (extShear (-((extCutoffScale k)⁻¹)) y) *
          deriv Real.smoothTransition (y (lastCoord (n := n)) - 1)‖ ≤ (2 * M) * S := by
      intro k
      filter_upwards with y
      rw [norm_mul]
      refine mul_le_mul (by rw [Real.norm_eq_abs]; exact hAbdd _) (hS _) (norm_nonneg _) ?_
      nlinarith
    have hlimpt : ∀ᵐ y ∂(volume.restrict K),
        Tendsto (fun k : ℕ => A (extShear (-((extCutoffScale k)⁻¹)) y) *
          deriv Real.smoothTransition (y (lastCoord (n := n)) - 1)) atTop (𝓝 0) := by
      filter_upwards with y
      set z : EuclideanSpace ℝ (Fin n) :=
        y - ((y (lastCoord (n := n))) • EuclideanSpace.single (lastCoord (n := n)) 1) with hzdef
      have hzcoord : z (lastCoord (n := n)) = 0 := by
        simp [hzdef]
      have hT : Tendsto (fun k : ℕ => extShear (-((extCutoffScale k)⁻¹)) y) atTop (𝓝 z) := by
        have h1 : Tendsto (fun k : ℕ => (1 - (extCutoffScale k)⁻¹) * y (lastCoord (n := n)))
            atTop (𝓝 (y (lastCoord (n := n)))) := by
          have h2 : Tendsto (fun k : ℕ => (1 - (extCutoffScale k)⁻¹)) atTop
              (nhds (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp extCutoffScale_tendsto_atTop)
          have h2' := h2.mul_const (y (lastCoord (n := n)))
          simpa using h2'
        have h3 : Tendsto (fun k : ℕ => ((1 - (extCutoffScale k)⁻¹) * y (lastCoord (n := n))) •
            EuclideanSpace.single (lastCoord (n := n)) (1 : ℝ)) atTop
            (𝓝 ((y (lastCoord (n := n))) •
              EuclideanSpace.single (lastCoord (n := n)) 1)) :=
          h1.smul_const _
        have h4 : Tendsto (fun k : ℕ => y - ((1 - (extCutoffScale k)⁻¹) *
            y (lastCoord (n := n))) • EuclideanSpace.single (lastCoord (n := n)) 1) atTop
            (𝓝 (y - ((y (lastCoord (n := n))) •
              EuclideanSpace.single (lastCoord (n := n)) 1))) :=
          tendsto_const_nhds.sub h3
        refine h4.congr' (Filter.Eventually.of_forall fun k => ?_)
        show y - ((1 - (extCutoffScale k)⁻¹) * y (lastCoord (n := n))) •
              EuclideanSpace.single (lastCoord (n := n)) 1
          = extShear (-((extCutoffScale k)⁻¹)) y
        have hc : (1 : ℝ) - (extCutoffScale k)⁻¹ = 1 + -((extCutoffScale k)⁻¹) := by ring
        rw [hc, extShear_apply]
      have hzA : A z = 0 := by
        have hfix := extShear_eq_of_coord_zero (n := n) (1 : ℝ) hzcoord
        simp only [hA, hzdef]
        rw [hfix]
        ring
      have hcomp : Tendsto (fun k : ℕ => A (extShear (-((extCutoffScale k)⁻¹)) y)) atTop
          (𝓝 (A z)) := hAc.continuousAt.tendsto.comp hT
      rw [hzA] at hcomp
      simpa using hcomp.mul_const (deriv Real.smoothTransition (y (lastCoord (n := n)) - 1))
    have hmain := tendsto_integral_of_dominated_convergence (fun _ => (2 * M) * S)
      hmeas (integrable_const _) hbound hlimpt
    have hzero : ∫ y, (0 : ℝ) ∂(volume.restrict K) = 0 := integral_zero _ _
    rw [hzero] at hmain
    have heq : ∀ k : ℕ, ∫ y, A (extShear (-((extCutoffScale k)⁻¹)) y) *
        deriv Real.smoothTransition (y (lastCoord (n := n)) - 1)
        = ∫ y in K, A (extShear (-((extCutoffScale k)⁻¹)) y) *
          deriv Real.smoothTransition (y (lastCoord (n := n)) - 1) :=
      fun k => (setIntegral_eq_integral_of_forall_compl_eq_zero (hsuppK k)).symm
    exact hmain.congr' (Filter.Eventually.of_forall fun k => (heq k).symm)
  refine hlim.congr' (Filter.Eventually.of_forall fun k => ?_)
  simp only [hA]
  exact (key k).symm


end LeanProject.PDE
