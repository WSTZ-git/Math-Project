import MathNote.PDE.Ch05.S08i_PoincareHardy

/-!
# 第 5 章 §8 附加课题（续二）：球上的 Poincaré 不等式与 Hardy 不等式

对应 LaTeX：`contents/Chapter-05/section-08.tex`。

## 环境清单

| 环境 | Lean | 状态 |
|---|---|---|
| `theorem:ch05-球Poincare` | `ch05_ballPoincareInequality` | ✅（与笔记逐字一致；`n = 1`、`p = 1` 已由一维分支覆盖） |
| `theorem:ch05-Hardy` | `theorem_ch05_Hardy`（`S08p_HardyGen.lean`） | ✅ 见文件末尾「Hardy 的实现位置」 |

## 路线

笔记对球上 Poincaré 的证明是「单位球 + 伸缩」：把 `u ∈ W^{1,p}(B(x,r))` 沿
`y ↦ x + r y` 拉回单位球，用单位球上的 Poincaré，再作变量代换。本文件补的正是
拉回所需的**局部载体复合引理**（`extHasWeakDerivOn` 在伸缩下的变换）与
`eLpNorm` 的伸缩公式。
-/

open MeasureTheory Filter Metric
open scoped ENNReal Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 伸缩平移下的换元与弱导数 -/

/-- **伸缩 + 平移的换元公式**（全空间 Bochner 积分，按 Lean 约定对不可积函数亦成立）：
`∫ y, F (x + r • y) = r^{-n} ∫ z, F z`（`r > 0`）。 -/
theorem integral_comp_add_smul (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∫ y, F (x + r • y) = (r ^ n)⁻¹ * ∫ z, F z := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) => F (x + r • y))
      = fun y => (fun z => F (z + x)) (r • y) := by
    funext y
    rw [add_comm x (r • y)]
  rw [hfun, Measure.integral_comp_smul (μ := volume) (f := fun z => F (z + x)) r]
  rw [integral_add_right_eq_self F x, smul_eq_mul]
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [hfr, abs_of_nonneg (by positivity)]

/-- 逆伸缩 `L z = r⁻¹ • (z - x)` 的 `fderiv` 作用：对 `ψ = φ ∘ L` 有
`(fderiv ψ z) v = r⁻¹ * (fderiv φ (L z)) v`。 -/
theorem fderiv_comp_smul_sub_apply {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Differentiable ℝ φ) (x z v : EuclideanSpace ℝ (Fin n)) {r : ℝ} (_hr : 0 < r) :
    (fderiv ℝ (fun w => φ (r⁻¹ • (w - x))) z) v
      = r⁻¹ * (fderiv ℝ φ (r⁻¹ • (z - x))) v := by
  have hinner : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => r⁻¹ • (w - x))
      (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z := by
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => w - x)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
      (hasFDerivAt_id z).sub_const x
    have h2 := h1.const_smul (r⁻¹)
    have hfun : (fun w : EuclideanSpace ℝ (Fin n) => r⁻¹ • (w - x))
        = r⁻¹ • fun w : EuclideanSpace ℝ (Fin n) => w - x := by
      funext w
      rfl
    rwa [hfun]
  have houter : HasFDerivAt φ (fderiv ℝ φ (r⁻¹ • (z - x))) (r⁻¹ • (z - x)) :=
    (hφ _).hasFDerivAt
  have hcomp : HasFDerivAt (fun w => φ (r⁻¹ • (w - x)))
      ((fderiv ℝ φ (r⁻¹ • (z - x))).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) z := houter.comp z hinner
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]

/-- **局部弱导数在伸缩平移下的变换**。

若 `u` 在 `B(x,r)` 上有局部弱导数 `g`（第 `i` 个方向），则
`y ↦ u (x + r • y)` 在 `B(0,1)` 上有局部弱导数 `y ↦ r * g (x + r • y)`。 -/
theorem extHasWeakDerivOn_comp_add_smul {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} {r : ℝ} (hr : 0 < r)
    (h : extHasWeakDerivOn u g (Metric.ball x r) i) :
    extHasWeakDerivOn (fun y => u (x + r • y)) (fun y => r * g (x + r • y))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) i := by
  intro φ hφ hφc hφsub
  -- `L z = r⁻¹ • (z - x)`，`ψ = φ ∘ L`
  set L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => r⁻¹ • (z - x) with hL
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z => φ (L z) with hψ
  have hφdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hLdef : ψ = fun z => φ (L z) := hψ
  -- **Step A**（对应笔记第 70–72 行）：`ψ` 光滑、紧支撑、支集含于 `B(x,r)`
  have hLcd : ContDiff ℝ (↑(⊤ : ℕ∞)) L := by
    have : ContDiff ℝ (↑(⊤ : ℕ∞)) fun z : EuclideanSpace ℝ (Fin n) => r⁻¹ • (z - x) :=
      (contDiff_id.sub contDiff_const).const_smul (r⁻¹)
    simpa only [hL] using this
  have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ := by
    have := hφ.comp hLcd
    simpa only [hLdef, Function.comp_def] using this
  have hψc : HasCompactSupport ψ := by
    let Lh : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      (Homeomorph.addRight (-x)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
    have hLh : ⇑Lh = L := by
      funext z
      simp only [Lh, Homeomorph.trans_apply, Homeomorph.coe_addRight,
        Homeomorph.smulOfNeZero_apply, hL, sub_eq_add_neg]
    have h := hφc.comp_homeomorph Lh
    rw [hLh] at h
    simpa only [hLdef, Function.comp_def] using h
  have hψsub : tsupport ψ ⊆ Metric.ball x r := by
    -- `ψ` 的支集含于 `L ⁻¹' (tsupport φ)`，而 `tsupport φ` 紧且含于开球 `B(0,1)`
    have hLcont : Continuous L := by
      have : Continuous fun z : EuclideanSpace ℝ (Fin n) => r⁻¹ • (z - x) := by fun_prop
      simpa only [hL] using this
    have hpre : tsupport ψ ⊆ L ⁻¹' tsupport φ := by
      have h := tsupport_comp_subset_preimage (f := L) (g := φ) hLcont
      simpa only [hLdef, Function.comp_def] using h
    -- `tsupport φ` 上的 `‖·‖` 有严格小于 `1` 的最大值
    have hmax : ∃ m : ℝ, m < 1 ∧ ∀ w ∈ tsupport φ, ‖w‖ ≤ m := by
      rcases (tsupport φ).eq_empty_or_nonempty with hem | hne
      · exact ⟨0, by norm_num, fun w hw => by simp [hem] at hw⟩
      · obtain ⟨w₀, hw₀, hm⟩ :=
          hφc.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
        refine ⟨‖w₀‖, ?_, fun w hw => isMaxOn_iff.mp hm w hw⟩
        have h1 : w₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := hφsub hw₀
        simpa [Metric.mem_ball, dist_zero_right] using h1
    obtain ⟨m, hm1, hbound⟩ := hmax
    intro z hz
    have hzL : L z ∈ tsupport φ := hpre hz
    have h1 : ‖L z‖ ≤ m := hbound _ hzL
    have h2 : ‖L z‖ < 1 := lt_of_le_of_lt h1 hm1
    have hLnorm : ‖L z‖ = r⁻¹ * ‖z - x‖ := by
      simp only [hL, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rw [Metric.mem_ball, dist_eq_norm]
    have h3 : r⁻¹ * ‖z - x‖ < 1 := by rwa [hLnorm] at h2
    have h4 := mul_lt_mul_of_pos_left h3 hr
    rw [mul_one] at h4
    have h5 : r * (r⁻¹ * ‖z - x‖) = ‖z - x‖ := by
      rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    rwa [h5] at h4
  -- **Step B**（用到 `u` 在 `B(x,r)` 上的弱导数恒等式）
  have hh := h ψ hψcd hψc hψsub
  -- **Step C**：换元。先是 `L (x + r • y) = y`、`ψ (x + r • y) = φ y`
  have hL_apply : ∀ y, L (x + r • y) = y := by
    intro y
    rw [hL]
    show r⁻¹ • (x + r • y - x) = y
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hψ_apply : ∀ y, ψ (x + r • y) = φ y := by
    intro y
    simp only [hLdef, hL_apply y]
  -- 导数的换算：`(fderiv φ (L z)) eᵢ = r * (fderiv ψ z) eᵢ`
  have hderiv : ∀ z, (fderiv ℝ φ (L z)) (EuclideanSpace.single i 1)
      = r * (fderiv ℝ ψ z) (EuclideanSpace.single i 1) := by
    intro z
    have hcomp := fderiv_comp_smul_sub_apply (φ := φ) hφdiff x z
      (EuclideanSpace.single i 1) hr
    have hψdef : ψ = fun w => φ (r⁻¹ • (w - x)) := by
      funext w
      simp only [hLdef, hL]
    have hLz : L z = r⁻¹ • (z - x) := by simp only [hL]
    rw [hψdef, hLz]
    rw [hcomp]
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  -- (A) 左端的换元
  have hA : ∫ y, u (x + r • y) * (fderiv ℝ φ y) (EuclideanSpace.single i 1)
      = (r ^ n)⁻¹ * ∫ z, u z * (fderiv ℝ φ (L z)) (EuclideanSpace.single i 1) := by
    have h1 := integral_comp_add_smul
      (F := fun z => u z * (fderiv ℝ φ (L z)) (EuclideanSpace.single i 1)) x hr
    simpa only [hL_apply] using h1
  -- (B) 右端的换元
  have hB : ∫ z, g z * ψ z = r ^ n * ∫ y, g (x + r • y) * φ y := by
    have h2 := integral_comp_add_smul (F := fun z => g z * ψ z) x hr
    simp only [hψ_apply] at h2
    rw [h2, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hr.ne'), one_mul]
  -- 组装
  have hX : ∫ y, (r * g (x + r • y)) * φ y = r * ∫ y, g (x + r • y) * φ y := by
    calc ∫ y, (r * g (x + r • y)) * φ y
        = ∫ y, r * (g (x + r • y) * φ y) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          ring
      _ = r * ∫ y, g (x + r • y) * φ y := integral_const_mul r _
  calc ∫ y, u (x + r • y) * (fderiv ℝ φ y) (EuclideanSpace.single i 1)
      = (r ^ n)⁻¹ * ∫ z, u z * (fderiv ℝ φ (L z)) (EuclideanSpace.single i 1) := hA
    _ = (r ^ n)⁻¹ * (r * ∫ z, u z * (fderiv ℝ ψ z) (EuclideanSpace.single i 1)) := by
        congr 1
        calc ∫ z, u z * (fderiv ℝ φ (L z)) (EuclideanSpace.single i 1)
            = ∫ z, u z * (r * (fderiv ℝ ψ z) (EuclideanSpace.single i 1)) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
              dsimp only
              rw [hderiv z]
          _ = ∫ z, r * (u z * (fderiv ℝ ψ z) (EuclideanSpace.single i 1)) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
          _ = r * ∫ z, u z * (fderiv ℝ ψ z) (EuclideanSpace.single i 1) :=
              integral_const_mul r _
    _ = (r ^ n)⁻¹ * (r * (-∫ z, g z * ψ z)) := by rw [hh]
    _ = (r ^ n)⁻¹ * (r * (-(r ^ n * ∫ y, g (x + r • y) * φ y))) := by rw [hB]
    _ = -(∫ y, (r * g (x + r • y)) * φ y) := by
        rw [hX]
        field_simp

/-! ## `eLpNorm` 与平均数的伸缩公式 -/

/-- 伸缩平移 `T y = x + r • y` 把 `B(0,1)` 上的体积测度推成 `B(x,r)` 上的 `r^{-n}` 倍。 -/
theorem map_comp_add_smul_restrict {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) :
    Measure.map (fun y => x + r • y) (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
      = ENNReal.ofReal ((r ^ n)⁻¹) • volume.restrict (Metric.ball x r) := by
  have hT : (fun y : EuclideanSpace ℝ (Fin n) => x + r • y)
      = (fun z => x + z) ∘ (fun y => r • y) := rfl
  have hpre : (fun y : EuclideanSpace ℝ (Fin n) => x + r • y) ⁻¹' Metric.ball x r
      = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext y
    rw [Set.mem_preimage, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm]
    have h1 : x + r • y - x = r • y := by rw [add_sub_cancel_left]
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    constructor
    · intro h
      exact lt_of_mul_lt_mul_left (by simpa using h) hr.le
    · intro h
      simpa using mul_lt_mul_of_pos_left h hr
  have hmapvol : Measure.map (fun y : EuclideanSpace ℝ (Fin n) => x + r • y) volume
      = ENNReal.ofReal ((r ^ n)⁻¹) • volume := by
    rw [hT, ← Measure.map_map
      (by fun_prop : Measurable (fun z : EuclideanSpace ℝ (Fin n) => x + z))
      (by fun_prop : Measurable (fun y : EuclideanSpace ℝ (Fin n) => r • y))]
    rw [Measure.map_addHaar_smul (μ := volume) hr.ne']
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    rw [hfr]
    rw [Measure.map_smul (ENNReal.ofReal |(r ^ n)⁻¹|)
      (by fun_prop : Measurable (fun z : EuclideanSpace ℝ (Fin n) => x + z)).aemeasurable]
    rw [Measure.IsAddLeftInvariant.map_add_left_eq_self,
      abs_of_pos (by positivity : (0 : ℝ) < (r ^ n)⁻¹)]
  have hrm := Measure.restrict_map (μ := volume)
    (f := fun y : EuclideanSpace ℝ (Fin n) => x + r • y) (by fun_prop)
    (Metric.isOpen_ball (x := x) (ε := r)).measurableSet
  rw [hpre, hmapvol, Measure.restrict_smul] at hrm
  exact hrm.symm

/-- 球的体积在伸缩下的变换：`|B(x,r)| = r^n |B(0,1)|`。 -/
theorem volume_ball_eq_mul_volume_unit {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hmap := map_comp_add_smul_restrict (n := n) (x := x) hr
  have h := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) => ν Set.univ) hmap
  simp only [Measure.map_apply (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin n) => x + r • y)
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ,
    smul_apply, smul_eq_mul] at h
  have step : ENNReal.ofReal (r ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = volume (Metric.ball x r) := by
    rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le n),
      mul_inv_cancel₀ (pow_ne_zero n hr.ne'), ENNReal.ofReal_one, one_mul]
  exact step.symm

/-- `eLpNorm` 在伸缩平移下的变换：
`‖G(x+r·)‖_{Lᵖ(B(0,1))} = r^{-n/p} ‖G‖_{Lᵖ(B(x,r))}`。 -/
theorem eLpNorm_comp_add_smul {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {p : ℝ≥0∞} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict (Metric.ball x r))) :
    eLpNorm (fun y => G (x + r • y)) p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
      = ENNReal.ofReal (r ^ (-(n : ℝ) / p.toReal))
        * eLpNorm G p (volume.restrict (Metric.ball x r)) := by
  have hT : Measurable fun y : EuclideanSpace ℝ (Fin n) => x + r • y := by fun_prop
  have hmap := map_comp_add_smul_restrict (n := n) (x := x) hr
  have hG' : AEStronglyMeasurable G
      (Measure.map (fun y : EuclideanSpace ℝ (Fin n) => x + r • y)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) := by
    rw [hmap]
    exact hG.smul_measure _
  have hc : ENNReal.ofReal ((r ^ n)⁻¹) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    positivity
  have hexp : (1 / p).toReal = 1 / p.toReal := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one]
  calc eLpNorm (fun y => G (x + r • y)) p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
      = eLpNorm G p (Measure.map (fun y : EuclideanSpace ℝ (Fin n) => x + r • y)
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
        (eLpNorm_map_measure hG' hT.aemeasurable).symm
    _ = eLpNorm G p (ENNReal.ofReal ((r ^ n)⁻¹) • volume.restrict (Metric.ball x r)) := by
        rw [hmap]
    _ = (ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p).toReal)
          * eLpNorm G p (volume.restrict (Metric.ball x r)) :=
        eLpNorm_smul_measure_of_ne_zero hc G p _
    _ = ENNReal.ofReal (r ^ (-(n : ℝ) / p.toReal))
          * eLpNorm G p (volume.restrict (Metric.ball x r)) := by
        congr 1
        rw [show ENNReal.ofReal ((r ^ n)⁻¹) = ENNReal.ofReal (r ^ (-(n : ℝ))) from by
          congr 1
          rw [Real.rpow_neg hr.le, Real.rpow_natCast]]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr.le _) (by positivity), hexp]
        congr 1
        rw [← Real.rpow_mul hr.le, one_div, div_eq_mul_inv]

/-- `MemLp` 在伸缩平移下保持。 -/
theorem memLp_comp_add_smul {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {p : ℝ≥0∞} {G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : MemLp G p (volume.restrict (Metric.ball x r))) :
    MemLp (fun y => G (x + r • y)) p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have hAE : AEStronglyMeasurable G (volume.restrict (Metric.ball x r)) := hG.aestronglyMeasurable
  refine memLp_iff.mpr ?_
  rw [eLpNorm_comp_add_smul (n := n) hr hAE]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hG)

/-- 平均在伸缩平移下不变：`⨍_{B(0,1)} u(x+r·) = ⨍_{B(x,r)} u`。 -/
theorem setAverage_comp_add_smul {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Metric.ball x r))) :
    ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, u (x + r • y) = ⨍ z in Metric.ball x r, u z := by
  have hT : Measurable fun y : EuclideanSpace ℝ (Fin n) => x + r • y := by fun_prop
  have hmap := map_comp_add_smul_restrict (n := n) (x := x) hr
  have hu' : AEStronglyMeasurable u
      (Measure.map (fun y : EuclideanSpace ℝ (Fin n) => x + r • y)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) := by
    rw [hmap]
    exact hu.smul_measure _
  have hint : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, u (x + r • y)
      = (r ^ n)⁻¹ * ∫ z in Metric.ball x r, u z := by
    have h1 : ∫ z, u z ∂(Measure.map (fun y : EuclideanSpace ℝ (Fin n) => x + r • y)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)))
        = ∫ y, u (x + r • y) ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
      integral_map hT.aemeasurable hu'
    rw [← h1, hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (r ^ n)⁻¹), smul_eq_mul]
  have hvol : (volume (Metric.ball x r)).toReal = r ^ n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
    rw [volume_ball_eq_mul_volume_unit (n := n) hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le n)]
  simp only [setAverage_eq, measureReal_def, smul_eq_mul]
  rw [hint, hvol, mul_inv]
  ring

/-! ## 球上的 Poincaré 不等式 -/

set_option maxHeartbeats 4000000 in
/-- **球上的 Poincaré 不等式**（`theorem:ch05-球Poincare`，LaTeX 57–77 行）。

设 `1 ≤ p ≤ ∞`。则存在只依赖 `n`、`p` 的常数 `C`，使对每个球 `B(x,r)` 与每个
`u ∈ W^{1,p}(B(x,r))` 有 `‖u-(u)_{x,r}‖_{L^p(B(x,r))} ≤ C r ‖Du‖_{L^p(B(x,r))}`。

证明按笔记第 67–77 行：`v(y) := u(x+ry)`，用单位球上的 Poincaré，再作变量代换。
（`n = 1, p = 1` 已由 `ch05_poincareInequality` 的一维分支覆盖，故假设与笔记逐字一致。） -/
theorem ch05_ballPoincareInequality [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p 1 (Metric.ball x r) u),
      eLpNorm (fun y => u y - ⨍ z in Metric.ball x r, u z) p
          (volume.restrict (Metric.ball x r))
        ≤ ENNReal.ofReal C * ENNReal.ofReal r * weakGradENormLoc p (Metric.ball x r) u hu := by
  classical
  obtain ⟨C₀, hC₀pos, hC₀⟩ :=
    ch05_poincareInequality (U := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      Metric.isOpen_ball Metric.isBounded_ball (isConnected_ball one_pos)
      (Ch05.isCkBoundary_ball (0 : EuclideanSpace ℝ (Fin n)) (R := 1) one_pos (k := 1) le_rfl)
      hp1
  refine ⟨C₀, hC₀pos, ?_⟩
  intro x r hr u hu
  -- `u` 的射流与 `Lᵖ` 成员性
  have huLp : MemLp u p (volume.restrict (Metric.ball x r)) := by
    have h := (extWkpJetOf hu).memLp [] (Nat.zero_le 1)
    rwa [(extWkpJetOf hu).nil] at h
  have huAE : AEStronglyMeasurable u (volume.restrict (Metric.ball x r)) := huLp.aestronglyMeasurable
  -- 拉回 `v(y) = u(x+ry)`
  have hvLp : MemLp (fun y => u (x + r • y)) p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    memLp_comp_add_smul (n := n) (x := x) hr huLp
  have hgrad_i : ∀ i : Fin n,
      extHasWeakDerivOn (fun y => u (x + r • y))
          (fun y => r * (extWkpJetOf hu).jet [i] (x + r • y)) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) i
        ∧ MemLp (fun y => r * (extWkpJetOf hu).jet [i] (x + r • y)) p
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    intro i
    have hstep : extHasWeakDerivOn u ((extWkpJetOf hu).jet [i]) (Metric.ball x r) i := by
      have h := (extWkpJetOf hu).step [] i (by simp : (i :: ([] : MultiIndex n)).length ≤ 1)
      rwa [(extWkpJetOf hu).nil] at h
    have hmem : MemLp ((extWkpJetOf hu).jet [i]) p (volume.restrict (Metric.ball x r)) :=
      (extWkpJetOf hu).memLp [i] (by simp)
    exact ⟨extHasWeakDerivOn_comp_add_smul (n := n) (x := x) hr hstep,
      (memLp_comp_add_smul (n := n) (x := x) (p := p) hr hmem).const_mul r⟩
  have hv : extMemWkpOnLoc p 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun y => u (x + r • y)) :=
    extMemWkpOnLoc_one hvLp (fun i => ⟨_, (hgrad_i i).1, (hgrad_i i).2⟩)
  -- 单位球上的 Poincaré
  have hP := hC₀ (fun y => u (x + r • y)) hv
  -- 平均值不变
  have hmean : ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, u (x + r • y) = ⨍ z in Metric.ball x r, u z :=
    setAverage_comp_add_smul (n := n) (x := x) hr huAE
  -- 左端的伸缩
  have hleft : eLpNorm (fun y => u (x + r • y) - ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, u (x + r • z)) p
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
      = ENNReal.ofReal (r ^ (-(n : ℝ) / p.toReal))
        * eLpNorm (fun z => u z - ⨍ w in Metric.ball x r, u w) p
            (volume.restrict (Metric.ball x r)) := by
    have hfun : (fun y => u (x + r • y) - ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, u (x + r • z))
        = fun y => (fun z => u z - ⨍ w in Metric.ball x r, u w) (x + r • y) := by
      funext y
      rw [hmean]
    rw [hfun]
    exact eLpNorm_comp_add_smul (n := n) (x := x) hr (huAE.sub aestronglyMeasurable_const)
  -- 弱梯度半范数的伸缩
  have hjet : ∀ i : Fin n,
      (extWkpJetOf hv).jet [i] =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
        (fun y => r * (extWkpJetOf hu).jet [i] (x + r • y)) := by
    intro i
    refine extHasWeakDerivMultiOn.ae_eq_restrict (u := fun y => u (x + r • y))
      (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (is := [i]) Metric.isOpen_ball ?_ ?_ ?_ ?_
    · exact (extWkpJetOf hv).toMultiOn [i] (by simp)
    · exact ⟨fun y => u (x + r • y), rfl, (hgrad_i i).1⟩
    · exact ext_locallyIntegrableOn_of_memLp ((extWkpJetOf hv).memLp [i] (by simp)) hp1
    · exact ext_locallyIntegrableOn_of_memLp (hgrad_i i).2 hp1
  have hright : weakGradENormLoc p (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun y => u (x + r • y)) hv
      = ENNReal.ofReal (r ^ (1 - (n : ℝ) / p.toReal))
        * weakGradENormLoc p (Metric.ball x r) u hu := by
    have hterm : ∀ i : Fin n,
        eLpNorm ((extWkpJetOf hv).jet [i]) p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
          = ENNReal.ofReal (r ^ (1 - (n : ℝ) / p.toReal))
            * eLpNorm ((extWkpJetOf hu).jet [i]) p (volume.restrict (Metric.ball x r)) := by
      intro i
      rw [eLpNorm_congr_ae (hjet i)]
      have h1 : (fun y => r * (extWkpJetOf hu).jet [i] (x + r • y))
          = r • (fun y => (extWkpJetOf hu).jet [i] (x + r • y)) := rfl
      rw [h1, eLpNorm_const_smul,
        eLpNorm_comp_add_smul (n := n) (x := x) hr
          ((extWkpJetOf hu).memLp [i] (by simp)).aestronglyMeasurable]
      rw [show ‖r‖ₑ = ENNReal.ofReal (r ^ (1 : ℝ)) from by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos hr, Real.rpow_one]]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
        ← Real.rpow_add hr]
      congr 1
      ring
    rw [weakGradENormLoc, weakGradENormLoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  rw [hleft, hright] at hP
  -- 乘 `r^{n/p}` 消去负指数
  have hkey : ENNReal.ofReal (r ^ ((n : ℝ) / p.toReal))
      * ENNReal.ofReal (r ^ (-(n : ℝ) / p.toReal)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
      show (n : ℝ) / p.toReal + -(n : ℝ) / p.toReal = 0 from by ring, Real.rpow_zero,
      ENNReal.ofReal_one]
  have hratio : ENNReal.ofReal (r ^ ((n : ℝ) / p.toReal))
      * ENNReal.ofReal (r ^ (1 - (n : ℝ) / p.toReal)) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
      show (n : ℝ) / p.toReal + (1 - (n : ℝ) / p.toReal) = 1 from by ring, Real.rpow_one]
  calc eLpNorm (fun y => u y - ⨍ z in Metric.ball x r, u z) p
        (volume.restrict (Metric.ball x r))
      = ENNReal.ofReal (r ^ ((n : ℝ) / p.toReal))
          * (ENNReal.ofReal (r ^ (-(n : ℝ) / p.toReal))
            * eLpNorm (fun y => u y - ⨍ z in Metric.ball x r, u z) p
                (volume.restrict (Metric.ball x r))) := by
        rw [← mul_assoc, hkey, one_mul]
    _ ≤ ENNReal.ofReal (r ^ ((n : ℝ) / p.toReal))
          * (ENNReal.ofReal C₀ * (ENNReal.ofReal (r ^ (1 - (n : ℝ) / p.toReal))
            * weakGradENormLoc p (Metric.ball x r) u hu)) :=
        mul_le_mul_right hP _
    _ = ENNReal.ofReal C₀ * (ENNReal.ofReal (r ^ ((n : ℝ) / p.toReal))
          * ENNReal.ofReal (r ^ (1 - (n : ℝ) / p.toReal)))
          * weakGradENormLoc p (Metric.ball x r) u hu := by ring
    _ = ENNReal.ofReal C₀ * ENNReal.ofReal r
          * weakGradENormLoc p (Metric.ball x r) u hu := by rw [hratio]


/-! ## Hardy 不等式的实现位置

本文件只承载球上 Poincaré（`ch05_ballPoincareInequality`）与伸缩复合引理。Hardy 的缺口
（球上的散度定理、挖去球心、常数优化、`H¹` 逼近）由 `S08k_Hardy`–`S08p_HardyGen` 关闭，
主声明 `theorem_ch05_Hardy`（`S08p_HardyGen.lean`）的常数与笔记逐字一致。与笔记不同的只有
内边界项的编码：笔记在环域上用 Green 恒等式，Lean 改用光滑径向截断 `ψ_δ`（见
`S08l_HardyDone.lean` 文件头）；库缺一般 `C¹` 映射的 Hausdorff 面积公式不再构成缺口。
状态见 `Ch05/ENV_AUDIT.md` §8 #7。
-/


end

end LeanProject.PDE
