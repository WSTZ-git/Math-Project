import MathNote.PDE.DifferenceQuotient.DqwMain
import MathNote.PDE.DifferenceQuotient.DqwMollifySlice

/-!
# 路线图第 1–2 步：截断后的全局差商界与磨光梯度的一致 `Lᵖ` 界

本文件为 `memW1p_of_diffQuot_bounded`（`DifferenceQuotientW1p.lean`）收尾路线
（`dq69_ROADMAP.md` 第 1、2 步）补两块砖。

## 第 1 步：全局化

定理假设只给出 `‖D^h u‖_{Lᵖ(U ∩ (U - h eᵢ))} ≤ C`，而 `D^h ũ`（`ũ = U.indicator u`）
在 `∂U` 附近有 `1/h` 量级的尖峰，故 `D^h ũ ∉ Lᵖ(ℝⁿ)`。为此对**紧支撑**于 `U` 的光滑
截断 `ζ` 取 `w = ζ · ũ`。由差商的乘法法则

`D^h w = ζ(·+h) · D^h ũ + ũ · D^h ζ`，

两项分别估计：

* 第一项：`ζ(x+h) ≠ 0` 迫使 `x + h eᵢ ∈ tsupport ζ ⊆ U`，而 `tsupport ζ` 到 `∂U`
  有正距离 `δ`，`|h| < δ` 时又有 `x ∈ U`；于是 `x ∈ U ∩ (U - h eᵢ)`，该项化为
  `ζ(·+h) · D^h u`，被 `‖D^h u‖_{Lᵖ(U ∩ (U - h eᵢ))} ≤ C` 控制；
* 第二项：`ũ ∈ Lᵖ`，而 `D^h ζ` 有统一界 `M`（`C^∞` 紧支撑 ⟹ `∇ζ` 有界），
  故被 `M ‖ũ‖_{Lᵖ}` 控制。

结论：**全局**界 `‖D^h w‖_{Lᵖ(ℝⁿ)} ≤ B := max C 0 + M ‖ũ‖_{Lᵖ}`。

## 第 2 步：磨光梯度的一致界

`w^ε = η_ε * w` 光滑，`∂ᵢ w^ε = lim_{h→0} D^h w^ε`；而
`D^h w^ε = (D^h w)^ε`（`diffQuot_mollify`），故 `‖D^h w^ε‖_{Lᵖ} ≤ ‖D^h w‖_{Lᵖ} ≤ B`。
Fatou（`dqw_eLpNorm_ae_limit_le`）给出 `‖∂ᵢ w^ε‖_{Lᵖ(ℝⁿ)} ≤ B`，与 `ε` 无关。

本文件零 `sorry`。 -/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 差商的乘法法则 -/

/-- **差商的乘法法则**（逐点恒等式）：

`D^h(ζ u) x = ζ(x + h eᵢ) · D^h u x + u x · D^h ζ x`。 -/
theorem dqw_diffQuot_mul (i : Fin n) (h : ℝ)
    (ζ u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diffQuot i h (fun y => ζ y * u y) x
      = ζ (translate i h x) * diffQuot i h u x + u x * diffQuot i h ζ x := by
  rw [diffQuot_def, diffQuot_def, diffQuot_def]
  by_cases h0 : h = 0
  · subst h0
    simp
  · simp only [translate]
    field_simp
    ring

/-- **`C^∞` 紧支撑函数的差商有统一界**（`D^h f x = ∫_0^1 ∂ᵢf(x + t h eᵢ) dt`）。 -/
theorem dqw_exists_diffQuot_bound_of_contDiff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hc : HasCompactSupport f) (i : Fin n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, h ≠ 0 → ∀ x, ‖diffQuot i h f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := HasCompactSupport.exists_bound_of_continuous
    (hasCompactSupport_fderiv_apply hc (EuclideanSpace.single i 1))
    (continuous_fderiv_apply hf (EuclideanSpace.single i 1))
  refine ⟨M, le_trans (norm_nonneg _) (hM 0), fun h hh x => ?_⟩
  rw [diffQuot_eq_intervalIntegral_of_contDiff hf hh x]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := M)
    (f := fun t : ℝ => iterDeriv f [i] (x + t • shiftVec i h))
    (fun t _ => hM (x + t • shiftVec i h))
  simpa using hb

/-! ## 连续函数的差商连续 -/

/-- 连续函数的差商连续。 -/
theorem dqw_continuous_diffQuot {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    {i : Fin n} {h : ℝ} (hh : h ≠ 0) : Continuous (diffQuot i h f) := by
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin n) => f (translate i h x) :=
    hf.comp (continuous_id.add continuous_const)
  change Continuous fun x : EuclideanSpace ℝ (Fin n) => (f (translate i h x) - f x) / h
  exact h1.sub hf |>.div_const h

/-! ## 第 1 步（第一块）：截断因子把差商压回 `U ∩ (U - h eᵢ)` -/

/-- **第 1 步的第一块**：`‖ζ(·+h) · D^h ũ‖_{Lᵖ(ℝⁿ)} ≤ ‖D^h u‖_{Lᵖ(U ∩ (U - h eᵢ))}`。

条件 `hd` 是「`tsupport ζ` 到 `∂U` 的距离至少为 `δ`」（由
`exists_dist_pos_of_isCompact_subset_open` 提供）。 -/
theorem dqw_eLpNorm_cutoff_mul_diffQuot_indicator_le {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {p : ℝ≥0∞} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p (volume.restrict U)) {i : Fin n}
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζU : tsupport ζ ⊆ U) (hζ0 : ∀ x, 0 ≤ ζ x) (hζ1 : ∀ x, ζ x ≤ 1)
    {δ : ℝ} (hd : ∀ x ∈ tsupport ζ, ∀ y, y ∉ U → δ ≤ dist x y)
    {h : ℝ} (hh : h ≠ 0) (hhδ : |h| < δ) :
    eLpNorm (fun x => ζ (translate i h x) * diffQuot i h (U.indicator u) x) p volume
      ≤ eLpNorm (diffQuot i h u) p
          (volume.restrict (U ∩ {x | translate i h x ∈ U})) := by
  classical
  have hcont : Measurable fun x : EuclideanSpace ℝ (Fin n) => translate i h x :=
    (continuous_id.add continuous_const).measurable
  set S : Set (EuclideanSpace ℝ (Fin n)) := U ∩ {x | translate i h x ∈ U} with hSdef
  have hS : MeasurableSet S := hU.inter (hU.preimage hcont)
  -- `tsupport ζ` 中的点平移回来仍在 `U` 中
  have key : ∀ x, translate i h x ∈ tsupport ζ → x ∈ U := by
    intro x hx
    by_contra hcon
    have h1 : δ ≤ dist (translate i h x) x := hd (translate i h x) hx x hcon
    have h2 : dist (translate i h x) x = |h| := by
      rw [dist_comm]; exact translate_dist i h x
    rw [h2] at h1
    linarith
  -- 逐点估计
  have hpt : ∀ x, ‖ζ (translate i h x) * diffQuot i h (U.indicator u) x‖
      ≤ ‖S.indicator (diffQuot i h u) x‖ := by
    intro x
    by_cases hx : translate i h x ∈ tsupport ζ
    · have hxU : x ∈ U := key x hx
      have hxU' : translate i h x ∈ U := hζU hx
      have hxS : x ∈ S := ⟨hxU, hxU'⟩
      have e1 : U.indicator u x = u x := Set.indicator_of_mem hxU u
      have e2 : U.indicator u (x + shiftVec i h) = u (x + shiftVec i h) :=
        Set.indicator_of_mem hxU' u
      have hDeq : diffQuot i h (U.indicator u) x = diffQuot i h u x := by
        simp only [diffQuot_def, e1, e2]
      rw [hDeq, Set.indicator_of_mem hxS, norm_mul]
      calc ‖ζ (translate i h x)‖ * ‖diffQuot i h u x‖
          ≤ 1 * ‖diffQuot i h u x‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [Real.norm_eq_abs, abs_of_nonneg (hζ0 _)]
            exact hζ1 _
        _ = ‖diffQuot i h u x‖ := one_mul _
    · have hz : ζ (translate i h x) = 0 := by
        by_contra hne
        exact hx (subset_tsupport ζ (Function.mem_support.mpr hne))
      rw [hz, zero_mul, norm_zero]
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS]; exact norm_nonneg _
      · rw [Set.indicator_of_notMem hxS]; simp
  have hmeas : AEStronglyMeasurable
      (fun x => ζ (translate i h x) * diffQuot i h (U.indicator u) x) volume :=
    (hζcd.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul
      (aemeasurable_diffQuot_indicator hU hu i h).aestronglyMeasurable
  calc eLpNorm (fun x => ζ (translate i h x) * diffQuot i h (U.indicator u) x) p volume
      ≤ eLpNorm (S.indicator (fun x => diffQuot i h u x)) p volume :=
        eLpNorm_mono hmeas hpt
    _ = eLpNorm (diffQuot i h u) p (volume.restrict S) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet

/-! ## 第 1 步的组装 -/

/-- **路线图第 1 步**：乘上紧支撑于 `U` 的光滑截断后，差商有**全局** `Lᵖ` 界。 -/
theorem dqw_exists_global_diffQuot_bound {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p (volume.restrict U)) (i : Fin n) {C : ℝ}
    (hC : ∀ h : ℝ, h ≠ 0 → |h| < 1 →
      eLpNorm (diffQuot i h u) p (volume.restrict (U ∩ {x | translate i h x ∈ U})) ≤
        ENNReal.ofReal C)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U)
    (hζ0 : ∀ x, 0 ≤ ζ x) (hζ1 : ∀ x, ζ x ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, h ≠ 0 → |h| < δ →
      eLpNorm (diffQuot i h (fun x => ζ x * U.indicator u x)) p volume ≤ ENNReal.ofReal B := by
  classical
  have hU : MeasurableSet U := hUo.measurableSet
  obtain ⟨M, hM0, hM⟩ := dqw_exists_diffQuot_bound_of_contDiff hζcd hζc i
  obtain ⟨d, hdpos, hd⟩ := exists_dist_pos_of_isCompact_subset_open hUo hζc.isCompact hζU
  have hũmem : MemLp (U.indicator u) p volume := memLp_indicator_of_memLp hU hu
  have hũtop : eLpNorm (U.indicator u) p volume ≠ ⊤ := ne_of_lt hũmem.eLpNorm_lt_top
  have hC' : ∀ h : ℝ, h ≠ 0 → |h| < 1 →
      eLpNorm (diffQuot i h u) p (volume.restrict (U ∩ {x | translate i h x ∈ U})) ≤
        ENNReal.ofReal (max C 0) := by
    intro h hh hh1
    refine (hC h hh hh1).trans (le_of_eq ?_)
    rcases le_total 0 C with hge | hle
    · rw [max_eq_left hge]
    · rw [max_eq_right hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
  refine ⟨(ENNReal.ofReal (max C 0)
      + ENNReal.ofReal M * eLpNorm (U.indicator u) p volume).toReal,
    ENNReal.toReal_nonneg, min d 1, lt_min hdpos one_pos, ?_⟩
  intro h hh hhδ
  have hh1 : |h| < 1 := lt_of_lt_of_le hhδ (min_le_right _ _)
  have hhd : |h| < d := lt_of_lt_of_le hhδ (min_le_left _ _)
  have hdecomp : diffQuot i h (fun y => ζ y * U.indicator u y)
      = fun x => ζ (translate i h x) * diffQuot i h (U.indicator u) x
          + U.indicator u x * diffQuot i h ζ x := by
    funext x
    exact dqw_diffQuot_mul i h ζ (U.indicator u) x
  rw [hdecomp]
  refine (eLpNorm_add_le hp).trans ?_
  have h1 : eLpNorm (fun x => ζ (translate i h x) * diffQuot i h (U.indicator u) x)
      p volume ≤ ENNReal.ofReal (max C 0) :=
    (dqw_eLpNorm_cutoff_mul_diffQuot_indicator_le hU hu hζcd hζU hζ0 hζ1 hd hh hhd).trans
      (hC' h hh hh1)
  have h2 : eLpNorm (fun x => diffQuot i h ζ x * U.indicator u x) p volume
      ≤ ENNReal.ofReal M * eLpNorm (U.indicator u) p volume :=
    eLpNorm_mul_le_of_ae_norm_le
      (φ := fun x => diffQuot i h ζ x) (f := U.indicator u)
      (dqw_continuous_diffQuot hζcd.continuous hh).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => hM h hh x))
  have h2' : eLpNorm (fun x => U.indicator u x * diffQuot i h ζ x) p volume
      ≤ ENNReal.ofReal M * eLpNorm (U.indicator u) p volume := by
    simpa only [mul_comm] using h2
  refine (add_le_add h1 h2').trans (le_of_eq ?_)
  exact (ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hũtop⟩)).symm

/-! ## 第 2 步：磨光梯度的一致 `Lᵖ` 界 -/

set_option maxHeartbeats 1600000 in
/-- **路线图第 2 步**：`‖∂ᵢ w^ε‖_{Lᵖ(ℝⁿ)} ≤ B`，且与磨光参数 `ε` 无关。 -/
theorem dqw_eLpNorm_fderiv_mollify_le {w : EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ≥0∞}
    (hq1 : 1 < q) (hqtop : q ≠ ⊤) {B : ℝ} (_hB0 : 0 ≤ B)
    (hw : MemLp w q volume) {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0)
    (h0 : Tendsto h atTop (nhds 0)) (i : Fin n)
    (hD : ∀ k, eLpNorm (diffQuot i (h k) w) q volume ≤ ENNReal.ofReal B)
    {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (fun x => (fderiv ℝ (mollify (n := n) ε hε w) x) (EuclideanSpace.single i 1))
      q volume ≤ ENNReal.ofReal B := by
  have hp : 1 ≤ q := le_of_lt hq1
  have hwloc : LocallyIntegrable w volume := hw.locallyIntegrable hp
  have hwεcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (mollify (n := n) ε hε w) :=
    mollify_contDiff hwloc ε hε
  have hDmem : ∀ k, MemLp (diffQuot i (h k) w) q volume := fun k =>
    memLp_iff.mpr (lt_of_le_of_lt (hD k) ENNReal.ofReal_lt_top)
  refine dqw_eLpNorm_ae_limit_le
    (f := fun k x => diffQuot i (h k) (mollify (n := n) ε hε w) x)
    (g := fun x => (fderiv ℝ (mollify (n := n) ε hε w) x) (EuclideanSpace.single i 1))
    ?_ ?_ ?_ ?_
  · intro k
    rw [diffQuot_mollify i hε hwloc]
    exact (mollify_contDiff ((hDmem k).locallyIntegrable hp) ε hε).continuous.aestronglyMeasurable
  · intro k
    rw [diffQuot_mollify i hε hwloc]
    exact (lpTools_eLpNorm_mollify_le ε hε hp hqtop (hDmem k)).trans (hD k)
  · exact (continuous_fderiv_apply hwεcd (EuclideanSpace.single i 1)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    have hd : DifferentiableAt ℝ (mollify (n := n) ε hε w) x :=
      (hwεcd.differentiable (by simp)).differentiableAt
    refine (tendsto_diffQuot_nhdsNE hd i).comp ?_
    rw [tendsto_nhdsWithin_iff]
    exact ⟨h0, Filter.Eventually.of_forall (fun k => by simpa using hh k)⟩

end LeanProject.PDE
