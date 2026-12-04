import MathNote.PDE.DifferenceQuotient.DqwPairing
import MathNote.PDE.DifferenceQuotient.DqwTendsto
import MathNote.PDE.DifferenceQuotient.DqwW1pRiesz2

/-!
# 路线图第 8 步与主装配的辅助砖

本文件为 `memW1p_of_diffQuot_bounded` 的最终装配准备以下内容：

## 1. a.e. 性质沿可数穷竭的粘合

`dqw_ae_of_ae_restrict_iUnion`：若 `P` 在每个 `μ.restrict (V m)` 上几乎处处成立，
则在 `μ.restrict (⋃ m, V m)` 上几乎处处成立。证明用「坏集与 `V m` 之交为零测，
可数并仍为零测」。

## 2. `eLpNorm` 沿单调穷竭的拼接

* `dqw_eLpNorm_le_of_iUnion_restrict`（`p ≠ ⊤`）：由
  `∫⁻ x in U, ‖g‖^r = ⨆ m, ∫⁻ x in V m, ‖g‖^r`（`setLIntegral_iUnion_of_directed`）
  与逐块的 `eLpNorm` 界拼出整体界，常数保持为 `C`；
* `dqw_eLpNorm_top_le_of_iUnion_restrict`（`p = ⊤`）：用第 1 条的粘合与
  `eLpNormEssSup_le_of_ae_bound`。

## 3. 紧支撑 + 一致 `L^∞` 界 ⟹ `L²` 界（路线图第 8 步的工具）

`dqw_eLpNorm_two_le_of_tsupport_subset`：
`eLpNorm f 2 volume ≤ ofReal (M · (volume K).toReal ^ (\frac{1}{2}))`，
其中 `tsupport f ⊆ K`（`K` 紧）且 `eLpNorm f ⊤ volume ≤ ofReal M`。
证明用 `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`（`2 ≤ ⊤`）把 `L²` 界化为 `L^∞` 界，
再用 `K` 的有限测度把整体的 `volume` 换成 `volume.restrict K`。

`dqw_tsupport_diffQuot_cutoff_subset`：`D^h(ζ · ũ)` 的支撑含于某个固定闭球。

`dqw_exists_global_diffQuot_bound_two`：**路线图第 8 步**。`p = ⊤` 时把
`dqw_exists_global_diffQuot_bound`（给出全局 `L^∞` 界）与上面的 `L^∞ ⟹ L²` 工具
组合，得到 `w = ζ · ũ` 的差商的**全局 `L²` 界** `B`（与 `h` 无关）。

本文件零 `sorry`。 -/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. a.e. 性质沿可数穷竭的粘合 -/

/-- 若 `P` 在限制到每个 `V m` 后几乎处处成立，则在限制到 `⋃ m, V m` 后也几乎处处成立。 -/
theorem dqw_ae_of_ae_restrict_iUnion {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V : ℕ → Set α} (hV : ∀ m, MeasurableSet (V m)) {P : α → Prop}
    (hP : MeasurableSet {x | P x})
    (h : ∀ m, ∀ᵐ x ∂(μ.restrict (V m)), P x) :
    ∀ᵐ x ∂(μ.restrict (⋃ m, V m)), P x := by
  have h1 : ∀ m, μ ({x | ¬ P x} ∩ V m) = 0 := by
    intro m
    have hm := h m
    rw [ae_iff, ← Set.compl_ofPred, Measure.restrict_apply hP.compl] at hm
    exact hm
  rw [ae_iff, ← Set.compl_ofPred, Measure.restrict_apply hP.compl,
    Set.inter_iUnion {x | P x}ᶜ V]
  exact measure_iUnion_null h1

/-! ## 2. `eLpNorm` 沿单调穷竭的拼接 -/

set_option maxHeartbeats 1600000 in
/-- **`p ≠ ⊤` 的拼接砖**：在每个 `V m` 上 `‖g‖_{Lᵖ} ≤ C`，`V m` 单调、并为 `U`，
则 `‖g‖_{Lᵖ(U)} ≤ C`（常数精确）。 -/
theorem dqw_eLpNorm_le_of_iUnion_restrict {α : Type*} [MeasureSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) {g : α → ℝ} (hg : Measurable g)
    {V : ℕ → Set α} (hV : ∀ m, MeasurableSet (V m)) (hmono : Monotone V)
    {U : Set α} (hUeq : ⋃ m, V m = U) {C : ℝ} (hC0 : 0 ≤ C)
    (h : ∀ m, eLpNorm g p (μ.restrict (V m)) ≤ ENNReal.ofReal C) :
    eLpNorm g p (μ.restrict U) ≤ ENNReal.ofReal C := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp1)
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hdir : Directed (· ⊆ ·) V := fun a b =>
    ⟨max a b, hmono (le_max_left a b), hmono (le_max_right a b)⟩
  have hterm : ∀ m, ∫⁻ x in V m, ‖g x‖ₑ ^ p.toReal ∂μ ≤ ENNReal.ofReal (C ^ p.toReal) := by
    intro m
    rw [← dqw_rpow_eLpNorm_eq_ex (μ.restrict (V m)) g hp0 hptop hg.aestronglyMeasurable]
    exact (ENNReal.rpow_le_rpow (h m) hr.le).trans
      (le_of_eq (ENNReal.ofReal_rpow_of_nonneg hC0 hr.le))
  have hbound : ∫⁻ x in U, ‖g x‖ₑ ^ p.toReal ∂μ ≤ ENNReal.ofReal (C ^ p.toReal) := by
    rw [← hUeq, setLIntegral_iUnion_of_directed (fun x => ‖g x‖ₑ ^ p.toReal) hdir]
    exact iSup_le hterm
  have step : (eLpNorm g p (μ.restrict U)) ^ p.toReal ≤ (ENNReal.ofReal C) ^ p.toReal := by
    rw [dqw_rpow_eLpNorm_eq_ex (μ.restrict U) g hp0 hptop hg.aestronglyMeasurable,
      ENNReal.ofReal_rpow_of_nonneg hC0 hr.le]
    exact hbound
  exact (ENNReal.rpow_le_rpow_iff hr).mp step

/-- **`p = ⊤` 的拼接砖**：在每个 `V m` 上几乎处处 `‖g‖ ≤ C`，`V m` 并为 `U`，
则 `‖g‖_{L^∞(U)} ≤ C`。 -/
theorem dqw_eLpNorm_top_le_of_iUnion_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Measurable g)
    {V : ℕ → Set α} (hV : ∀ m, MeasurableSet (V m))
    {U : Set α} (hUeq : ⋃ m, V m = U) {C : ℝ}
    (h : ∀ m, ∀ᵐ x ∂(μ.restrict (V m)), ‖g x‖ ≤ C) :
    eLpNorm g ⊤ (μ.restrict U) ≤ ENNReal.ofReal C := by
  have hae : ∀ᵐ x ∂(μ.restrict U), ‖g x‖ ≤ C := by
    rw [← hUeq]
    exact dqw_ae_of_ae_restrict_iUnion hV
      (measurableSet_le hg.norm measurable_const) h
  rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound hae

/-! ## 3. 紧支撑 + 一致 `L^∞` 界 ⟹ `L²` 界 -/

set_option maxHeartbeats 1600000 in
/-- **紧支撑 + 一致 `L^∞` 界 ⟹ `L²` 界**：

`eLpNorm f 2 volume ≤ ofReal (M · (volume K).toReal ^ (\frac{1}{2}))`，
其中 `tsupport f ⊆ K`（`K` 紧）且 `eLpNorm f ⊤ volume ≤ ofReal M`。 -/
theorem dqw_eLpNorm_two_le_of_tsupport_subset {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hsub : tsupport f ⊆ K)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : eLpNorm f ⊤ volume ≤ ENNReal.ofReal M) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (M * (volume K).toReal ^ (1 / 2 : ℝ)) := by
  have hKtop : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hzero : ∀ x ∉ tsupport f, f x = 0 := by
    intro x hx
    by_contra hne
    exact hx (subset_tsupport f (Function.mem_support.mpr hne))
  have hEq : eLpNorm f 2 volume = eLpNorm f 2 (volume.restrict K) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hzero x (fun hc => hx (hsub hc))]
  have hvol : (volume.restrict K) Set.univ = volume K := by
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp
  have htop : eLpNorm f ⊤ (volume.restrict K) ≤ ENNReal.ofReal M :=
    (eLpNorm_mono_measure f Measure.restrict_le_self).trans hM
  have hf : AEStronglyMeasurable f volume := by
    by_contra hf
    rw [eLpNorm_of_not_aestronglyMeasurable hf] at hM
    exact absurd hM (not_le.mpr ENNReal.ofReal_lt_top)
  have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volume.restrict K) (f := f) (p := 2) (q := ⊤) le_top
    (hf.mono_measure Measure.restrict_le_self)
  have hexp : (1 : ℝ) / (2 : ℝ≥0∞).toReal - 1 / (⊤ : ℝ≥0∞).toReal = 1 / 2 := by simp
  calc eLpNorm f 2 volume
      = eLpNorm f 2 (volume.restrict K) := hEq
    _ ≤ eLpNorm f ⊤ (volume.restrict K) * (volume K) ^ (1 / 2 : ℝ) := by
        simpa only [hvol, hexp] using hcompare
    _ ≤ ENNReal.ofReal M * (volume K) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right htop (by positivity)
    _ = ENNReal.ofReal (M * (volume K).toReal ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_mul hM0]
        conv_lhs => rw [← ENNReal.ofReal_toReal hKtop]
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
          (by norm_num : (0 : ℝ) ≤ 1 / 2)]

set_option maxHeartbeats 1600000 in
/-- **`D^h(ζ · ũ)` 的支撑含于固定闭球**（`|h| < 1`）。

设 `tsupport ζ ⊆ closedBall 0 R`。则 `x ∉ closedBall 0 (R+1)` 时 `‖x‖ > R + 1`，
故 `x` 与 `translate i h x` 都不在 `tsupport ζ` 内（后者因 `‖translate i h x‖ ≥ ‖x‖ - |h| > R`），
于是被差商的两个函数值都是 `0`。 -/
theorem dqw_tsupport_diffQuot_cutoff_subset {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {ζ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hζc : HasCompactSupport ζ) {R : ℝ}
    (hR : ∀ x ∈ tsupport ζ, ‖x‖ ≤ R) {i : Fin n} {h : ℝ} (hh : |h| < 1) :
    tsupport (diffQuot i h (fun x => ζ x * U.indicator u x)) ⊆
      Metric.closedBall 0 (R + 1) := by
  have hsupp : Function.support (diffQuot i h (fun x => ζ x * U.indicator u x)) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1) := by
    intro x hx
    by_contra hxK
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxK
    apply hx
    have hx1 : x ∉ tsupport ζ := fun hc => by
      have := hR x hc; linarith
    have hx2 : x + shiftVec i h ∉ tsupport ζ := fun hc => by
      have h1 := hR _ hc
      have h2 : ‖x‖ ≤ ‖x + shiftVec i h‖ + ‖x + shiftVec i h - x‖ := by
        calc ‖x‖ = ‖(x + shiftVec i h) - (x + shiftVec i h - x)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x + shiftVec i h‖ + ‖x + shiftVec i h - x‖ := norm_sub_le _ _
      have h3 : ‖x + shiftVec i h - x‖ = |h| := by
        rw [add_sub_cancel_left, shiftVec_norm]
      rw [h3] at h2
      linarith
    have h1 : ζ x * U.indicator u x = 0 := by
      have hz : ζ x = 0 := by
        by_contra hne
        exact hx1 (subset_tsupport ζ (Function.mem_support.mpr hne))
      rw [hz, zero_mul]
    have h2 : ζ (x + shiftVec i h) * U.indicator u (x + shiftVec i h) = 0 := by
      have hz : ζ (x + shiftVec i h) = 0 := by
        by_contra hne
        exact hx2 (subset_tsupport ζ (Function.mem_support.mpr hne))
      rw [hz, zero_mul]
    simp only [diffQuot_def, h1, h2, sub_self, zero_div]
  calc tsupport (diffQuot i h (fun x => ζ x * U.indicator u x))
      = closure (Function.support (diffQuot i h (fun x => ζ x * U.indicator u x))) := rfl
    _ ⊆ closure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)) := closure_mono hsupp
    _ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1) :=
        Metric.isClosed_closedBall.closure_eq

set_option maxHeartbeats 2000000 in
/-- **路线图第 8 步**（`p = ⊤` 的 `L²` 砖）：

设 `u ∈ L^∞(U)`、`‖D^h u‖_{L^∞(U ∩ (U-h))} ≤ C`（`0 < |h| < 1`），`ζ` 光滑紧支撑于 `U`、
`0 ≤ ζ ≤ 1`。则 `w := ζ · ũ`（`ũ = U.indicator u`）的差商有**全局 `L²` 界** `B`，
对一切 `0 < |h| < δ` 成立，且 `B` 与 `h` 无关。

证明：`dqw_exists_global_diffQuot_bound`（对 `p = ⊤`）给出全局 `L^∞` 界 `B₁`；
`D^h w` 的支撑含于固定闭球（`dqw_tsupport_diffQuot_cutoff_subset`），
再用 `dqw_eLpNorm_two_le_of_tsupport_subset` 换成 `L²` 界
`B₁ · (volume (closedBall 0 (R+1))).toReal ^ (\frac{1}{2})`。 -/
theorem dqw_exists_global_diffQuot_bound_two {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u ⊤ (volume.restrict U)) (i : Fin n) {C : ℝ}
    (hC : ∀ h : ℝ, h ≠ 0 → |h| < 1 →
      eLpNorm (diffQuot i h u) ⊤ (volume.restrict (U ∩ {x | translate i h x ∈ U})) ≤
        ENNReal.ofReal C)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U)
    (hζ0 : ∀ x, 0 ≤ ζ x) (hζ1 : ∀ x, ζ x ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, h ≠ 0 → |h| < δ →
      eLpNorm (diffQuot i h (fun x => ζ x * U.indicator u x)) 2 volume ≤ ENNReal.ofReal B := by
  classical
  obtain ⟨B₁, hB₁0, δ₁, hδ₁, hbound⟩ :=
    dqw_exists_global_diffQuot_bound (p := ⊤) hUo le_top hu i hC hζcd hζc hζU hζ0 hζ1
  obtain ⟨R, hR⟩ := hζc.isCompact.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin n))
  have hR' : ∀ x ∈ tsupport ζ, ‖x‖ ≤ R := by
    intro x hx
    have h1 := hR hx
    simpa [Metric.mem_closedBall, dist_zero_right] using h1
  refine ⟨B₁ * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1))).toReal
      ^ (1 / 2 : ℝ), ?_, min δ₁ 1, lt_min hδ₁ one_pos, ?_⟩
  · positivity
  intro h hh hhδ
  have hh1 : |h| < 1 := lt_of_lt_of_le hhδ (min_le_right _ _)
  have hhδ₁ : |h| < δ₁ := lt_of_lt_of_le hhδ (min_le_left _ _)
  have htop : eLpNorm (diffQuot i h (fun x => ζ x * U.indicator u x)) ⊤ volume
      ≤ ENNReal.ofReal B₁ := hbound h hh hhδ₁
  exact dqw_eLpNorm_two_le_of_tsupport_subset (isCompact_closedBall _ _)
    (dqw_tsupport_diffQuot_cutoff_subset hζc hR' hh1) hB₁0 htop

/-! ## 4. 从 `L^∞` 界取出几乎处处的逐点界 -/

/-- 若 `‖g‖_{L^∞(μ)} ≤ ofReal C`（`C ≥ 0`），则几乎处处 `‖g‖ ≤ C`。 -/
theorem dqw_ae_norm_le_of_eLpNorm_top_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (h : eLpNorm g ⊤ μ ≤ ENNReal.ofReal C) : ∀ᵐ x ∂μ, ‖g x‖ ≤ C := by
  have h1 : eLpNormEssSup g μ ≤ ENNReal.ofReal C := by
    by_cases hg : AEStronglyMeasurable g μ
    · rwa [eLpNorm_exponent_top hg] at h
    · rw [eLpNorm_of_not_aestronglyMeasurable hg] at h
      exact absurd h (not_le.mpr ENNReal.ofReal_lt_top)
  filter_upwards [ae_le_eLpNormEssSup (f := g)] with x hx
  have h2 : ‖g x‖ₑ = ENNReal.ofReal ‖g x‖ := by
    simpa using (dqw_ofReal_norm_rpow (g x) (show (0 : ℝ) ≤ 1 by norm_num)).symm
  rw [h2] at hx
  exact (ENNReal.ofReal_le_ofReal_iff hC0).mp (hx.trans h1)

/-- **紧支撑 + `L^∞` ⟹ `L²`**：`f ∈ L^∞` 且 `tsupport f ⊆ K`（`K` 紧），则 `f ∈ L²`。 -/
theorem dqw_memLp_two_of_memLp_top_of_tsupport_subset {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f ⊤ volume) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hsub : tsupport f ⊆ K) : MemLp f 2 volume := by
  have htop : eLpNorm f ⊤ volume ≠ ⊤ := hf.eLpNorm_lt_top.ne
  have hM : eLpNorm f ⊤ volume ≤ ENNReal.ofReal ((eLpNorm f ⊤ volume).toReal) := by
    rw [ENNReal.ofReal_toReal htop]
  refine memLp_iff.mpr (lt_of_le_of_lt
    (dqw_eLpNorm_two_le_of_tsupport_subset hK hsub ENNReal.toReal_nonneg hM)
    ENNReal.ofReal_lt_top)

/-! ## 5. 支撑含于可测集时，限制测度上的积分等于整体积分 -/

/-- 若 `Function.support F ⊆ K` 且 `K` 可测，则 `∫ F ∂(volume.restrict K) = ∫ F ∂volume`。 -/
theorem dqw_integral_eq_of_support_subset {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K)
    (hsub : Function.support F ⊆ K) :
    ∫ x, F x ∂(volume.restrict K) = ∫ x, F x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [← integral_indicator hK]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    by_contra hne
    exact hx (hsub (Function.mem_support.mpr (fun h => hne h.symm)))

/-! ## 6. 主定理的装配 -/

set_option maxHeartbeats 4000000 in
/-- **主装配**（附加假设 `0 ≤ C`）：Evans 5.8.2 定理 (ii) 的完整形式。

`1 < p ≤ ∞`、`U` 开、`u ∈ Lᵖ(U)`，且对所有 `0 < |h| < 1`，
`‖D^h_i u‖_{Lᵖ(U ∩ (U - h eᵢ))} ≤ C`。则存在 `g ∈ Lᵖ(U)`，`‖g‖_{Lᵖ(U)} ≤ C`，
使对一切 `φ ∈ C_c^∞(U)`，`∫ u ∂ᵢφ = -∫ g φ`。

### 证明结构

1. 取 `ũ` 为 `U.indicator u` 的**可测代表元**（`ũ =ᵐ U.indicator u` 于整个 `volume`）；
2. 取 Meyers–Serrin 截断族：开集 `V m ∋ msExh U m`、`ζ m`（`= 1` 于 `V m`、
   `tsupport ⊆ U`、`0 ≤ ζ m ≤ 1`），以及 `ρ m > 0` 使 `thickening (ρ m) (msExh U m) ⊆ V m`；
3. 对每个 `m`：用 `dqw_exists_global_diffQuot_bound`（`p ≠ ⊤`）或
   `dqw_exists_global_diffQuot_bound_two`（`p = ⊤`，取 `q = 2`）得 `B m`、`δ m`；
   把移位序列 `h (· + N m)`（`|h (·+N m)| < min (min (δ m) (ρ m)) 1`）喂给
   `dqw_global_ae_limit`，得 `G m` 与 `D^{h(k+N m)}(ζ_m ũ) → G m` a.e.；
   在 `msExh U m` 上 `ζ m = 1`，故 `D^{h(k+N m)}ũ → G m` a.e.，再用
   `tendsto_add_atTop_iff_nat` 换回全序列 `h k`；
4. 用 `dqw_ae_of_ae_restrict_iUnion`（配 `measurableSet_cauchy_atTop`）把
   「`D^{h k}ũ` 是 Cauchy」粘到 `U` 上，`exists_stronglyMeasurable_limit_of_tendsto_ae`
   取出可测的 `g`；
5. 在每个 `msExh U m` 上用 `dqw_eLpNorm_ae_limit_le`（移位序列）得
   `‖g‖_{Lᵖ(msExh U m)} ≤ ofReal C`；再用 `dqw_eLpNorm_le_of_iUnion_restrict`
   （或 `p = ⊤` 版）沿穷竭拼出 `‖g‖_{Lᵖ(U)} ≤ ofReal C`；
6. 配对：对 `φ ∈ C_c^∞(U)` 取 `m` 使 `tsupport φ ⊆ msExh U m`，则
   `∫ ũ D^{-H_k}φ = -∫ D^{H_k}ũ · φ → -∫ g φ`，而左边 `→ ∫ ũ ∂ᵢφ`；
   最后用 `∫ u ∂ᵢφ = ∫ ũ ∂ᵢφ`（`∂ᵢφ` 支撑在 `U` 内）完成。 -/
theorem dqw_memW1p_aux_succ {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp1 : 1 < p) {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hu : MemLp u p (volume.restrict U)) (i : Fin (d + 1)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ h : ℝ, h ≠ 0 → |h| < 1 →
      eLpNorm (diffQuot i h u) p (volume.restrict (U ∩ {x | translate i h x ∈ U})) ≤
        ENNReal.ofReal C) :
    ∃ g, MemLp g p (volume.restrict U) ∧
      eLpNorm g p (volume.restrict U) ≤ ENNReal.ofReal C ∧
        ∀ φ, TestFunction U φ →
          ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = -∫ x, g x * φ x := by
  classical
  have hU : MeasurableSet U := hUo.measurableSet
  -- ===== 0. 可测代表元 `ũ` =====
  have hUm : MemLp (U.indicator u) p volume := memLp_indicator_of_memLp hU hu
  set ũ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := hUm.aestronglyMeasurable.mk (U.indicator u)
    with hũdef
  have hũmeas : Measurable ũ := hUm.aestronglyMeasurable.measurable_mk
  have hũae : ũ =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))] U.indicator u :=
    hUm.aestronglyMeasurable.ae_eq_mk.symm
  have hũmem : MemLp ũ p volume := (memLp_congr_ae hũae).mpr hUm
  -- ===== 1. 序列 `h k = 1/(k+2)` =====
  set h : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2) with hdef
  have hpos : ∀ k, 0 < h k := by intro k; rw [hdef]; positivity
  have hne : ∀ k, h k ≠ 0 := fun k => ne_of_gt (hpos k)
  have h0 : Tendsto h atTop (nhds 0) := by
    have hbase : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (nhds 0))
    have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hzero hbase ?_ ?_
    · intro k
      rw [hdef]
      positivity
    · intro k
      rw [hdef]
      refine one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1) ?_
      push_cast
      linarith
  have hsmall_aux : ∀ (c : ℝ), 0 < c → ∃ N : ℕ, ∀ k : ℕ, |h (k + N)| < c := by
    intro c hc
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / c < (N : ℝ) + 2 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
      exact ⟨N, by linarith⟩
    have hNc : h N < c := by
      rw [hdef, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
      rw [div_lt_iff₀ hc] at hN
      linarith [mul_comm c ((N : ℝ) + 2)]
    refine ⟨N, fun k => ?_⟩
    have hle : h (k + N) ≤ h N := by
      rw [hdef]
      refine one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 2) ?_
      push_cast
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hp' : 0 < h (k + N) := by rw [hdef]; positivity
    rw [abs_of_pos hp']
    exact lt_of_le_of_lt hle hNc
  -- ===== 2. 截断族 =====
  obtain ⟨V, ζ, hVopen, hKV, hζcd, hζc, hζU, hζ0, hζ1, hζone⟩ := ms_exists_cutoff' hUo
  have hVU : ∀ m, V m ⊆ U := by
    intro m x hx
    have h1 : ζ m x = 1 := hζone m x hx
    refine hζU m (subset_tsupport (ζ m) ?_)
    rw [Function.mem_support, h1]
    norm_num
  have hρ : ∀ m, ∃ ρ : ℝ, 0 < ρ ∧ Metric.thickening ρ (msExh U m) ⊆ V m := by
    intro m
    obtain ⟨ρ, hρ, hsub⟩ :=
      (msExh_isCompact U m).exists_cthickening_subset_open (hVopen m) (hKV m)
    exact ⟨ρ, hρ, (Metric.thickening_subset_cthickening ρ (msExh U m)).trans hsub⟩
  choose ρ hρpos hρsub using hρ
  have hUeq : ⋃ m, msExh U m = U := by
    refine Set.Subset.antisymm (Set.iUnion_subset (fun m => msExh_subset hUo m)) ?_
    intro x hx
    obtain ⟨m, hm⟩ := msExh_mem_interior hUo hx
    exact Set.mem_iUnion.mpr ⟨m, interior_subset hm⟩
  have hthick : ∀ (m : ℕ) {h' : ℝ}, |h'| < ρ m → ∀ x ∈ msExh U m,
      x + shiftVec i h' ∈ U := by
    intro m h' hh' x hx
    refine hVU m (hρsub m (Metric.mem_thickening_iff.mpr ⟨x, hx, ?_⟩))
    rw [dist_eq_norm, add_sub_cancel_left, shiftVec_norm]
    exact hh'
  -- ===== 3. `msExh U m` 上的 `L^p` 界 =====
  have hCms : ∀ (m : ℕ) (h' : ℝ), h' ≠ 0 → |h'| < 1 → |h'| < ρ m →
      eLpNorm (diffQuot i h' ũ) p (volume.restrict (msExh U m)) ≤ ENNReal.ofReal C := by
    intro m h' hh' hh1 hhρ
    have hsub : msExh U m ⊆ U ∩ {x | translate i h' x ∈ U} := fun x hx =>
      ⟨msExh_subset hUo m hx, hthick m hhρ x hx⟩
    have hME : MeasurableSet (msExh U m) := (msExh_isCompact U m).measurableSet
    have hae : ∀ᵐ x ∂(volume.restrict (msExh U m)), diffQuot i h' ũ x = diffQuot i h' u x := by
      have hmem : ∀ᵐ x ∂(volume.restrict (msExh U m)), x ∈ U :=
        (ae_restrict_mem hME).mono (fun x hx => msExh_subset hUo m hx)
      have hmem' : ∀ᵐ x ∂(volume.restrict (msExh U m)), x + shiftVec i h' ∈ U :=
        (ae_restrict_mem hME).mono (fun x hx => hthick m hhρ x hx)
      have h1 : ∀ᵐ x ∂(volume.restrict (msExh U m)), ũ x = u x := by
        filter_upwards [hmem, hũae.filter_mono (ae_mono Measure.restrict_le_self)]
          with x hxU hx
        rw [hx, Set.indicator_of_mem hxU]
      have h2 : ∀ᵐ x ∂(volume.restrict (msExh U m)),
          ũ (x + shiftVec i h') = u (x + shiftVec i h') := by
        filter_upwards [hmem', (diffQuot_ae_shift hũae (shiftVec i h')).filter_mono
          (ae_mono Measure.restrict_le_self)] with x hxU hx
        rw [hx, Set.indicator_of_mem hxU]
      filter_upwards [h1, h2] with x hx hxs
      simp only [diffQuot_def, hx, hxs]
    calc eLpNorm (diffQuot i h' ũ) p (volume.restrict (msExh U m))
        = eLpNorm (diffQuot i h' u) p (volume.restrict (msExh U m)) := eLpNorm_congr_ae hae
      _ ≤ eLpNorm (diffQuot i h' u) p
            (volume.restrict (U ∩ {x | translate i h' x ∈ U})) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
      _ ≤ ENNReal.ofReal C := hC h' hh' hh1
  -- ===== 4. 全局 `L^q` 界（`q = p` 或 `q = 2`）=====
  have hglob : ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ h' : ℝ, h' ≠ 0 → |h'| < δ →
      eLpNorm (diffQuot i h' (fun x => ζ m x * ũ x)) (if p = ⊤ then 2 else p) volume
        ≤ ENNReal.ofReal B := by
    intro m
    have hbase : ∃ B : ℝ, 0 ≤ B ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ h' : ℝ, h' ≠ 0 → |h'| < δ →
        eLpNorm (diffQuot i h' (fun x => ζ m x * U.indicator u x))
          (if p = ⊤ then 2 else p) volume ≤ ENNReal.ofReal B := by
      by_cases hptop : p = ⊤
      · subst hptop
        simpa using dqw_exists_global_diffQuot_bound_two hUo hu i hC
          (hζcd m) (hζc m) (hζU m) (hζ0 m) (hζ1 m)
      · have hp : p ≠ ⊤ := hptop
        have h1 := dqw_exists_global_diffQuot_bound (p := p) hUo hp1.le hu i hC
          (hζcd m) (hζc m) (hζU m) (hζ0 m) (hζ1 m)
        simpa only [if_neg hp] using h1
    obtain ⟨B, hB0, δ, hδ0, hB⟩ := hbase
    refine ⟨B, hB0, δ, hδ0, fun h' hh' hhδ => ?_⟩
    have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
        diffQuot i h' (fun x => ζ m x * ũ x) x
          = diffQuot i h' (fun x => ζ m x * U.indicator u x) x := by
      have h1 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
          ζ m x * ũ x = ζ m x * U.indicator u x := by
        filter_upwards [hũae] with x hx
        rw [hx]
      have h2 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
          ζ m (x + shiftVec i h') * ũ (x + shiftVec i h')
            = ζ m (x + shiftVec i h') * U.indicator u (x + shiftVec i h') := by
        filter_upwards [diffQuot_ae_shift hũae (shiftVec i h')] with x hx
        rw [hx]
      filter_upwards [h1, h2] with x hx hxs
      simp only [diffQuot_def, hx, hxs]
    rw [eLpNorm_congr_ae hae]
    exact hB h' hh' hhδ
  -- ===== 5. 逐 m 的几乎处处收敛 =====
  have hper : ∀ m, ∃ G : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
      ∀ᵐ x ∂(volume.restrict (msExh U m)),
        Tendsto (fun k => diffQuot i (h k) ũ x) atTop (nhds (G x)) := by
    intro m
    obtain ⟨B, hB0, δ, hδ0, hB⟩ := hglob m
    set η : ℝ := min (min δ (ρ m)) 1 with hηdef
    have hη0 : 0 < η := lt_min (lt_min hδ0 (hρpos m)) one_pos
    have hηδ : η ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hηρ : η ≤ ρ m := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨N, hN⟩ := hsmall_aux η hη0
    have hq1 : 1 < (if p = ⊤ then 2 else p) := by
      by_cases hptop : p = ⊤
      · simp [hptop]
      · simpa [if_neg hptop] using hp1
    have hqtop : (if p = ⊤ then 2 else p) ≠ ⊤ := by
      by_cases hptop : p = ⊤
      · simp [hptop]
      · simpa [if_neg hptop] using hptop
    have hζmeas : Measurable fun x => ζ m x * ũ x :=
      (hζcd m).continuous.measurable.mul hũmeas
    have hnorm : ∀ x, ‖ζ m x * ũ x‖ ≤ ‖ũ x‖ := by
      intro x
      rw [norm_mul]
      calc ‖ζ m x‖ * ‖ũ x‖ ≤ 1 * ‖ũ x‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [Real.norm_eq_abs, abs_of_nonneg (hζ0 m x)]
            exact hζ1 m x
        _ = ‖ũ x‖ := one_mul _
    have hsupp : tsupport (fun x => ζ m x * ũ x) ⊆ tsupport (ζ m) := by
      refine closure_minimal ?_ (isClosed_tsupport _)
      intro x hx
      refine subset_tsupport (ζ m) ?_
      have h1 : ζ m x * ũ x ≠ 0 := hx
      exact fun h0 => h1 (by rw [h0, zero_mul])
    have hwmem : MemLp (fun x => ζ m x * ũ x) (if p = ⊤ then 2 else p) volume := by
      by_cases hptop : p = ⊤
      · subst hptop
        simp only [if_pos rfl]
        exact dqw_memLp_two_of_memLp_top_of_tsupport_subset
          (MemLp.of_le hũmem hζmeas.aestronglyMeasurable
            (Filter.Eventually.of_forall hnorm))
          (hζc m).isCompact hsupp
      · simp only [if_neg hptop]
        exact MemLp.of_le hũmem hζmeas.aestronglyMeasurable
          (Filter.Eventually.of_forall hnorm)
    obtain ⟨G, _hGmem, _hGbound, hGconv⟩ :=
      dqw_global_ae_limit (i := i) (q := (if p = ⊤ then 2 else p)) hq1 hqtop
        (w := fun x => ζ m x * ũ x) hwmem hζmeas (B := B) hB0
        (h := fun k => h (k + N)) (fun k => hpos (k + N))
        (h0.comp (tendsto_add_atTop_nat N))
        (fun k => hB _ (hne _) (lt_of_lt_of_le (hN k) hηδ))
    refine ⟨G, ?_⟩
    have hconv' : ∀ᵐ x ∂(volume.restrict (msExh U m)),
        Tendsto (fun k => diffQuot i (h (k + N)) (fun x => ζ m x * ũ x) x) atTop (nhds (G x)) :=
      hGconv.filter_mono (ae_mono Measure.restrict_le_self)
    have hmem : ∀ᵐ x ∂(volume.restrict (msExh U m)), x ∈ msExh U m :=
      ae_restrict_mem (msExh_isCompact U m).measurableSet
    filter_upwards [hconv', hmem] with x hx hxmem
    have hident : ∀ k, diffQuot i (h (k + N)) (fun x => ζ m x * ũ x) x
        = diffQuot i (h (k + N)) ũ x := by
      intro k
      have hxV : x ∈ V m := hKV m hxmem
      have hxV' : x + shiftVec i (h (k + N)) ∈ V m := by
        refine hρsub m (Metric.mem_thickening_iff.mpr ⟨x, hxmem, ?_⟩)
        rw [dist_eq_norm, add_sub_cancel_left, shiftVec_norm]
        exact lt_of_lt_of_le (hN k) hηρ
      simp only [diffQuot_def, hζone m x hxV, hζone m (x + shiftVec i (h (k + N))) hxV',
        one_mul]
    rw [show (fun k => diffQuot i (h (k + N)) (fun x => ζ m x * ũ x) x)
        = (fun k => diffQuot i (h (k + N)) ũ x) from funext hident] at hx
    exact (tendsto_add_atTop_iff_nat N).mp hx
  -- ===== 6. 粘合与 `g` =====
  have hexlim : ∀ᵐ x ∂(volume.restrict U),
      ∃ l : ℝ, Tendsto (fun k => diffQuot i (h k) ũ x) atTop (nhds l) := by
    have hcauchy : ∀ᵐ x ∂(volume.restrict U), DqwCauchy (fun k => diffQuot i (h k) ũ x) := by
      rw [← hUeq]
      refine dqw_ae_of_ae_restrict_iUnion (fun m => (msExh_isCompact U m).measurableSet)
        (measurableSet_cauchy_atTop (fun k => measurable_diffQuot_of_measurable hũmeas i (h k)))
        (fun m => ?_)
      obtain ⟨G, hG⟩ := hper m
      filter_upwards [hG] with x hx
      exact cauchy_form_of_tendsto hx
    filter_upwards [hcauchy] with x hx
    exact exists_tendsto_of_cauchy_atTop hx
  obtain ⟨g, hgstrong, hgconv⟩ :=
    exists_stronglyMeasurable_limit_of_tendsto_ae
      (μ := (volume.restrict U)) (f := fun k x => diffQuot i (h k) ũ x)
      (fun k => (measurable_diffQuot_of_measurable hũmeas i (h k)).aestronglyMeasurable) hexlim
  have hgmeas : Measurable g := hgstrong.measurable
  -- ===== 7. `‖g‖_{L^p(msExh U m)} ≤ C` =====
  have hbound_m : ∀ m, eLpNorm g p (volume.restrict (msExh U m)) ≤ ENNReal.ofReal C := by
    intro m
    obtain ⟨N, hN⟩ := hsmall_aux (min (ρ m) 1) (lt_min (hρpos m) one_pos)
    have hconvG : ∀ᵐ x ∂(volume.restrict (msExh U m)),
        Tendsto (fun k => diffQuot i (h (k + N)) ũ x) atTop (nhds (g x)) := by
      have h2 : ∀ᵐ x ∂(volume.restrict (msExh U m)),
          Tendsto (fun k => diffQuot i (h k) ũ x) atTop (nhds (g x)) :=
        hgconv.filter_mono
          (ae_mono (Measure.restrict_mono (msExh_subset hUo m) le_rfl))
      filter_upwards [h2] with x hx
      exact (tendsto_add_atTop_iff_nat N).mpr hx
    have hg' : AEStronglyMeasurable g (volume.restrict (msExh U m)) :=
      hgmeas.aestronglyMeasurable
    refine dqw_eLpNorm_ae_limit_le
      (f := fun k => fun x => diffQuot i (h (k + N)) ũ x) (g := g)
      (μ := volume.restrict (msExh U m)) ?_ ?_ hg' hconvG
    · intro k
      exact (measurable_diffQuot_of_measurable hũmeas i (h (k + N))).aestronglyMeasurable
    · intro k
      exact hCms m (h (k + N)) (hne _)
        (lt_of_lt_of_le (hN k) (min_le_right _ _))
        (lt_of_lt_of_le (hN k) (min_le_left _ _))
  -- ===== 8. 拼接 =====
  have hgbound : eLpNorm g p (volume.restrict U) ≤ ENNReal.ofReal C := by
    by_cases hptop : p = ⊤
    · subst hptop
      refine dqw_eLpNorm_top_le_of_iUnion_restrict hgmeas
        (fun m => (msExh_isCompact U m).measurableSet) hUeq (fun m => ?_)
      exact dqw_ae_norm_le_of_eLpNorm_top_le hC0 (hbound_m m)
    · exact dqw_eLpNorm_le_of_iUnion_restrict hp1 hptop hgmeas
        (fun m => (msExh_isCompact U m).measurableSet) (msExh_mono U) hUeq hC0 hbound_m
  -- ===== 9. 配对 =====
  have hfinal : ∀ φ, TestFunction U φ →
      ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = -∫ x, g x * φ x := by
    intro φ hφ
    have hφuniv : TestFunction Set.univ φ :=
      ⟨hφ.contDiff, hφ.hasCompactSupport, Set.subset_univ _⟩
    have hφloc : LocallyIntegrable φ volume := hφ.contDiff.continuous.locallyIntegrable
    have hφmeas : Measurable φ := hφ.contDiff.continuous.measurable
    have hũloc : LocallyIntegrable ũ volume := hũmem.locallyIntegrable hp1.le
    obtain ⟨m, hm⟩ := msExh_absorb hUo hφ.hasCompactSupport.isCompact hφ.tsupport_subset
    have hME : MeasurableSet (msExh U m) := (msExh_isCompact U m).measurableSet
    obtain ⟨M, hM⟩ := HasCompactSupport.exists_bound_of_continuous hφ.hasCompactSupport
      hφ.contDiff.continuous
    obtain ⟨B, hB0, δ, hδ0, hB⟩ := hglob m
    set η : ℝ := min (min δ (ρ m)) 1 with hηdef
    have hη0 : 0 < η := lt_min (lt_min hδ0 (hρpos m)) one_pos
    have hηδ : η ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hηρ : η ≤ ρ m := (min_le_left _ _).trans (min_le_right _ _)
    have hη1 : η ≤ 1 := min_le_right _ _
    obtain ⟨N, hN⟩ := hsmall_aux η hη0
    have hq1 : 1 < (if p = ⊤ then 2 else p) := by
      by_cases hptop : p = ⊤
      · simp [hptop]
      · simpa [if_neg hptop] using hp1
    have hqtop : (if p = ⊤ then 2 else p) ≠ ⊤ := by
      by_cases hptop : p = ⊤
      · simp [hptop]
      · simpa [if_neg hptop] using hptop
    have hconvG : ∀ᵐ x ∂(volume.restrict (msExh U m)),
        Tendsto (fun k => diffQuot i (h (k + N)) ũ x) atTop (nhds (g x)) := by
      have h2 : ∀ᵐ x ∂(volume.restrict (msExh U m)),
          Tendsto (fun k => diffQuot i (h k) ũ x) atTop (nhds (g x)) :=
        hgconv.filter_mono
          (ae_mono (Measure.restrict_mono (msExh_subset hUo m) le_rfl))
      filter_upwards [h2] with x hx
      exact (tendsto_add_atTop_iff_nat N).mpr hx
    have h0' : Tendsto (fun k : ℕ => h (k + N)) atTop (nhds 0) :=
      h0.comp (tendsto_add_atTop_nat N)
    have hne' : ∀ k : ℕ, h (k + N) ≠ 0 := fun k => hne _
    have hlt1' : ∀ k : ℕ, |h (k + N)| < 1 := fun k =>
      lt_of_lt_of_le (hN k) hη1
    have hltρ' : ∀ k : ℕ, |h (k + N)| < ρ m := fun k =>
      lt_of_lt_of_le (hN k) hηρ
    -- 差商的 `L^q` 界（在 `msExh U m` 上）
    have hidentq : ∀ k : ℕ, ∀ x ∈ msExh U m,
        diffQuot i (h (k + N)) (fun x => ζ m x * ũ x) x = diffQuot i (h (k + N)) ũ x := by
      intro k x hxmem
      have hxV : x ∈ V m := hKV m hxmem
      have hxV' : x + shiftVec i (h (k + N)) ∈ V m := by
        refine hρsub m (Metric.mem_thickening_iff.mpr ⟨x, hxmem, ?_⟩)
        rw [dist_eq_norm, add_sub_cancel_left, shiftVec_norm]
        exact hltρ' k
      simp only [diffQuot_def, hζone m x hxV, hζone m (x + shiftVec i (h (k + N))) hxV',
        one_mul]
    have hquot : ∀ k : ℕ, eLpNorm (diffQuot i (h (k + N)) ũ) (if p = ⊤ then 2 else p)
        (volume.restrict (msExh U m)) ≤ ENNReal.ofReal B := by
      intro k
      have h1 : eLpNorm (diffQuot i (h (k + N)) (fun x => ζ m x * ũ x))
          (if p = ⊤ then 2 else p) (volume.restrict (msExh U m)) ≤ ENNReal.ofReal B :=
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (hB _ (hne' k) (lt_of_lt_of_le (hN k) hηδ))
      have h2 : eLpNorm (diffQuot i (h (k + N)) (fun x => ζ m x * ũ x))
            (if p = ⊤ then 2 else p) (volume.restrict (msExh U m))
          = eLpNorm (diffQuot i (h (k + N)) ũ) (if p = ⊤ then 2 else p)
            (volume.restrict (msExh U m)) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem (msExh_isCompact U m).measurableSet] with x hxmem
        exact hidentq k x hxmem
      rwa [h2] at h1
    have hgq : eLpNorm g (if p = ⊤ then 2 else p) (volume.restrict (msExh U m))
        ≤ ENNReal.ofReal B := by
      refine dqw_eLpNorm_ae_limit_le
        (f := fun k => fun x => diffQuot i (h (k + N)) ũ x) (g := g)
        (μ := volume.restrict (msExh U m)) (p := (if p = ⊤ then 2 else p)) ?_ ?_ ?_ hconvG
      · exact fun k => (measurable_diffQuot_of_measurable hũmeas i (h (k + N))).aestronglyMeasurable
      · exact hquot
      · exact hgmeas.aestronglyMeasurable
    -- 左端
    have hΦ : Tendsto (fun k : ℕ => ∫ x, ũ x * diffQuot i (-(h (k + N))) φ x) atTop
        (nhds (∫ x, ũ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
      have hmain := tendsto_integral_mul_diffQuot (u := ũ) hũloc hφ.contDiff
        hφ.hasCompactSupport i
      refine hmain.comp ?_
      refine tendsto_inf.mpr ⟨?_, ?_⟩
      · rw [tendsto_nhdsWithin_iff]
        exact ⟨by simpa using h0'.neg,
          Filter.Eventually.of_forall (fun k => by simpa using hne' k)⟩
      · rw [tendsto_principal]
        exact Filter.Eventually.of_forall (fun k => by
          rw [Set.mem_setOf_eq, abs_neg]; exact hlt1' k)
    -- 右端
    have hR : Tendsto (fun k : ℕ => ∫ x, diffQuot i (h (k + N)) ũ x * φ x
        ∂(volume.restrict (msExh U m))) atTop
        (nhds (∫ x, g x * φ x ∂(volume.restrict (msExh U m)))) := by
      refine dqw_tendsto_integral_mul_of_ae (f := fun k => fun x => diffQuot i (h (k + N)) ũ x)
        (g := g) (χ := φ) (p := (if p = ⊤ then 2 else p)) (B := B) (L := M)
        hq1 hqtop hB0 ?_ ?_ hquot hgmeas hgq
        hφmeas (fun x => hM x) hconvG
      · have hμ : (volume.restrict (msExh U m)) Set.univ ≠ ⊤ := by
          rw [Measure.restrict_apply MeasurableSet.univ]
          simpa using (msExh_isCompact U m).measure_lt_top.ne
        exact hμ
      · intro k
        exact measurable_diffQuot_of_measurable hũmeas i (h (k + N))
    -- 把限制测度上的积分换成整体积分
    have hsuppφ : ∀ (F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ),
        Function.support (fun x => F x * φ x) ⊆ msExh U m := by
      intro F x hx
      refine hm (subset_tsupport φ ?_)
      rw [Function.mem_support]
      intro h0
      exact hx (by show F x * φ x = 0; rw [h0, mul_zero])
    have hR' : Tendsto (fun k : ℕ => ∫ x, diffQuot i (h (k + N)) ũ x * φ x) atTop
        (nhds (∫ x, g x * φ x)) := by
      have h1 : ∀ k : ℕ, ∫ x, diffQuot i (h (k + N)) ũ x * φ x
            ∂(volume.restrict (msExh U m)) = ∫ x, diffQuot i (h (k + N)) ũ x * φ x :=
        fun k => dqw_integral_eq_of_support_subset hME (hsuppφ _)
      have h2 : ∫ x, g x * φ x ∂(volume.restrict (msExh U m)) = ∫ x, g x * φ x :=
        dqw_integral_eq_of_support_subset hME (hsuppφ g)
      rw [show (fun k : ℕ => ∫ x, diffQuot i (h (k + N)) ũ x * φ x
            ∂(volume.restrict (msExh U m))) = fun k => ∫ x, diffQuot i (h (k + N)) ũ x * φ x
          from funext h1, h2] at hR
      exact hR
    -- 分部积分
    have hPP : ∀ k : ℕ, ∫ x, ũ x * diffQuot i (-(h (k + N))) φ x
        = -∫ x, diffQuot i (h (k + N)) ũ x * φ x := by
      intro k
      have hh : (-(h (k + N))) ≠ 0 := neg_ne_zero.mpr (hne' k)
      have h1 := integral_diffQuot_mul hũloc hφloc i hh φ hφuniv
      have hback : diffQuotBack i (-(h (k + N))) ũ = diffQuot i (h (k + N)) ũ := by
        funext x
        rw [diffQuotBack_eq_diffQuot_neg, neg_neg]
      rw [hback] at h1
      exact h1
    have hlim1 : Tendsto (fun k : ℕ => ∫ x, ũ x * diffQuot i (-(h (k + N))) φ x) atTop
        (nhds (-∫ x, g x * φ x)) := by
      have h2 : (fun k : ℕ => -∫ x, diffQuot i (h (k + N)) ũ x * φ x)
          = fun k => ∫ x, ũ x * diffQuot i (-(h (k + N))) φ x := by
        funext k
        exact (hPP k).symm
      rw [← h2]
      exact hR'.neg
    have hkey : ∫ x, ũ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = -∫ x, g x * φ x :=
      tendsto_nhds_unique hΦ hlim1
    -- 把 `ũ` 换回 `u`
    have hzero : ∀ x ∉ U, (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := fun x hx =>
      dqw_fderiv_eq_zero_of_notMem_tsupport hφ.contDiff
        (fun hc => hx (hφ.tsupport_subset hc)) i
    have hstep1 : ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        = ∫ x, (U.indicator u) x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      show u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        = U.indicator u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hzero x hx, mul_zero, mul_zero]
    have hstep2 : ∫ x, (U.indicator u) x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        = ∫ x, ũ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
      refine integral_congr_ae ?_
      filter_upwards [hũae] with x hx
      show U.indicator u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        = ũ x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      rw [hx]
    rw [hstep1, hstep2, hkey]
  exact ⟨g, memLp_iff.mpr (lt_of_le_of_lt hgbound ENNReal.ofReal_lt_top), hgbound, hfinal⟩

/-- **主装配**（`0 ≤ C` 的一般 `n` 形式）：由 `n = m + 1` 归约到
`dqw_memW1p_aux_succ`；`n = 0` 时 `Fin 0` 为空，命题空洞成立。 -/
theorem dqw_memW1p_of_diffQuot_bounded_aux {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {p : ℝ≥0∞} (hp1 : 1 < p) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p (volume.restrict U)) (i : Fin n) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ h : ℝ, h ≠ 0 → |h| < 1 →
      eLpNorm (diffQuot i h u) p (volume.restrict (U ∩ {x | translate i h x ∈ U})) ≤
        ENNReal.ofReal C) :
    ∃ g, MemLp g p (volume.restrict U) ∧
      eLpNorm g p (volume.restrict U) ≤ ENNReal.ofReal C ∧
        ∀ φ, TestFunction U φ →
          ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = -∫ x, g x * φ x := by
  cases n with
  | zero => exact i.elim0
  | succ m => exact dqw_memW1p_aux_succ (d := m) hUo hp1 hu i hC0 hC

/-- **Evans 5.8.2 定理 (ii)**（`theorem:ch05-差商弱导数` 的修正陈述，`1 < p ≤ ∞` 完整版）。

`U` 开、`u ∈ Lᵖ(U)`，且对所有 `0 < |h| < 1`，
`‖D^h_i u‖_{Lᵖ(U ∩ (U - h eᵢ))} ≤ C`。则存在 `g ∈ Lᵖ(U)`，`‖g‖_{Lᵖ(U)} ≤ C`，
使对一切 `φ ∈ C_c^∞(U)`，`∫ u ∂ᵢφ = -∫ g φ`（即 `g` 是 `u` 沿 `eᵢ` 的弱导数）。

`C < 0` 时 `ofReal C = 0`，此时 `hC` 强迫 `D^h u =ᵐ 0`，结论以 `C = 0` 成立即可，
故直接归约到 `0 ≤ C` 的 `dqw_memW1p_of_diffQuot_bounded_aux`。 -/
theorem dqw_memW1p_of_diffQuot_bounded {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp1 : 1 < p) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p (volume.restrict U)) (i : Fin n) {C : ℝ}
    (hC : ∀ h : ℝ, h ≠ 0 → |h| < 1 →
      eLpNorm (diffQuot i h u) p (volume.restrict (U ∩ {x | translate i h x ∈ U})) ≤
        ENNReal.ofReal C) :
    ∃ g, MemLp g p (volume.restrict U) ∧
      eLpNorm g p (volume.restrict U) ≤ ENNReal.ofReal C ∧
        ∀ φ, TestFunction U φ →
          ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = -∫ x, g x * φ x := by
  by_cases hC0 : 0 ≤ C
  · exact dqw_memW1p_of_diffQuot_bounded_aux hUo hp1 hu i hC0 hC
  · push_neg at hC0
    have hzero : ENNReal.ofReal C = 0 := ENNReal.ofReal_of_nonpos hC0.le
    have hC' : ∀ h : ℝ, h ≠ 0 → |h| < 1 →
        eLpNorm (diffQuot i h u) p (volume.restrict (U ∩ {x | translate i h x ∈ U})) ≤
          ENNReal.ofReal (0 : ℝ) := by
      intro h hh hh1
      have h1 := hC h hh hh1
      rw [hzero] at h1
      simpa using h1
    obtain ⟨g, hmem, hbound, hid⟩ :=
      dqw_memW1p_of_diffQuot_bounded_aux hUo hp1 hu i le_rfl hC'
    refine ⟨g, hmem, ?_, hid⟩
    rw [hzero]
    simpa using hbound

end LeanProject.PDE
