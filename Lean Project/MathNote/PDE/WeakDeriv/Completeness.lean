import Mathlib
import MathNote.PDE.WeakDeriv.Uniqueness
import MathNote.PDE.WeakDeriv.Sobolev

/-!
# `W^{k,p}` 的完备性（M5）

对应 LaTeX：`Chapter-05/section-03.tex` 中 Step 6/7 隐含使用的
「`W^{k,p}` 是 Banach 空间」。

## 路线

1. `tendsto_integral_mul_of_dominated`：带控制函数的积分极限
   （`Lᵖ` 收敛 / a.e. 收敛下，与有界试验函数的积分可交换极限）。
2. `HasWeakDeriv.of_tendsto`：弱导数在极限下封闭。
3. 由 `Lᵖ` 完备性得 `W^{k,p}` 完备性。
-/

open Filter MeasureTheory
open scoped Topology ENNReal Convolution

namespace LeanProject.PDE

variable {n : ℕ}

/-- **带控制的积分极限**：若 `F m` 被可积函数 `U` 控制、逐点收敛到 `f`，
且 `φ` 有界，则 `∫ F m · φ → ∫ f · φ`。 -/
theorem tendsto_integral_mul_of_dominated
    {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hF_meas : ∀ m, AEStronglyMeasurable (F m) volume)
    (hφ_cont : Continuous φ) (hφ_bound : ∀ x, ‖φ x‖ ≤ C)
    (hU : Integrable U) (hU_nonneg : ∀ᵐ x ∂volume, 0 ≤ U x)
    (hF_dom : ∀ m, ∀ᵐ x ∂volume, ‖F m x‖ ≤ U x)
    (hF_lim : ∀ᵐ x ∂volume, Tendsto (fun m => F m x) atTop (𝓝 (f x))) :
    Tendsto (fun m => ∫ x, F m x * φ x) atTop (𝓝 (∫ x, f x * φ x)) := by
  have hbound_int : Integrable fun x => U x * C := hU.mul_const C
  have hmeas : ∀ m, AEStronglyMeasurable (fun x => F m x * φ x) volume :=
    fun m => (hF_meas m).mul hφ_cont.aestronglyMeasurable
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun x => U x * C) hmeas (by simpa using hbound_int) ?_ ?_
  · intro m
    filter_upwards [hF_dom m, hU_nonneg] with x hx hUx
    rw [norm_mul]
    exact mul_le_mul hx (hφ_bound x) (norm_nonneg _) hUx
  · filter_upwards [hF_lim] with x hx
    exact hx.mul tendsto_const_nhds

/-- **弱导数在极限下封闭**：若 `u m` 的弱导数 `g m` 逐点收敛，
且被可积函数控制，则极限函数的弱导数是 `g` 的极限。

这是 `W^{k,p}` 完备性论证的核心（`Lᵖ` Cauchy 列 ⟹ 极限仍弱可微）。 -/
theorem HasWeakDeriv.of_tendsto {u g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {uLim gLim : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : ∀ m, HasWeakDeriv (u m) (g m) i)
    (hu_meas : ∀ m, AEStronglyMeasurable (u m) volume)
    (hg_meas : ∀ m, AEStronglyMeasurable (g m) volume)
    (hu : ∀ᵐ x ∂volume, Tendsto (fun m => u m x) atTop (𝓝 (uLim x)))
    (hg : ∀ᵐ x ∂volume, Tendsto (fun m => g m x) atTop (𝓝 (gLim x)))
    {U G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Integrable U) (hU_nonneg : ∀ᵐ x ∂volume, 0 ≤ U x)
    (hu_dom : ∀ m, ∀ᵐ x ∂volume, ‖u m x‖ ≤ U x)
    (hG : Integrable G) (hG_nonneg : ∀ᵐ x ∂volume, 0 ≤ G x)
    (hg_dom : ∀ m, ∀ᵐ x ∂volume, ‖g m x‖ ≤ G x)
    (huLim : Integrable uLim) (hgLim : Integrable gLim) :
    HasWeakDeriv uLim gLim i := by
  refine ⟨huLim.locallyIntegrable, hgLim.locallyIntegrable, ?_⟩
  intro φ hφ hc
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous
    (hasCompactSupport_fderiv_apply hc _) (continuous_fderiv_apply hφ _)
  obtain ⟨D, hD⟩ := HasCompactSupport.exists_bound_of_continuous hc hφ.continuous
  have hL := tendsto_integral_mul_of_dominated (U := U) (C := C)
    hu_meas (continuous_fderiv_apply hφ _) hC hU hU_nonneg hu_dom hu
  have hR := tendsto_integral_mul_of_dominated (U := G) (C := D)
    hg_meas hφ.continuous hD hG hG_nonneg hg_dom hg
  have hR' : Tendsto (fun m => -(∫ x, g m x * φ x)) atTop
      (𝓝 (-(∫ x, gLim x * φ x))) := hR.neg
  have hEq : (fun m => -(∫ x, g m x * φ x))
      = fun m => ∫ x, u m x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    funext m
    have := (h m).integral_eq_neg hφ hc
    linarith [this]
  rw [hEq] at hR'
  exact tendsto_nhds_unique hL hR'


/-- **Hölder 积分界**：`‖∫ f·φ‖ ≤ ‖f‖_{Lᵖ} · ‖φ‖_{Lq}`（实指数形式）。

这是「`Lᵖ` 收敛 ⟹ 积分收敛」的核心工具。 -/
theorem norm_integral_mul_le {p q : ℝ} (hpq : p.HolderConjugate q)
    {f φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume)
    (hφ : MemLp φ (ENNReal.ofReal q) volume) :
    ‖∫ x, f x * φ x‖
      ≤ (∫ x, ‖f x‖ ^ p) ^ (1 / p) * (∫ x, ‖φ x‖ ^ q) ^ (1 / q) := by
  have h1 : ‖∫ x, f x * φ x‖ ≤ ∫ x, ‖f x * φ x‖ := norm_integral_le_integral_norm _
  have h2 : ∫ x, ‖f x * φ x‖ = ∫ x, ‖f x‖ * ‖φ x‖ := by
    apply integral_congr_ae
    filter_upwards with x
    rw [norm_mul]
  rw [h2] at h1
  have h3 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) hpq
    (f := fun x => ‖f x‖) (g := fun x => ‖φ x‖)
    (by filter_upwards with x; exact norm_nonneg _)
    (by filter_upwards with x; exact norm_nonneg _)
    hf.norm hφ.norm
  linarith


/-- **`Lᵖ` 收敛蕴含积分收敛**：若 `F m → f` 在 `Lᵖ` 中且 `φ ∈ Lq`，
则 `∫ F m · φ → ∫ f · φ`（Hölder + 夹逼）。 -/
theorem tendsto_integral_mul_of_lp {p q : ℝ} (hpq : p.HolderConjugate q)
    {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ m, MemLp (F m) (ENNReal.ofReal p) volume)
    (hf : MemLp f (ENNReal.ofReal p) volume)
    (hφ : MemLp φ (ENNReal.ofReal q) volume)
    (hint : ∀ m, Integrable fun x => F m x * φ x)
    (hint_f : Integrable fun x => f x * φ x)
    (hconv : Tendsto (fun m => (∫ x, ‖F m x - f x‖ ^ p) ^ (1 / p)) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, F m x * φ x) atTop (𝓝 (∫ x, f x * φ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hC : ∀ m, ‖(∫ x, F m x * φ x) - ∫ x, f x * φ x‖
      ≤ (∫ x, ‖F m x - f x‖ ^ p) ^ (1 / p) * (∫ x, ‖φ x‖ ^ q) ^ (1 / q) := by
    intro m
    have hsub : (∫ x, F m x * φ x) - ∫ x, f x * φ x
        = ∫ x, (F m x - f x) * φ x := by
      rw [← integral_sub (hint m) hint_f]
      apply integral_congr_ae
      filter_upwards with x
      ring
    rw [hsub]
    exact norm_integral_mul_le hpq ((hF m).sub hf) hφ
  have hsq : Tendsto (fun m => (∫ x, ‖F m x - f x‖ ^ p) ^ (1 / p)
      * (∫ x, ‖φ x‖ ^ q) ^ (1 / q)) atTop (𝓝 0) := by
    have := hconv.mul_const ((∫ x, ‖φ x‖ ^ q) ^ (1 / q))
    simpa using this
  refine squeeze_zero (fun m => ?_) (fun m => ?_) hsq
  · positivity
  · exact hC m


/-- **弱导数在 `L¹` 极限下封闭**（`p = 1` 情形）。

若 `u m → uLim`、`g m → gLim` 在 `L¹` 中，且每个 `g m` 是 `u m` 的弱导数，
则 `gLim` 是 `uLim` 的弱导数。这是 `W^{k,1}` 完备性的核心。 -/
theorem HasWeakDeriv.of_tendsto_l1 {u g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {uLim gLim : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : ∀ m, HasWeakDeriv (u m) (g m) i)
    (hu_int : ∀ m, Integrable (u m)) (huLim_int : Integrable uLim)
    (hg_int : ∀ m, Integrable (g m)) (hgLim_int : Integrable gLim)
    (hu : Tendsto (fun m => ∫ x, ‖u m x - uLim x‖) atTop (𝓝 0))
    (hg : Tendsto (fun m => ∫ x, ‖g m x - gLim x‖) atTop (𝓝 0)) :
    HasWeakDeriv uLim gLim i := by
  have key : ∀ (w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
      (wLim : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ m, Integrable (w m)) → Integrable wLim →
      Tendsto (fun m => ∫ x, ‖w m x - wLim x‖) atTop (𝓝 0) →
      ∀ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ),
      AEStronglyMeasurable χ volume → (∀ x, ‖χ x‖ ≤ C) →
      Tendsto (fun m => ∫ x, w m x * χ x) atTop (𝓝 (∫ x, wLim x * χ x)) := by
    intro w wLim hw hwLim hconv χ C hχ_meas hχ_bound
    have hwm : ∀ m, Integrable fun x => w m x * χ x :=
      fun m => (hw m).mul_bdd hχ_meas (by filter_upwards with x; exact hχ_bound x)
    have hwLm : Integrable fun x => wLim x * χ x :=
      hwLim.mul_bdd hχ_meas (by filter_upwards with x; exact hχ_bound x)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ m, ‖(∫ x, w m x * χ x) - ∫ x, wLim x * χ x‖
        ≤ C * ∫ x, ‖w m x - wLim x‖ := by
      intro m
      have hsub : (∫ x, w m x * χ x) - ∫ x, wLim x * χ x
          = ∫ x, (w m x - wLim x) * χ x := by
        rw [← integral_sub (hwm m) hwLm]
        apply integral_congr_ae
        filter_upwards with x
        ring
      rw [hsub]
      have h1 : Integrable fun x => ‖w m x - wLim x‖ * C :=
        ((hw m).sub hwLim).norm.mul_const C
      calc ‖∫ x, (w m x - wLim x) * χ x‖
          ≤ ∫ x, ‖(w m x - wLim x) * χ x‖ := norm_integral_le_integral_norm _
        _ = ∫ x, ‖w m x - wLim x‖ * ‖χ x‖ := by
            congr 1; ext x; rw [norm_mul]
        _ ≤ ∫ x, ‖w m x - wLim x‖ * C :=
            integral_mono_of_nonneg (by filter_upwards with x; positivity) h1
              (by filter_upwards with x
                  exact mul_le_mul_of_nonneg_left (hχ_bound x) (norm_nonneg _))
        _ = C * ∫ x, ‖w m x - wLim x‖ := by
            rw [integral_mul_const, mul_comm]
    have hsq : Tendsto (fun m => C * ∫ x, ‖w m x - wLim x‖) atTop (𝓝 0) := by
      have := hconv.const_mul C
      simpa using this
    exact squeeze_zero (fun m => by positivity) (fun m => hb m) hsq
  refine ⟨huLim_int.locallyIntegrable, hgLim_int.locallyIntegrable, ?_⟩
  intro ψ hψ hc
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous
    (hasCompactSupport_fderiv_apply hc (EuclideanSpace.single i 1))
    (continuous_fderiv_apply hψ (EuclideanSpace.single i 1))
  obtain ⟨D, hD⟩ := HasCompactSupport.exists_bound_of_continuous hc hψ.continuous
  have hu_c := key u uLim hu_int huLim_int hu
    (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) C
    (continuous_fderiv_apply hψ _).aestronglyMeasurable hC
  have hg_c := key g gLim hg_int hgLim_int hg ψ D hψ.continuous.aestronglyMeasurable hD
  have hR : Tendsto (fun m => -(∫ x, g m x * ψ x)) atTop (𝓝 (-(∫ x, gLim x * ψ x))) :=
    hg_c.neg
  have hEq : (fun m => -(∫ x, g m x * ψ x))
      = fun m => ∫ x, u m x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) := by
    funext m
    have := (h m).integral_eq_neg hψ hc
    linarith [this]
  rw [hEq] at hR
  exact tendsto_nhds_unique hu_c hR


/-- **`W^{1,1}(Ω)` 在 `L¹` 极限下封闭**：一阶 Sobolev 函数的 `L¹` 极限仍属于 `W^{1,1}`。

这是 `W^{1,1}` 完备性的一半（另一半是从 Cauchy 列到收敛子列）。 -/
theorem MemWkpOn.one_of_tendsto_l1 {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {uLim : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℕ → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {gLim : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ∀ m i, HasWeakDeriv (u m) (g m i) i)
    (hu_int : ∀ m, Integrable (u m)) (huLim_int : Integrable uLim)
    (hg_int : ∀ m i, Integrable (g m i)) (hgLim_int : ∀ i, Integrable (gLim i))
    (hu : Tendsto (fun m => ∫ x, ‖u m x - uLim x‖) atTop (𝓝 0))
    (hg : ∀ i, Tendsto (fun m => ∫ x, ‖g m i x - gLim i x‖) atTop (𝓝 0)) :
    MemWkpOn 1 1 Ω uLim := by
  have hmem : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ), Integrable w →
      MemLp w 1 (volume.restrict Ω) := by
    intro w hw
    exact (memLp_one_iff_integrable.mpr hw).restrict Ω
  intro is his
  rcases is with _ | ⟨i, is'⟩
  · exact ⟨uLim, rfl, hmem uLim huLim_int⟩
  · cases is' with
    | nil =>
        exact ⟨gLim i, ⟨uLim, rfl, HasWeakDeriv.of_tendsto_l1 (fun m => hd m i) hu_int huLim_int
            (fun m => hg_int m i) (hgLim_int i) hu (hg i)⟩,
          hmem (gLim i) (hgLim_int i)⟩
    | cons j js =>
        simp only [List.length_cons] at his
        omega


/-- **紧支撑有界函数属于任意 `Lᵩ`**。

`MemLp.of_bound` 要求 `IsFiniteMeasure`（全空间体积无限，不满足），
这里用紧支撑集的有限测度构造指示函数作支配。 -/
theorem memLp_of_bounded_of_hasCompactSupport {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : ℝ} {q : ℝ≥0∞}
    (hC : 0 ≤ C) (hχ : AEStronglyMeasurable χ volume) (hb : ∀ x, ‖χ x‖ ≤ C)
    (hc : HasCompactSupport χ) : MemLp χ q volume := by
  have hfin : volume (tsupport χ) ≠ ∞ := (hc.isCompact.measure_lt_top).ne
  have hnull : NullMeasurableSet (tsupport χ) volume :=
    hc.isCompact.isClosed.measurableSet.nullMeasurableSet
  have hg : MemLp (fun x => C * (tsupport χ).indicator (fun _ => (1 : ℝ)) x) q volume :=
    (memLp_indicator_const (μ := volume) q hnull (1 : ℝ) (Or.inr hfin)).const_mul C
  refine MemLp.of_le hg hχ ?_
  filter_upwards with x
  by_cases hx : x ∈ tsupport χ
  · rw [Set.indicator_of_mem hx, mul_one, Real.norm_of_nonneg hC]
    exact hb x
  · have h0 : χ x = 0 := by
      by_contra h
      exact hx (subset_tsupport χ (Function.mem_support.mpr h))
    simp [Set.indicator_of_notMem hx, h0]


/-- **弱导数在 `Lᵖ` 极限下封闭**（`1 < p < ∞`）。

用 Hölder 界把「`Lᵖ` 收敛」转成「积分收敛」，再让弱导数等式过极限。 -/
theorem HasWeakDeriv.of_tendsto_lp {p q : ℝ} (hpq : p.HolderConjugate q)
    {u g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {uLim gLim : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : ∀ m, HasWeakDeriv (u m) (g m) i)
    (hu_int : ∀ m, Integrable (u m)) (huLim_int : Integrable uLim)
    (hg_int : ∀ m, Integrable (g m)) (hgLim_int : Integrable gLim)
    (hu_mem : ∀ m, MemLp (u m) (ENNReal.ofReal p))
    (huLim_mem : MemLp uLim (ENNReal.ofReal p))
    (hg_mem : ∀ m, MemLp (g m) (ENNReal.ofReal p))
    (hgLim_mem : MemLp gLim (ENNReal.ofReal p))
    (hu : Tendsto (fun m => (∫ x, ‖u m x - uLim x‖ ^ p) ^ (1 / p)) atTop (𝓝 0))
    (hg : Tendsto (fun m => (∫ x, ‖g m x - gLim x‖ ^ p) ^ (1 / p)) atTop (𝓝 0)) :
    HasWeakDeriv uLim gLim i := by
  have key : ∀ (w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
      (wLim : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ m, Integrable (w m)) → Integrable wLim →
      (∀ m, MemLp (w m) (ENNReal.ofReal p)) → MemLp wLim (ENNReal.ofReal p) →
      Tendsto (fun m => (∫ x, ‖w m x - wLim x‖ ^ p) ^ (1 / p)) atTop (𝓝 0) →
      ∀ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ),
      AEStronglyMeasurable χ volume → (∀ x, ‖χ x‖ ≤ C) →
      HasCompactSupport χ →
      Tendsto (fun m => ∫ x, w m x * χ x) atTop (𝓝 (∫ x, wLim x * χ x)) := by
    intro w wLim hw hwLim hwm hwLm hconv χ C hχ_meas hχ_bound hχ_supp
    have hχ_mem : MemLp χ (ENNReal.ofReal q) volume :=
      memLp_of_bounded_of_hasCompactSupport (le_trans (norm_nonneg _) (hχ_bound 0)) hχ_meas hχ_bound hχ_supp
    refine tendsto_integral_mul_of_lp hpq hwm hwLm hχ_mem (fun m => ?_) ?_ hconv
    · exact (hw m).mul_bdd hχ_meas (by filter_upwards with x; exact hχ_bound x)
    · exact hwLim.mul_bdd hχ_meas (by filter_upwards with x; exact hχ_bound x)
  refine ⟨huLim_int.locallyIntegrable, hgLim_int.locallyIntegrable, ?_⟩
  intro ψ hψ hc
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous
    (hasCompactSupport_fderiv_apply hc (EuclideanSpace.single i 1))
    (continuous_fderiv_apply hψ (EuclideanSpace.single i 1))
  obtain ⟨D, hD⟩ := HasCompactSupport.exists_bound_of_continuous hc hψ.continuous
  have hu_c := key u uLim hu_int huLim_int hu_mem huLim_mem hu
    (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) C
    (continuous_fderiv_apply hψ _).aestronglyMeasurable hC
    (hasCompactSupport_fderiv_apply hc _)
  have hg_c := key g gLim hg_int hgLim_int hg_mem hgLim_mem hg ψ D
    hψ.continuous.aestronglyMeasurable hD hc
  have hR : Tendsto (fun m => -(∫ x, g m x * ψ x)) atTop (𝓝 (-(∫ x, gLim x * ψ x))) :=
    hg_c.neg
  have hEq : (fun m => -(∫ x, g m x * ψ x))
      = fun m => ∫ x, u m x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) := by
    funext m
    have := (h m).integral_eq_neg hψ hc
    linarith [this]
  rw [hEq] at hR
  exact tendsto_nhds_unique hu_c hR


/-- **`C_c^∞` 在 `Lᵖ` 中稠密**（`1 ≤ p < ∞`，`p ≠ ∞`）。

直接接入 mathlib 的 `MeasureTheory.MemLp.exist_eLpNorm_sub_le`：
任意 `Lᵖ` 函数可用紧支撑光滑函数在 `Lᵖ` 范数下任意逼近。 -/
theorem MemLp.exists_smooth_hasCompactSupport_sub_le {p : ℝ≥0∞} (hp : p ≠ ⊤) (hp2 : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      HasCompactSupport g ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧
      eLpNorm (f - g) p volume ≤ ENNReal.ofReal ε := by
  obtain ⟨g, h1, h2, h3⟩ := MeasureTheory.MemLp.exist_eLpNorm_sub_le (μ := volume) hp hp2 hf hε
  exact ⟨g, h1, h2, h3⟩


end LeanProject.PDE
