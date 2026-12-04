import MathNote.PDE.DifferenceQuotient.DqwAC

/-!
# 一维差商有界：导数的 `Lᵖ` 界、线段公式与弱导数恒等式

本文件是 `DqwAC.lean`（一维绝对连续性核心）的收尾，给出 Evans 5.8.2 一维情形的完整结论：

设 `v : ℝ → ℝ` 局部可积、`1 < p < ∞`，且沿一列 `h k → 0`（`h k ≠ 0`）有统一 `Lᵖ` 界
`‖D^{h_k} v‖_{Lᵖ(ℝ)} ≤ C`。则存在 `F : ℝ → ℝ` 使

1. `F` 在每个 `[a,b]` 上绝对连续；
2. `F =ᵐ v`；
3. `‖F'‖_{Lᵖ} ≤ C`；
4. 线段公式 `F b - F a = ∫_a^b F'`；
5. 弱导数恒等式 `∫ v ψ' = -∫ F' ψ`（`ψ` 光滑紧支撑）。

其中 3 由 Fatou 得到：由 `F =ᵐ v`，对几乎每个 `t` 与**一切** `k` 有
`v (t + h k) = F (t + h k)`（可数多个零测集的并仍是零测集），故
`D^{h_k} v t = (F (t + h k) - F t)/h k → F'(t)`（`F` 绝对连续 ⟹ a.e. 可微）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {v : ℝ → ℝ}

/-- `(eLpNorm f p volume) ^ p.toReal = ∫⁻ ‖f‖ ^ p.toReal`（`ℝ` 版本）。 -/
theorem dqw_rpow_eLpNorm_eq {f : ℝ → ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (hf : AEStronglyMeasurable f volume) :
    (eLpNorm f p volume) ^ p.toReal = ∫⁻ t, ‖f t‖ₑ ^ p.toReal := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf]
  rw [show (1 : ℝ) / p.toReal = p.toReal⁻¹ by ring]
  exact ENNReal.rpow_inv_rpow hr.ne' _

/-- **`F` 在每个 `[a,b]` 上绝对连续 ⟹ `F` 几乎处处可微**。

把 `ℝ` 写成可数并 `⋃ N, uIcc (-N) N`，在每个 `uIcc (-N) N` 上用
`AbsolutelyContinuousOnInterval.ae_differentiableAt`，再取可数并。 -/
theorem dqw_ae_differentiableAt_of_ac {F : ℝ → ℝ}
    (h : ∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b) :
    ∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ F t := by
  have hN : ∀ N : ℕ, volume ({t : ℝ | ¬ DifferentiableAt ℝ F t} ∩
      Set.uIcc (-(N : ℝ)) (N : ℝ)) = 0 := by
    intro N
    have h1 := MeasureTheory.ae_iff.mp (h (-(N : ℝ)) (N : ℝ)).ae_differentiableAt
    have hset : {t : ℝ | ¬ (t ∈ Set.uIcc (-(N : ℝ)) (N : ℝ) → DifferentiableAt ℝ F t)}
        = {t : ℝ | ¬ DifferentiableAt ℝ F t} ∩ Set.uIcc (-(N : ℝ)) (N : ℝ) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, not_imp, and_comm]
    rwa [hset] at h1
  rw [MeasureTheory.ae_iff]
  have hsub : {t : ℝ | ¬ DifferentiableAt ℝ F t} ⊆
      ⋃ N : ℕ, {t : ℝ | ¬ DifferentiableAt ℝ F t} ∩ Set.uIcc (-(N : ℝ)) (N : ℝ) := by
    intro t ht
    refine Set.mem_iUnion.mpr ⟨Nat.ceil |t| + 1, ht, ?_⟩
    have h1 : |t| ≤ ((Nat.ceil |t| + 1 : ℕ) : ℝ) := by
      have h2 := Nat.le_ceil |t|
      push_cast
      linarith
    rw [abs_le] at h1
    exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
  exact measure_mono_null hsub (measure_iUnion_null hN)

/-- **差商几乎处处收敛到 `F'`**：若 `F =ᵐ v` 且 `F` 在每个 `[a,b]` 上绝对连续，
则 `D^{h_k} v t → deriv F t` 对几乎每个 `t` 成立。

关键：对几乎每个 `t` 与**一切** `k` 同时有 `v (t + h k) = F (t + h k)`
（每个 `k` 的例外集是零测集，可数并仍零测）。 -/
theorem dqw_diffQuot_tendsto_deriv_ae {F : ℝ → ℝ} {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0)
    (h0 : Tendsto h atTop (nhds (0 : ℝ)))
    (hFeq : F =ᵐ[volume] v) (hFac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b) :
    ∀ᵐ t ∂(volume : Measure ℝ), Tendsto (fun k => dqwDQ1 (h k) v t) atTop (nhds (deriv F t)) := by
  have hnullB : volume {t : ℝ | v t ≠ F t} = 0 := by
    have h1 := MeasureTheory.ae_iff.mp hFeq
    simpa only [ne_comm] using h1
  -- 平移不改变零测性
  have hshift : ∀ k, ∀ᵐ t ∂(volume : Measure ℝ), v (t + h k) = F (t + h k) := by
    intro k
    rw [MeasureTheory.ae_iff]
    have hle := Measure.le_map_apply (μ := (volume : Measure ℝ))
      (f := fun t : ℝ => t + h k) ((continuous_id.add continuous_const).measurable).aemeasurable
      {z : ℝ | v z ≠ F z}
    rw [Measure.IsAddRightInvariant.map_add_right_eq_self] at hle
    refine le_antisymm ?_ bot_le
    calc volume ((fun t : ℝ => t + h k) ⁻¹' {z : ℝ | v z ≠ F z})
        ≤ volume {z : ℝ | v z ≠ F z} := hle
      _ = 0 := hnullB
  have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ k, v (t + h k) = F (t + h k) := by
    rw [MeasureTheory.ae_all_iff]
    exact hshift
  filter_upwards [dqw_ae_differentiableAt_of_ac hFac, hFeq, hall] with t htD htF htS
  have hderiv : HasDerivAt F (deriv F t) t := htD.hasDerivAt
  have hslope : Tendsto (fun s : ℝ => (F (t + s) - F t) / s) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (nhds (deriv F t)) := by
    have h1 := hderiv.tendsto_slope_zero
    simpa [smul_eq_mul, div_eq_inv_mul] using h1
  have hcomp : Tendsto (fun k => (F (t + h k) - F t) / h k) atTop (nhds (deriv F t)) := by
    refine hslope.comp ?_
    rw [tendsto_nhdsWithin_iff]
    exact ⟨h0, Filter.Eventually.of_forall (fun k => by simpa using hh k)⟩
  refine hcomp.congr' ?_
  filter_upwards with k
  simp only [dqwDQ1]
  rw [← htS k, ← htF]

/-- 收敛数列的 `liminf` 等于极限（`ℝ≥0∞` 值）。 -/
theorem dqw_liminf_eq_of_tendsto {u : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (hu : Tendsto u atTop (nhds a)) : atTop.liminf u = a := by
  refine le_antisymm ?_ ?_
  · refine (Filter.liminf_le_iff (u := u) (f := atTop) (x := a)).mpr fun y hy => ?_
    exact (hu.eventually (isOpen_Iio.mem_nhds hy)).frequently.mono fun k hk => hk
  · refine (Filter.le_liminf_iff (u := u) (f := atTop) (x := a)).mpr fun y hy => ?_
    exact (hu.eventually (isOpen_Ioi.mem_nhds hy)).mono fun k hk => hk

set_option maxHeartbeats 2000000 in
/-- **导数的 `Lᵖ` 界**：由 Fatou 引理，`‖deriv F‖_{Lᵖ} ≤ C`。 -/
theorem dqw_eLpNorm_deriv_le {F : ℝ → ℝ} {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {C : ℝ} {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0) (h0 : Tendsto h atTop (nhds (0 : ℝ)))
    (hC : ∀ k, eLpNorm (dqwDQ1 (h k) v) p (volume : Measure ℝ) ≤ ENNReal.ofReal C)
    (hFac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b)
    (hFeq : F =ᵐ[volume] v) :
    eLpNorm (deriv F) p volume ≤ ENNReal.ofReal C := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp1)
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hconv := dqw_diffQuot_tendsto_deriv_ae hh h0 hFeq hFac
  -- 可测性
  have hmeas : ∀ k, AEMeasurable (fun t => ‖dqwDQ1 (h k) v t‖ₑ ^ p.toReal) volume := by
    intro k
    have hmemD : MemLp (dqwDQ1 (h k) v) p volume :=
      memLp_iff.mpr (lt_of_le_of_lt (hC k) ENNReal.ofReal_lt_top)
    exact hmemD.aemeasurable.eNorm.pow_const _
  -- 逐点 liminf
  have hlim : ∀ᵐ t ∂(volume : Measure ℝ),
      atTop.liminf (fun k => ‖dqwDQ1 (h k) v t‖ₑ ^ p.toReal) = ‖deriv F t‖ₑ ^ p.toReal := by
    filter_upwards [hconv] with t ht
    have h2 : Tendsto (fun k => ‖dqwDQ1 (h k) v t‖ₑ) atTop (nhds ‖deriv F t‖ₑ) :=
      (continuous_eNorm.tendsto (deriv F t)).comp ht
    have h3 : Tendsto (fun k => ‖dqwDQ1 (h k) v t‖ₑ ^ p.toReal) atTop
        (nhds (‖deriv F t‖ₑ ^ p.toReal)) :=
      (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto _ |>.comp h2
    exact dqw_liminf_eq_of_tendsto h3
  -- 每一项的界
  have hbound : ∀ k, ∫⁻ t, ‖dqwDQ1 (h k) v t‖ₑ ^ p.toReal ≤ (ENNReal.ofReal C) ^ p.toReal := by
    intro k
    rw [← dqw_rpow_eLpNorm_eq hp0 hptop
      (memLp_iff.mpr (lt_of_le_of_lt (hC k) ENNReal.ofReal_lt_top)).aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (hC k) hr.le
  -- Fatou
  have hFatou : ∫⁻ t, ‖deriv F t‖ₑ ^ p.toReal ≤ (ENNReal.ofReal C) ^ p.toReal := by
    calc ∫⁻ t, ‖deriv F t‖ₑ ^ p.toReal
        = ∫⁻ t, atTop.liminf (fun k => ‖dqwDQ1 (h k) v t‖ₑ ^ p.toReal) := by
          apply lintegral_congr_ae
          filter_upwards [hlim] with t ht
          exact ht.symm
      _ ≤ atTop.liminf (fun k => ∫⁻ t, ‖dqwDQ1 (h k) v t‖ₑ ^ p.toReal) :=
          lintegral_liminf_le' hmeas
      _ ≤ atTop.limsup (fun k => ∫⁻ t, ‖dqwDQ1 (h k) v t‖ₑ ^ p.toReal) :=
          Filter.liminf_le_limsup
      _ ≤ (ENNReal.ofReal C) ^ p.toReal :=
          Filter.limsup_le_of_le (h := Filter.Eventually.of_forall hbound)
  -- 取 `1/r` 次幂
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (measurable_deriv F).aestronglyMeasurable,
    show (1 : ℝ) / p.toReal = p.toReal⁻¹ by ring]
  calc (∫⁻ t, ‖deriv F t‖ₑ ^ p.toReal) ^ p.toReal⁻¹
      ≤ ((ENNReal.ofReal C) ^ p.toReal) ^ p.toReal⁻¹ := ENNReal.rpow_le_rpow hFatou (le_of_lt (inv_pos.mpr hr))
    _ = ENNReal.ofReal C := ENNReal.rpow_rpow_inv hr.ne' _

set_option maxHeartbeats 4000000 in
/-- **一维差商有界 ⟹ 绝对连续代表元 + 弱导数**（Evans 5.8.2 `(ii) ⟹ (i)` 的一维情形）。

设 `v : ℝ → ℝ` 局部可积，`1 < p < ∞`，且沿一列 `h k → 0`（`h k ≠ 0`）有统一 `Lᵖ` 界
`‖D^{h_k} v‖_{Lᵖ(ℝ)} ≤ C`（`C` 不必非负；内部换成 `max C 0`）。则存在 `F : ℝ → ℝ` 使

1. `F` 在每个 `[a,b]` 上绝对连续；
2. `F =ᵐ v`；
3. `‖F'‖_{Lᵖ} ≤ C`；
4. 线段公式 `F b - F a = ∫_a^b F'`；
5. 弱导数恒等式 `∫ v ψ' = -∫ F' ψ`（`ψ` 光滑紧支撑）。 -/
theorem dqw_exists_ac_of_diffQuot_bounded {v : ℝ → ℝ} (hv : LocallyIntegrable v volume)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) {C : ℝ} {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0)
    (h0 : Tendsto h atTop (nhds (0 : ℝ)))
    (hC : ∀ k, eLpNorm (dqwDQ1 (h k) v) p (volume : Measure ℝ) ≤ ENNReal.ofReal C) :
    ∃ F : ℝ → ℝ, (∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b) ∧
      F =ᵐ[volume] v ∧
      eLpNorm (deriv F) p volume ≤ ENNReal.ofReal C ∧
      (∀ a b : ℝ, F b - F a = ∫ t in a..b, deriv F t) ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
        ∫ t, v t * deriv ψ t = -(∫ t, deriv F t * ψ t)) := by
  classical
  -- 把 `C` 换成 `max C 0`
  set C' : ℝ := max C 0 with hC'def
  have hC0' : 0 ≤ C' := le_max_right _ _
  have hCle : C ≤ C' := le_max_left _ _
  have hC' : ∀ k, eLpNorm (dqwDQ1 (h k) v) p (volume : Measure ℝ) ≤ ENNReal.ofReal C' :=
    fun k => (hC k).trans (ENNReal.ofReal_le_ofReal hCle)
  have hofC : ENNReal.ofReal C' = ENNReal.ofReal C := by
    rcases le_total 0 C with hge | hle
    · rw [hC'def, max_eq_left hge]
    · simp [hC'def, max_eq_right hle, ENNReal.ofReal_of_nonpos hle]
  -- 平均差商
  set W : ℕ → ℝ → ℝ := fun k t => dqwAvg v (h k) t with hW
  -- 坏集
  set G : Set ℝ := {t | ¬ Tendsto (fun k => W k t) atTop (nhds (v t))} with hGdef
  have hG : volume G = 0 := by
    have h1 := dqwAvg_tendsto_ae hv hh h0
    rw [MeasureTheory.ae_iff] at h1
    simpa only [hGdef] using h1
  -- 一点处的有界性（取一个收敛点）
  obtain ⟨t₀, ht₀⟩ : ∃ t, Tendsto (fun k => W k t) atTop (nhds (v t)) := by
    by_contra hcon
    push Not at hcon
    have h1 := dqwAvg_tendsto_ae hv hh h0
    rw [MeasureTheory.ae_iff] at h1
    have h2 : {t : ℝ | ¬ Tendsto (fun k => W k t) atTop (nhds (v t))} = Set.univ :=
      Set.eq_univ_of_forall hcon
    rw [h2] at h1
    have h3 : (⊤ : ℝ≥0∞) = 0 := by simpa using h1
    exact ENNReal.top_ne_zero h3
  -- 统一 Hölder 界
  have hHolderW : ∀ k s t, |W k t - W k s| ≤
      C' * |t - s| ^ (1 / Real.conjExponent p.toReal) :=
    fun k s t => dqwAvg_holder_bound hv hp1 hptop hC0' hh hC' k s t
  have hBdd : ∀ t, ∃ M : ℝ, ∀ k, |W k t| ≤ M :=
    fun t => dqw_pointwise_bounded_of_holder hC0' hHolderW ht₀ t
  -- `F := limsup W_k`
  set F : ℝ → ℝ := fun t => limsup (fun k => W k t) atTop with hF
  have hFholder : ∀ s t, |F t - F s| ≤ C' * |t - s| ^ (1 / Real.conjExponent p.toReal) :=
    fun s t => dqw_limsup_holder (fun t => by simpa using congrFun hF t) hC0' hHolderW hBdd s t
  -- `F =ᵐ v`
  have hFeq : F =ᵐ[volume] v := by
    filter_upwards [dqwAvg_tendsto_ae hv hh h0] with t ht
    rw [hF]
    obtain ⟨M, hM⟩ := hBdd t
    exact dqw_limsup_eq_of_tendsto hM ht
  -- `G` 外的逐点收敛
  have hconvG : ∀ t, t ∉ G → Tendsto (fun k => W k t) atTop (nhds (F t)) := by
    intro t ht
    have h1 : Tendsto (fun k => W k t) atTop (nhds (v t)) := by
      by_contra hcon
      exact ht hcon
    obtain ⟨M, hM⟩ := hBdd t
    have h2 : F t = limsup (fun k => W k t) atTop := by
      simpa using congrFun hF t
    rw [h2, dqw_limsup_eq_of_tendsto hM h1]
    exact h1
  -- 绝对连续
  have hFac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b := fun a b =>
    dqw_absolutelyContinuous_of_diffQuot_bounded hv hp1 hptop hC0' hh hC' hFholder hG hconvG a b
  -- 导数 `Lᵖ` 界
  have hLp : eLpNorm (deriv F) p volume ≤ ENNReal.ofReal C' :=
    dqw_eLpNorm_deriv_le hp1 hptop hh h0 hC' hFac hFeq
  refine ⟨F, hFac, hFeq, ?_, ?_, ?_⟩
  · rwa [hofC] at hLp
  · intro a b
    exact (hFac a b).integral_deriv_eq_sub.symm
  · -- 弱导数恒等式（AC 分部积分）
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
    have hψAC : AbsolutelyContinuousOnInterval ψ A B :=
      ((hψ.contDiffOn.of_le (by simp) : ContDiffOn ℝ 1 ψ (Set.uIcc A B))).absolutelyContinuousOnInterval
    have hIBP := (hFac A B).integral_mul_deriv_eq_deriv_mul hψAC
    have hout : ∀ t : ℝ, t ∉ Set.Ioc A B → t ∉ Set.Icc (-(N : ℝ)) (N : ℝ) := by
      intro t ht
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rw [Set.mem_Icc, not_and_or, not_le, not_le]
      rcases ht with h' | h'
      · left; rw [hAdef] at h'; linarith
      · right; rw [hBdef] at h'; linarith
    have hsuppF : ∀ t : ℝ, t ∉ Set.Ioc A B → F t * deriv ψ t = 0 := by
      intro t ht
      have hderiv0 : deriv ψ t = 0 :=
        deriv_of_notMem_tsupport (fun hc => hout t ht (htsupp hc))
      rw [hderiv0, mul_zero]
    have hsuppG : ∀ t : ℝ, t ∉ Set.Ioc A B → deriv F t * ψ t = 0 := by
      intro t ht
      rw [hN t (hout t ht), mul_zero]
    have h1 : ∫ t, v t * deriv ψ t = ∫ t, F t * deriv ψ t := by
      apply integral_congr_ae
      filter_upwards [hFeq] with t ht
      rw [ht]
    have h2 : ∫ t, F t * deriv ψ t = ∫ t in A..B, F t * deriv ψ t := by
      rw [intervalIntegral.integral_of_le hAB,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hsuppF]
    have h3 : ∫ t, deriv F t * ψ t = ∫ t in A..B, deriv F t * ψ t := by
      rw [intervalIntegral.integral_of_le hAB,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hsuppG]
    rw [h1, h2, h3, hIBP, hψA, hψB, mul_zero, mul_zero]
    ring

