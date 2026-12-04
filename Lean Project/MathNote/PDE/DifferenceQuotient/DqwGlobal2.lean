import MathNote.PDE.DifferenceQuotient.DqwWeakDeriv
import MathNote.PDE.DifferenceQuotient.DqwLineBound

/-!
# 路线图第 5 步：逐线一维定理 ⟹ `ℝⁿ` 上 `D^{h_k}w` 的几乎处处收敛

把 `DqwLineBound.dqw_perline_fatou` 给出的逐线 `liminf` 界喂给一维定理
`dqw_exists_ac_of_diffQuot_bounded`，再沿 `bndPoint` 搬回全空间。

本文件零 `sorry`。 -/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-- **沿 `bndPoint` 的差商 = 一维 `dqwDQ1`**。 -/
theorem dqwDQ1_bndPoint {m : ℕ} (i : Fin (m + 1)) (c : ℝ)
    (w : traceRn (m + 1) → ℝ) (y : bndParam m) :
    dqwDQ1 c (fun t : ℝ => w (bndPoint (n := m) i t y))
      = fun t => diffQuot i c w (bndPoint (n := m) i t y) := by
  have h1 : (fun t : ℝ => w (bndPoint (n := m) i t y))
      = fun t => w (sliceAt i (bndPoint (n := m) i 0 y) t) := by
    funext t; rw [bndPoint_eq_sliceAt]
  have h2 : (fun t : ℝ => diffQuot i c w (bndPoint (n := m) i t y))
      = fun t => diffQuot i c w (sliceAt i (bndPoint (n := m) i 0 y) t) := by
    funext t; rw [bndPoint_eq_sliceAt]
  rw [h1, h2]
  funext t
  exact (diffQuot_sliceAt i c w (bndPoint (n := m) i 0 y) t).symm

set_option maxHeartbeats 2000000 in
/-- **路线图第 5 步**：逐线一维定理 ⟹ 全空间 `D^{h_k}w` 的 a.e. Cauchy 性。 -/
theorem dqw_perline_cauchy {m : ℕ} (i : Fin (m + 1)) {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ⊤)
    {w : traceRn (m + 1) → ℝ} (hw : MemLp w q volume) (hwmeas : Measurable w)
    {h : ℕ → ℝ} (hpos : ∀ k, 0 < h k) (h0 : Tendsto h atTop (nhds (0 : ℝ)))
    {M : bndParam m → ℝ≥0∞}
    (hM : ∀ᵐ y ∂(volume : Measure (bndParam m)), M y ≠ ⊤)
    (hper : ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ k,
      ∫⁻ t, ‖diffQuot i (h k) w (bndPoint (n := m) i t y)‖ₑ ^ q.toReal ≤ M y) :
    ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))),
      DqwCauchy (fun k => diffQuot i (h k) w x) := by
  classical
  have hq0 : q ≠ 0 := ne_of_gt (lt_trans zero_lt_one hq1)
  have hrle : (1 : ℝ) ≤ q.toReal := by
    have hh := ENNReal.toReal_mono hqtop (le_of_lt hq1); simpa using hh
  have hrpos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hrle
  have hwloc : LocallyIntegrable w volume := hw.locallyIntegrable (le_of_lt hq1)
  have hDmeas : ∀ k, Measurable (diffQuot i (h k) w) := fun k =>
    measurable_diffQuot_of_measurable hwmeas i (h k)
  have hslice : ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ N : ℕ,
      IntegrableOn (fun t : ℝ => w (bndPoint (n := m) i t y))
        (Set.Icc (-(N : ℝ)) (N : ℝ)) volume :=
    ae_slice_integrableOn_Icc hwloc hwmeas i
  have hperline_cauchy : ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ᵐ t,
      DqwCauchy (fun k => diffQuot i (h k) w (bndPoint (n := m) i t y)) := by
    filter_upwards [hper, hM, hslice] with y hy hMy hslicey
    have hli : LocallyIntegrable (fun t : ℝ => w (bndPoint (n := m) i t y)) volume :=
      nacl_locallyIntegrable_of_Icc hslicey
    set C : ℝ := max ((M y).toReal) 1 with hCdef
    have hfun2 : ∀ k : ℕ, dqwDQ1 (h k) (fun t : ℝ => w (bndPoint (n := m) i t y))
        = fun t => diffQuot i (h k) w (bndPoint (n := m) i t y) := fun k =>
      dqwDQ1_bndPoint i (h k) w y
    have hCy : ∀ k, eLpNorm (dqwDQ1 (h k) (fun t : ℝ => w (bndPoint (n := m) i t y)))
        q volume ≤ ENNReal.ofReal C := by
      intro k
      have hmeas_t : AEStronglyMeasurable
          (fun t : ℝ => diffQuot i (h k) w (bndPoint (n := m) i t y)) volume :=
        ((hDmeas k).comp (measurable_bndPoint_in_t i y)).aestronglyMeasurable
      rw [hfun2 k]
      calc eLpNorm (fun t : ℝ => diffQuot i (h k) w (bndPoint (n := m) i t y)) q volume
          = (∫⁻ t, ‖diffQuot i (h k) w (bndPoint (n := m) i t y)‖ₑ ^ q.toReal)
              ^ (1 / q.toReal) :=
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hmeas_t
        _ ≤ (M y) ^ (1 / q.toReal) := ENNReal.rpow_le_rpow (hy k) (by positivity)
        _ = ENNReal.ofReal (((M y).toReal) ^ (1 / q.toReal)) := by
            conv_lhs => rw [← ENNReal.ofReal_toReal hMy]
            rw [ENNReal.ofReal_rpow_of_nonneg (x := (M y).toReal) (p := 1 / q.toReal)
              ENNReal.toReal_nonneg (by positivity)]
        _ ≤ ENNReal.ofReal C :=
            ENNReal.ofReal_le_ofReal (rpow_inv_le_max_one hrle ENNReal.toReal_nonneg)
    obtain ⟨F, hFac, hFeq, _hFLp, _hFint, _⟩ :=
      dqw_exists_ac_of_diffQuot_bounded hli hq1 hqtop (fun k => ne_of_gt (hpos k)) h0 hCy
    have hconvF := dqw_diffQuot_tendsto_deriv_ae (v := fun t : ℝ => w (bndPoint (n := m) i t y))
      (F := F) (h := h) (fun k => ne_of_gt (hpos k)) h0 hFeq hFac
    filter_upwards [hconvF] with t ht
    simpa only [hfun2] using cauchy_form_of_tendsto ht
  exact ae_of_ae_ae_bndPoint
    (P := fun x => DqwCauchy (fun k => diffQuot i (h k) w x)) i
    (measurableSet_cauchy_atTop hDmeas) hperline_cauchy


end LeanProject.PDE
