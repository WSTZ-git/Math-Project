import MathNote.PDE.DifferenceQuotient.DqwDiag
import MathNote.PDE.DifferenceQuotient.DqwSliceFatou

/-!
# 路线图第 4 步：逐线 `liminf` 界

设 `w ∈ Lᵖ(ℝⁿ)`、`h k > 0`、`ε j > 0`，且对角线磨光在每条直线上收敛到**可测**代表元
`W k`：`D^{h_k} w^{ε_j}(x) → W k x`（`j → ∞`）。则对几乎每个基点 `y` 与**一切** `k`，

`∫⁻ t, ‖W k (bndPoint i t y)‖^r ≤ Ψ(y) := liminf_j ∫⁻ t, ‖∂ᵢ w^{ε_j}(bndPoint i t y)‖^r`。

右端 `Ψ(y)` 对 a.e. `y` 有限，且 `∫⁻ y, Ψ y ≤ B^r`（`DqwSliceFatou.lean`）。

## 证明

1. `dqw_perline_convergence`：由 `ae_ae_bndPoint_of_ae` 把 `∀ᵐ x` 的收敛搬到
   `∀ᵐ y, ∀ᵐ t`（需要对**可测**的代表元陈述，故 `W k` 取可测函数）；
2. `dqw_perline_fatou`：逐线 Fatou（`lintegral_liminf_le'`）给出
   `∫⁻ ‖W k‖^r ≤ liminf_j ∫⁻ ‖D^{h_k}w^{ε_j}‖^r`，再由逐线 Jensen
   （`dqw_jensen_bndPoint`）与 `liminf` 单调性得到结论。

本文件零 `sorry`。 -/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-- 可测函数的差商可测。 -/
theorem measurable_diffQuot_of_measurable {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (i : Fin n) (h : ℝ) : Measurable (diffQuot i h f) := by
  have h1 : Measurable fun x : EuclideanSpace ℝ (Fin n) => f (translate i h x) :=
    hf.comp (measurable_id.add measurable_const)
  change Measurable fun x : EuclideanSpace ℝ (Fin n) =>
    (f (translate i h x) - f x) / h
  exact h1.sub hf |>.div_const h

/-- **可测函数的 `atTop` 收敛点集可测**。 -/
theorem measurableSet_tendsto_atTop_nhds {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ j, Measurable (f j)) (hg : Measurable g) :
    MeasurableSet {x : α | Tendsto (fun j => f j x) atTop (nhds (g x))} := by
  have hset : {x : α | Tendsto (fun j => f j x) atTop (nhds (g x))}
      = ⋂ n : ℕ, ⋃ N : ℕ, ⋂ j : ℕ, ⋂ (_ : N ≤ j),
          {x : α | dist (f j x) (g x) < 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [Metric.tendsto_atTop]
    constructor
    · intro h n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨N, hN⟩ := h _ hpos
      exact ⟨N, fun j hj => hN j hj⟩
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h n
      exact ⟨N, fun j hj => lt_trans (hN j hj) hn⟩
  rw [hset]
  refine MeasurableSet.iInter (fun n => MeasurableSet.iUnion (fun N =>
    MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => ?_))))
  exact measurableSet_lt (by simpa [dist_eq_norm] using ((hf j).sub hg).norm) measurable_const

/-- `bndPoint` 就是过 `bndPoint i 0 y` 的 `sliceAt` 直线。 -/
theorem bndPoint_eq_sliceAt {m : ℕ} (i : Fin (m + 1)) (y : bndParam m) (t : ℝ) :
    bndPoint (n := m) i t y = sliceAt i (bndPoint (n := m) i 0 y) t := by
  rw [bndPoint_eq_add i 0 t y, sliceAt_apply, bndPoint_apply_same]
  simp only [bndAxisDir]

/-- `t ↦ bndPoint i t y` 可测。 -/
theorem measurable_bndPoint_in_t' {m : ℕ} (i : Fin (m + 1)) (y : bndParam m) :
    Measurable fun t : ℝ => bndPoint (n := m) i t y :=
  measurable_bndPoint_in_t i y

/-- **逐线 Jensen 界（`bndPoint` 形式）**：

`∫⁻ t, ‖D^h u^ε (bndPoint i t y)‖^r ≤ ∫⁻ t, ‖∂ᵢ u^ε (bndPoint i t y)‖^r`（`h > 0`，`r ≥ 1`）。 -/
theorem dqw_jensen_bndPoint {m : ℕ} (i : Fin (m + 1)) {ε : ℝ} (hε : 0 < ε)
    {f : traceRn (m + 1) → ℝ} (hf : LocallyIntegrable f volume) (y : bndParam m)
    {r : ℝ} (hr : 1 ≤ r) {hk : ℝ} (hh : 0 < hk) :
    ∫⁻ t, ‖diffQuot i hk (mollify (n := m + 1) ε hε f) (bndPoint (n := m) i t y)‖ₑ ^ r
      ≤ ∫⁻ t, ‖(fderiv ℝ (mollify (n := m + 1) ε hε f) (bndPoint (n := m) i t y))
          (EuclideanSpace.single i 1)‖ₑ ^ r := by
  have h1 : ∫⁻ t, ‖diffQuot i hk (mollify (n := m + 1) ε hε f)
        (bndPoint (n := m) i t y)‖ₑ ^ r
      = ∫⁻ t, ‖diffQuot i hk (mollify (n := m + 1) ε hε f)
          (sliceAt i (bndPoint (n := m) i 0 y) t)‖ₑ ^ r :=
    lintegral_congr (fun t => by rw [bndPoint_eq_sliceAt])
  have h2 : ∫⁻ t, ‖(fderiv ℝ (mollify (n := m + 1) ε hε f)
        (bndPoint (n := m) i t y)) (EuclideanSpace.single i 1)‖ₑ ^ r
      = ∫⁻ t, ‖(fderiv ℝ (mollify (n := m + 1) ε hε f)
          (sliceAt i (bndPoint (n := m) i 0 y) t)) (EuclideanSpace.single i 1)‖ₑ ^ r :=
    lintegral_congr (fun t => by rw [bndPoint_eq_sliceAt])
  rw [h1, h2]
  exact dqw_jensen_slice_mollify i hε hf (bndPoint (n := m) i 0 y) hr hh

set_option maxHeartbeats 4000000 in
/-- **路线图第 4 步（第一块）**：把 `∀ᵐ x` 的对角线收敛搬到每条直线。 -/
theorem dqw_perline_convergence {m : ℕ} (i : Fin (m + 1))
    {w : traceRn (m + 1) → ℝ} (hw : LocallyIntegrable w volume)
    {h : ℕ → ℝ} (hh : ∀ k, h k ≠ 0) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j)
    {W : ℕ → traceRn (m + 1) → ℝ} (hWmeas : ∀ k, Measurable (W k))
    (hconv : ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))), ∀ k,
      Tendsto (fun j => diffQuot i (h k) (mollify (n := m + 1) (ε j) (hε j) w) x) atTop
        (nhds (W k x))) :
    ∀ᵐ y ∂(volume : Measure (bndParam m)), ∀ k, ∀ᵐ t,
      Tendsto (fun j => diffQuot i (h k) (mollify (n := m + 1) (ε j) (hε j) w)
        (bndPoint (n := m) i t y)) atTop (nhds (W k (bndPoint (n := m) i t y))) := by
  classical
  have hAmeas : ∀ k j, Measurable (fun x : traceRn (m + 1) =>
      diffQuot i (h k) (mollify (n := m + 1) (ε j) (hε j) w) x) := by
    intro k j
    exact (dqw_continuous_diffQuot (mollify_contDiff hw (ε j) (hε j)).continuous (hh k)).measurable
  have hPmeas : ∀ k, MeasurableSet {x : traceRn (m + 1) |
      Tendsto (fun j => diffQuot i (h k) (mollify (n := m + 1) (ε j) (hε j) w) x) atTop
        (nhds (W k x))} :=
    fun k => measurableSet_tendsto_atTop_nhds (fun j => hAmeas k j) (hWmeas k)
  refine MeasureTheory.ae_all_iff.mpr (fun k => ?_)
  refine ae_ae_bndPoint_of_ae
    (P := fun x => Tendsto (fun j => diffQuot i (h k)
      (mollify (n := m + 1) (ε j) (hε j) w) x) atTop (nhds (W k x))) i (hPmeas k) ?_
  exact MeasureTheory.ae_all_iff.mp hconv k

set_option maxHeartbeats 4000000 in
/-- **路线图第 4 步（第二块）**：单条直线上的 Fatou + Jensen。 -/
theorem dqw_perline_fatou {m : ℕ} (i : Fin (m + 1)) {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ⊤)
    {w : traceRn (m + 1) → ℝ} (hw : LocallyIntegrable w volume)
    {h : ℕ → ℝ} (hpos : ∀ k, 0 < h k) {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j)
    {W : ℕ → traceRn (m + 1) → ℝ} (_hWmeas : ∀ k, Measurable (W k))
    (y : bndParam m) (k : ℕ)
    (hy : ∀ᵐ t, Tendsto (fun j => diffQuot i (h k) (mollify (n := m + 1) (ε j) (hε j) w)
        (bndPoint (n := m) i t y)) atTop (nhds (W k (bndPoint (n := m) i t y)))) :
    ∫⁻ t, ‖W k (bndPoint (n := m) i t y)‖ₑ ^ q.toReal
      ≤ atTop.liminf (fun j => ∫⁻ t,
          ‖(fderiv ℝ (mollify (n := m + 1) (ε j) (hε j) w) (bndPoint (n := m) i t y))
            (EuclideanSpace.single i 1)‖ₑ ^ q.toReal) := by
  classical
  have hr1 : (1 : ℝ) ≤ q.toReal := by
    have h := ENNReal.toReal_mono hqtop (le_of_lt hq1)
    simpa using h
  have hAmeas : ∀ j, Measurable (fun x : traceRn (m + 1) =>
      diffQuot i (h k) (mollify (n := m + 1) (ε j) (hε j) w) x) := fun j =>
    (dqw_continuous_diffQuot (mollify_contDiff hw (ε j) (hε j)).continuous
      (ne_of_gt (hpos k))).measurable
  have hFatou : ∫⁻ t, ‖W k (bndPoint (n := m) i t y)‖ₑ ^ q.toReal
      ≤ atTop.liminf (fun j => ∫⁻ t,
          ‖diffQuot i (h k) (mollify (n := m + 1) (ε j) (hε j) w)
            (bndPoint (n := m) i t y)‖ₑ ^ q.toReal) := by
    calc ∫⁻ t, ‖W k (bndPoint (n := m) i t y)‖ₑ ^ q.toReal
        = ∫⁻ t, atTop.liminf (fun j =>
            ‖diffQuot i (h k) (mollify (n := m + 1) (ε j) (hε j) w)
              (bndPoint (n := m) i t y)‖ₑ ^ q.toReal) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hy] with t ht
          have h1 : Tendsto (fun j =>
              ‖diffQuot i (h k) (mollify (n := m + 1) (ε j) (hε j) w)
                (bndPoint (n := m) i t y)‖ₑ) atTop
              (nhds ‖W k (bndPoint (n := m) i t y)‖ₑ) :=
            (continuous_eNorm.tendsto _).comp ht
          have h2 : Tendsto (fun j =>
              ‖diffQuot i (h k) (mollify (n := m + 1) (ε j) (hε j) w)
                (bndPoint (n := m) i t y)‖ₑ ^ q.toReal) atTop
              (nhds (‖W k (bndPoint (n := m) i t y)‖ₑ ^ q.toReal)) :=
            (ENNReal.continuous_rpow_const (y := q.toReal)).tendsto _ |>.comp h1
          exact (dqw_liminf_eq_of_tendsto h2).symm
      _ ≤ atTop.liminf (fun j => ∫⁻ t,
            ‖diffQuot i (h k) (mollify (n := m + 1) (ε j) (hε j) w)
              (bndPoint (n := m) i t y)‖ₑ ^ q.toReal) := by
          refine lintegral_liminf_le' (fun j => ?_)
          exact (((hAmeas j).comp (measurable_bndPoint_in_t' i y)).aemeasurable.eNorm.pow_const
            q.toReal)
  refine hFatou.trans ?_
  exact Filter.liminf_le_liminf
    (Filter.Eventually.of_forall (fun j =>
      dqw_jensen_bndPoint (i := i) (hε := hε j) (f := w) hw y
        (hr := hr1) (hk := h k) (hpos k)))

end LeanProject.PDE
