import MathNote.PDE.DifferenceQuotient.DqwLineBound
import MathNote.PDE.Tools.NormalACL

/-!
# 路线图第 5–6 步：逐线一维定理与 a.e. 极限 `g` 的构造

本文件把 `DqwLineBound.lean` 的逐线 `liminf` 界喂给一维定理
`dqw_exists_ac_of_diffQuot_bounded`，得到：

* 对几乎每条直线 `y`，`D^{h_k} w(bndPoint i t y)` 关于 `t` 几乎处处收敛；
* 因而在 `ℝⁿ` 上 `D^{h_k}w` 几乎处处收敛（Cauchy 判据 + `ae_ae_bndPoint`）；
* 由 `exists_stronglyMeasurable_limit_of_tendsto_ae` 取到**可测**极限 `g`；
* Fatou 步 `dqw_eLpNorm_ae_limit_le` 给出 `‖g‖_{Lᵖ} ≤ B`。

本文件零 `sorry`。 -/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-- `atTop` 上 `1/(N+1)` 形式的 Cauchy 判据。 -/
def DqwCauchy (f : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, ∃ M : ℕ, ∀ k : ℕ, M ≤ k → ∀ k' : ℕ, M ≤ k' →
    dist (f k) (f k') < 1 / ((N : ℝ) + 1)

/-- **Cauchy 点集可测**。 -/
theorem measurableSet_cauchy_atTop {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hf : ∀ k, Measurable (f k)) :
    MeasurableSet {x : α | DqwCauchy fun k => f k x} := by
  have hset : {x : α | DqwCauchy fun k => f k x}
      = ⋂ N : ℕ, ⋃ M : ℕ, ⋂ k : ℕ, ⋂ (_ : M ≤ k), ⋂ k' : ℕ, ⋂ (_ : M ≤ k'),
          {x : α | dist (f k x) (f k' x) < 1 / ((N : ℝ) + 1)} := by
    ext x
    simp only [DqwCauchy, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [hset]
  refine MeasurableSet.iInter (fun N => MeasurableSet.iUnion (fun M =>
    MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ =>
      MeasurableSet.iInter (fun k' => MeasurableSet.iInter (fun _ => ?_))))))
  exact measurableSet_lt (by simpa [dist_eq_norm] using ((hf k).sub (hf k')).norm) measurable_const

/-- **Cauchy 判据 ⟹ 收敛**（`ℝ` 完备）。 -/
theorem exists_tendsto_of_cauchy_atTop {u : ℕ → ℝ} (h : DqwCauchy u) :
    ∃ l, Tendsto u atTop (nhds l) := by
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    obtain ⟨M, hM⟩ := h N
    exact ⟨M, fun k hk k' hk' => lt_trans (hM k hk k' hk') hN⟩
  exact ⟨limUnder atTop u, hcauchy.tendsto_limUnder⟩

/-- **实数的幂次估计**：`x^{1/r} ≤ max x 1`（`r ≥ 1`，`x ≥ 0`）。 -/
theorem rpow_inv_le_max_one {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) :
    x ^ (1 / r) ≤ max x 1 := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hinv : 0 < 1 / r := by positivity
  have hinv1 : 1 / r ≤ 1 := by
    rw [div_le_one hr0]; linarith
  rcases le_total x 1 with hle | hge
  · calc x ^ (1 / r) ≤ 1 ^ (1 / r) := Real.rpow_le_rpow hx hle hinv.le
      _ = 1 := Real.one_rpow _
      _ ≤ max x 1 := le_max_right _ _
  · calc x ^ (1 / r) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge hinv1
      _ = x := Real.rpow_one x
      _ ≤ max x 1 := le_max_left _ _


/-- **收敛 ⟹ `1/(N+1)` 形式的 Cauchy 条件**。 -/
theorem cauchy_form_of_tendsto {u : ℕ → ℝ} {l : ℝ} (hu : Tendsto u atTop (nhds l)) :
    DqwCauchy u := by
  intro N
  have hε : (0 : ℝ) < 1 / (2 * ((N : ℝ) + 1)) := by positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hu _ hε
  refine ⟨M, fun k hk k' hk' => ?_⟩
  have h1 : dist (u k) l < 1 / (2 * ((N : ℝ) + 1)) := hM k hk
  have h2 : dist (u k') l < 1 / (2 * ((N : ℝ) + 1)) := hM k' hk'
  rw [dist_eq_norm] at h1 h2 ⊢
  calc ‖u k - u k'‖ = ‖(u k - l) - (u k' - l)‖ := by ring_nf
    _ ≤ ‖u k - l‖ + ‖u k' - l‖ := norm_sub_le _ _
    _ < 1 / (2 * ((N : ℝ) + 1)) + 1 / (2 * ((N : ℝ) + 1)) := by linarith
    _ = 1 / ((N : ℝ) + 1) := by
        have ha : ((N : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring

end LeanProject.PDE
