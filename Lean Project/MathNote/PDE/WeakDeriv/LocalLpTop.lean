import MathNote.PDE.WeakDeriv.LocalLp

/-!
# `L^∞_loc ⊄ L^∞`：`p = ∞` 的反例

对应 LaTeX：`Chapter-05/section-02.tex`，
`\label{proposition:整体可积与局部可积的关系}` 之 (2)
（`\label{proposition:整体可积与局部可积的关系-1}` 已覆盖 `p ≠ ∞` 的情形，
见 `LocalLp.memLpLoc_not_memLp_const_one`）。

`LocalLp.lean` 中的 `memLpLoc_not_memLp_const_one` 需要 `p ≠ ∞`：常函数 `f ≡ 1`
在 `p = ∞` 时其实属于 `L^∞(ℝⁿ)`。本文件补上 `p = ∞` 的反例：

取 `U = ℝⁿ`（`n ≥ 1`，故 `ℝⁿ` 无界）与 `f(x) = ‖x‖`。则

* `f ∈ L^∞_loc(ℝⁿ)`：`f` 连续，在每个紧集 `K` 上有界（`K` 有界）；
* `f ∉ L^∞(ℝⁿ)`：`f` 不本质有界 —— 若 `‖f‖ ≤ C` a.e.，则集合 `{‖x‖ > C}`
  含余球 `(closedBall 0 (C+1))ᶜ`，后者的测度为 `⊤`（`volume univ = ⊤`
  而闭球测度有限），与「零测」矛盾。

这就是「`L^∞` 不能换成 `L^∞_loc`」在 `p = ∞` 的反例。
-/

open MeasureTheory
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **`f(x) = ‖x‖` 在 `ℝⁿ` 上局部属于 `L^∞`**（`n ≥ 1`）：连续函数在每个紧集上有界。 -/
theorem memLpLoc_norm_infty [NeZero n] :
    MemLpLoc ∞ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (fun x => ‖x‖) := by
  intro K hK _
  obtain ⟨R, hR⟩ : ∃ R : ℝ, K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    hK.isBounded.subset_closedBall 0
  refine memLp_top_of_bound continuous_norm.aestronglyMeasurable R ?_
  rw [MeasureTheory.ae_restrict_iff' hK.isClosed.measurableSet]
  refine Filter.Eventually.of_forall fun x hx => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
  have h := hR hx
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact h

/-- **`f(x) = ‖x‖` 不属于 `L^∞(ℝⁿ)`**（`n ≥ 1`）：`f` 不本质有界。

若 `eLpNorm f ∞ volume < ⊤`，则由 `eLpNormEssSup_lt_top_iff_isBoundedUnder`
得 `‖f‖` 在 `a.e.` 意义下有界；但 `{x | ‖x‖ > C}` 包含余球
`(closedBall 0 (C+1))ᶜ`，其测度为 `⊤`，矛盾。 -/
theorem not_memLp_norm_infty [NeZero n] :
    ¬ MemLp (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖) ∞ volume := by
  intro h
  have hlt : eLpNormEssSup (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖) volume < ⊤ := by
    rw [← eLpNorm_exponent_top h.aestronglyMeasurable]
    exact h.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
  -- `hC : ∀ᵐ x, ‖‖x‖‖₊ ≤ C`
  set R : ℝ := (C : ℝ) + 1 with hRdef
  have hnull : volume {x | ¬ ‖(‖x‖ : ℝ)‖₊ ≤ C} = 0 := MeasureTheory.ae_iff.mp hC
  have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ
      ⊆ {x | ¬ ‖(‖x‖ : ℝ)‖₊ ≤ C} := by
    intro x hx
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right] at hx
    have hx' : R < ‖x‖ := not_le.mp hx
    have hcoe : ((‖(‖x‖ : ℝ)‖₊ : ℝ≥0) : ℝ) = ‖x‖ := by
      rw [_root_.coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    show ¬ ‖(‖x‖ : ℝ)‖₊ ≤ C
    intro hle
    have h1 : ‖x‖ ≤ (C : ℝ) := by
      have h2 : ((‖(‖x‖ : ℝ)‖₊ : ℝ≥0) : ℝ) ≤ (C : ℝ) := by
        rw [NNReal.coe_le_coe]
        exact hle
      rwa [hcoe] at h2
    rw [hRdef] at hx'
    linarith
  have htop : volume {x : EuclideanSpace ℝ (Fin n) | ¬ ‖(‖x‖ : ℝ)‖₊ ≤ C} = ⊤ := by
    have hfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ≠ ⊤ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).measure_lt_top.ne
    have hc : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ = ⊤ := by
      rw [measure_compl (Metric.isClosed_closedBall.measurableSet) hfin,
        volume_univ_euclideanSpace_eq_top]
      exact ENNReal.top_sub hfin
    exact le_antisymm le_top (hc ▸ measure_mono hsub)
  rw [hnull] at htop
  exact ENNReal.zero_ne_top htop

/-- **`p = ∞` 时的反例**：`U = ℝⁿ`、`f(x) = ‖x‖` 满足
`f ∈ L^∞_loc(U)` 但 `f ∉ L^∞(U)`。

对应 `\label{proposition:整体可积与局部可积的关系}` 之 (2)。 -/
theorem memLpLoc_not_memLp_norm_infty [NeZero n] :
    MemLpLoc ∞ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (fun x => ‖x‖) ∧
      ¬ MemLp (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖) ∞ volume :=
  ⟨memLpLoc_norm_infty, not_memLp_norm_infty⟩

end LeanProject.PDE
