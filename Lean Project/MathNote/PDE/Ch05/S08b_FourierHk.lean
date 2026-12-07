import MathNote.PDE.Ch05.S08_AdditionalTopics

/-!
# 第 5 章 §8 附加课题（续）：多项式等价

对应 LaTeX：`Chapter-05/section-08.tex` 第 369–468 行（`lemma:多项式等价`）。
-/

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 多项式等价（`lemma:多项式等价`，LaTeX 355–453） -/

/-- **`lemma:多项式等价`**（LaTeX 355–368，`\eqref{eq:多项式等价-常数}`、`\eqref{eq:多项式等价}`）：

记 `N_{n,k} := #{α ∈ ℕⁿ : |α| ≤ k}`（`Nnk`）、`C_{n,k} := max{N_{n,k}, 2(1+k!)}`（`polyConstUnif`），
则 `C_{n,k} ≥ 1`，且对一切 `y ∈ ℝⁿ`，
`(1/C_{n,k})(1+|y|^k)² ≤ ∑_{|α|≤k}|y^α|² ≤ C_{n,k}(1+|y|^k)²`。

**证明按笔记四段组织**（`polySum k y = P(y)`、`(1+|y|^k)² = Q(y)`）：

* **第一段（LaTeX 382–393）**上界 `P ≤ N_{n,k}Q`：`|y^α| ≤ 1+|y|^k`（第 382–389 行），
  再对 `N_{n,k}` 个指标求和（第 390–393 行）；Lean 对应 `polySum_le_card_mul`；
* **第二段（LaTeX 395–432）**下界 `Q ≤ 2(1+k!)P`，`k ≥ 1` 时：`P ≥ 1+X`、
  `|y|^{2k} ≤ k!X`、`|y|^k ≤ √(k!X)`、`2√X ≤ 1+X`，合并得 `Q ≤ (1+√(k!)+k!)(1+X)`，
  再 `1+√(k!)+k! ≤ 2(1+k!)`；Lean 对应 `one_add_norm_pow_sq_le_two_mul_factorial_mul_polySum`；
* **第三段（LaTeX 434–438）**`k = 0` 单独验证：`P ≡ 1`、`Q ≡ 4`、`2(1+0!)P = 4`；
  Lean 对应 `one_add_norm_pow_sq_zero_eq_four_mul_polySum`；
* **第四段（LaTeX 440–452）**合并：`C_{n,k} = max{N_{n,k}, 2(1+k!)}`
  （`polyConstUnif`），并注意 `C_{n,k} ≥ 2 > 1`。 -/
theorem polyEquiv (k : ℕ) (y : fourierEuc n) :
    1 ≤ polyConstUnif n k ∧
      (1 / polyConstUnif n k) * (1 + ‖y‖ ^ k) ^ 2 ≤ polySum k y ∧
        polySum k y ≤ polyConstUnif n k * (1 + ‖y‖ ^ k) ^ 2 := by
  have hC : 0 < polyConstUnif n k := polyConstUnif_pos n k
  -- 第一段（LaTeX 382–393）：上界 `P ≤ N_{n,k}·Q`
  have step1_upper : polySum k y ≤ (Nnk n k : ℝ) * (1 + ‖y‖ ^ k) ^ 2 := by
    simpa [Nnk] using polySum_le_card_mul (n := n) k y
  -- 第二段（LaTeX 395–432）与第三段（LaTeX 434–438）：下界 `Q ≤ 2(1+k!)·P`
  have step23_lower : (1 + ‖y‖ ^ k) ^ 2 ≤ 2 * (1 + (Nat.factorial k : ℝ)) * polySum k y := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      -- 第三段：`k = 0` 时 `Q = 4P`
      have h4 : (1 + ‖y‖ ^ (0 : ℕ)) ^ 2 = 4 * polySum 0 y := by
        simpa using one_add_norm_pow_sq_zero_eq_four_mul_polySum (n := n) y
      rw [h4]
      norm_num
    · -- 第二段：`k ≥ 1`
      simpa using one_add_norm_pow_sq_le_two_mul_factorial_mul_polySum (n := n) (k := k) (ξ := y)
  -- 第四段（LaTeX 440–452）：`Q ≤ C_{n,k}·P`
  have step4_lower : (1 + ‖y‖ ^ k) ^ 2 ≤ polyConstUnif n k * polySum k y :=
    one_add_norm_pow_sq_le_polyConstUnif_mul_polySum n k y
  refine ⟨?_, ?_, ?_⟩
  · -- `C_{n,k} ≥ 1`（LaTeX 452）
    have h2 : (2 : ℝ) ≤ polyConstUnif n k := by
      have h := two_mul_one_add_factorial_le_polyConstUnif n k
      have h1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
      linarith
    linarith
  · -- 下界：`Q ≤ C·P` 两边乘 `C⁻¹`
    calc (1 / polyConstUnif n k) * (1 + ‖y‖ ^ k) ^ 2
        = (polyConstUnif n k)⁻¹ * (1 + ‖y‖ ^ k) ^ 2 := by rw [one_div]
      _ ≤ (polyConstUnif n k)⁻¹ * (polyConstUnif n k * polySum k y) :=
          mul_le_mul_of_nonneg_left step4_lower (inv_nonneg.mpr hC.le)
      _ = polySum k y := by
          rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  · -- 上界：`N_{n,k} ≤ C_{n,k}`
    calc polySum k y ≤ (Nnk n k : ℝ) * (1 + ‖y‖ ^ k) ^ 2 := step1_upper
      _ ≤ polyConstUnif n k * (1 + ‖y‖ ^ k) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simpa [Nnk] using multiIndexCount_le_polyConstUnif n k

end

end LeanProject.PDE
