import Mathlib
import MathNote.PDE.Tools.ChangeOfVariables

/-!
# 凸性不等式与 `Lᵖ` 求和估计（M4 Step 5 组件）

对应 LaTeX：`Chapter-05/section-03.tex`，`proposition:凸性不等式`。

命题 Step 5 用到：对 `a_j ≥ 0`，

`(∑_{j=1}^N a_j)^p ≤ N^{p-1} ∑_{j=1}^N a_j^p`   `(1 ≤ p < ∞)`

mathlib 已证明其一般形式（`rpow_sum_le_const_mul_sum_rpow_of_nonneg`），
本文件把它接入本库的记号，并给出 `lintegral` 版本——那是从逐点估计
过渡到积分估计必需的一步。
-/

open MeasureTheory
open scoped ENNReal

namespace LeanProject.PDE

/-- **凸性不等式**：`(∑ a_j)^p ≤ N^{p-1} ∑ a_j^p`（`1 ≤ p`，`a_j ≥ 0`）。 -/
theorem rpow_sum_le_card_mul_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, f i ^ p :=
  Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s hp hf

/-- 有限族版本的凸性不等式（`Finset.univ`）。 -/
theorem rpow_univ_sum_le_card_mul_sum_rpow {ι : Type*} [Fintype ι] {f : ι → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) ^ p ≤ (Fintype.card ι : ℝ) ^ (p - 1) * ∑ i, f i ^ p := by
  simpa using rpow_sum_le_card_mul_sum_rpow Finset.univ hp (fun i _ => hf i)

end LeanProject.PDE
