import MathNote.PDE.DifferenceQuotient.DqwMollifySlice
import MathNote.PDE.Trace.BoundaryTools

/-!
# 路线图第 4 步：逐线 `liminf` 的 Fatou 估计

本文件为 `memW1p_of_diffQuot_bounded`（`DifferenceQuotientW1p.lean`）收尾路线
（模块 docstring 第 4.4 节的「磨光 + liminf」）落地**路线图第 4 步**：

> `∫_y liminf_ε ‖∂ᵢ u^ε_y‖^p ≤ liminf_ε ‖∂ᵢ u^ε‖^p ≤ C^p`

即：把「磨光梯度的一致 `Lʳ` 界」沿 `bndPoint` 分解成「逐条直线的 `liminf`」后，
其积分仍被同一个常数 `B` 控制。由此立刻得到：对**几乎每个**基点 `y`，
`liminf_ε ∫_t ‖∂ᵢ u^ε(bndPoint i t y)‖^r < ∞`（`dqw_ae_liminf_slice_ne_top`）。

## 证明

* `bnd_lintegral_split'`（`BoundaryTools.lean`，**已证**）：坐标分解的 Tonelli
  `∫⁻ x, f x = ∫⁻ y, ∫⁻ t, f (bndPoint i t y)`；
* `measurable_bndPoint_pair'`：`(y,t) ↦ bndPoint i t y` 联合可测，故由
  `Measurable.lintegral_prod_right` 得每个 `j` 的内层积分 `y ↦ ∫⁻ t, a j (bndPoint i t y)`
  可测；
* `lintegral_liminf_le'`（Fatou）：`∫⁻ y, liminf_j F_j y ≤ liminf_j ∫⁻ y, F_j y`；
* `Filter.liminf_le_of_le`：`liminf_j ‖∂ᵢu^{ε_j}‖ ≤ B`。

本文件不含 `sorry`。 -/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution Pointwise

namespace LeanProject.PDE

/-- `(y, t) ↦ bndPoint i t y` 联合可测。 -/
theorem measurable_bndPoint_pair' {m : ℕ} (i : Fin (m + 1)) :
    Measurable fun p : bndParam m × ℝ => bndPoint (n := m) i p.2 p.1 := by
  have h1 : (fun p : bndParam m × ℝ => bndPoint (n := m) i p.2 p.1)
      = fun p : bndParam m × ℝ => bndPoint (n := m) i 0 p.1 + p.2 • bndAxisDir i := by
    funext p
    rw [bndPoint_eq_add i 0 p.2 p.1, sub_zero]
  rw [h1]
  exact ((measurable_bndPoint i 0).comp measurable_fst).add
    (measurable_snd.smul measurable_const)

/-- 每个固定 `j` 的内层积分关于基点 `y` 可测。 -/
theorem measurable_lintegral_slice_bndPoint {m : ℕ} (i : Fin (m + 1))
    {a : traceRn (m + 1) → ℝ≥0∞} (ha : Measurable a) :
    Measurable fun y : bndParam m => ∫⁻ t, a (bndPoint (n := m) i t y) := by
  have h2 : Measurable fun p : bndParam m × ℝ => a (bndPoint (n := m) i p.2 p.1) :=
    ha.comp (measurable_bndPoint_pair' i)
  exact Measurable.lintegral_prod_right (ν := volume) h2

/-- **路线图第 4 步（抽象形式）**：逐线 `liminf` 的积分被同一常数控制。

设 `a j : ℝⁿ⁺¹ → ℝ≥0∞` 可测、`∫⁻ x, a j x ≤ B` 对一切 `j` 成立。则

`∫⁻ y, liminf_j ∫⁻ t, a j (bndPoint i t y) ≤ B`。

取 `a j = ‖∂ᵢ u^{ε_j}‖ₑ ^ r`（磨光梯度的 `r` 次幂）即得路线图第 4 步。 -/
theorem dqw_lintegral_liminf_slice_le {m : ℕ} (i : Fin (m + 1))
    {a : ℕ → traceRn (m + 1) → ℝ≥0∞} (ha : ∀ j, Measurable (a j)) {B : ℝ≥0∞}
    (hB : ∀ j, ∫⁻ x, a j x ≤ B) :
    ∫⁻ y, atTop.liminf (fun j => ∫⁻ t, a j (bndPoint (n := m) i t y)) ≤ B := by
  calc ∫⁻ y, atTop.liminf (fun j => ∫⁻ t, a j (bndPoint (n := m) i t y))
      ≤ atTop.liminf (fun j => ∫⁻ y, ∫⁻ t, a j (bndPoint (n := m) i t y)) :=
        lintegral_liminf_le' (fun j => (measurable_lintegral_slice_bndPoint i (ha j)).aemeasurable)
    _ = atTop.liminf (fun j => ∫⁻ x, a j x) := by
        congr 1
        funext j
        exact (bnd_lintegral_split' i (ha j)).symm
    _ ≤ B := by
        refine Filter.liminf_le_of_le (u := fun j => ∫⁻ x, a j x) (a := B)
          ⟨0, Filter.Eventually.of_forall (fun j => bot_le)⟩ ?_
        intro b hb
        obtain ⟨j, hj⟩ := Filter.Eventually.exists hb
        exact le_trans hj (hB j)

/-- **路线图第 4 步的推论**：逐线常数几乎处处有限。

若 `B ≠ ⊤`，则 `Ψ y := liminf_j ∫⁻ t, a j (bndPoint i t y)` 满足 `Ψ y ≠ ⊤`
对几乎每个 `y` 成立——即「逐线 `liminf` 界」是一个**真正的有限数**（不必是常数），
这正是路线图第 3、4 步合起来提供给逐线一维定理 `dqw_exists_ac_of_diffQuot_bounded`
的常数。 -/
theorem dqw_ae_liminf_slice_ne_top {m : ℕ} (i : Fin (m + 1))
    {a : ℕ → traceRn (m + 1) → ℝ≥0∞} (ha : ∀ j, Measurable (a j)) {B : ℝ≥0∞} (hBt : B ≠ ⊤)
    (hB : ∀ j, ∫⁻ x, a j x ≤ B) :
    ∀ᵐ y ∂(volume : Measure (bndParam m)),
      atTop.liminf (fun j => ∫⁻ t, a j (bndPoint (n := m) i t y)) ≠ ⊤ := by
  have hfin : ∫⁻ y, atTop.liminf (fun j => ∫⁻ t, a j (bndPoint (n := m) i t y)) ≠ ⊤ :=
    ne_top_of_le_ne_top hBt (dqw_lintegral_liminf_slice_le i ha hB)
  have hmeas : Measurable fun y : bndParam m =>
      atTop.liminf (fun j => ∫⁻ t, a j (bndPoint (n := m) i t y)) :=
    Measurable.liminf (fun j => measurable_lintegral_slice_bndPoint i (ha j))
  filter_upwards [MeasureTheory.ae_lt_top hmeas hfin] with y hy
  exact ne_of_lt hy

end LeanProject.PDE
