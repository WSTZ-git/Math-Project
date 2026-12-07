import MathNote.PDE.Tools.ScalarChain

/-!
# 一阶弱导数链式法则（`W^{1,p}` 完整版）

对应 LaTeX：`Chapter-05/section-03.tex` 的
`proposition:一阶弱导数链式法则`（行 919）：

> 设 `U ⊆ ℝⁿ` 为有界开集，`1 ≤ p ≤ ∞`，`F ∈ C¹(ℝ)` 且 `M := sup_t |F'(t)| < ∞`。
> 若 `u ∈ W^{1,p}(U)`，则 `v := F(u) ∈ W^{1,p}(U)`，且
> `v_{x_i} = F'(u) u_{x_i}`（`i = 1,…,n`，在 `U` 上几乎处处成立）。

`Approximation.hasWeakDeriv_comp_one` 是**微分同胚复合** `u∘Φ` 的整体光滑情形
（对应 `proposition:ch05-复合Wkp` 的一阶公式），不是本命题（本命题是标量复合
`F(u)`，与 `Φ` 无关）。本文件用 `Tools/ScalarChain.hasWeakDeriv_comp_scalar`
（`F 0 = 0` 的 `L¹_loc` 标量链式法则）补齐：

* `HasWeakDeriv.add_const`：去掉 `F 0 = 0` 的技术砖
  （弱导数在加常数下不变，用 `WeakDeriv.hasWeakDeriv_const`）；
* `hasWeakDeriv_comp_scalar'`：无 `F 0 = 0` 的一阶链式法则；
* `memWkpOn_comp_scalar`：本命题的 `W^{1,p}` 形式（含 `1 ≤ p ≤ ∞` 与
  `F'(u) u_{x_i}` 的显式弱导数）。

`U` 有界只用于「常数 `F 0` 属于 `L^p(U)`」，因此陈述只假设
`volume U < ∞`（有界开集自动满足）。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 「加常数」不变性 -/

/-- **弱导数在加常数下不变**：`HasWeakDeriv u g i ⟹ HasWeakDeriv (u + c) g i`。 -/
theorem HasWeakDeriv.add_const {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) (c : ℝ) :
    HasWeakDeriv (fun x => u x + c) g i := by
  have h' : HasWeakDeriv
      ((u : EuclideanSpace ℝ (Fin n) → ℝ) + fun _ => c)
      (g + (0 : EuclideanSpace ℝ (Fin n) → ℝ)) i :=
    h.add (hasWeakDeriv_const c i)
  have h'' : HasWeakDeriv ((u : EuclideanSpace ℝ (Fin n) → ℝ) + fun _ => c) g i := by
    simpa using h'
  exact h''

/-! ## 2. 无 `F 0 = 0` 假设的一阶链式法则 -/

/-- **一阶弱导数链式法则（标量，无 `F 0 = 0`）**：

若 `g` 是 `u` 沿 `eᵢ` 的弱导数，`F ∈ C¹(ℝ)` 且 `|F'| ≤ C`，则
`F'(u)·g` 是 `F(u)` 沿 `eᵢ` 的弱导数。

证明：令 `G t = F t - F 0`，则 `G 0 = 0`、`G' = F'`，由
`hasWeakDeriv_comp_scalar` 得 `G(u)` 的弱导数为 `F'(u)·g`；再加回常数 `F 0`
（`HasWeakDeriv.add_const`）。 -/
theorem hasWeakDeriv_comp_scalar' {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) {F F' : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) {C : ℝ} (hC : ∀ t, |F' t| ≤ C)
    (hF' : ∀ t, HasDerivAt F (F' t) t) :
    HasWeakDeriv (fun x => F (u x)) (fun x => F' (u x) * g x) i := by
  set G : ℝ → ℝ := fun t => F t - F 0 with hG
  have hG0 : G 0 = 0 := by simp [hG]
  have hGd : ∀ t, HasDerivAt G (F' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => F s - F 0) (F' t) t := (hF' t).sub_const (F 0)
    simpa [hG] using h1
  have hGcd : ContDiff ℝ 1 G := by
    have h1 : ContDiff ℝ 1 (fun t : ℝ => F t - F 0) := hF.sub contDiff_const
    simpa [hG] using h1
  have hmain : HasWeakDeriv (fun x => G (u x)) (fun x => F' (u x) * g x) i :=
    hasWeakDeriv_comp_scalar h hG0 hGcd hC hGd
  have h2 : HasWeakDeriv (fun x => G (u x) + F 0) (fun x => F' (u x) * g x) i :=
    hmain.add_const (F 0)
  simpa [hG, sub_add_cancel] using h2

/-! ## 3. `W^{1,p}(U)` 形式（本命题的完整陈述） -/

/-- **一阶弱导数链式法则**（`proposition:一阶弱导数链式法则`，完整陈述）。

设 `volume U < ∞`（有界开集自动满足）、`u ∈ W^{1,p}(U)`（`1 ≤ p ≤ ∞`，
`p : ℝ≥0∞`）、`F ∈ C¹(ℝ)`、`F'` 是 `F` 的导数且 `|F'| ≤ C`（即
`sup_t |F'(t)| < ∞`）。则

* `F ∘ u ∈ W^{1,p}(U)`；
* 对每个 `i`，存在 `u` 的弱偏导数 `g = u_{x_i}`（`g ∈ L^p(U)`），使
  `F'(u)·g` 是 `F(u)` 沿 `eᵢ` 的弱导数，即 `(F∘u)_{x_i} = F'(u) u_{x_i}`。

（后一条正是笔记「上述等式在 `U` 上几乎处处成立」的弱导数形式：
弱导数只在 a.e. 意义下确定。） -/
theorem memWkpOn_comp_scalar {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUfin : volume U < ∞) {p : ℝ≥0∞} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p 1 U u) {F F' : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hF' : ∀ t, HasDerivAt F (F' t) t) {C : ℝ}
    (hC : ∀ t, |F' t| ≤ C) :
    MemWkpOn p 1 U (fun x => F (u x)) ∧
      ∀ i : Fin n, ∃ g, HasWeakDeriv u g i ∧ MemLp g p (volume.restrict U) ∧
        HasWeakDeriv (fun x => F (u x)) (fun x => F' (u x) * g x) i := by
  classical
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hUfin⟩
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (F' 0)) (hC 0)
  have hlip := scalarChain_abs_sub_le hF' hC
  have hF'cont : Continuous F' := scalarChain_continuous_of_hasDerivAt hF hF'
  -- `u ∈ L^p(U)`
  have hu_mem : MemLp u p (volume.restrict U) := by
    obtain ⟨g, hg, hmem⟩ := hu [] (by simp)
    rwa [show g = u from hg] at hmem
  have hu_aes : AEStronglyMeasurable u (volume.restrict U) := hu_mem.aestronglyMeasurable
  -- `F ∘ u ∈ L^p(U)`：`|F(u x)| ≤ C‖u x‖ + |F 0|`
  have hFu_mem : MemLp (fun x => F (u x)) p (volume.restrict U) := by
    refine MemLp.of_le
      (g := fun x => C * ‖u x‖ + |F 0|) ?_ ?_ ?_
    · exact (hu_mem.norm.const_mul C).add (memLp_const (|F 0|))
    · exact hF.continuous.comp_aestronglyMeasurable hu_aes
    · filter_upwards with x
      have h1 : |F (u x) - F 0| ≤ C * ‖u x‖ := by
        simpa using hlip (u x) 0
      have h3 : |F (u x)| ≤ |F (u x) - F 0| + |F 0| := by
        calc |F (u x)| = |(F (u x) - F 0) + F 0| := by rw [sub_add_cancel]
          _ ≤ |F (u x) - F 0| + |F 0| := abs_add_le _ _
      have hnn : (0 : ℝ) ≤ C * ‖u x‖ + |F 0| :=
        add_nonneg (mul_nonneg hC0 (norm_nonneg _)) (abs_nonneg _)
      have h4 : ‖C * ‖u x‖ + |F 0|‖ = C * ‖u x‖ + |F 0| := by
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [h4, Real.norm_eq_abs]
      linarith
  constructor
  · intro is his
    match is, his with
    | [], _ => exact ⟨fun x => F (u x), rfl, hFu_mem⟩
    | [i], _ =>
        obtain ⟨g, ⟨h0, hh0, hwg⟩, hmem⟩ := hu [i] (by simp)
        have hwg' : HasWeakDeriv u g i := by
          rw [show h0 = u from hh0] at hwg
          exact hwg
        have hgaes : AEStronglyMeasurable g (volume.restrict U) := hmem.aestronglyMeasurable
        have hmeas : AEStronglyMeasurable (fun x => F' (u x) * g x)
            (volume.restrict U) :=
          (hF'cont.comp_aestronglyMeasurable hu_aes).mul hgaes
        have hmem' : MemLp (fun x => F' (u x) * g x) p (volume.restrict U) := by
          refine MemLp.of_le (g := fun x => C * g x) (hmem.const_mul C) hmeas ?_
          filter_upwards with x
          calc ‖F' (u x) * g x‖ = ‖F' (u x)‖ * ‖g x‖ := norm_mul _ _
            _ = |F' (u x)| * |g x| := by rw [Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ C * |g x| := mul_le_mul_of_nonneg_right (hC (u x)) (abs_nonneg _)
            _ = ‖C * g x‖ := by
                rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC0]
        exact ⟨fun x => F' (u x) * g x,
          ⟨fun x => F (u x), rfl, hasWeakDeriv_comp_scalar' hwg' hF hC hF'⟩, hmem'⟩
    | _ :: _ :: _, hh => exact absurd hh (by simp)
  · intro i
    obtain ⟨g, ⟨h0, hh0, hwg⟩, hmem⟩ := hu [i] (by simp)
    have hwg' : HasWeakDeriv u g i := by
      rw [show h0 = u from hh0] at hwg
      exact hwg
    exact ⟨g, hwg', hmem, hasWeakDeriv_comp_scalar' hwg' hF hC hF'⟩

end LeanProject.PDE
