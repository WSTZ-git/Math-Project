import MathNote.PDE.Ch05.S04g_DiffQuot
import MathNote.PDE.DifferenceQuotient.DifferenceQuotientW1p

/-!
# 第 5 章 §4 `theorem:ch05-差商弱导数` (ii)（笔记 L408–417）

差商一致有界 ⟹ 弱导数存在且 `‖Du‖_{L^p(V)} ≤ C`。

分析内核已证于 `DifferenceQuotient/DifferenceQuotientW1p.lean` 的
`memW1p_of_diffQuot_bounded`（局部弱导数载体，`1 < p`，常数精确为 `C`）。
本文件把它包装成笔记载体 `extHasWeakDerivOn` / `extMemWkpOnLoc`，
使陈述与笔记一致。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **差商一致有界 ⟹ 单方向弱导数**（笔记 L408–417 的单方向形式）：

设 `V` 开、`u ∈ L^p(V)`（`1 < p < ∞`）、且差商在 `V` 上一致有界：
`‖D_i^h u‖_{L^p(V ∩ (V - h eᵢ))} ≤ C`（`0 < |h| < 1`）。
则 `u` 沿 `eᵢ` 的弱导数 `g` 存在，`g ∈ L^p(V)`，`‖g‖_{L^p(V)} ≤ C`。 -/
theorem diffQuot_bounded_imp_hasWeakDerivOn [NeZero n]
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V)
    {p : ℝ≥0∞} (hp1 : 1 < p) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p (volume.restrict V)) {i : Fin n} {C : ℝ}
    (hC : ∀ h : ℝ, h ≠ 0 → |h| < 1 →
      eLpNorm (diffQuot i h u) p (volume.restrict (V ∩ {x | translate i h x ∈ V}))
        ≤ ENNReal.ofReal C) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ),
      extHasWeakDerivOn u g V i ∧ MemLp g p (volume.restrict V) ∧
      eLpNorm g p (volume.restrict V) ≤ ENNReal.ofReal C := by
  obtain ⟨g, hgm, hgle, hint⟩ := memW1p_of_diffQuot_bounded hVo hp1 hu i hC
  exact ⟨g, fun φ hφ hc hsub => hint φ ⟨hφ, hc, hsub⟩, hgm, hgle⟩

/-- **差商一致有界 ⟹ `W^{1,p}(V)`**（笔记 L408–417）：逐方向应用上一条。 -/
theorem memWkpOnLoc_of_diffQuot_bounded [NeZero n]
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V)
    {p : ℝ≥0∞} (hp1 : 1 < p) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p (volume.restrict V)) {C : ℝ}
    (hC : ∀ (i : Fin n) (h : ℝ), h ≠ 0 → |h| < 1 →
      eLpNorm (diffQuot i h u) p (volume.restrict (V ∩ {x | translate i h x ∈ V}))
        ≤ ENNReal.ofReal C) :
    ∃ g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
      extMemWkpOnLoc p 1 V u ∧
      (∀ i, extHasWeakDerivOn u (g i) V i) ∧
      (∀ i, MemLp (g i) p (volume.restrict V)) ∧
      (∀ i, eLpNorm (g i) p (volume.restrict V) ≤ ENNReal.ofReal C) := by
  choose g hw hgm hgle using fun i : Fin n =>
    diffQuot_bounded_imp_hasWeakDerivOn hVo hp1 hu (hC i)
  exact ⟨g, extMemWkpOnLoc_one hu (fun i => ⟨g i, hw i, hgm i⟩), hw, hgm, hgle⟩

end LeanProject.PDE
