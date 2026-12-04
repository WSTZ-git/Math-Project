import Mathlib

/-!
# 紧集在开集中的相对紧开邻域

对应 Evans《偏微分方程》第 5 章 §2，`\label{proposition:紧集的相对紧开邻域}`：

设 `A ⊆ ℝⁿ` 开、`B ⊆ A` 紧，则存在开集 `U` 使
`B ⊆ U ⊆ closure U ⊆ A` 且 `closure U` 紧（即 `U ⋐ A`）。

证明直接取 `U` 为 `B` 的某个开加厚 `thickening δ B`：
由 `IsCompact.exists_cthickening_subset_open` 取 `δ > 0` 使
`cthickening δ B ⊆ A`；则 `closure U ⊆ cthickening δ B ⊆ A`，
而 `closure U` 闭且有界（含于紧集 `cthickening δ B`），故紧。
-/

open Set

namespace LeanProject.PDE

variable {n : ℕ}

/-- **紧集的相对紧开邻域**（`\label{proposition:紧集的相对紧开邻域}`）。

设 `A` 开、`B ⊆ A` 紧。则存在开集 `U`，使得

`B ⊆ U`，`closure U ⊆ A`，且 `closure U` 紧。

即：紧集 `B` 有相对紧开邻域 `U ⋐ A`。 -/
theorem exists_isOpen_closure_subset_of_isCompact
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsOpen A) (hB : IsCompact B) (hBA : B ⊆ A) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ B ⊆ U ∧ closure U ⊆ A ∧ IsCompact (closure U) := by
  obtain ⟨δ, hδ, hδA⟩ := hB.exists_cthickening_subset_open hA hBA
  refine ⟨Metric.thickening δ B, Metric.isOpen_thickening, Metric.self_subset_thickening hδ B, ?_, ?_⟩
  · exact fun x hx => hδA (Metric.closure_thickening_subset_cthickening δ B hx)
  · exact (hB.cthickening (r := δ)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening δ B)

/-- 空集情形下的平凡版本：`U = ∅`。 -/
theorem exists_isOpen_closure_subset_of_isCompact_empty
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsOpen A) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ (∅ : Set _) ⊆ U ∧ closure U ⊆ A ∧ IsCompact (closure U) :=
  exists_isOpen_closure_subset_of_isCompact hA isCompact_empty (empty_subset A)


/-! ## 紧包含 A ⋐ B（section-02.tex:10 的定义） -/

/-- **紧包含** A ⊂⊂ B（也记 A ⋐ B）：closure A 是紧集且 closure A ⊆ B。 -/
def CompactIn (A B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompact (closure A) ∧ closure A ⊆ B

/-- **开集情形下的等价刻画**（section-02.tex:10 的「特别地」）：

A ⋐ B（B 开）当且仅当存在开集 U 使 A ⊆ U、closure U ⊆ B 且 closure U 紧。 -/
theorem compactIn_iff_exists_isOpen {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsOpen B) :
    CompactIn A B ↔
      ∃ U : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ A ⊆ U ∧ closure U ⊆ B ∧ IsCompact (closure U) := by
  constructor
  · rintro ⟨hAcl, hAB⟩
    obtain ⟨U, hUo, hU1, hU2, hU3⟩ :=
      exists_isOpen_closure_subset_of_isCompact hB hAcl hAB
    exact ⟨U, hUo, subset_trans subset_closure hU1, hU2, hU3⟩
  · rintro ⟨U, hUo, hAU, hUB, hUc⟩
    refine ⟨?_, ?_⟩
    · exact hUc.of_isClosed_subset isClosed_closure (closure_mono hAU)
    · exact subset_trans (closure_mono hAU) hUB

/-- 开集的紧包含自动给出「正距离」形式：closure A 是 B 的紧子集。 -/
theorem CompactIn.isCompact_closure {A B : Set (EuclideanSpace ℝ (Fin n))}
    (h : CompactIn A B) : IsCompact (closure A) := h.1

end LeanProject.PDE
