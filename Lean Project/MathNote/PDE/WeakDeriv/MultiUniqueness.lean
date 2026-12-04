import Mathlib
import MathNote.PDE.WeakDeriv.Uniqueness
import MathNote.PDE.WeakDeriv.Sobolev

/-!
# 多指标弱导数的唯一性

由单阶的 `HasWeakDeriv.ae_eq` 归纳得到：`D^α u` 在 a.e. 意义下唯一。
这是 `wkpENorm` 与 `Classical.choose` 取法无关的基础。
-/

open MeasureTheory
open scoped Topology ENNReal Convolution

namespace LeanProject.PDE

variable {n : ℕ}

/-- **多指标弱导数在 a.e. 意义下唯一**（归纳自单阶唯一性）。

对应笔记 `\label{lemma:ch05-弱导数唯一性}`（多指标形式：弱 `\alpha` 阶偏导数若存在，
则在相差零测集的意义下唯一）。 -/
theorem HasWeakDerivMulti.ae_eq {u g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n}
    (h₁ : HasWeakDerivMulti u is g₁) (h₂ : HasWeakDerivMulti u is g₂) :
    g₁ =ᵐ[volume] g₂ := by
  induction is generalizing g₁ g₂ with
  | nil =>
      have e1 : g₁ = u := h₁
      have e2 : g₂ = u := h₂
      rw [e1, e2]
  | cons i is ih =>
      obtain ⟨h₁', hh₁, hg₁⟩ := h₁
      obtain ⟨h₂', hh₂, hg₂⟩ := h₂
      have hh : h₁' =ᵐ[volume] h₂' := ih hh₁ hh₂
      have hg₁' : HasWeakDeriv h₂' g₁ i :=
        hg₁.congr hh (Filter.EventuallyEq.refl (ae volume) g₁)
      exact hg₁'.ae_eq hg₂


end LeanProject.PDE
