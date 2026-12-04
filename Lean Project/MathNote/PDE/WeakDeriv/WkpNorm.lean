import Mathlib
import MathNote.PDE.WeakDeriv.MultiIndex
import MathNote.PDE.WeakDeriv.MultiUniqueness

/-!
# `W^{k,p}` 的半范数（M5 组件）

对所有 `|α| ≤ k` 的弱导数取 `Lᵖ` 半范数再求和：

`‖u‖_{W^{k,p}} = Σ_{|α|≤k} ‖D^α u‖_{Lᵖ}`

因为弱导数只在 a.e. 意义下确定，这里用 `Classical.choose` 从
`MemWkpOn` 的存在性中取一组代表；后续的完备性/稠密性陈述都在
这个半范数下表述。

对应 LaTeX：`Chapter-05/section-03.tex` 中 `(eq:ch05-复合估计)` 两端的范数。
-/

open MeasureTheory
open scoped ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- `W^{k,p}(Ω)` 的半范数：对 `|α| ≤ k` 的弱导数求 `Lᵖ` 半范数之和。 -/
noncomputable def wkpENorm (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : MemWkpOn p k Ω u) : ℝ≥0∞ :=
  ∑ is ∈ (listsUpTo k).attach,
    eLpNorm (Classical.choose (h is.1 (mem_listsUpTo.mp is.2))) p (volume.restrict Ω)

/-- 属于 `W^{k,p}` 的函数，其半范数有限。 -/
theorem wkpENorm_lt_top {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) :
    wkpENorm p k Ω u h < ⊤ := by
  rw [wkpENorm, ENNReal.sum_lt_top]
  intro is _
  exact (Classical.choose_spec (h is.1 (mem_listsUpTo.mp is.2))).2.eLpNorm_lt_top

/-- `k = 0` 时半范数退化为 `Lᵖ` 半范数。 -/
theorem wkpENorm_zero_eq (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : MemWkpOn p 0 Ω u) :
    wkpENorm p 0 Ω u h = eLpNorm u p (volume.restrict Ω) := by
  rw [wkpENorm]
  have hcongr : ∀ is ∈ (listsUpTo (n := n) 0).attach,
      eLpNorm (Classical.choose (h is.1 (mem_listsUpTo.mp is.2))) p (volume.restrict Ω)
        = eLpNorm u p (volume.restrict Ω) := by
    rintro ⟨l, hl⟩ -
    have hlen : l = [] :=
      List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (mem_listsUpTo.mp hl))
    subst hlen
    rw [show Classical.choose (h [] (by simp)) = u from (Classical.choose_spec (h [] (by simp))).1]
  rw [Finset.sum_congr rfl hcongr]
  have hcard : (listsUpTo (n := n) 0).attach.card = 1 := by
    rw [Finset.card_attach]
    simp [listsUpTo, listsLen]
  rw [Finset.sum_const, hcard]
  simp


/-- **半范数的三角不等式**。

依赖多指标弱导数的 a.e. 唯一性（`HasWeakDerivMulti.ae_eq`）。 -/
theorem wkpENorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ : MemWkpOn p k Ω u₁) (h₂ : MemWkpOn p k Ω u₂) :
    wkpENorm p k Ω (u₁ + u₂) (h₁.add h₂) ≤
      wkpENorm p k Ω u₁ h₁ + wkpENorm p k Ω u₂ h₂ := by
  simp only [wkpENorm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro is _
  set g := Classical.choose ((h₁.add h₂) is.1 (mem_listsUpTo.mp is.2)) with hg_def
  set g₁ := Classical.choose (h₁ is.1 (mem_listsUpTo.mp is.2)) with hg₁_def
  set g₂ := Classical.choose (h₂ is.1 (mem_listsUpTo.mp is.2)) with hg₂_def
  have hg : HasWeakDerivMulti (u₁ + u₂) is.1 g :=
    (Classical.choose_spec ((h₁.add h₂) is.1 (mem_listsUpTo.mp is.2))).1
  have hg1 : HasWeakDerivMulti u₁ is.1 g₁ :=
    (Classical.choose_spec (h₁ is.1 (mem_listsUpTo.mp is.2))).1
  have hg2 : HasWeakDerivMulti u₂ is.1 g₂ :=
    (Classical.choose_spec (h₂ is.1 (mem_listsUpTo.mp is.2))).1
  have hsum : HasWeakDerivMulti (u₁ + u₂) is.1 (g₁ + g₂) := hg1.add hg2
  have heq : g =ᵐ[volume.restrict Ω] (g₁ + g₂) := ae_restrict_of_ae (hg.ae_eq hsum)
  rw [eLpNorm_congr_ae heq]
  exact eLpNorm_add_le hp



/-- **半范数与 `MemWkpOn` 的证明项无关**（同一函数的两个成员性证明给出相同半范数）。

因为 `MemWkpOn` 是 `Prop`，证明项无关，`Classical.choose` 的结果与证明无关。 -/
theorem wkpENorm_congr {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ h₂ : MemWkpOn p k Ω u) :
    wkpENorm p k Ω u h₁ = wkpENorm p k Ω u h₂ := by
  simp only [wkpENorm]


/-- **零函数的半范数为零**。

关键用到弱导数的 a.e. 唯一性：零函数的任取弱导数代表都 a.e. 等于零函数。 -/
theorem wkpENorm_zero (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    wkpENorm p k Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) (memWkpOn_zero p k Ω) = 0 := by
  rw [wkpENorm]
  apply Finset.sum_eq_zero
  intro is _
  have h0 : HasWeakDerivMulti (0 : EuclideanSpace ℝ (Fin n) → ℝ) is.1
      (Classical.choose ((memWkpOn_zero p k Ω) is.1 (mem_listsUpTo.mp is.2))) :=
    (Classical.choose_spec ((memWkpOn_zero p k Ω) is.1 (mem_listsUpTo.mp is.2))).1
  have hz : HasWeakDerivMulti (0 : EuclideanSpace ℝ (Fin n) → ℝ) is.1 0 :=
    hasWeakDerivMulti_zero is.1
  have heq : Classical.choose ((memWkpOn_zero p k Ω) is.1 (mem_listsUpTo.mp is.2))
      =ᵐ[volume] 0 := h0.ae_eq hz
  rw [eLpNorm_congr_ae (ae_restrict_of_ae heq)]
  simp


end LeanProject.PDE
