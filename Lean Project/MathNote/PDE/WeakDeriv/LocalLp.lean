import Mathlib
import MathNote.PDE.WeakDeriv.SobolevBasic

/-!
# 整体可积与局部可积的关系（§2）

对应 Evans《偏微分方程》第 5 章 §2，
`\label{proposition:整体可积与局部可积的关系}`：

设 `U ⊆ ℝⁿ` 可测、`1 ≤ q ≤ p ≤ ∞`。则

1. `L^p(U) ⊆ L^p_loc(U) ⊆ L^q_loc(U)`
   （子标签 `\label{proposition:整体可积与局部可积的关系-1}`）；
2. 存在可测集 `U` 与 `f ∈ L^p_loc(U)` 使 `f ∉ L^p(U)`
   （即反向包含一般不成立）。

本文件用「在每个含于 `U` 的紧集上属于 `L^p`」作为 `L^p_loc(U)` 的定义
（`MemLpLoc`），这是笔记中 `V ⋐ U` 的逐字翻译。

## 约定

笔记中 `L^p_loc(U)` 的 `V ⋐ U` 指 `V` 紧且 `V ⊆ U`（`U` 开时等价于
`closure V` 紧且含于 `U`）。故这里取

`MemLpLoc p U u := ∀ K, IsCompact K → K ⊆ U → MemLp u p (volume.restrict K)`。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **`L^p_loc(U)`**：在每个含于 `U` 的紧集上属于 `L^p(U)`。

对应笔记 `\label{definition:local_integrable_2026}` 中的
`L^p_{\mathrm{loc}}(U) = {u : 对每个 V ⋐ U, u ∈ L^p(V)}`。 -/
def MemLpLoc (p : ℝ≥0∞) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U →
    MemLp u p (volume.restrict K)

/-- **`L^p(U) ⊆ L^p_loc(U)`**：整体可积蕴含局部可积。

对应 `\label{proposition:整体可积与局部可积的关系}` 之 (1) 的前半
（子标签 `\label{proposition:整体可积与局部可积的关系-1}`）。 -/
theorem MemLp.memLpLoc {p : ℝ≥0∞} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemLp u p (volume.restrict U)) :
    MemLpLoc p U u := by
  intro K _hK hKU
  exact h.mono_measure (Measure.restrict_mono hKU le_rfl)

/-- **`L^p_loc(U) ⊆ L^q_loc(U)`（`q ≤ p`）**：紧集上测度有限，故由 `L^p ⊆ L^q`。

对应 `\label{proposition:整体可积与局部可积的关系}` 之 (1) 的后半
（子标签 `\label{proposition:整体可积与局部可积的关系-1}`）。 -/
theorem MemLpLoc.mono_exponent {p q : ℝ≥0∞} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hpq : q ≤ p) (h : MemLpLoc p U u) :
    MemLpLoc q U u := by
  intro K hK hKU
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa using hK.measure_lt_top⟩
  exact MemLp.mono_exponent (h K hK hKU) hpq

/-- **`L^p(U) ⊆ L^p_loc(U) ⊆ L^q_loc(U)`（`q ≤ p`）**：命题 (1) 的合并形式。

对应 `\label{proposition:整体可积与局部可积的关系}` 之 (1)
（子标签 `\label{proposition:整体可积与局部可积的关系-1}`）。 -/
theorem memLp_subset_memLpLoc_subset {p q : ℝ≥0∞} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hpq : q ≤ p)
    (h : MemLp u p (volume.restrict U)) : MemLpLoc q U u :=
  (MemLp.memLpLoc h).mono_exponent hpq

/-! ## 反向包含一般不成立：`L^p_loc` 不蕴含 `L^p`

取 `U = ℝⁿ`（`n ≥ 1`）与常函数 `f ≡ 1`。由 `volume(ℝⁿ) = ∞`，`f ∉ L^p(ℝⁿ)`
（`p ≠ ∞`）；而 `f` 在每个紧集上显然属于 `L^p`。
-/

/-- **`ℝⁿ`（`n ≥ 1`）的体积为无穷**。

由 `EuclideanSpace.volume_closedBall` 的齐次性
`volume (closedBall 0 r) = (ofReal r)^n · C`（`C > 0`），令 `r → ∞` 即得
`volume univ = ⊤`。 -/
theorem volume_univ_euclideanSpace_eq_top [NeZero n] :
    volume (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
  classical
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set C : ℝ := √Real.pi ^ n / Real.Gamma (n / 2 + 1) with hCdef
  have hCpos : 0 < C := by
    rw [hCdef]
    have h1 : 0 < √Real.pi := by positivity
    have h2 : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    exact div_pos (pow_pos h1 n) h2
  have hbound : ∀ M : ℕ,
      (M : ℝ≥0∞) ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
    intro M
    obtain ⟨k, hk⟩ := exists_nat_gt (max ((M : ℝ) / C) 1)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hk)
    have hkM : (M : ℝ) < (k : ℝ) * C := by
      have h : (M : ℝ) / C < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
      have := mul_lt_mul_of_pos_right h hCpos
      rwa [div_mul_cancel₀ _ hCpos.ne'] at this
    have hmono : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ))
        ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := measure_mono (Set.subset_univ _)
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin] at hmono
    refine le_trans ?_ hmono
    have hpow : (k : ℝ) ≤ (k : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ hk1 hn
    have hle : (M : ℝ) ≤ (k : ℝ) ^ n * C :=
      (le_of_lt hkM).trans (by gcongr)
    calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := by simp
      _ ≤ ENNReal.ofReal ((k : ℝ) ^ n * C) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (k : ℝ) ^ n * ENNReal.ofReal C := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  have htop : (⊤ : ℝ≥0∞) ≤ volume (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [← ENNReal.iSup_natCast]
    exact iSup_le hbound
  exact top_le_iff.mp htop

/-- **反向包含不成立**（`p ≠ ∞`）：`U = ℝⁿ`、`f ≡ 1` 时
`f ∈ L^p_loc(U)` 但 `f ∉ L^p(U)`。

对应 `\label{proposition:整体可积与局部可积的关系}` 之 (2)。 -/
theorem memLpLoc_not_memLp_const_one [NeZero n] {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    MemLpLoc p (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
        (fun _ => (1 : ℝ)) ∧
      ¬ MemLp (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) p volume := by
  constructor
  · intro K hK _
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
      simpa using hK.measure_lt_top⟩
    have h : MemLp (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) p
        (volume.restrict K) := memLp_const (1 : ℝ)
    simpa using h
  · intro h
    have h' : MemLp (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) p volume := h
    have := (memLp_const_iff (μ := volume) (c := (1 : ℝ)) hp0 hptop).mp h'
    rcases this with h0 | h0
    · exact one_ne_zero h0
    · rw [volume_univ_euclideanSpace_eq_top] at h0
      exact absurd h0 (not_lt.mpr le_top)

/-- **反向包含不成立**（`p ≠ ∞`）：命题 (2) 的存在性形式
（子标签 `\label{proposition:整体可积与局部可积的关系}` 之 (2)）。 -/
theorem exists_memLpLoc_not_memLp [NeZero n] {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      MeasurableSet U ∧ MemLpLoc p U f ∧ ¬ MemLp f p (volume.restrict U) := by
  refine ⟨Set.univ, fun _ => (1 : ℝ), MeasurableSet.univ, ?_⟩
  rw [Measure.restrict_univ]
  exact memLpLoc_not_memLp_const_one hp0 hptop

end LeanProject.PDE
