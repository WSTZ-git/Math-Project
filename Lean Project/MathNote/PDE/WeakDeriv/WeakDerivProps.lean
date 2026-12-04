import Mathlib
import MathNote.PDE.WeakDeriv.Sobolev
import MathNote.PDE.WeakDeriv.MultiUniqueness

/-!
# 弱导数的性质（§2，`theorem:ch05-弱导数性质`）

对应 Evans《偏微分方程》第 5 章 §2，
`\label{theorem:ch05-弱导数性质}`。该定理有四条：

1. `D^α u ∈ W^{k-|α|,p}(U)`，且 `D^β(D^α u) = D^{α+β}u`（子标签
   `\label{theorem:ch05-弱导数性质-1}`）；
2. `W^{k,p}(U)` 是线性空间且 `D^α` 线性（子标签
   `\label{theorem:ch05-弱导数性质-2}`）；
3. 对开子集 `V ⊆ U` 有 `W^{k,p}(U) ⊆ W^{k,p}(V)`（子标签
   `\label{theorem:ch05-弱导数性质-3}`）；
4. 对 `ζ ∈ C_c^∞(U)`，`ζu ∈ W^{k,p}(U)` 且
   `D^α(ζu) = Σ_{β≤α} C(α,β) D^βζ·D^{α-β}u`
   （Leibniz 公式，子标签 `\label{theorem:ch05-弱导数性质-4}`）。

本文件给出第 1 条的「高阶弱导数存在性」部分：把 `D^α u` 上的后续求导
（`D^β(D^α u)`）化归为 `u` 的高阶弱导数 `D^{β++α}u`。注意**不需要**弱导数的
可交换性：列表 `β ++ α` 恰好表示「先对 `u` 求 `α` 阶、再求 `β` 阶」，与
`HasWeakDerivMulti` 的定义逐字对应；两个代表的差异由弱导数的 a.e. 唯一性
（`HasWeakDerivMulti.ae_eq`）吸收。

第 2 条见 `MemWkpOn.add`、`MemWkpOn.const_mul`（`Sobolev.lean`）与
`HasWeakDeriv.add`、`HasWeakDeriv.const_mul`（`WeakDeriv.lean`）；
第 3 条见 `MemWkpOn.mono_set`；第 4 条见 `Approximation.hasWeakDerivMulti_leib`
（完整的多重指标 Leibniz 公式）与 `HasWeakDeriv.mul_left`（一阶情形）。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **把后续弱导数合并进多重指标**：若 `v = D^α u`（弱意义），且 `g = D^β v`，
则 `g = D^{β++α}u`。

这是 `HasWeakDerivMulti` 定义的直接归纳，**不需要**弱导数可交换。
对应 `\label{theorem:ch05-弱导数性质}` 之 (1)（子标签
`\label{theorem:ch05-弱导数性质-1}`）中 `D^β(D^α u) = D^{α+β}u` 的组合部分。 -/
theorem HasWeakDerivMulti.append_right {u v g : EuclideanSpace ℝ (Fin n) → ℝ}
    {α : MultiIndex n} (hα : HasWeakDerivMulti u α v) {β : MultiIndex n}
    (hβ : HasWeakDerivMulti v β g) : HasWeakDerivMulti u (β ++ α) g := by
  induction β generalizing g with
  | nil => exact hβ ▸ hα
  | cons i β ih =>
      obtain ⟨h, hh, hg⟩ := hβ
      exact ⟨h, ih hh, hg⟩

/-- **反向读法**：若 `v = D^α u`，且 `G` 是 `u` 的 `β ++ α` 阶弱导数，
则 `G` 几乎处处等于 `v` 的某个 `β` 阶弱导数。

证明对 `β` 归纳：`β = []` 时由 `α` 阶弱导数的 a.e. 唯一性得 `G =ᵐ v`；
`β = i :: β'` 时把 `D^{i::β'++α}u = D_i(D^{β'++α}u)` 拆开，对
`D^{β'++α}u` 用归纳假设，再对 `D_i` 用 `HasWeakDeriv.congr`。 -/
theorem exists_hasWeakDerivMulti_append {u v G : EuclideanSpace ℝ (Fin n) → ℝ}
    {α : MultiIndex n} (hα : HasWeakDerivMulti u α v) {β : MultiIndex n}
    (hG : HasWeakDerivMulti u (β ++ α) G) :
    ∃ w, HasWeakDerivMulti v β w ∧ w =ᵐ[volume] G := by
  induction β generalizing G with
  | nil =>
      have hG' : HasWeakDerivMulti u α G := hG
      exact ⟨v, rfl, hα.ae_eq hG'⟩
  | cons i β ih =>
      rw [List.cons_append] at hG
      obtain ⟨h, hh, hGi⟩ := hG
      obtain ⟨w, hw, hwe⟩ := ih hh
      have hwG : HasWeakDeriv w G i := hGi.congr hwe.symm (Filter.EventuallyEq.refl _ G)
      exact ⟨G, ⟨w, hw, hwG⟩, Filter.EventuallyEq.refl _ G⟩

/-- **`D^α u ∈ W^{k-|α|,p}(U)`**（`theorem:ch05-弱导数性质` 之 (1)，子标签
`\label{theorem:ch05-弱导数性质-1}` 的前半）。

若 `u ∈ W^{k,p}(Ω)` 且 `|α| ≤ k`，则存在 `u` 的 `α` 阶弱导数 `gα`，使
`gα ∈ W^{k-|α|,p}(Ω)`。

证明：对任意 `|β| ≤ k - |α|`，由 `u ∈ W^{k,p}(Ω)` 与 `|β ++ α| = |β| + |α| ≤ k`
得 `D^{β++α}u` 存在且属于 `L^p`；由 `exists_hasWeakDerivMulti_append`，它几乎处处
等于 `gα` 的某个 `β` 阶弱导数，故 `gα ∈ W^{k-|α|,p}(Ω)`。 -/
theorem MemWkpOn.exists_weakDeriv_mem {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn p k Ω u) {α : MultiIndex n} (hα : α.length ≤ k) :
    ∃ gα : EuclideanSpace ℝ (Fin n) → ℝ,
      HasWeakDerivMulti u α gα ∧ MemWkpOn p (k - α.length) Ω gα := by
  obtain ⟨gα, hgα, -⟩ := h α hα
  refine ⟨gα, hgα, fun β hβ => ?_⟩
  have hlen : (β ++ α).length ≤ k := by
    rw [List.length_append]
    omega
  obtain ⟨G, hG, hGLp⟩ := h (β ++ α) hlen
  obtain ⟨w, hw, hwe⟩ := exists_hasWeakDerivMulti_append hgα hG
  exact ⟨w, hw, MemLp.ae_eq (ae_restrict_of_ae hwe.symm) hGLp⟩

/-- **`D^α u` 的 `L^p` 归属**（`MemWkpOn` 定义的直接展开）。 -/
theorem MemWkpOn.exists_memLp_weakDeriv {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn p k Ω u) {α : MultiIndex n} (hα : α.length ≤ k) :
    ∃ gα : EuclideanSpace ℝ (Fin n) → ℝ,
      HasWeakDerivMulti u α gα ∧ MemLp gα p (volume.restrict Ω) :=
  h α hα

end LeanProject.PDE
