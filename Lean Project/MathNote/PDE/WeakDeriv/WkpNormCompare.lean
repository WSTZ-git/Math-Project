import Mathlib
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.WeakDeriv.MultiIndex
import MathNote.PDE.WeakDeriv.WkpNorm

/-!
# `W^{k,p}` 半范数随阶数与指数的单调性（命题 5.6 (3)）

对应 LaTeX：`Chapter-05/section-02.tex` 中 `proposition:ch05-Winftyp` 的第 (3) 条，
即 `\label{proposition:ch05-Winftyp-3}`：对 `0 ≤ l ≤ m` 有连续嵌入
`W^{m,p}(U) ↪ W^{l,p}(U)`，且 `‖u‖_{W^{l,p}} ≤ ‖u‖_{W^{m,p}}`；
有界区域上 `p ≤ q` 时还有 `‖u‖_{W^{k,p}} ≤ C ‖u‖_{W^{k,q}}`。

两个结论：

* `wkpENorm_le_of_le`：`l ≤ m` 时 `‖u‖_{W^{l,p}} ≤ ‖u‖_{W^{m,p}}`，
  即 `W^{m,p}(Ω) ↪ W^{l,p}(Ω)` 是**保范数不增**（1-Lipschitz）的嵌入。
* `wkpENorm_le_mul_of_le`：有限测度区域上 `p ≤ q` 时
  `‖u‖_{W^{k,p}} ≤ C ‖u‖_{W^{k,q}}`，其中 `C = #(k 阶多指标) · |Ω|^{1/p-1/q}`。
  这是有界区域上 `L^q ↪ L^p` 在 Sobolev 半范数上的对应物
  （`eLpNorm_le_eLpNorm_mul_rpow_measure_univ` 的求和版本）。

## 技术要点

`wkpENorm` 的定义里用 `Classical.choose` 从 `MemWkpOn` 的存在性取弱导数代表，
所以把 `wkpENorm` 写成对 `Finset` 的普通求和（`wkpENorm_eq_sum`）是必要的：
`wkpTerm p k Ω u h is` 在 `is.length ≤ k` 时**与 `h` 的选取无关**（证明项无关），
这样 `l ≤ m` 的求和就能用 `Finset.sum_le_sum_of_subset_of_nonneg` 逐项比较。
-/

open MeasureTheory
open scoped ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 把 `wkpENorm` 展开为 `Finset` 求和 -/

/-- `wkpENorm` 的第 `is` 项（`is` 的长度超过 `k` 时取 `0`，使函数不依赖成员性证明）。 -/
noncomputable def wkpTerm (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : MemWkpOn p k Ω u)
    (is : List (Fin n)) : ℝ≥0∞ :=
  if his : is.length ≤ k then
    eLpNorm (Classical.choose (h is his)) p (volume.restrict Ω) else 0

/-- `wkpENorm` 等于 `wkpTerm` 在 `listsUpTo k` 上的普通求和。 -/
theorem wkpENorm_eq_sum {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn p k Ω u) :
    wkpENorm p k Ω u h = ∑ is ∈ listsUpTo k, wkpTerm p k Ω u h is := by
  rw [wkpENorm]
  have key : ∀ is ∈ (listsUpTo k).attach,
      eLpNorm (Classical.choose (h is.1 (mem_listsUpTo.mp is.2))) p (volume.restrict Ω)
        = wkpTerm p k Ω u h is.1 := by
    intro is _
    rw [wkpTerm, dif_pos (mem_listsUpTo.mp is.2)]
  rw [Finset.sum_congr rfl key]
  exact Finset.sum_attach (listsUpTo k) (wkpTerm p k Ω u h)

/-- 在 `is.length ≤ k` 处，`wkpTerm` 与成员性证明的选取无关（证明项无关）。 -/
theorem wkpTerm_congr {p : ℝ≥0∞} {l m : ℕ} (hlm : l ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hl : MemWkpOn p l Ω u) (hm : MemWkpOn p m Ω u)
    {is : List (Fin n)} (his : is.length ≤ l) :
    wkpTerm p l Ω u hl is = wkpTerm p m Ω u hm is := by
  rw [wkpTerm, wkpTerm, dif_pos his, dif_pos (le_trans his hlm)]

/-! ## (3) 第一段：阶数单调 -/

/-- **半范数随阶数单调**：`l ≤ m` 时 `‖u‖_{W^{l,p}} ≤ ‖u‖_{W^{m,p}}`。

这是「`W^{m,p}(Ω) ↪ W^{l,p}(Ω)` 是保范数不增的连续嵌入」的定量形式，
对应 `proposition:ch05-Winftyp-3`（LaTeX 中 `proposition:ch05-Winftyp` 的 (3)）的
前半：`‖u‖_{W^{l,p}(U)} ≤ ‖u‖_{W^{m,p}(U)}`。 -/
theorem wkpENorm_le_of_le {p : ℝ≥0∞} {l m : ℕ} (hlm : l ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hl : MemWkpOn p l Ω u) (hm : MemWkpOn p m Ω u) :
    wkpENorm p l Ω u hl ≤ wkpENorm p m Ω u hm := by
  rw [wkpENorm_eq_sum hl, wkpENorm_eq_sum hm]
  have hleft : ∑ is ∈ listsUpTo l, wkpTerm p l Ω u hl is
      = ∑ is ∈ listsUpTo l, wkpTerm p m Ω u hm is :=
    Finset.sum_congr rfl fun _ his => wkpTerm_congr hlm hl hm (mem_listsUpTo.mp his)
  rw [hleft]
  exact Finset.sum_le_sum_of_subset_of_nonneg (listsUpTo_mono hlm) (fun _ _ _ => bot_le)

/-- `W^{m,p}(Ω) ⊆ W^{l,p}(Ω)`（`l ≤ m`），且半范数不增。

即 `MemWkpOn.mono` 与 `wkpENorm_le_of_le` 合起来给出
`proposition:ch05-Winftyp` (3) 前半的完整内容。 -/
theorem wkpENorm_le_of_mem {p : ℝ≥0∞} {l m : ℕ} (hlm : l ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : MemWkpOn p m Ω u) :
    wkpENorm p l Ω u (hm.mono hlm) ≤ wkpENorm p m Ω u hm :=
  wkpENorm_le_of_le hlm _ hm

/-- `W^{∞,p}` 上同理：半范数随阶数单调。 -/
theorem wkpENorm_le_of_memSobolevInftyOn {p : ℝ≥0∞} {l m : ℕ} (hlm : l ≤ m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemSobolevInftyOn p Ω u) :
    wkpENorm p l Ω u (h l) ≤ wkpENorm p m Ω u (h m) :=
  wkpENorm_le_of_le hlm _ _

/-! ## (3) 第二段：指数单调（有限测度区域） -/

/-- **逐项指数比较**：`p ≤ q` 时第 `is` 项的 `Lᵖ` 半范数被 `Lᵍ` 半范数控制。

用的是 Mathlib 的 `eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos`，
并把两个成员性证明给出的弱导数代表用 a.e. 唯一性对齐。 -/
theorem wkpTerm_le_exponent {p q : ℝ≥0∞} (hpq : p ≤ q) (hp : 0 < p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp' : MemWkpOn p k Ω u) (hq : MemWkpOn q k Ω u) :
    ∀ {is : List (Fin n)}, is.length ≤ k →
      wkpTerm p k Ω u hp' is ≤
        wkpTerm q k Ω u hq is * (volume Ω) ^ (1 / p.toReal - 1 / q.toReal) := by
  intro is his
  rw [wkpTerm, wkpTerm, dif_pos his, dif_pos his]
  have h1 : eLpNorm (Classical.choose (hp' is his)) p (volume.restrict Ω) ≤
      eLpNorm (Classical.choose (hp' is his)) q (volume.restrict Ω) *
        (volume.restrict Ω : Measure (EuclideanSpace ℝ (Fin n))) Set.univ ^
          (1 / p.toReal - 1 / q.toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := volume.restrict Ω) hpq hp
  have huniv : (volume.restrict Ω : Measure (EuclideanSpace ℝ (Fin n))) Set.univ = volume Ω := by
    simp
  rw [huniv] at h1
  have h2 : eLpNorm (Classical.choose (hp' is his)) q (volume.restrict Ω) =
      eLpNorm (Classical.choose (hq is his)) q (volume.restrict Ω) :=
    eLpNorm_congr_ae (ae_restrict_of_ae (HasWeakDerivMulti.ae_eq
      (Classical.choose_spec (hp' is his)).1 (Classical.choose_spec (hq is his)).1))
  rw [h2] at h1
  exact h1

/-- **半范数的指数比较**（`proposition:ch05-Winftyp` (3) 后半的定量形式）。

`0 < p ≤ q ≤ ∞` 时 `‖u‖_{W^{k,p}} ≤ C ‖u‖_{W^{k,q}}`，
其中 `C = #(listsUpTo k) · |Ω|^{1/p-1/q}`（多指标个数乘 `L^q → L^p` 的常数）。 -/
theorem wkpENorm_le_mul_of_le {p q : ℝ≥0∞} (hpq : p ≤ q) (hp : 0 < p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp' : MemWkpOn p k Ω u) (hq : MemWkpOn q k Ω u) :
    wkpENorm p k Ω u hp' ≤
      ((listsUpTo (n := n) k).card : ℝ≥0∞) * (volume Ω) ^ (1 / p.toReal - 1 / q.toReal) *
        wkpENorm q k Ω u hq := by
  rw [wkpENorm_eq_sum hp', wkpENorm_eq_sum hq]
  set K : ℝ≥0∞ := (volume Ω) ^ (1 / p.toReal - 1 / q.toReal) with hK
  have hstep : ∑ is ∈ listsUpTo k, wkpTerm p k Ω u hp' is
      ≤ ∑ is ∈ listsUpTo k, wkpTerm q k Ω u hq is * K := by
    refine Finset.sum_le_sum ?_
    intro is his
    exact wkpTerm_le_exponent hpq hp hp' hq (mem_listsUpTo.mp his)
  refine hstep.trans ?_
  rw [← Finset.sum_mul]
  have hcard : (1 : ℝ≥0∞) ≤ ((listsUpTo (n := n) k).card : ℝ≥0∞) := by
    have hpos : 0 < (listsUpTo (n := n) k).card :=
      Finset.card_pos.mpr ⟨[], mem_listsUpTo.mpr (Nat.zero_le k)⟩
    exact_mod_cast hpos
  have hKle : (1 : ℝ≥0∞) * K ≤ ((listsUpTo (n := n) k).card : ℝ≥0∞) * K :=
    mul_le_mul_of_nonneg_right hcard (by simp)
  calc (∑ is ∈ listsUpTo k, wkpTerm q k Ω u hq is) * K
      = K * ∑ is ∈ listsUpTo k, wkpTerm q k Ω u hq is := mul_comm _ _
    _ ≤ (((listsUpTo (n := n) k).card : ℝ≥0∞) * K) *
          ∑ is ∈ listsUpTo k, wkpTerm q k Ω u hq is := by
        refine mul_le_mul_of_nonneg_right ?_ (by simp)
        simpa using hKle

/-! ## (3) 后半：有界区域上的存在形式 -/

/-- 指数差 `1/p - 1/q` 非负（`p ≤ q`，`ℝ≥0∞` 的 `toReal` 版本）。 -/
theorem one_div_toReal_sub_nonneg {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) :
    0 ≤ 1 / p.toReal - 1 / q.toReal := by
  rcases eq_or_ne p ⊤ with hp_top | hp_top
  · have hq_top : q = ⊤ := top_le_iff.mp (hp_top ▸ hpq)
    simp [hp_top, hq_top]
  rcases eq_or_ne q ⊤ with hq_top | hq_top
  · simp [hq_top]
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  have hle : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
  have h := one_div_le_one_div_of_le hp0 hle
  linarith

/-- **有界区域上的指数嵌入**（`proposition:ch05-Winftyp` (3) 后半的存在形式）。

`Ω` 有界、`0 < p ≤ q` 时存在常数 `C = C(Ω,p,q,k) ∈ (0,∞)` 使
`‖u‖_{W^{k,p}(Ω)} ≤ C ‖u‖_{W^{k,q}(Ω)}` 对一切 `u ∈ W^{k,q}(Ω)` 成立。
连同 `MemWkpOn.mono_exponent` 即得连续嵌入 `W^{k,q}(Ω) ↪ W^{k,p}(Ω)`。 -/
theorem exists_wkpENorm_le_mul_of_bounded {p q : ℝ≥0∞} (hpq : p ≤ q) (hp : 0 < p)
    {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Bornology.IsBounded Ω) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hp' : MemWkpOn p k Ω u)
        (hq : MemWkpOn q k Ω u), wkpENorm p k Ω u hp' ≤ C * wkpENorm q k Ω u hq := by
  have hsign : 0 ≤ 1 / p.toReal - 1 / q.toReal := one_div_toReal_sub_nonneg hp hpq
  have hKtop : (volume Ω) ^ (1 / p.toReal - 1 / q.toReal) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hsign hΩ.measure_lt_top.ne).ne
  refine ⟨((listsUpTo (n := n) k).card : ℝ≥0∞) *
      (volume Ω) ^ (1 / p.toReal - 1 / q.toReal) + 1, ?_, ?_, ?_⟩
  · have h1 : (0 : ℝ≥0∞) < 1 := zero_lt_one
    have h2 : (1 : ℝ≥0∞) ≤ ((listsUpTo (n := n) k).card : ℝ≥0∞) *
        (volume Ω) ^ (1 / p.toReal - 1 / q.toReal) + 1 := le_add_self
    exact lt_of_lt_of_le h1 h2
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hKtop, by simp⟩
  · intro u hp' hq
    calc wkpENorm p k Ω u hp' ≤ ((listsUpTo (n := n) k).card : ℝ≥0∞) *
          (volume Ω) ^ (1 / p.toReal - 1 / q.toReal) * wkpENorm q k Ω u hq :=
          wkpENorm_le_mul_of_le hpq hp hp' hq
      _ ≤ (((listsUpTo (n := n) k).card : ℝ≥0∞) *
            (volume Ω) ^ (1 / p.toReal - 1 / q.toReal) + 1) * wkpENorm q k Ω u hq := by
          refine mul_le_mul_of_nonneg_right ?_ (by simp)
          exact le_self_add

end LeanProject.PDE
