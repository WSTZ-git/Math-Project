import Mathlib
import MathNote.PDE.WeakDeriv.Sobolev

/-!
# 多指标的有限枚举

`W^{k,p}` 的范数是"对所有 `|α| ≤ k` 求和"，必须先证明这些多指标构成**有限集**。
本文件用方向列表表示多指标，递归构造长度恰为 `m` 的列表集合，
再并起来得到"长度 ≤ k"的有限集。

对应 LaTeX：`Chapter-05/section-03.tex` 中 Step 4 的
"`α` 只取有限多个值"这一步。
-/

open scoped ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- 长度恰为 `m` 的方向列表的有限集合。 -/
def listsLen : ℕ → Finset (List (Fin n))
  | 0 => {[]}
  | m + 1 => (listsLen m).biUnion (fun l => Finset.univ.image (fun i : Fin n => i :: l))

@[simp] theorem listsLen_zero : listsLen (n := n) 0 = {[]} := rfl

theorem mem_listsLen : ∀ {m : ℕ} {l : List (Fin n)}, l ∈ listsLen m ↔ l.length = m
  | 0, l => by
      simp only [listsLen_zero, Finset.mem_singleton, List.length_eq_zero_iff]
  | m + 1, l => by
      simp only [listsLen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨l', hl', i, rfl⟩
        rw [List.length_cons, mem_listsLen.mp hl']
      · intro h
        cases l with
        | nil => simp at h
        | cons i l' =>
            refine ⟨l', ?_, i, rfl⟩
            rw [mem_listsLen]
            have hh : l'.length + 1 = m + 1 := by simpa using h
            omega

/-- 长度不超过 `k` 的全部方向列表。 -/
def listsUpTo (k : ℕ) : Finset (List (Fin n)) :=
  (Finset.range (k + 1)).biUnion (fun m => listsLen (n := n) m)

theorem mem_listsUpTo {k : ℕ} {l : List (Fin n)} : l ∈ listsUpTo (n := n) k ↔ l.length ≤ k := by
  simp only [listsUpTo, Finset.mem_biUnion, Finset.mem_range, mem_listsLen]
  constructor
  · rintro ⟨m, hm, hl⟩; omega
  · intro h; exact ⟨l.length, by omega, rfl⟩


/-- `listsUpTo` 对 `k` 单调。 -/
theorem listsUpTo_mono {k k' : ℕ} (hk : k ≤ k') :
    listsUpTo (n := n) k ⊆ listsUpTo (n := n) k' := by
  intro l hl
  rw [mem_listsUpTo] at hl ⊢
  omega

/-- 长度恰为 `m` 的多指标共有 `n^m` 个。 -/
theorem card_listsLen (m : ℕ) : (listsLen (n := n) m).card = n ^ m := by
  induction m with
  | zero => simp [listsLen]
  | succ m ih =>
      rw [listsLen, Finset.card_biUnion]
      · have hcard : ∀ l ∈ listsLen (n := n) m,
            (Finset.univ.image (fun i : Fin n => i :: l)).card = n := by
          intro l _
          rw [Finset.card_image_of_injective _ (fun i j hij => by simpa using hij)]
          simp
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, ih]
        ring
      · intro l hl l' hl' hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, hj⟩ := hx'
        simp only [List.cons.injEq] at hj
        exact hne hj.2.symm


end LeanProject.PDE
