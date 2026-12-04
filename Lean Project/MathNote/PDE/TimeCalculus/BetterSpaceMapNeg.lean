import MathNote.PDE.TimeCalculus.BetterSpaceMapImgClass

/-!
# `betterSpaceMap` 装配层（续 8）：`MemWkp0On` 的一般阶取负（步骤 1）

步骤 3 的 `hmzImgFun_sub` 需要 `u - v = u + (-v)` 里的 `MemWkp0On 2 k Ω (-v)`
**一般阶**版本；库中 `MemWkp0On.neg` 钉在 `k = 1`（README 75），`MemWkpOn.neg` 则泛化。

四块：`HasWeakDerivMulti.neg'`（库中无 `neg`，归纳证明）、`MemWkp0On.neg'` 的
`MemWkpOn` 半（免费）、试验函数取负（`ContDiff.neg`/`HasCompactSupport.neg`/`tsupport_neg`）、
各阶收敛（`iterDeriv_neg` + `eLpNorm_neg`，写法见 README 76）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-- **迭代弱导数的取负**（一般多指标）：`g = D^{is}u ⟹ -g = D^{is}(-u)`。 -/
theorem HasWeakDerivMulti.neg' {u g : EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n}
    (h : HasWeakDerivMulti u is g) : HasWeakDerivMulti (-u) is (-g) := by
  induction is generalizing g with
  | nil => exact congrArg Neg.neg h
  | cons i is ih =>
      obtain ⟨h', hh', hg'⟩ := h
      exact ⟨-h', ih hh', hg'.neg⟩

/-- **`MemWkp0On` 的一般阶取负**：`u ∈ W^{k,p}_0(Ω) ⟹ -u ∈ W^{k,p}_0(Ω)`。 -/
theorem MemWkp0On.neg' {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp0On p k Ω u) :
    MemWkp0On p k Ω (-u) := by
  obtain ⟨hwkp, uₘ, huₘ, hconv⟩ := hu
  refine ⟨hwkp.neg, fun m => fun x => -(uₘ m) x, ?_, ?_⟩
  · -- 取负后仍是试验函数
    intro m
    refine ⟨(huₘ m).1.neg, (huₘ m).2.1.neg, ?_⟩
    show tsupport (fun x => -(uₘ m) x) ⊆ Ω
    have hEq : tsupport (fun x => -(uₘ m) x) = tsupport (uₘ m) := tsupport_neg (uₘ m)
    rw [hEq]
    exact (huₘ m).2.2
  · -- 各阶收敛
    intro α hα
    obtain ⟨g, hg, ht⟩ := hconv α hα
    refine ⟨-g, HasWeakDerivMulti.neg' hg, ?_⟩
    have hEq : (fun m => eLpNorm
          (fun x => iterDeriv (fun x => -(uₘ m) x) α x - (-g) x) p (volume.restrict Ω))
        = fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
            (volume.restrict Ω) := by
      funext m
      have hfun : (fun x => iterDeriv (fun x => -(uₘ m) x) α x - (-g) x)
          = -(fun x => iterDeriv (uₘ m) α x - g x) := by
        rw [iterDeriv_neg (uₘ m) α (huₘ m).1]
        funext x
        simp only [Pi.neg_apply]
        ring
      rw [hfun, eLpNorm_neg]
    rw [hEq]
    exact ht

/-- **`MemWkp0On` 的一般阶减法**：`u, v ∈ W^{k,p}_0(Ω) ⇒ u - v ∈ W^{k,p}_0(Ω)`。

库中 `MemWkp0On.sub` 钉在 `k = 1`（README 75），故用泛化的 `MemWkp0On.add`
（需 `hp : 1 ≤ p`，作参数传入以保持一般性）+ 本文件的 `MemWkp0On.neg'` 拼出。
`u - v` 与 `u + -v` 在 `Pi` 上只 defeq（`sub_eq_add_neg` 不是 `rfl`），故先 `show`。 -/
theorem MemWkp0On.sub' {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkp0On p k Ω u) (hv : MemWkp0On p k Ω v) :
    MemWkp0On p k Ω (u - v) := by
  show MemWkp0On p k Ω (u + -v)
  exact MemWkp0On.add hp hu (MemWkp0On.neg' hv)

/-- **`hmzImgFun` 保减法**：`u - v` 的像等于两个像之差。

证明：在 `u + (-1) • v` 这一项上用 `hmzImgFun_add` + `hmzImgFun_smul (-1)`
算出 `key`，再用 `simpa only [huv_eq]` 搬到 `u - v`（`simpa` 靠 proof irrelevance
处理证明项的 cast，比 `▸` 稳）。注意 `(-1) • v` 与 `-v` 只是
`neg_one_smul` 的等式（**不 defeq**），故全程统一用 `(-1) • v`。 -/
theorem hmzImgFun_sub {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkp0On 2 m Ω u) (hv : MemWkp0On 2 m Ω v) :
    hmzImgFun Ω m (u - v) (MemWkp0On.sub' (by norm_num) hu hv)
      = hmzImgFun Ω m u hu - hmzImgFun Ω m v hv := by
  classical
  have huv_eq : u - v = u + (-1 : ℝ) • v := by
    rw [sub_eq_add_neg u v, neg_one_smul]
  have hwv : MemWkp0On 2 m Ω ((-1 : ℝ) • v) := by
    rw [neg_one_smul]
    exact MemWkp0On.neg' hv
  have hw : MemWkp0On 2 m Ω (u + (-1 : ℝ) • v) :=
    MemWkp0On.add (by norm_num) hu hwv
  have key : hmzImgFun Ω m (u + (-1 : ℝ) • v) hw
      = hmzImgFun Ω m u hu - hmzImgFun Ω m v hv := by
    calc hmzImgFun Ω m (u + (-1 : ℝ) • v) hw
        = hmzImgFun Ω m u hu + hmzImgFun Ω m ((-1 : ℝ) • v) hwv :=
            hmzImgFun_add hu hwv hw
      _ = hmzImgFun Ω m u hu + (-1 : ℝ) • hmzImgFun Ω m v hv := by
            rw [hmzImgFun_smul (-1) hv hwv]
      _ = hmzImgFun Ω m u hu - hmzImgFun Ω m v hv := by
            rw [neg_one_smul, sub_eq_add_neg]
  simpa only [huv_eq] using key

end otherSpaces

end LeanProject.PDE
