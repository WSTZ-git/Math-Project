import MathNote.PDE.TimeCalculus.BetterSpaceMapAux

/-!
# 逐 `α` 弱导数的 `L²` 类作为 `L²(0,T;L²(Ω))` 的元素

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

`betterSpaceMap` 的 Lions–Magenes 路线要逐多指标把 `D^α u` 看成
`L²(Ω)` 值的时间函数，再套用 `H^1 ⊂ L² ⊂ H^{-1}` 三元组。这需要两样东西：

1. **取值强可测性**：`t ↦ [D^α u t]`（`L²(Ω)` 中的类）强可测；
2. **`L²(0,T;L²(Ω))` 成员性**：`∫₀^T ‖[D^α u t]‖² dt < ∞`。

第 2 条由 `MemL2HmTime` 的第二个合取项（`t ↦ (hmENorm Ω m (u t)).toReal ∈ L²`）
与「单项 ≤ 半范数和」推出；第 1 条**不在** `MemL2HmTime` 的现有定义里：定义只把
零阶类 `t ↦ [u t]` 的强可测性写进第三个合取项（`OtherSpaces.lean:4426`），
而 `1 ≤ |α| ≤ m` 的类没有。这正是 `MemL2HmTime` 的 docstring 末尾
（`OtherSpaces.lean:4420`）记的「仍待补」项。

本文交付：

* `hmzDerivRep`：`α` 阶弱导数代表的**全函数**（`u t ∈ H^m` 时取
  `Classical.choose` 代表，否则取 `0`），使「取值强可测」可以被陈述；
* `memLpTime_hmzDerivRep`：在第 1 条（作为显式假设 `hmeas`）下，
  `t ↦ [D^α u t] ∈ L²(0,T;L²(Ω))`。

**`TODO(statement fixed)`**：最终应把
`AEStronglyMeasurable (fun t => h1ZeroLp Ω (hmzDerivRep Ω m u α t))` 对每个
`α : ↥(listsUpTo m)` 加进 `MemL2HmTime` 的定义（与已有的零阶项、以及
`MemL2H1ZeroTime` 中逐 `i` 的一阶项同一手法）。本文不修改 `MemL2HmTime`
（避免与其他并行修改冲突），故把它留作显式假设。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-- **`α` 阶弱导数代表的全函数**：`u t ∈ H^m(Ω)` 时取 `MemWkpOn` 存在性中
`Classical.choose` 出的代表（与 `wkpENorm` 用的是同一组代表），否则取 `0`。

`MemL2HmTime` 只控制 `t ↦ (hmENorm Ω m (u t)).toReal`，没有「某时刻的弱导数代表」
这一函数；本定义把它补成总函数，从而可以陈述取值层的强可测性。 -/
noncomputable def hmzDerivRep (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (α : ↥(listsUpTo (n := n) m))
    (t : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ := by
  classical
  exact if h : MemHkOn m Ω (u t) then
    Classical.choose (h.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)) else 0

/-- 成员时刻处 `hmzDerivRep` 就是 `wkpENorm` 使用的那个代表。 -/
theorem hmzDerivRep_of_mem {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (α : ↥(listsUpTo (n := n) m)) {t : ℝ}
    (ht : MemHkOn m Ω (u t)) :
    hmzDerivRep Ω m u α t
      = Classical.choose (ht.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)) := by
  classical
  rw [hmzDerivRep, dif_pos ht]

/-- 成员时刻处 `hmzDerivRep` 属于 `L²(Ω)`。 -/
theorem memLp_hmzDerivRep {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (α : ↥(listsUpTo (n := n) m)) {t : ℝ}
    (ht : MemHkOn m Ω (u t)) :
    MemLp (hmzDerivRep Ω m u α t) 2 (volume.restrict Ω) := by
  rw [hmzDerivRep_of_mem α ht]
  exact (Classical.choose_spec (ht.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2

/-- **单项被 `H^m` 半范数控制**：成员时刻处，
`‖D^α u(t)‖_{L²} ≤ ‖u(t)‖_{H^m}`（`hmENorm` 是各阶 `L²` 半范数之和）。 -/
theorem eLpNorm_hmzDerivRep_le_hmENorm {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (α : ↥(listsUpTo (n := n) m)) {t : ℝ}
    (ht : MemHkOn m Ω (u t)) :
    eLpNorm (hmzDerivRep Ω m u α t) 2 (volume.restrict Ω) ≤ hmENorm Ω m (u t) := by
  rw [hmzDerivRep_of_mem α ht, hmz_hmENorm_eq ht, wkpENorm]
  exact Finset.single_le_sum
    (f := fun is : ↥(listsUpTo (n := n) m) =>
      eLpNorm (Classical.choose (ht.toMemWkpOn is.1 (mem_listsUpTo.mp is.2))) 2
        (volume.restrict Ω))
    (fun is _ => bot_le) (Finset.mem_attach _ α)

/-- **逐 `α` 弱导数类属于 `L²(0,T;L²(Ω))`**。

设 `u ∈ L²(0,T;H^m(Ω))`（`MemL2HmTime`），且 `t ↦ [D^α u t]` 强可测
（`hmeas`，见文件头的 `TODO(statement fixed)`）。则 `t ↦ [D^α u t]` 是
`L²(0,T;L²(Ω))` 的元素。

证明：`‖[D^α u t]‖ = (eLpNorm (D^α u t)).toReal ≤ (hmENorm Ω m (u t)).toReal`
（`norm_h1ZeroLp`、`eLpNorm_hmzDerivRep_le_hmENorm`），再用 `MemL2HmTime`
第二个合取项的 `L²` 界与 `eLpNorm_mono_ae_real`。 -/
theorem memLpTime_hmzDerivRep {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2HmTime Ω T m u)
    (α : ↥(listsUpTo (n := n) m))
    (hmeas : AEStronglyMeasurable (fun t => h1ZeroLp Ω (hmzDerivRep Ω m u α t))
      (volume.restrict (Set.Ioo 0 T))) :
    MemLpTime 2 T (fun t => h1ZeroLp Ω (hmzDerivRep Ω m u α t)) := by
  refine lt_of_le_of_lt (eLpNorm_mono_ae_real hmeas ?_) hu.2.1
  filter_upwards [hu.1] with t ht
  rw [norm_h1ZeroLp (memLp_hmzDerivRep α ht)]
  exact ENNReal.toReal_mono (ne_of_lt (hmENorm_lt_top ht))
    (eLpNorm_hmzDerivRep_le_hmENorm α ht)

end otherSpaces

end LeanProject.PDE
