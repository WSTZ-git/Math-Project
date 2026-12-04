import MathNote.PDE.TimeCalculus.BetterSpaceMapHneg1Bound

/-!
# `betterSpaceMap` 装配层（续 3）：`hmzHneg1Rep` 的**弱可测性**（`MemL2Hneg1Time` 第 3 项）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

`MemL2Hneg1Time Ω T G` 的第 3 个合取项是 `∀ w, AEMeasurable (fun t => G t w)`。
本文件对 `G = hmzHneg1Rep Ω m v α` 证明它。

## 关键设计

低阶分支原来写成 `fun t w => ∫_Ω (D^αv_t)·w`，对**不可测**的 `w` 无法证明
`t ↦ G t w` 可测（`MemL2Hneg1Time` 却要求对**任意** `w` 成立）。
现按 lead 批准改为 `fun t w => ∫_Ω (D^αv_t)·(h1ZeroLp Ω w)`：
`h1ZeroLp Ω w` 是 `w` 的 `L²` 类代表（对任意 `w` 都有定义、且**可测**），
而 `w ∈ MemWkp0On` 时它 `=ᵐ w`，故配对值与 `HasWeakDerivTimeHneg1` 的陈述都不变
（见 `BetterSpaceMapHneg1`、`BetterSpaceMapCommute` 的相应引理）。

## 两个分支的做法

* **低阶**：`G t w = ∫_Ω (D^αv_t)·(h1ZeroLp Ω w)`，`ψ := (h1ZeroLp Ω w : E → ℝ)`
  是 `L²` 元素的代表故可测；联合可测性取自 `MemL2HmTimeMeas` 的合取项 B
  （`hv.hmeas_uncurry`），用 `AEStronglyMeasurable.integral_prod_right'`。
* **临界阶**：`G t w = -weakPairingH1Zero Ω (D^{α.tail}v_t) (α.head) w`。
  若 `w ∈ MemWkpOn`，按砖③ 的定义展开成 `∫_Ω (D^{α.tail}v_t)·(∂_{α.head}w 的代表)`
  （`weakPairingH1Zero_apply`）后同上；若 `w ∉ MemWkpOn`，`weakPairingH1Zero` 取 `0`，
  函数恒为零故可测。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

set_option maxHeartbeats 1000000

/-! ## 一、联合可测性 ⟹ 固定试验函数下的积分可测 -/

/-- **`t ↦ ∫_Ω g(t,x)·ψ(x)` 强可测**：`g` 关于乘积测度联合强可测、`ψ` 可测时成立。

把 `(t,x) ↦ g t x * ψ x` 看成乘积测度上的强可测函数
（`Function.uncurry g` 乘上 `ψ ∘ snd`，后者由 `AEStronglyMeasurable.comp_snd`），
再用 `AEStronglyMeasurable.integral_prod_right'` 沿 `t` 积分。 -/
theorem aestronglyMeasurable_integral_mul_uncurry
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : AEStronglyMeasurable ψ (volume.restrict Ω)) :
    AEStronglyMeasurable (fun t => ∫ x in Ω, g t x * ψ x)
      (volume.restrict (Set.Ioo 0 T)) := by
  have hz : AEStronglyMeasurable
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) => g z.1 z.2 * ψ z.2)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Ω)) :=
    hg.mul hψ.comp_snd
  simpa using hz.integral_prod_right'

/-! ## 二、`hmzHneg1Rep` 的弱可测性 -/

/-- **`MemL2Hneg1Time` 第 3 项**：对**任意**函数 `w`，`t ↦ hmzHneg1Rep Ω m v α t w`
关于 `volume.restrict (Ioo 0 T)` 可测。 -/
theorem aemeasurable_hmzHneg1Rep {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemL2HmTimeMeas Ω T m v) (α : ↥(listsUpTo (n := n) (m + 1)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    AEMeasurable (fun t => hmzHneg1Rep Ω m v α t w)
      (volume.restrict (Set.Ioo 0 T)) := by
  classical
  by_cases hcase : α.1.length = m + 1
  · -- 临界阶
    rw [hmzHneg1Rep_of_length_eq hcase]
    show AEMeasurable (fun t =>
      -weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hcase) t)
        (α.1.head (ne_nil_of_length_eq_succ hcase)) w) _
    by_cases hw : MemWkpOn 2 1 Ω w
    · -- `w ∈ W^{1,2}`：按砖③ 的定义展开成积分
      set ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
        Classical.choose (hw [α.1.head (ne_nil_of_length_eq_succ hcase)]
          (length_singleton_le_one _)) with hψdef
      have hψ : AEStronglyMeasurable ψ (volume.restrict Ω) :=
        ((Classical.choose_spec (hw [α.1.head (ne_nil_of_length_eq_succ hcase)]
          (length_singleton_le_one _))).2).aestronglyMeasurable
      have hfun : (fun t => -weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hcase) t)
            (α.1.head (ne_nil_of_length_eq_succ hcase)) w)
          = fun t => -(∫ x in Ω, hmzDerivRep Ω m v (tailIdx hcase) t x * ψ x) := by
        funext t
        rw [weakPairingH1Zero_apply hw]
      rw [hfun]
      exact (aestronglyMeasurable_integral_mul_uncurry
        (hv.hmeas_uncurry (tailIdx hcase)) hψ).neg.aemeasurable
    · -- `w ∉ W^{1,2}`：`weakPairingH1Zero` 取 `0`
      have hzero : (fun t => -weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hcase) t)
            (α.1.head (ne_nil_of_length_eq_succ hcase)) w) = fun _ => 0 := by
        funext t
        rw [weakPairingH1Zero, dite_eq_right hw, neg_zero]
      rw [hzero]
      exact aemeasurable_const
  · -- 低阶：`∫_Ω (D^αv_t)·(h1ZeroLp Ω w)`，第二个因子是 `L²` 类的可测代表
    rw [hmzHneg1Rep_of_length_lt hcase]
    set idx : ↥(listsUpTo (n := n) m) :=
      ⟨α.1, mem_listsUpTo.mpr (by have := length_le_of_mem_listsUpTo α.2; omega)⟩ with hidx
    show AEMeasurable (fun t => ∫ x in Ω, hmzDerivRep Ω m v idx t x *
      (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x) _
    exact (aestronglyMeasurable_integral_mul_uncurry (hv.hmeas_uncurry idx)
      (Lp.memLp (h1ZeroLp Ω w)).aestronglyMeasurable).aemeasurable

end otherSpaces

end LeanProject.PDE
