import MathNote.PDE.TimeCalculus.BetterSpaceMapL2Data

/-!
# 单 α 时间弱导数的前两步（(2) 的第 1–2 步）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`）。

对 `α`（`|α| ≤ m+2`）、`φ ∈ C_c^∞(0,T)`、`w ∈ C_c^∞(Ω)`：

`∫_t φ'(t) ∫_Ω (D^αu(t)) w = -(-1)^|α| ∫_t φ(t) ∫_Ω v(t) (D^{α.reverse}w)`

* 第 1 步（空间 byParts，对 a.e. `t`）：取 `is := α` 的 `HasWeakDerivByParts`，
  试验函数是 `iterDeriv w α.reverse`，得
  `∫_Ω (D^αu) w = (-1)^|α| ∫_Ω u (iterDeriv w α.reverse)`；
* 第 2 步（时间恒等式）：`HasWeakDerivTimeAgainst` 取试验 `Φ := iterDeriv w α.reverse`
  （`C_c^∞` 由 `contDiff_iterDeriv` / `hasCompactSupport_iterDeriv` 保持）。

第 3 步（砖②，把 `∫_Ω v Φ` 化成 `(-1)^m ∫ (D^{α.tail}v)(∂_{α.head}w)`）留给
`BetterSpaceMapDerivIdentity` 的后续：`α.reverse = α.head :: α.tail.reverse`，
`α.reverse.dropLast` 的反转是 `α.tail`（`List.dropLast_reverse`）。

**a.e. 过滤注意**：byParts 需要 `u t ∈ H^{m+2}`，而时间恒等式那一侧只需要 `v t`
可积；本文件的 a.e. 集用 `hu.1`（`u` 的成员性）即可，`Φ` 侧不依赖 `v` 的成员性。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-- **(2) 第 1–2 步**：`D^αu` 的时间弱导数（对 `C_c^∞` 试验）等于
`(-1)^|α|` 乘 `v` 与 `D^{α.reverse}w` 的配对。 -/
theorem hasWeakDerivTime_iterDeriv_raw {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTime Ω T (m + 2) u)
    (hderiv : HasWeakDerivTimeAgainst Ω T u v)
    (α : ↥(listsUpTo (n := n) (m + 2)))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hcφ : HasCompactSupport φ)
    (hsubφ : Function.support φ ⊆ Set.Ioo 0 T)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : TestFunction Ω w) :
    (∫ t in Set.Ioo 0 T, deriv φ t *
        (∫ x in Ω, hmzDerivRep Ω (m + 2) u α t x * w x)) =
      -((-1 : ℝ) ^ α.1.length *
        ∫ t in Set.Ioo 0 T, φ t * (∫ x in Ω, v t x * iterDeriv w α.1.reverse x)) := by
  classical
  -- `Φ := D^{α.reverse}w` 仍是试验函数
  have hΦcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv w α.1.reverse) :=
    contDiff_iterDeriv hw.contDiff α.1.reverse
  have hΦc : HasCompactSupport (iterDeriv w α.1.reverse) :=
    hasCompactSupport_iterDeriv hw.hasCompactSupport α.1.reverse
  have hΦs : tsupport (iterDeriv w α.1.reverse) ⊆ Ω :=
    (tsupport_iterDeriv_subset' α.1.reverse).trans hw.tsupport_subset
  -- 第 2 步：时间恒等式
  have htime := hderiv φ hφ hcφ hsubφ (iterDeriv w α.1.reverse) ⟨hΦcd, hΦc, hΦs⟩
  -- 第 1 步：逐 a.e. `t` 的空间 byParts
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (∫ x in Ω, hmzDerivRep Ω (m + 2) u α t x * w x)
        = (-1 : ℝ) ^ α.1.length * (∫ x in Ω, u t x * iterDeriv w α.1.reverse x) := by
    filter_upwards [hu.1] with t htu
    have hmem : MemHkOn (m + 2) Ω (u t) := htu.toMemWkpOn
    have hder : HasWeakDerivMulti (u t) α.1 (hmzDerivRep Ω (m + 2) u α t) := by
      rw [hmzDerivRep_of_mem α hmem]
      exact (Classical.choose_spec (hmem.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1
    have hbp := extHasWeakDerivMultiOn.integral_byParts α.1
      (hmzDerivRep Ω (m + 2) u α t) (extHasWeakDerivMultiOn.of_hasWeakDerivMulti hder)
      w hw.contDiff hw.hasCompactSupport hw.tsupport_subset
    -- 全空间积分与 `Ω` 上积分一致
    have h1 : ∫ x, u t x * iterDeriv w α.1.reverse x
        = ∫ x in Ω, u t x * iterDeriv w α.1.reverse x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hΦs h)), mul_zero]).symm
    have h2 : ∫ x, hmzDerivRep Ω (m + 2) u α t x * w x
        = ∫ x in Ω, hmzDerivRep Ω (m + 2) u α t x * w x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport
          (fun h => hx (hw.tsupport_subset h)), mul_zero]).symm
    rw [h1, h2] at hbp
    have hc2 : ((-1 : ℝ) ^ α.1.length) * ((-1 : ℝ) ^ α.1.length) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow (show Even (α.1.length + α.1.length) from ⟨α.1.length, rfl⟩)
    calc (∫ x in Ω, hmzDerivRep Ω (m + 2) u α t x * w x)
        = (-1 : ℝ) ^ α.1.length *
            ((-1 : ℝ) ^ α.1.length *
              ∫ x in Ω, hmzDerivRep Ω (m + 2) u α t x * w x) := by
          rw [← mul_assoc, hc2, one_mul]
      _ = (-1 : ℝ) ^ α.1.length *
            (∫ x in Ω, u t x * iterDeriv w α.1.reverse x) := by
          rw [← hbp]
  calc (∫ t in Set.Ioo 0 T, deriv φ t *
        (∫ x in Ω, hmzDerivRep Ω (m + 2) u α t x * w x))
      = ∫ t in Set.Ioo 0 T, deriv φ t *
          ((-1 : ℝ) ^ α.1.length *
            (∫ x in Ω, u t x * iterDeriv w α.1.reverse x)) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with t ht
        rw [ht]
    _ = (-1 : ℝ) ^ α.1.length *
          (∫ t in Set.Ioo 0 T, deriv φ t *
            (∫ x in Ω, u t x * iterDeriv w α.1.reverse x)) := by
        rw [← integral_const_mul]
        congr 1
        funext t
        ring
    _ = (-1 : ℝ) ^ α.1.length *
          (-(∫ t in Set.Ioo 0 T, φ t *
            (∫ x in Ω, v t x * iterDeriv w α.1.reverse x))) := by
        rw [htime]
    _ = -((-1 : ℝ) ^ α.1.length *
          ∫ t in Set.Ioo 0 T, φ t *
            (∫ x in Ω, v t x * iterDeriv w α.1.reverse x)) := by
        ring

end otherSpaces

end LeanProject.PDE
