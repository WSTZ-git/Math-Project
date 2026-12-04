import MathNote.PDE.TimeCalculus.BetterSpaceMapHneg1

/-!
# `betterSpaceMap` 装配层（续）：低阶 `|α| ≤ m` 与统一结论

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

`BetterSpaceMapHneg1.hasWeakDerivTimeHneg1_hmzHneg1Rep` 只覆盖临界阶 `|α| = m+1`
（那里必须用泛函载体 `weakPairingH1Zero`，因为 `D^αv` 落在 `H^{m-1}` 而非 `L²`）。
`BetterSpaceMapAssembly.betterSpaceMap_assembly` 还需要 `|α| ≤ m` 的各阶，那里
`D^αv ∈ L²` 可用，函数配对成立。

## 本文件交付

1. **`hasWeakDerivTimeAgainst_deriv`（交换性）**：若 `v` 是 `u` 的时间弱导数，则对
   `|α| ≤ m`，`D^αv` 是 `D^αu` 的时间弱导数（`HasWeakDerivTimeAgainst`）。即「空间弱导数
   与时间弱导数可交换」。证明只用测试函数上的两次空间分部积分：

   * 对 `u(t) ∈ H^{m+2}`：`∫_Ω u_t·(D^{α.reverse}w) = (-1)^{|α|} ∫_Ω (D^αu_t)·w`
     （`extHasWeakDerivMultiOn.integral_byParts`，试验函数取 `w`）；
   * 用 `hderiv`，试验函数取 `D^{α.reverse}w = iterDeriv w α.reverse`（仍是 `C_c^∞`）；
   * 对 `v(t) ∈ H^m`：`∫_Ω v_t·(D^{α.reverse}w) = (-1)^{|α|} ∫_Ω (D^αv_t)·w`（同一条）。

   `u` 侧要再乘一次 `(-1)^{|α|}`（`(-1)^{2|α|} = 1`）才能把符号翻到 `∫_Ω (D^αu_t)·w` 上；
   `v` 侧的 byParts **正好**给 `∫_Ω v_t·(D^{α.reverse}w) = (-1)^{|α|}·∫_Ω (D^αv_t)·w`，
   无需再翻。合并后两次 `(-1)^{|α|}` 抵消，右端就是 `-(∫_t φ·∫_Ω (D^αv_t)·w)`。

2. **`hasWeakDerivTimeHneg1_hmzHneg1Rep_lt`**：低阶的 `HasWeakDerivTimeHneg1`。
   `hmzHneg1Rep` 的低阶分支正是 `fun t w => ∫ x in Ω, D^αv_t x * w x`，与交换性引理
   逐字同形（`HasWeakDerivTimeHneg1` 就是「函数配对」被读成「泛函」）。

3. **`hasWeakDerivTimeHneg1_hmzHneg1Rep_all`**：**统一结论**——对一切
   `α : ↥(listsUpTo (m+1))`（即 `|α| ≤ m+1`），`D^αu` 的时间弱导数就是
   `hmzHneg1Rep Ω m v α`。这是 `betterSpaceMap_assembly` 逐 `α` 所需的**全部**前提
   （配合 `memHneg1_hmzHneg1Rep`：每个时刻都是 `H^{-1}` 元素）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

set_option maxHeartbeats 1000000

/-! ## 一、空间弱导数与时间弱导数可交换（低阶 `|α| ≤ m`） -/

/-- **交换性**：`|α| ≤ m` 时，若 `v` 是 `u` 的时间弱导数，则 `D^αv` 是 `D^αu` 的时间弱导数。

证明结构见文件头：对 a.e. `t` 各用一次 `extHasWeakDerivMultiOn.integral_byParts`
（试验函数都是 `w`），夹住 `hderiv`（试验函数取 `iterDeriv w α.reverse`）。 -/
theorem hasWeakDerivTimeAgainst_deriv {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTime Ω T (m + 2) u)
    (hv : MemL2HmZeroTime Ω T m v)
    (hderiv : HasWeakDerivTimeAgainst Ω T u v)
    (α : ↥(listsUpTo (n := n) m)) :
    HasWeakDerivTimeAgainst Ω T
      (fun t => hmzDerivRep Ω (m + 2) u
        (hmzSuccIdx (α := α.1) (m := m) (by have := length_le_of_mem_listsUpTo α.2; omega)) t)
      (fun t => hmzDerivRep Ω m v α t) := by
  classical
  intro φ hφ hcφ hsubφ w hw
  -- `u` 侧的指标（`|α| ≤ m ≤ m+2`）
  set aidxU : ↥(listsUpTo (n := n) (m + 2)) :=
    hmzSuccIdx (α := α.1) (m := m) (by have := length_le_of_mem_listsUpTo α.2; omega) with haidxU
  -- 试验函数 `D^{α.reverse}w` 仍是 `C_c^∞(Ω)`
  have hW₀cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv w α.1.reverse) :=
    contDiff_iterDeriv hw.contDiff α.1.reverse
  have hW₀c : HasCompactSupport (iterDeriv w α.1.reverse) :=
    hasCompactSupport_iterDeriv hw.hasCompactSupport α.1.reverse
  have hW₀s : tsupport (iterDeriv w α.1.reverse) ⊆ Ω :=
    (tsupport_iterDeriv_subset' α.1.reverse).trans hw.tsupport_subset
  -- 符号平方：`(-1)^{|α|} * (-1)^{|α|} = 1`
  have hc2 : ((-1 : ℝ) ^ α.1.length) * ((-1 : ℝ) ^ α.1.length) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨α.1.length, rfl⟩
  -- (1) a.e. `t`：`u` 侧的 byParts，符号翻到 `∫_Ω (D^αu_t)·w` 上
  have hae1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (∫ x in Ω, hmzDerivRep Ω (m + 2) u aidxU t x * w x)
        = (-1 : ℝ) ^ α.1.length * (∫ x in Ω, u t x * iterDeriv w α.1.reverse x) := by
    filter_upwards [hu.1] with t ht
    have hmemHk : MemHkOn (m + 2) Ω (u t) := ht.toMemWkpOn
    have hder : HasWeakDerivMulti (u t) α.1 (hmzDerivRep Ω (m + 2) u aidxU t) := by
      rw [hmzDerivRep_of_mem aidxU hmemHk]
      exact (Classical.choose_spec
        (hmemHk.toMemWkpOn aidxU.1 (mem_listsUpTo.mp aidxU.2))).1
    have hbp := extHasWeakDerivMultiOn.integral_byParts α.1
      (hmzDerivRep Ω (m + 2) u aidxU t) (extHasWeakDerivMultiOn.of_hasWeakDerivMulti hder)
      w hw.contDiff hw.hasCompactSupport hw.tsupport_subset
    have h1 : ∫ x, u t x * iterDeriv w α.1.reverse x
        = ∫ x in Ω, u t x * iterDeriv w α.1.reverse x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hW₀s h)), mul_zero]).symm
    have h2 : ∫ x, hmzDerivRep Ω (m + 2) u aidxU t x * w x
        = ∫ x in Ω, hmzDerivRep Ω (m + 2) u aidxU t x * w x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport
          (fun h => hx (hw.tsupport_subset h)), mul_zero]).symm
    rw [h1, h2] at hbp
    calc (∫ x in Ω, hmzDerivRep Ω (m + 2) u aidxU t x * w x)
        = (-1 : ℝ) ^ α.1.length *
            ((-1 : ℝ) ^ α.1.length *
              ∫ x in Ω, hmzDerivRep Ω (m + 2) u aidxU t x * w x) := by
          rw [← mul_assoc, hc2, one_mul]
      _ = (-1 : ℝ) ^ α.1.length *
            (∫ x in Ω, u t x * iterDeriv w α.1.reverse x) := by rw [← hbp]
  -- (2) a.e. `t`：`v` 侧的 byParts（方向正好是所需的）
  have hae2 : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (∫ x in Ω, v t x * iterDeriv w α.1.reverse x)
        = (-1 : ℝ) ^ α.1.length * (∫ x in Ω, hmzDerivRep Ω m v α t x * w x) := by
    filter_upwards [hv.1] with t ht
    have hmemHk : MemHkOn m Ω (v t) := ht.toMemWkpOn
    have hder : HasWeakDerivMulti (v t) α.1 (hmzDerivRep Ω m v α t) := by
      rw [hmzDerivRep_of_mem α hmemHk]
      exact (Classical.choose_spec (hmemHk.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1
    have hbp := extHasWeakDerivMultiOn.integral_byParts α.1
      (hmzDerivRep Ω m v α t) (extHasWeakDerivMultiOn.of_hasWeakDerivMulti hder)
      w hw.contDiff hw.hasCompactSupport hw.tsupport_subset
    have h1 : ∫ x, v t x * iterDeriv w α.1.reverse x
        = ∫ x in Ω, v t x * iterDeriv w α.1.reverse x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hW₀s h)), mul_zero]).symm
    have h2 : ∫ x, hmzDerivRep Ω m v α t x * w x
        = ∫ x in Ω, hmzDerivRep Ω m v α t x * w x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport
          (fun h => hx (hw.tsupport_subset h)), mul_zero]).symm
    rwa [h1, h2] at hbp
  -- (3) 左侧时间积分：提出 `(-1)^{|α|}`
  have hstep1 : (∫ t in Set.Ioo 0 T, deriv φ t *
        (∫ x in Ω, hmzDerivRep Ω (m + 2) u aidxU t x * w x))
      = (-1 : ℝ) ^ α.1.length * (∫ t in Set.Ioo 0 T, deriv φ t *
          (∫ x in Ω, u t x * iterDeriv w α.1.reverse x)) := by
    calc (∫ t in Set.Ioo 0 T, deriv φ t *
          (∫ x in Ω, hmzDerivRep Ω (m + 2) u aidxU t x * w x))
        = ∫ t in Set.Ioo 0 T, deriv φ t *
            ((-1 : ℝ) ^ α.1.length *
              (∫ x in Ω, u t x * iterDeriv w α.1.reverse x)) := by
          refine integral_congr_ae ?_
          filter_upwards [hae1] with t ht
          rw [ht]
      _ = (-1 : ℝ) ^ α.1.length * (∫ t in Set.Ioo 0 T, deriv φ t *
            (∫ x in Ω, u t x * iterDeriv w α.1.reverse x)) := by
          rw [← integral_const_mul]
          congr 1
          funext t
          ring
  -- (4) 右侧时间积分：提出 `(-1)^{|α|}`
  have hstep2 : (∫ t in Set.Ioo 0 T, φ t *
        (∫ x in Ω, v t x * iterDeriv w α.1.reverse x))
      = (-1 : ℝ) ^ α.1.length * (∫ t in Set.Ioo 0 T, φ t *
          (∫ x in Ω, hmzDerivRep Ω m v α t x * w x)) := by
    calc (∫ t in Set.Ioo 0 T, φ t * (∫ x in Ω, v t x * iterDeriv w α.1.reverse x))
        = ∫ t in Set.Ioo 0 T, φ t *
            ((-1 : ℝ) ^ α.1.length *
              (∫ x in Ω, hmzDerivRep Ω m v α t x * w x)) := by
          refine integral_congr_ae ?_
          filter_upwards [hae2] with t ht
          rw [ht]
      _ = (-1 : ℝ) ^ α.1.length * (∫ t in Set.Ioo 0 T, φ t *
            (∫ x in Ω, hmzDerivRep Ω m v α t x * w x)) := by
          rw [← integral_const_mul]
          congr 1
          funext t
          ring
  -- (5) `hderiv` 用在试验函数 `D^{α.reverse}w` 上
  have htime := hderiv φ hφ hcφ hsubφ (iterDeriv w α.1.reverse) ⟨hW₀cd, hW₀c, hW₀s⟩
  -- (6) 合并：两次 `(-1)^{|α|}` 抵消
  calc (∫ t in Set.Ioo 0 T, deriv φ t *
        (∫ x in Ω, hmzDerivRep Ω (m + 2) u aidxU t x * w x))
      = (-1 : ℝ) ^ α.1.length * (∫ t in Set.Ioo 0 T, deriv φ t *
          (∫ x in Ω, u t x * iterDeriv w α.1.reverse x)) := hstep1
    _ = (-1 : ℝ) ^ α.1.length * (-(∫ t in Set.Ioo 0 T, φ t *
          (∫ x in Ω, v t x * iterDeriv w α.1.reverse x))) := by rw [htime]
    _ = (-1 : ℝ) ^ α.1.length * (-((-1 : ℝ) ^ α.1.length * (∫ t in Set.Ioo 0 T, φ t *
          (∫ x in Ω, hmzDerivRep Ω m v α t x * w x)))) := by rw [hstep2]
    _ = -(∫ t in Set.Ioo 0 T, φ t *
          (∫ x in Ω, hmzDerivRep Ω m v α t x * w x)) := by
        rw [mul_neg, ← mul_assoc, hc2, one_mul]

/-! ## 二、低阶的 `HasWeakDerivTimeHneg1` -/

/-- **低阶情形**：`|α| ≠ m+1`（即 `|α| ≤ m`）时，`D^αu` 的时间弱导数就是
`hmzHneg1Rep Ω m v α`（其低阶分支是 `fun t w => ∫_Ω (D^αv_t)·(h1ZeroLp Ω w)`）。

两步：

1. **交换性**（`hasWeakDerivTimeAgainst_deriv`）给 `C_c^∞` 检验的恒等式；
2. **检验类延拓**（3c，`hasWeakDerivTimeAgainst_of_memWkp0On`）把它推到 `H^1_0`；
3. 最后用 `h1ZeroLp_coeFn_ae_eq`（`w ∈ H^1_0 ⇒ w ∈ L²`）把内层配对
   `∫_Ω (D^αv_t)·(h1ZeroLp Ω w)` 换回 `∫_Ω (D^αv_t)·w`。

为什么低阶分支写成 `h1ZeroLp Ω w` 而不是直接 `w`：`MemL2Hneg1Time` 的第 3 条要求
对**任意** `w` 都有 `AEMeasurable (fun t => G t w)`，而 `∫_Ω (D^αv_t)·w` 对不可测的 `w`
无法证明可测；取 `L²` 类的可测代表 `h1ZeroLp Ω w` 后可由联合可测直接得。 -/
theorem hasWeakDerivTimeHneg1_hmzHneg1Rep_lt {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTimeMeas Ω T (m + 2) u)
    (hv : MemL2HmZeroTimeMeas Ω T m v)
    (hderiv : HasWeakDerivTimeAgainst Ω T u v)
    (α : ↥(listsUpTo (n := n) (m + 1))) (hα : α.1.length ≠ m + 1) :
    HasWeakDerivTimeHneg1 Ω T
      (hmzDerivRep Ω (m + 2) u (hmzSuccIdx (α := α.1) (m := m)
        (length_le_of_mem_listsUpTo α.2)))
      (hmzHneg1Rep Ω m v α) := by
  -- 固定两个指标，避免巨型 `show` 反复展开
  set αU : ↥(listsUpTo (n := n) (m + 2)) :=
    hmzSuccIdx (α := α.1) (m := m) (length_le_of_mem_listsUpTo α.2) with hαU
  set αV : ↥(listsUpTo (n := n) m) :=
    hmzPredIdx (α := α.1) (m := m) (by have := length_le_of_mem_listsUpTo α.2; omega) with hαV
  rw [hmzHneg1Rep_of_length_lt hα]
  show HasWeakDerivTimeHneg1 Ω T (hmzDerivRep Ω (m + 2) u αU)
    (fun t w => ∫ x in Ω, hmzDerivRep Ω m v αV t x *
      (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x)
  -- (1) 交换性（`C_c^∞` 检验的恒等式）
  have hcomm : HasWeakDerivTimeAgainst Ω T (fun t => hmzDerivRep Ω (m + 2) u αU t)
      (fun t => hmzDerivRep Ω m v αV t) :=
    hasWeakDerivTimeAgainst_deriv hu.toMemL2HmZeroTime hv.toMemL2HmZeroTime hderiv αV
  -- (2) 检验类延拓：`C_c^∞ ⟹ H^1_0`（3c）
  intro φ hφ hcφ hsubφ w hw
  obtain ⟨h1, h2, h3⟩ := hu.toMemL2HmTimeMeas.toL2Data αU
  obtain ⟨h4, h5, h6⟩ := hv.toMemL2HmTimeMeas.toL2Data αV
  have h3c := hasWeakDerivTimeAgainst_of_memWkp0On h1 h2 h3 h4 h5 h6 hcomm φ hφ hcφ hsubφ w hw
  -- (3) `h1ZeroLp Ω w =ᵐ w`（`w ∈ H^1_0 ⇒ w ∈ L²`）⇒ 内层配对一致
  have hinter : ∀ t, (∫ x in Ω, hmzDerivRep Ω m v αV t x *
        (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x)
      = ∫ x in Ω, hmzDerivRep Ω m v αV t x * w x := fun t =>
    integral_mul_congr_ae_restrict (h1ZeroLp_coeFn_ae_eq (MemWkpOn.memLp hw.toMemWkpOn))
  rw [show (∫ t in Set.Ioo 0 T, φ t * ∫ x in Ω, hmzDerivRep Ω m v αV t x *
        (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x)
      = ∫ t in Set.Ioo 0 T, φ t * ∫ x in Ω, hmzDerivRep Ω m v αV t x * w x from by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show φ t * (∫ x in Ω, hmzDerivRep Ω m v αV t x *
        (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x)
      = φ t * (∫ x in Ω, hmzDerivRep Ω m v αV t x * w x)
    rw [hinter t]]
  exact h3c

/-- **装配层统一结论**：对一切 `α : ↥(listsUpTo (m+1))`（即 `|α| ≤ m+1`），
`D^αu` 的时间弱导数（作为 `H^{-1}(Ω)` 值函数）就是 `hmzHneg1Rep Ω m v α`。

按 `|α| = m+1` 分支：临界阶用 `hasWeakDerivTimeHneg1_hmzHneg1Rep`
（泛函载体 `weakPairingH1Zero`），低阶用 `hasWeakDerivTimeHneg1_hmzHneg1Rep_lt`
（函数配对 + 空间/时间弱导数的交换性）。配合 `memHneg1_hmzHneg1Rep`，
这给出了 `betterSpaceMap_assembly` 逐 `α` 所需的**全部**前提。 -/
theorem hasWeakDerivTimeHneg1_hmzHneg1Rep_all {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTimeMeas Ω T (m + 2) u)
    (hv : MemL2HmZeroTimeMeas Ω T m v)
    (hderiv : HasWeakDerivTimeAgainst Ω T u v)
    (α : ↥(listsUpTo (n := n) (m + 1))) :
    HasWeakDerivTimeHneg1 Ω T
      (hmzDerivRep Ω (m + 2) u (hmzSuccIdx (α := α.1) (m := m)
        (length_le_of_mem_listsUpTo α.2)))
      (hmzHneg1Rep Ω m v α) := by
  by_cases hα : α.1.length = m + 1
  · exact hasWeakDerivTimeHneg1_hmzHneg1Rep hu hv hderiv α hα
  · exact hasWeakDerivTimeHneg1_hmzHneg1Rep_lt hu hv hderiv α hα

end otherSpaces

end LeanProject.PDE
