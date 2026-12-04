import MathNote.PDE.TimeCalculus.BetterSpaceMapCommute

/-!
# `betterSpaceMap` 装配层（续 2）：`hneg1ENorm` 的上界工具与 `hmzHneg1Rep` 的界

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

`MemL2Hneg1Time Ω T G` 的第 2 个合取项是 `MemLp (fun t => (hneg1ENorm Ω (G t)).toReal) 2`。
本文件把「逐点 `H^{-1}` 范数的界」这一半补齐。

## 交付

1. **`hneg1ENorm_le_of_abs_le`**（通用 `sSup` 工具）：若对一切 `u ∈ H^1_0(Ω)` 有
   `|f u| ≤ C‖u‖_{H^1}`（`C ≥ 0`），则 `hneg1ENorm Ω f ≤ ofReal C`。
   `hneg1ENorm` 是 `sSup`（`OtherSpaces.lean:245`），用 `sSup_le` 逐元估计即得；
   `ℝ≥0∞` 有底 `0`，故 `sSup_le` **不需要**非空性（与 `hneg1ENorm_zero` 的现有证法一致）。

2. **`hneg1ENorm_congr_on_memWkp0On`**：`hneg1ENorm` 只依赖泛函在 `H^1_0(Ω)` 上的取值
   （`sSup` 的定义集只在 `MemWkp0On` 元素上量化）。用来在
   「`w ↦ ∫_Ω f·(h1ZeroLp Ω w)`」与 `ofL2 Ω f` 之间搬运范数。

3. **`hneg1ENorm_weakPairingH1Zero_le`**（含带负号版本）：砖③ 的配对泛函
   `w ↦ ±weakPairingH1Zero Ω g i w` 满足
   `hneg1ENorm Ω (…) ≤ ofReal ((eLpNorm g 2 (volume.restrict Ω)).toReal)`（`g ∈ L²`），
   依据砖③ 的定量估计 `abs_weakPairingH1Zero_le`。

   低阶分支用的 `w ↦ ∫_Ω f·w` 不必新证：`OtherSpaces.hneg1ENorm_ofL2_le`（:2294）
   已给更强的 `hneg1ENorm Ω (ofL2 Ω f) ≤ eLpNorm f 2 (volume.restrict Ω)`（`ℝ≥0∞` 层）。

4. **`hneg1ENorm_hmzHneg1Rep_le`**：把 1–3 用到 `hmzHneg1Rep` 的两个分支上，得

   `hneg1ENorm Ω (hmzHneg1Rep Ω m v α t) ≤ ofReal ((hmENorm Ω m (v t)).toReal)`（a.e. `t`），

   依据 `eLpNorm_hmzDerivRep_le_hmENorm`（单项 ≤ 半范数和）。

## 仍然缺的一半（精确）

上面给的是 `hneg1ENorm` 的**上界**。要得到 `MemL2Hneg1Time` 第 2 项所需的
`MemLp (fun t => (hneg1ENorm Ω (G t)).toReal) 2`，还需要 `t ↦ (hneg1ENorm Ω (G t)).toReal`
的**可测性**：`hneg1ENorm` 是 `sSup`，可测性要么来自 **可数**上确界（需 `H^1_0(Ω)` 可分，
本库 `Lp` 缺 `SeparableSpace`），要么来自 `hneg1ENorm` 在 `weakPairingH1Zero` 型泛函上的
**精确值**（那需要构造饱和 `∂ᵢu = g/‖g‖` 且 `‖u‖_{H^1} ≤ 1` 的试验函数）。
两条都比本文件重；`MoreCalculusDone.lean` 里若构造过 `MemL2Hneg1Time` 的实例，
优先照抄它的做法（见交付报告）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

set_option maxHeartbeats 1000000

/-! ## 一、通用 `sSup` 工具 -/

/-- **`hneg1ENorm` 的上界**：若对一切 `u ∈ H^1_0(Ω)` 有 `|f u| ≤ C‖u‖_{H^1}`，则
`‖f‖_{H^{-1}} ≤ C`。

`hneg1ENorm Ω f = sSup {ofReal |f u| : u ∈ H^1_0, ‖u‖_{H^1} ≤ 1}`；对集合中每个元素用
`|f u| ≤ C‖u‖ ≤ C·1 = C`，再 `sSup_le`。`ℝ≥0∞` 有底，故无需求非空性。 -/
theorem hneg1ENorm_le_of_abs_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkp0On 2 1 Ω u),
      |f u| ≤ C * (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal) :
    hneg1ENorm Ω f ≤ ENNReal.ofReal C := by
  apply sSup_le
  rintro r ⟨u, hu, hu1, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  calc |f u| ≤ C * (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal := h u hu
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hu1 hC
    _ = C := mul_one C

/-- **`hneg1ENorm` 只依赖泛函在 `H^1_0(Ω)` 上的取值**：若两个泛函在一切
`MemWkp0On 2 1 Ω u` 上相等，则它们的 `H^{-1}` 范数相等。

`hneg1ENorm` 的定义集里，「`∃ u hu`」的 `hu` 就是 `MemWkp0On` 的证明，且
`r = ofReal |f u|`；把 `f u` 换成 `g u` 即得集合相等。 -/
theorem hneg1ENorm_congr_on_memWkp0On {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (h : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, MemWkp0On 2 1 Ω u → f u = g u) :
    hneg1ENorm Ω f = hneg1ENorm Ω g := by
  have hset : {r : ℝ≥0∞ |
        ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkp0On 2 1 Ω u),
          (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal ≤ 1 ∧ r = ENNReal.ofReal |f u|}
      = {r : ℝ≥0∞ |
        ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkp0On 2 1 Ω u),
          (wkpENorm 2 1 Ω u hu.toMemWkpOn).toReal ≤ 1 ∧ r = ENNReal.ofReal |g u|} := by
    ext r
    constructor
    · rintro ⟨u, hu, h1, rfl⟩
      exact ⟨u, hu, h1, by rw [h u hu]⟩
    · rintro ⟨u, hu, h1, rfl⟩
      exact ⟨u, hu, h1, by rw [h u hu]⟩
  rw [hneg1ENorm, hneg1ENorm, hset]

/-! ## 二、砖③ 配对泛函的 `H^{-1}` 范数界 -/

/-- **`weakPairingH1Zero` 的 `H^{-1}` 范数界**：`g ∈ L²(Ω)` 时
`‖w ↦ weakPairingH1Zero Ω g i w‖_{H^{-1}} ≤ ‖g‖_{L²}`。

依据砖③ 的定量估计 `abs_weakPairingH1Zero_le`（`|⟨G, w⟩| ≤ ‖g‖_{L²}‖w‖_{H^1}`）。 -/
theorem hneg1ENorm_weakPairingH1Zero_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hg : MemLp g 2 (volume.restrict Ω)) :
    hneg1ENorm Ω (weakPairingH1Zero Ω g i)
      ≤ ENNReal.ofReal ((eLpNorm g 2 (volume.restrict Ω)).toReal) :=
  hneg1ENorm_le_of_abs_le ENNReal.toReal_nonneg
    fun u hu => abs_weakPairingH1Zero_le (w := u) hg hu.toMemWkpOn

/-- **带负号的版本**：`hmzHneg1Rep` 的临界阶分支带 `-`，而范数对取负不变
（逐元用 `abs_neg`）。 -/
theorem hneg1ENorm_neg_weakPairingH1Zero_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hg : MemLp g 2 (volume.restrict Ω)) :
    hneg1ENorm Ω (fun w => -weakPairingH1Zero Ω g i w)
      ≤ ENNReal.ofReal ((eLpNorm g 2 (volume.restrict Ω)).toReal) := by
  refine hneg1ENorm_le_of_abs_le ENNReal.toReal_nonneg fun u hu => ?_
  show |-(weakPairingH1Zero Ω g i u)| ≤ _
  rw [abs_neg]
  exact abs_weakPairingH1Zero_le (w := u) hg hu.toMemWkpOn

/-! ## 三、`hmzHneg1Rep` 的逐点 `H^{-1}` 范数界 -/

/-- **`hmzHneg1Rep` 的 `H^{-1}` 范数界**：a.e. `t`（`v t ∈ H^m` 的时刻）有

`hneg1ENorm Ω (hmzHneg1Rep Ω m v α t) ≤ ofReal (‖v t‖_{H^m})`。

两个分支分别用 `hneg1ENorm_neg_weakPairingH1Zero_le`（临界阶）与
`hneg1ENorm_congr_on_memWkp0On` + `hneg1ENorm_ofL2_le`（低阶，把
`w ↦ ∫_Ω f·(h1ZeroLp Ω w)` 换成 `ofL2 Ω f`）；
再用「单项 ≤ 半范数和」`eLpNorm_hmzDerivRep_le_hmENorm` 换成 `hmENorm`。 -/
theorem hneg1ENorm_hmzHneg1Rep_le {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T : ℝ} {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemL2HmZeroTime Ω T m v) (α : ↥(listsUpTo (n := n) (m + 1))) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      hneg1ENorm Ω (hmzHneg1Rep Ω m v α t)
        ≤ ENNReal.ofReal ((hmENorm Ω m (v t)).toReal) := by
  filter_upwards [hv.1] with t ht
  have hmemHk : MemHkOn m Ω (v t) := ht.toMemWkpOn
  have htop : hmENorm Ω m (v t) ≠ ⊤ := ne_of_lt (hmENorm_lt_top hmemHk)
  by_cases hcase : α.1.length = m + 1
  · -- 临界阶：`-weakPairingH1Zero`
    rw [hmzHneg1Rep_of_length_eq hcase]
    refine (hneg1ENorm_neg_weakPairingH1Zero_le
      (memLp_hmzDerivRep_all (tailIdx hcase) t)).trans ?_
    exact ENNReal.ofReal_le_ofReal
      (ENNReal.toReal_mono htop (eLpNorm_hmzDerivRep_le_hmENorm (tailIdx hcase) hmemHk))
  · -- 低阶：`ofL2` 形式（两者在 `H^1_0` 上相同）
    rw [hmzHneg1Rep_of_length_lt hcase]
    set idx : ↥(listsUpTo (n := n) m) :=
      ⟨α.1, mem_listsUpTo.mpr (by have := length_le_of_mem_listsUpTo α.2; omega)⟩ with hidx
    have hcongr : hneg1ENorm Ω (fun w => ∫ x in Ω, hmzDerivRep Ω m v idx t x *
          (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x)
        = hneg1ENorm Ω (ofL2 Ω (hmzDerivRep Ω m v idx t)) :=
      hneg1ENorm_congr_on_memWkp0On fun w hw =>
        integral_mul_congr_ae_restrict
          (h1ZeroLp_coeFn_ae_eq (MemWkpOn.memLp hw.toMemWkpOn))
    rw [hcongr]
    refine (hneg1ENorm_ofL2_le (memLp_hmzDerivRep_all idx t)).trans ?_
    rw [ENNReal.ofReal_toReal htop]
    exact eLpNorm_hmzDerivRep_le_hmENorm idx hmemHk

end otherSpaces

end LeanProject.PDE
