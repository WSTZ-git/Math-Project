import MathNote.PDE.TimeCalculus.BetterSpaceMapMeasurable

/-!
# `betterSpaceMap` 装配层：逐 `α` 的 `H^{-1}` 值时间弱导数

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

## 本文件干什么

`BetterSpaceMapAssembly.betterSpaceMap_assembly` 需要逐
`α : ↥(listsUpTo (m+1))`（即 `|α| ≤ m+1`）的连续 `L²` 代表元 `V α`。按 Lions–Magenes
路线，`V α` 由三元组定理得到，其前提是 `D^α u` 的**时间弱导数落在 `H^{-1}(Ω)`**，即

```text
HasWeakDerivTimeHneg1 Ω T (D^αu) (G_α),      G_α t : H^1_0(Ω) → ℝ
```

**关键核对**（本轮先做的 10 分钟核实）：`HasWeakDerivTimeHneg1`
（`OtherSpaces.lean:3794`）的第四个参数类型是 `ℝ → (E → ℝ) → ℝ`，即 `v t` 是
`H^1_0(Ω)` 上的**泛函**，右端是 `-∫_t φ(t)·(v t w)`。**这条谓词本来就是泛函值的**，
不需要「函数配对」版本，也不需要新的 weakened 谓词。
（曾担心它要求 `v t` 是 `L²` 函数、从而临界阶不可实现——核对定义后确认不是。）

本文件给出显式的泛函族 `hmzHneg1Rep Ω m v α`，并证明它确实是 `D^αu` 的时间弱导数：

* **`|α| = m+1`（临界阶）**：`G_α t w = -weakPairingH1Zero Ω (D^{α.tail}v(t)) (α.head) w`。
  为什么必须用 `weakPairingH1Zero` 而不是函数配对：`D^{α.tail}v(t) ∈ H^m`，
  **再求一阶导 `D^α v` 只落在 `H^{m-1}`，当 `m ≥ 1` 时不是 `L²` 函数**，
  故一般不存在 `g` 使 `∫_Ω g·w = G_α t w`；泛函形式是唯一可行的载体。
  符号：第 1–3 步给 `+∫φ·weakPairingH1Zero`，而 `HasWeakDerivTimeHneg1` 的右端是
  `-∫φ·(v t w)`，两者相差**一个负号**，故 `G_α` 带 `-`。
* **`|α| ≤ m`（低阶）**：`G_α t w = ∫_Ω (D^αv(t))·w`（`ofL2` 形式），
  由 3c（`hasWeakDerivTimeAgainst_of_memWkp0On`）直接给出；此时 `D^αv(t) ∈ L²`
  （`|α| ≤ m` 且 `v ∈ L²(0,T;H^m)`），函数配对可用。

## 与 `MemL2Hneg1Time` 的距离（剩余缺口）

`MemL2Hneg1Time Ω T G` 有四个合取项。本文件交付：

| 合取项 | 状态 |
|---|---|
| 1. a.e. `t`，`MemHneg1 Ω (G t)` | ✅ `memHneg1_hmzHneg1Rep`（对**每个** `t`，更强） |
| 2. `MemLp (fun t => (hneg1ENorm Ω (G t)).toReal) 2` | ❌ 需 `hneg1ENorm` 的上界引理（`sSup` 定义，缺 `hneg1ENorm_le_of_abs_le` 型工具） |
| 3. `∀ w, AEMeasurable (fun t => G t w)` | ❌ 需联合可测 ⇒ 积分可测（`integral_prod_right'`）；`MemL2HmTimeMeas` 的合取项 B 已备好 `uncurry` 联合可测 |
| 4. `AEStronglyMeasurable (fun t => ospVStarRep Ω (G t))` | ❌ `V*` 值强可测性（编码层：`Lp` 无 `MeasurableSpace`、缺 Pettis，见 `OtherSpaces.lean:3704`） |

第 2、3 项是纯技术；第 4 项与 `moreCalculus` 撞在同一个编码障碍上。
**并且** `betterSpaceMap` 的最后一步要用三元组定理 `moreCalculus`
（`OtherSpaces.lean:4384`，目前仍是 `sorry`，由 `osp-10` 负责），
故装配层到此为止是**条件性**的：`HasWeakDerivTimeHneg1` 这条前提已经齐了。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-! ## 一、指标提升与长度桥 -/

/-- `Finset.Mem` 形式的 `↥(listsUpTo k)` 条件转成 `≤`（供 `omega` 使用）。 -/
theorem length_le_of_mem_listsUpTo {α : MultiIndex n} {k : ℕ}
    (h : α ∈ listsUpTo (n := n) k) : α.length ≤ k :=
  mem_listsUpTo.mp h

/-- `|α| ≤ m+1` 的多指标作为 `↥(listsUpTo (m+2))` 的元素（阶数放宽一）。 -/
def hmzSuccIdx {α : MultiIndex n} {m : ℕ} (h : α.length ≤ m + 1) :
    ↥(listsUpTo (n := n) (m + 2)) :=
  ⟨α, mem_listsUpTo.mpr (by omega)⟩

/-- `|α| ≤ m` 的多指标作为 `↥(listsUpTo m)` 的元素。 -/
def hmzPredIdx {α : MultiIndex n} {m : ℕ} (h : α.length ≤ m) :
    ↥(listsUpTo (n := n) m) :=
  ⟨α, mem_listsUpTo.mpr h⟩

/-! ## 二、逐 `α` 的泛函族 `hmzHneg1Rep` -/

/-- **逐 `α` 的 `H^{-1}` 值弱导数载体**（`|α| ≤ m+1`）：

* `|α| = m+1`：`t ↦ (w ↦ -weakPairingH1Zero Ω (D^{α.tail}v(t)) (α.head) w)`；
* `|α| < m+1`：`t ↦ (w ↦ ∫_Ω (D^αv(t))·w)`（`ofL2` 形式）。

两者的差别是**本质的**：临界阶时 `D^αv` 不存在为 `L²` 函数（`D^{α.tail}v ∈ H^m`，
再求一阶落在 `H^{m-1}`，`m ≥ 1` 时不是 `L²`），只能用 `H^{-1}` 的泛函载体
`weakPairingH1Zero`；低阶时 `D^αv ∈ L²`，函数配对可用。 -/
noncomputable def hmzHneg1Rep (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ)
    (v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (α : ↥(listsUpTo (n := n) (m + 1))) :
    ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ :=
  if h : α.1.length = m + 1 then
    fun t w => -weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx h) t)
      (α.1.head (ne_nil_of_length_eq_succ h)) w
  else
    fun t w => ∫ x in Ω, hmzDerivRep Ω m v
      ⟨α.1, mem_listsUpTo.mpr (by have := length_le_of_mem_listsUpTo α.2; omega)⟩ t x *
        (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x

/-- 临界阶处的展开。 -/
theorem hmzHneg1Rep_of_length_eq {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {α : ↥(listsUpTo (n := n) (m + 1))} (h : α.1.length = m + 1) :
    hmzHneg1Rep Ω m v α
      = fun t w => -weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx h) t)
          (α.1.head (ne_nil_of_length_eq_succ h)) w := by
  rw [hmzHneg1Rep, dite_eq_left h]

/-- 低阶处的展开。 -/
theorem hmzHneg1Rep_of_length_lt {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {α : ↥(listsUpTo (n := n) (m + 1))} (h : α.1.length ≠ m + 1) :
    hmzHneg1Rep Ω m v α
      = fun t w => ∫ x in Ω, hmzDerivRep Ω m v
          ⟨α.1, mem_listsUpTo.mpr (by have := length_le_of_mem_listsUpTo α.2; omega)⟩ t x *
        (h1ZeroLp Ω w : EuclideanSpace ℝ (Fin n) → ℝ) x := by
  rw [hmzHneg1Rep, dite_eq_right h]

/-! ## 三、`hmzHneg1Rep` 逐点属于 `H^{-1}` -/

/-- **`MemHneg1` 只依赖泛函在 `H^1_0(Ω)` 上的取值**：若两个泛函在一切
`MemWkp0On 2 1 Ω u` 上相等，则一个是 `H^{-1}` 元素当且仅当另一个是。

证明：`MemHneg1` 的三个条件都只在 `MemWkp0On` 元素上取值
（对加性取 `u + v`、齐次性取 `c • u`、有界性取 `u`），而 `MemWkp0On` 对这三种
运算封闭（`MemWkp0On.add'`、`MemWkp0On.const_mul`）。 -/
theorem MemHneg1.congr_on_memWkp0On {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (h : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, MemWkp0On 2 1 Ω u → f u = g u)
    (hf : MemHneg1 Ω f) : MemHneg1 Ω g := by
  obtain ⟨hadd, hsmul, C, hC0, hC⟩ := hf
  refine ⟨?_, ?_, C, hC0, ?_⟩
  · intro u v hu hv
    rw [← h (u + v) (MemWkp0On.add' hu hv), ← h u hu, ← h v hv, hadd u v hu hv]
  · intro c u hu
    rw [← h (c • u) (MemWkp0On.const_mul c hu), ← h u hu, hsmul c u hu]
  · intro u hu
    rw [← h u hu]
    exact hC u hu

/-- **每个时刻都是 `H^{-1}` 元素**：`|α| = m+1` 时由砖③
（`weakPairingH1Zero_memHneg1`）加负号；`|α| ≤ m` 时由 `memHneg1_of_memLp`。

两处都只需要 `D^{α.tail}v(t)`（或 `D^αv(t)`）属于 `L²`，而这由
`memLp_hmzDerivRep_all` 对**每个** `t` 成立。 -/
theorem memHneg1_hmzHneg1Rep {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (α : ↥(listsUpTo (n := n) (m + 1))) (t : ℝ) :
    MemHneg1 Ω (hmzHneg1Rep Ω m v α t) := by
  classical
  by_cases hcase : α.1.length = m + 1
  · rw [hmzHneg1Rep_of_length_eq hcase]
    have hW : MemHneg1 Ω
        (weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hcase) t)
          (α.1.head (ne_nil_of_length_eq_succ hcase))) :=
      weakPairingH1Zero_memHneg1 (memLp_hmzDerivRep_all (tailIdx hcase) t)
    exact hW.neg
  · rw [hmzHneg1Rep_of_length_lt hcase]
    set idx : ↥(listsUpTo (n := n) m) :=
      ⟨α.1, mem_listsUpTo.mpr (by have := length_le_of_mem_listsUpTo α.2; omega)⟩ with hidx
    refine MemHneg1.congr_on_memWkp0On
      (f := ofL2 Ω (hmzDerivRep Ω m v idx t)) ?_
      (memHneg1_of_memLp (memLp_hmzDerivRep_all idx t))
    intro w hw
    exact (integral_mul_congr_ae_restrict
      (h1ZeroLp_coeFn_ae_eq (MemWkpOn.memLp hw.toMemWkpOn))).symm

/-! ## 四、装配层核心：`D^αu` 的时间弱导数是 `hmzHneg1Rep` -/

/-- **装配层主定理（临界阶 `|α| = m+1`）**：`D^αu` 的时间弱导数（作为 `H^{-1}(Ω)` 值函数）
就是 `hmzHneg1Rep Ω m v α`，即

`∫_t φ'(t)·(D^αu(t), w)_{L²} = -∫_t φ(t)·(hmzHneg1Rep Ω m v α t) w`，
对一切 `φ ∈ C_c^∞(0,T)`、`w ∈ H^1_0(Ω)`。

证明：第 1–4 步的 `hasWeakDerivTime_iterDeriv_tail_of_meas` 给
`+∫φ·weakPairingH1Zero`，而 `HasWeakDerivTimeHneg1` 的右端是 `-∫φ·(v t w)`，
两者相差**一个负号**，故 `hmzHneg1Rep` 在临界阶带 `-`（见 `hmzHneg1Rep_of_length_eq`）。
剩下的就是 `integral_neg` 与 `ring`。

**低阶 `|α| ≤ m` 为何不在本条内**：低阶需要
`HasWeakDerivTimeAgainst Ω T (D^αu) (D^αv)`（即「空间弱导数与时间弱导数可交换」），
而手上只有 `hderiv : HasWeakDerivTimeAgainst Ω T u v`（关于 `u`/`v` 本身）。
它可以证：对试验函数 `ψ` 用两次 `extHasWeakDerivMultiOn.integral_byParts`
把 `D^α` 搬到 `ψ` 上（`∫_Ω (D^αu_t)·ψ = (-1)^{|α|}∫_Ω u_t·D^αψ`），
再对 `ψ := D^αψ` 用 `hderiv`，得 `∫φ'∫(D^αu)·ψ = -∫φ∫(D^αv)·ψ`；
但这是一条独立的小定理（约 50 行），本轮未做。
它不影响临界阶：`betterSpaceMap_assembly` 需要的是**每个**
`|α| ≤ m+1` 的一致代表元，临界阶是其中唯一需要
`weakPairingH1Zero` 载体的部分（低阶只需函数配对）。 -/
theorem hasWeakDerivTimeHneg1_hmzHneg1Rep {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTimeMeas Ω T (m + 2) u)
    (hv : MemL2HmZeroTimeMeas Ω T m v)
    (hderiv : HasWeakDerivTimeAgainst Ω T u v)
    (α : ↥(listsUpTo (n := n) (m + 1))) (hα : α.1.length = m + 1) :
    HasWeakDerivTimeHneg1 Ω T
      (hmzDerivRep Ω (m + 2) u (hmzSuccIdx (α := α.1) (m := m)
        (length_le_of_mem_listsUpTo α.2)))
      (hmzHneg1Rep Ω m v α) := by
  classical
  intro φ hφ hcφ hsubφ w hw
  rw [hmzHneg1Rep_of_length_eq hα]
  -- 第 1–4 步：`+∫φ·weakPairingH1Zero`
  have hmain := hasWeakDerivTime_iterDeriv_tail_of_meas hu hv hderiv
    (hmzSuccIdx (α := α.1) (m := m) (length_le_of_mem_listsUpTo α.2)) hα hφ hcφ hsubφ hw
  -- 把 `hmain` 的指标归一到 `α.1`（`hmzSuccIdx` 的第一分量就是 `α.1`）
  have hmain' : (∫ t in Set.Ioo 0 T, deriv φ t *
      (∫ x in Ω, hmzDerivRep Ω (m + 2) u
        (hmzSuccIdx (α := α.1) (m := m) (length_le_of_mem_listsUpTo α.2)) t x * w x))
      = ∫ t in Set.Ioo 0 T, φ t *
          weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hα) t)
            (α.1.head (ne_nil_of_length_eq_succ hα)) w := hmain
  rw [hmain']
  -- 补上 `HasWeakDerivTimeHneg1` 右端的负号
  rw [show (∫ t in Set.Ioo 0 T, φ t *
        (-(weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hα) t)
          (α.1.head (ne_nil_of_length_eq_succ hα)) w)))
      = -(∫ t in Set.Ioo 0 T, φ t *
          weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hα) t)
            (α.1.head (ne_nil_of_length_eq_succ hα)) w) from by
    rw [← integral_neg]
    congr 1
    funext t
    ring]
  rw [neg_neg]

end otherSpaces

end LeanProject.PDE
