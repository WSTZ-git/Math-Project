import MathNote.PDE.TimeCalculus.BetterSpaceMapMeasurable

/-!
# `(M1)`：各阶弱导数代表的**时间类强可测性**（零阶部分已证，一般阶仍缺）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

## 一、目标陈述 `(M1)`

对 `u ∈ L²(0,T;H^m_0(Ω))`（编码形式 `MemL2HmZeroTime Ω T m u`）与每个多指标
`γ : ↥(listsUpTo m)`，要证

```text
AEStronglyMeasurable (fun t => h1ZeroLp Ω (hmzDerivRep Ω m u γ t))
  (volume.restrict (Ioo 0 T))
```

这正是加强谓词 `MemL2HmZeroTimeMeas` 的合取项 A
（`BetterSpaceMapMeasurable.lean` 的 `MemL2HmZeroTimeMeas` 第 2 分量），
也是把单 `α` 链（`hasWeakDerivTime_iterDeriv_tail_of_meas`）从「假设 A」变成
「定理」的唯一缺口。

## 二、本文件交付（可证部分）

1. `hmzDerivRep_nil`：**零阶**代表就是 `u t` 本身。
   `HasWeakDerivMulti f [] g` 按定义就是 `g = f`（`WeakDeriv/Sobolev.lean:40` 的第一分支
   `| [], g => g = u`），故 `Classical.choose` 出的零阶代表与 `u t` **逐字相等**，
   不需要任何可测性输入；
2. `aestronglyMeasurable_hmzDerivRep_class_nil`：`(M1)` 对 `γ.1 = []` 成立
   —— 由 `MemL2HmZeroTime` 的第 3 个合取项（零阶类强可测性）直接转交；
3. `eq_nil_of_length_le_zero` / `aestronglyMeasurable_hmzDerivRep_class_zero`：
   **`m = 0` 时 `(M1)` 无条件成立**（`listsUpTo 0 = {[]}`，故所有 `γ` 都是零阶）。

## 三、一般 `γ` 仍未证：精确阻塞

`γ ≠ []` 时 `(M1)` **不能**由 `MemL2HmZeroTime` 的四个合取项直接转交：那个
`Classical.choose` 代表只由「`u t` 属于 `H^m`」决定（且弱导数只确定到
`volume.restrict Ω` 的零测集），而 `MemL2HmZeroTime` 对每个时刻的弱导数代表
**没有**任何可测性信息。要在 `t` 上获得可测性，本质上是下面这条**闭算子定理**：

> 若 `f : (0,T) → L²(Ω)` 强可测、a.e. 落在弱导数算子 `D^γ` 的定义域 `H^{|γ|}(Ω)` 内，
> 则 `t ↦ D^γ f(t)`（`L²(Ω)` 值）强可测。

该定理为真（`D^γ` 是闭算子，可用 Yosida 逼近
`A_n = A (1 + n⁻¹ A^*A)⁻¹` 得 `A_n f → Af` a.e.），但 **mathlib v4.36 与
本工程都没有它**，且两条可行路线各自缺砖：

* **磨光路线**：缺
  (a) `D^γ(mollify_ε f) = mollify_ε(D^γ f)`（弱导数与卷积交换，本工程未证）；
  (b) `mollify_ε g → g` 于 `L²`（`DqwMollifyLocal.eLpNorm_mollify_restrict_le`
  只给压缩性，不给收敛）；
  (c) 「联合强可测 ⟹ `L²` 值强可测」桥（mathlib 无 `Lp` 的 `MeasurableSpace` 实例，
  无 Pettis 定理，也无切片 `toLp` 可测性引理）；
* **差商路线**：本工程已有 `diffQuot_tendsto_weakDeriv`
  （`DifferenceQuotient.lean:818`，**局部**：`K` 紧、`K ⊆ U` 开、`p = 2`），
  但还缺
  (d) `t ↦ [diffQuot i h (u t)]` 在 `L²(K)` 中的强可测性
  （平移-限制作为 `L2 Ω → L2 K` 的连续线性映射，本工程未 bundled）；
  (e) 紧集穷尽 `Ω` 后把 `L²(K)` 的可测性搬回 `L²(Ω)`（需要 `IsOpen Ω`）。

因此本文件只交付零阶与 `m = 0` 两个**无条件**情形；一般 `γ` 的 `(M1)` 仍是缺口，
不应把它当作已解决。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-! ## 一、零阶：`hmzDerivRep` 就是 `u t` -/

/-- **零阶代表就是 `u t`**：`HasWeakDerivMulti f [] g` 按定义即 `g = f`
（`WeakDeriv/Sobolev.lean` 的 `| [], g => g = u` 分支），故 `MemWkpOn` 的
`Classical.choose` 代表在零阶与 `u t` 逐字相等。

这是 `(M1)` 零阶情形「免费」的根据：不需要任何可测性输入。 -/
theorem hmzDerivRep_nil {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {γ : ↥(listsUpTo (n := n) m)}
    (hγ : γ.1 = []) {t : ℝ} (ht : MemWkp0On 2 m Ω (u t)) :
    hmzDerivRep Ω m u γ t = u t := by
  classical
  obtain ⟨l, hl⟩ := γ
  simp only at hγ
  subst hγ
  have hmem : MemHkOn m Ω (u t) := ht.toMemWkpOn
  rw [hmzDerivRep_of_mem ⟨[], hl⟩ hmem]
  exact (Classical.choose_spec (hmem.toMemWkpOn [] (mem_listsUpTo.mp hl))).1

/-- **`(M1)` 的零阶情形**：`γ.1 = []` 时
`t ↦ [D^γ u(t)] = t ↦ [u(t)]`，而后者正是 `MemL2HmZeroTime` 的第 3 个合取项。

（第 3 个合取项是**零阶**类强可测性；一般 `γ` 不在其中，见文件头第三节。） -/
theorem aestronglyMeasurable_hmzDerivRep_class_nil {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2HmZeroTime Ω T m u)
    (γ : ↥(listsUpTo (n := n) m)) (hγ : γ.1 = []) :
    AEStronglyMeasurable (fun t => h1ZeroLp Ω (hmzDerivRep Ω m u γ t))
      (volume.restrict (Set.Ioo 0 T)) := by
  refine AEStronglyMeasurable.congr hu.2.2.1 ?_
  filter_upwards [hu.1] with t ht
  rw [hmzDerivRep_nil hγ ht]

/-! ## 二、`m = 0`：`(M1)` 无条件成立 -/

/-- `|γ| ≤ 0` 的多指标只能是空表。 -/
theorem eq_nil_of_length_le_zero {γ : MultiIndex n} (h : γ.length ≤ 0) : γ = [] := by
  cases γ with
  | nil => rfl
  | cons i is => simp at h

/-- **`(M1)` 在 `m = 0` 时无条件成立**：`listsUpTo 0` 只有一个元素 `[]`
（`|γ| ≤ 0`），故每个 `γ` 都落在零阶情形。 -/
theorem aestronglyMeasurable_hmzDerivRep_class_zero {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTime Ω T 0 u) (γ : ↥(listsUpTo (n := n) 0)) :
    AEStronglyMeasurable (fun t => h1ZeroLp Ω (hmzDerivRep Ω 0 u γ t))
      (volume.restrict (Set.Ioo 0 T)) :=
  aestronglyMeasurable_hmzDerivRep_class_nil hu γ
    (eq_nil_of_length_le_zero (mem_listsUpTo.mp γ.2))

end otherSpaces

end LeanProject.PDE
