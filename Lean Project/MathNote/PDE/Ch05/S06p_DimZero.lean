import MathNote.PDE.Ch05.S06k_AeDiff
import MathNote.PDE.Ch05.S06m_WinftyOpen

/-!
# §5.6 `n = 0` 退化情形：`ae_differentiable_loc` 与 `s06m_exists_memCinftyU`

全库约定 `[NeZero n]`（即 `n ≥ 1`，见 `Ch05/ENV_AUDIT.md` §6 #16）。本文件补上两条定理在
`n = 0` 时的**独立声明**，不改动原声明的陈述与 `[NeZero n]` 约定。

## 为什么 `n = 0` 时两条定理都有意义且平凡成立

`EuclideanSpace ℝ (Fin 0) = (Fin 0 → ℝ)` 是**单点**空间（`Fin 0` 为空）。因此：

* 任何函数 `u : ℝ⁰ → ℝ` 都是常函数（`eq_const_dim_zero`），故在**任意**集合 `U ⊆ ℝ⁰` 上
  连续（`continuousOn_dim_zero`）、且对任意 `k` 是 `C^k`（`contDiffOn_dim_zero`）；
* 任何函数在唯一的一点处可微，且 `fderiv ℝ u x = 0`（`differentiableAt_dim_zero`）；
* `Fin 0` 为空，故 `∀ i : Fin 0, …` 形式的条件全部**真空成立**；
* `U ⊆ ℝ⁰` 只能是 `∅` 或 `univ`，两者都开，故「`U` 开」不构成限制。

于是 `ae_differentiable_loc` 在 `n = 0` 时只需取 `u' = u`、`g` 任意（例如 `0`）：
连续性、a.e. 相等、逐坐标弱导数（真空）、a.e. 可微（处处可微）全部成立。
`s06m_exists_memCinftyU` 在 `n = 0` 时只需取 `u' = u`，因为任意函数都是 `C^∞(U)`。

两条证明**都不使用**各自的假设 `hu`（`n = 0` 时结论与 `u` 的弱导数无关），但陈述里
**逐字保留**了原定理的全部假设（`hp`／`hp1`、`hUo`、`hu`），没有删减或弱化。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| `ℝ⁰` 上函数恒为常函数 | `eq_const_dim_zero` |
| `ℝ⁰` 上函数在任意 `U` 上连续 | `continuousOn_dim_zero` |
| `ℝ⁰` 上函数在任意 `U` 上 `C^k` | `contDiffOn_dim_zero` |
| `ℝ⁰` 上函数处处可微 | `differentiableAt_dim_zero` |
| `ae_differentiable_loc` 的 `n = 0` 版本 | `ae_differentiable_loc_dim_zero` |
| `s06m_exists_memCinftyU` 的 `n = 0` 版本 | `s06m_exists_memCinftyU_dim_zero` |
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

/-  = 0\ 时结论与假设无关（见文件头说明），但陈述里逐字保留原定理的假设，
故 \hp\／\hUo\／\hu\ 等绑定名在证明体中不出现。关掉该样式 linter 以保持绑定名与原定理一致。 -/
set_option linter.unusedVariables false

namespace LeanProject.PDE

/-! ## 一、`ℝ⁰`（单点空间）上的基本事实 -/

/-- `ℝ⁰` 上的函数恒为常函数（`ℝ⁰` 是单点空间）。

`EuclideanSpace ℝ (Fin 0)` 是 `Fin 0 → ℝ`；`Fin 0` 为空，故该类型是单点类型，
`Subsingleton.elim` 给出任意两点相等。 -/
theorem eq_const_dim_zero (u : EuclideanSpace ℝ (Fin 0) → ℝ) :
    u = fun _ => u (Classical.arbitrary (EuclideanSpace ℝ (Fin 0))) := by
  funext y
  rw [Subsingleton.elim y (Classical.arbitrary (EuclideanSpace ℝ (Fin 0)))]

/-- `ℝ⁰` 上的函数在**任意**集合上连续。 -/
theorem continuousOn_dim_zero (u : EuclideanSpace ℝ (Fin 0) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 0))) : ContinuousOn u U := by
  rw [eq_const_dim_zero u]
  exact continuous_const.continuousOn

/-- `ℝ⁰` 上的函数在**任意**集合上都是 `C^k`（`C^k(U)` 的载体 `MemCkU`）。 -/
theorem memCkU_dim_zero (u : EuclideanSpace ℝ (Fin 0) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 0))) (k : ℕ) : MemCkU k U u := by
  rw [MemCkU, eq_const_dim_zero u]
  exact contDiffOn_const

/-- `ℝ⁰` 上的函数属于 `C^∞(U)`（`C^∞(U)` 的载体 `MemCinftyU`）。 -/
theorem memCinftyU_dim_zero (u : EuclideanSpace ℝ (Fin 0) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 0))) : MemCinftyU U u :=
  fun k => memCkU_dim_zero u U k

/-- `ℝ⁰` 上的函数在**任意**点处可微（`definition:ch05-可微`）。

`ℝ⁰` 是单点空间，故 `u` 是常函数，`differentiableAt_const` 给出可微性。 -/
theorem differentiableAt_dim_zero (u : EuclideanSpace ℝ (Fin 0) → ℝ)
    (x : EuclideanSpace ℝ (Fin 0)) : DifferentiableAtReal u x := by
  rw [DifferentiableAtReal, eq_const_dim_zero u]
  exact differentiableAt_const _

/-! ## 二、`ae_differentiable_loc` 的 `n = 0` 版本 -/

/-- **`theorem:ch05-a.e.可微` 的 `n = 0` 退化情形**（对照 `ae_differentiable_loc`）。

原声明 `ae_differentiable_loc` 带 `[NeZero n]`（即 `n ≥ 1`）。本条是把它在 `n = 0` 时的
陈述**逐字**写出（`n` 处处取 `0`，其余假设、结论、量词顺序完全不变），并证明。

陈述对照（与 `ae_differentiable_loc` 逐项一致，只把 `n := 0`）：
  - `hp : ((0 : ℕ) : ℝ≥0∞) < p` 对应原 `hp : (n : ℝ≥0∞) < p`（`n = 0` 时为 `0 < p`）；
  - `hUo : IsOpen U`、`hu : ∀ V ⊆ U, IsBounded V → MemWkp p 1 V u` 原样保留；
  - 结论仍是 `∃ u' g, ContinuousOn u' U ∧ u' =ᵐ u ∧ (∀ i, …) ∧ ∀ᵐ x, DifferentiableAtReal u' x ∧ …`。

证明：取 `u' = u`、`g = fun _ => 0`。
  * `ContinuousOn u U`：`continuousOn_dim_zero`；
  * `u =ᵐ u`：`Filter.EventuallyEq.refl`；
  * `∀ i : Fin 0, …`：`Fin 0` 为空，`i.elim0`；
  * `∀ᵐ x, DifferentiableAtReal u x ∧ …`：`differentiableAt_dim_zero` 加上同一真空条件。

注意：`n = 0` 时结论与 `u` 的弱导数**无关**（`Fin 0` 上没有坐标方向），故证明不使用
`hp` 与 `hu`；它们仍逐字保留在陈述里。 -/
theorem ae_differentiable_loc_dim_zero {p : ℝ≥0∞} (hp : ((0 : ℕ) : ℝ≥0∞) < p)
    {U : Set (EuclideanSpace ℝ (Fin 0))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin 0) → ℝ}
    (hu : ∀ V : Set (EuclideanSpace ℝ (Fin 0)), V ⊆ U → Bornology.IsBounded V →
      MemWkp p 1 V u) :
    ∃ (u' : EuclideanSpace ℝ (Fin 0) → ℝ) (g : Fin 0 → EuclideanSpace ℝ (Fin 0) → ℝ),
      ContinuousOn u' U ∧ u' =ᵐ[volume.restrict U] u ∧
      (∀ i, ∀ V : Set (EuclideanSpace ℝ (Fin 0)), V ⊆ U → Bornology.IsBounded V →
        extHasWeakDerivOn u (g i) V i) ∧
      ∀ᵐ x ∂(volume.restrict U),
        DifferentiableAtReal u' x ∧
          ∀ i, fderiv ℝ u' x (EuclideanSpace.single i 1) = g i x := by
  refine ⟨u, fun _ => 0, continuousOn_dim_zero u U, Filter.EventuallyEq.refl _ _,
    fun i => i.elim0, ?_⟩
  filter_upwards with x
  exact ⟨differentiableAt_dim_zero u x, fun i => i.elim0⟩

/-! ## 三、`s06m_exists_memCinftyU` 的 `n = 0` 版本 -/

/-- **`theorem:ch05-Winfty光滑性` (1) 的 `n = 0` 退化情形**（对照 `s06m_exists_memCinftyU`）。

原声明带 `[NeZero n]`。本条的陈述与它逐字一致，只把 `n` 取 `0`：

  `1 ≤ p`、`U ⊆ ℝ⁰` 开、`u ∈ W^{∞,p}(U)` ⟹ 存在 `u'`，`u' =ᵐ u`（于 `U`）且 `u' ∈ C^∞(U)`。

证明：取 `u' = u`。`u` 是常函数，故属于 `C^∞(U)`（`memCinftyU_dim_zero`），
`u =ᵐ u` 由 `Filter.EventuallyEq.refl`。结论与 `1 ≤ p`（`hp1`）及 `hu` 无关，
但两者都逐字保留在陈述里。 -/
theorem s06m_exists_memCinftyU_dim_zero {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin 0))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin 0) → ℝ} (hu : extMemSobolevInftyOnLoc p U u) :
    ∃ u' : EuclideanSpace ℝ (Fin 0) → ℝ,
      u' =ᵐ[volume.restrict U] u ∧ MemCinftyU U u' :=
  ⟨u, Filter.EventuallyEq.refl _ _, memCinftyU_dim_zero u U⟩

end LeanProject.PDE
