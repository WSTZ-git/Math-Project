import MathNote.PDE.Ch05.S09s_II

/-!
# 第 5 章 §9 定理 4：(ii) 的第 6 步 —— 逐层能量估计与 `hB` 的消去

对应 LaTeX：`contents/Chapter-05/section-09.tex`
（`theorem:ch05-更好空间映射`，`Step 2` L358–370、`Step 3` L372–376）。

## 一、这一步做什么

`S09s` 交付了 (ii) 的两个前置工具：

* `energyIdentity_H1`：极限曲线的一阶能量恒等式 `HasWeakDerivTime T Φ₀ G₀`，其中
  `Φ₀ = ∑ᵢ‖DᵢD^αū‖²`、`G₀ = -2∑ᵢ⟪Dᵢ²D^αū, D^αū'⟫`；
* `exists_continuous_of_hasWeakDerivTime_L1`：`L¹` 数据下的连续代表元与牛顿–莱布尼茨公式
  （一阶能量 `Φ₀` 一般只属 `L¹(0,T)`，不能直接用 `L²` 版抽象微积分）。

本文件在此之上完成**纯拼装**：

1. **逐层能量估计**（`layer_energy_bound`）。对每个 `|α| ≤ m`：
   * 一阶能量 `Φ_α = ∑ᵢ‖DᵢD^αū‖²` 由 `energyIdentity_H1` 得连续代表元 `Ψ_α`
     与恒等式 `Ψ_α t = Ψ_α s + ∫_s^t G_α`（牛顿–莱布尼茨，全区间 `0 ≤ s ≤ t ≤ T`）；
   * 零阶能量 `Ψ⁰_α = ‖D^αū‖²` 由 `S09k.exists_energyIdentity_L2`（定理 2 用于 `X = L²`）
     得连续代表元与恒等式 `Ψ⁰_α t = Ψ⁰_α s + ∫_s^t 2⟪D^αū', D^αū⟫`；
   * 两者相加，代入 `S09m.h1_estimate_of_energyIdentities`（`t₀` 取最小值点），控制函数
     `F_α = ∑ᵢ‖DᵢD^αū‖² + ‖D^αū‖² + ∑ᵢ‖Dᵢ²D^αū‖² + ‖D^αū'‖²`，
     Cauchy–Schwarz 给出 `|G_α| ≤ (n+1)F_α`、`|2⟪D^αū',D^αū⟫| ≤ (n+1)F_α`、
     `Φ_α ≤ F_α`、`Ψ⁰_α ≤ F_α`；
   * 得 `‖D^{i::α}ū(t)‖² + ‖D^αū(t)‖² ≤ C(T,n)·∫_0^T F_α` 对**一切** `t ∈ [0,T]`
     （端点由代表元的连续性取极限 —— 第 41 条的端点处理）。
2. **第 6 步**（`theorem4_ii`）：逐 `γ`（`|γ| ≤ m+1`）分 `γ = []` 与 `γ = i :: α`
   （`|α| ≤ m`）两种情形，把上面的估计变成 `S09o.theorem4_ii_reduction` 所需的 `hB`，
   从而**消去 `hB`**，得 (ii) 的极大值估计。

## 二、环境清单

| 内容 | Lean 声明 |
|---|---|
| 控制函数 `F_α` | `layerF` |
| 逐层界 `C(T,n)∫_0^T F_α` | `layerBound` |
| 时间导数配对 `2⟪D^αū', ut⟫` | `layerH` |
| `∫_0^T F_α` 的 `L¹` 归属 | `integrable_layerF` |
| 逐层极大值估计 | `layer_energy_bound` |
| `∫_0^T F_α` 的逐项展开 | `intervalIntegral_layerF` |
| `∫_0^T ‖timeCurve‖² = ‖·‖²_{L²}` | `integral_timeCurve_norm_sq_eq` |
| 时间 `L²` 范数与范数和 | `tNorm`、`WnormSum`、`VnormSum` |
| `∫_0^T F_α ≤ (2n+2)(S+S')²` | `intervalIntegral_layerF_le` |
| **定理 4 (ii)**（消去 `hB`） | `theorem4_ii` |
| **定理 4 (ii)**（`L²` 范数形式） | `theorem4_ii_norm` |
-/

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

local notation "Vol" => (volume : Measure (EuclideanSpace ℝ (Fin n)))
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "L2v" => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## 0. 一般工具 -/

section Tools

/-- 有限和的 `ContinuousOn`（逐点相加）。 -/
theorem continuousOn_finset_sum' {ι : Type*} (s : Finset ι) {T : ℝ} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc 0 T)) :
    ContinuousOn (fun t => ∑ i ∈ s, f i t) (Set.Icc 0 T) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const (s := Set.Icc 0 T) (c := (0 : ℝ)))
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `MemLp` 的 `toLp` 的范数与 `eLpNorm` 的 `toReal` 一致。 -/
theorem toReal_eLpNorm_eq_norm_h1ZeroLpVol {w : En → ℝ} (h : MemLp w 2 Vol) :
    (eLpNorm w 2 Vol).toReal = ‖h1ZeroLpVol w‖ := by
  rw [h1ZeroLpVol_eq_toLp h, Lp.norm_toLp]

end Tools

/-! ## 1. 控制函数、逐层界与可积性 -/

section Layer

variable {T : ℝ}

/-- 第 `α` 层的控制函数
`F_α = ∑ᵢ‖DᵢD^αū‖² + ‖D^αū‖² + ∑ᵢ‖Dᵢ²D^αū‖² + ‖D^αū'‖²`。 -/
noncomputable def layerF (T : ℝ) (W V : MultiIndex n → ℝ → En → ℝ) (α : MultiIndex n) :
    ℝ → ℝ :=
  fun t =>
    (∑ i : Fin n, ‖timeCurve T (fun s => W (i :: α) s) t‖ ^ 2)
    + ‖timeCurve T (fun s => W α s) t‖ ^ 2
    + (∑ i : Fin n, ‖timeCurve T (fun s => W (i :: i :: α) s) t‖ ^ 2)
    + ‖timeCurve T (fun s => V α s) t‖ ^ 2

/-- 第 `α` 层的界 `C(T,n)·∫_0^T F_α`（`C(T,n) = 2/T + 2(n+1)`）。 -/
noncomputable def layerBound (T : ℝ) (W V : MultiIndex n → ℝ → En → ℝ) (α : MultiIndex n) :
    ℝ :=
  (2 / T + 2 * ((n : ℝ) + 1)) * (∫ τ in (0 : ℝ)..T, layerF T W V α τ)

/-- 零阶能量的时间导数配对 `2⟪[D^αū'], [D^αū]⟫`（用连续代表元 `ut` 表示）。 -/
noncomputable def layerH (W V : MultiIndex n → ℝ → En → ℝ) (α : MultiIndex n)
    (ut : ℝ → L2v) (τ : ℝ) : ℝ :=
  2 * ⟪h1ZeroLpVol (V α τ), ut τ⟫

theorem layerF_nonneg (T : ℝ) (W V : MultiIndex n → ℝ → En → ℝ) (α : MultiIndex n) (t : ℝ) :
    0 ≤ layerF T W V α t := by
  unfold layerF
  have h1 : (0 : ℝ) ≤ ∑ i : Fin n, ‖timeCurve T (fun s => W (i :: α) s) t‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : (0 : ℝ) ≤ ‖timeCurve T (fun s => W α s) t‖ ^ 2 := sq_nonneg _
  have h3 : (0 : ℝ) ≤ ∑ i : Fin n, ‖timeCurve T (fun s => W (i :: i :: α) s) t‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : (0 : ℝ) ≤ ‖timeCurve T (fun s => V α s) t‖ ^ 2 := sq_nonneg _
  linarith

theorem layerBound_nonneg {W V : MultiIndex n → ℝ → En → ℝ} {α : MultiIndex n} (hT : 0 < T) :
    0 ≤ layerBound T W V α := by
  refine mul_nonneg ?_ ?_
  · have hcoef : (0 : ℝ) ≤ 2 / T + 2 * ((n : ℝ) + 1) := by positivity
    exact hcoef
  · exact intervalIntegral.integral_nonneg_of_forall hT.le (fun τ => layerF_nonneg T W V α τ)

theorem integrable_layerF {W V : MultiIndex n → ℝ → En → ℝ} {α : MultiIndex n}
    (hW : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hV : MemLpTime 2 T (fun s => h1ZeroLpVol (V α s))) :
    Integrable (layerF T W V α) (volume.restrict (Set.Ioo 0 T)) := by
  unfold layerF
  have hA : Integrable (fun t => ∑ i : Fin n,
      ‖timeCurve T (fun s => W (i :: α) s) t‖ ^ 2) (volume.restrict (Set.Ioo 0 T)) :=
    integrable_finset_sum' _ (fun i _ => integrable_timeCurve_norm_sq (hW (i :: α)))
  have hB : Integrable (fun t => ‖timeCurve T (fun s => W α s) t‖ ^ 2)
      (volume.restrict (Set.Ioo 0 T)) :=
    integrable_timeCurve_norm_sq (hW α)
  have hC : Integrable (fun t => ∑ i : Fin n,
      ‖timeCurve T (fun s => W (i :: i :: α) s) t‖ ^ 2) (volume.restrict (Set.Ioo 0 T)) :=
    integrable_finset_sum' _ (fun i _ => integrable_timeCurve_norm_sq (hW (i :: i :: α)))
  have hD : Integrable (fun t => ‖timeCurve T (fun s => V α s) t‖ ^ 2)
      (volume.restrict (Set.Ioo 0 T)) :=
    integrable_timeCurve_norm_sq hV
  exact ((hA.add hB).add hC).add hD

/-- `F_α` 在内部时刻的「`L²` 类」表达式。 -/
theorem layerF_eq_norms {W V : MultiIndex n → ℝ → En → ℝ} {α : MultiIndex n} {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) :
    layerF T W V α t
      = (∑ i : Fin n, ‖h1ZeroLpVol (W (i :: α) t)‖ ^ 2) + ‖h1ZeroLpVol (W α t)‖ ^ 2
        + (∑ i : Fin n, ‖h1ZeroLpVol (W (i :: i :: α) t)‖ ^ 2)
        + ‖h1ZeroLpVol (V α t)‖ ^ 2 := by
  simp only [layerF, timeCurve_apply_of_mem ht]

/-- 一阶能量的一个分量被 `F_α` 控制。 -/
theorem sum_first_le_layerF {W V : MultiIndex n → ℝ → En → ℝ} {α : MultiIndex n} {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) :
    (∑ i : Fin n, ‖h1ZeroLpVol (W (i :: α) t)‖ ^ 2) ≤ layerF T W V α t := by
  rw [layerF_eq_norms ht]
  have h2 : (0 : ℝ) ≤ ‖h1ZeroLpVol (W α t)‖ ^ 2 := sq_nonneg _
  have h3 : (0 : ℝ) ≤ ∑ i : Fin n, ‖h1ZeroLpVol (W (i :: i :: α) t)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : (0 : ℝ) ≤ ‖h1ZeroLpVol (V α t)‖ ^ 2 := sq_nonneg _
  linarith

/-- 零阶能量被 `F_α` 控制。 -/
theorem norm_sq_le_layerF {W V : MultiIndex n → ℝ → En → ℝ} {α : MultiIndex n} {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) :
    ‖h1ZeroLpVol (W α t)‖ ^ 2 ≤ layerF T W V α t := by
  rw [layerF_eq_norms ht]
  have h1 : (0 : ℝ) ≤ ∑ i : Fin n, ‖h1ZeroLpVol (W (i :: α) t)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 : (0 : ℝ) ≤ ∑ i : Fin n, ‖h1ZeroLpVol (W (i :: i :: α) t)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : (0 : ℝ) ≤ ‖h1ZeroLpVol (V α t)‖ ^ 2 := sq_nonneg _
  linarith

/-- **第 37 条的逐点估计（一阶能量的导数）**：`|G₀| ≤ (n+1)F_α`。 -/
theorem abs_G0_le_layerF {W V : MultiIndex n → ℝ → En → ℝ} {α : MultiIndex n} {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) :
    |G0 T W (fun s => V α s) α t| ≤ ((n : ℝ) + 1) * layerF T W V α t := by
  have hGval : G0 T W (fun s => V α s) α t
      = -2 * ∑ i : Fin n,
          ⟪h1ZeroLpVol (W (i :: i :: α) t), h1ZeroLpVol (V α t)⟫ := by
    unfold G0
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [timeCurve_apply_of_mem ht, timeCurve_apply_of_mem ht]
  have hS : |∑ i : Fin n,
      ⟪h1ZeroLpVol (W (i :: i :: α) t), h1ZeroLpVol (V α t)⟫|
      ≤ ∑ i : Fin n,
          ‖h1ZeroLpVol (W (i :: i :: α) t)‖ * ‖h1ZeroLpVol (V α t)‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact abs_real_inner_le_norm _ _
  have hterm : ∀ i : Fin n,
      2 * (‖h1ZeroLpVol (W (i :: i :: α) t)‖ * ‖h1ZeroLpVol (V α t)‖)
        ≤ ‖h1ZeroLpVol (W (i :: i :: α) t)‖ ^ 2 + ‖h1ZeroLpVol (V α t)‖ ^ 2 := by
    intro i
    nlinarith [sq_nonneg (‖h1ZeroLpVol (W (i :: i :: α) t)‖ - ‖h1ZeroLpVol (V α t)‖)]
  have hstep : 2 * ∑ i : Fin n,
      ‖h1ZeroLpVol (W (i :: i :: α) t)‖ * ‖h1ZeroLpVol (V α t)‖
      ≤ (∑ i : Fin n, ‖h1ZeroLpVol (W (i :: i :: α) t)‖ ^ 2)
        + (n : ℝ) * ‖h1ZeroLpVol (V α t)‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ i : Fin n,
        2 * (‖h1ZeroLpVol (W (i :: i :: α) t)‖ * ‖h1ZeroLpVol (V α t)‖)
        ≤ ∑ i : Fin n,
            (‖h1ZeroLpVol (W (i :: i :: α) t)‖ ^ 2 + ‖h1ZeroLpVol (V α t)‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin n, ‖h1ZeroLpVol (W (i :: i :: α) t)‖ ^ 2)
            + (n : ℝ) * ‖h1ZeroLpVol (V α t)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  have hFval := layerF_eq_norms (T := T) (W := W) (V := V) (α := α) ht
  have hA : (0 : ℝ) ≤ ∑ i : Fin n, ‖h1ZeroLpVol (W (i :: α) t)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : (0 : ℝ) ≤ ‖h1ZeroLpVol (W α t)‖ ^ 2 := sq_nonneg _
  have hC : (0 : ℝ) ≤ ∑ i : Fin n, ‖h1ZeroLpVol (W (i :: i :: α) t)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hD : (0 : ℝ) ≤ ‖h1ZeroLpVol (V α t)‖ ^ 2 := sq_nonneg _
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [hGval, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2S : 2 * |∑ i : Fin n,
      ⟪h1ZeroLpVol (W (i :: i :: α) t), h1ZeroLpVol (V α t)⟫| ≤ 2 * ∑ i : Fin n,
        ‖h1ZeroLpVol (W (i :: i :: α) t)‖ * ‖h1ZeroLpVol (V α t)‖ := by
    exact mul_le_mul_of_nonneg_left hS (by norm_num)
  rw [hFval]
  nlinarith [h2S, hstep, hA, hB, hC, hD, hn,
    abs_nonneg (∑ i : Fin n, ⟪h1ZeroLpVol (W (i :: i :: α) t), h1ZeroLpVol (V α t)⟫)]

/-- **第 37 条的逐点估计（零阶能量）**：`|2⟪D^αū', D^αū⟫| ≤ (n+1)F_α`。 -/
theorem abs_layerH_le_layerF {W V : MultiIndex n → ℝ → En → ℝ} {α : MultiIndex n}
    {ut : ℝ → L2v} {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (hut : ‖ut t‖ ^ 2 = ‖h1ZeroLpVol (W α t)‖ ^ 2) :
    |layerH W V α ut t| ≤ ((n : ℝ) + 1) * layerF T W V α t := by
  have hinner : |⟪h1ZeroLpVol (V α t), ut t⟫|
      ≤ ‖h1ZeroLpVol (V α t)‖ * ‖ut t‖ := abs_real_inner_le_norm _ _
  have h2ab : 2 * (‖h1ZeroLpVol (V α t)‖ * ‖ut t‖)
      ≤ ‖h1ZeroLpVol (V α t)‖ ^ 2 + ‖ut t‖ ^ 2 := by
    nlinarith [sq_nonneg (‖h1ZeroLpVol (V α t)‖ - ‖ut t‖)]
  have h2ab' : 2 * (‖h1ZeroLpVol (V α t)‖ * ‖ut t‖)
      ≤ ‖h1ZeroLpVol (V α t)‖ ^ 2 + ‖h1ZeroLpVol (W α t)‖ ^ 2 := by
    rw [← hut]
    exact h2ab
  have hFval := layerF_eq_norms (T := T) (W := W) (V := V) (α := α) ht
  have hA : (0 : ℝ) ≤ ∑ i : Fin n, ‖h1ZeroLpVol (W (i :: α) t)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hC : (0 : ℝ) ≤ ∑ i : Fin n, ‖h1ZeroLpVol (W (i :: i :: α) t)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hD : (0 : ℝ) ≤ ‖h1ZeroLpVol (V α t)‖ ^ 2 := sq_nonneg _
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  simp only [layerH, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hFval]
  nlinarith [hinner, h2ab', hA, hC, hD, hn,
    abs_nonneg ⟪h1ZeroLpVol (V α t), ut t⟫]

/-- **逐层极大值估计**（第 6 步的核心）。对 `|α| ≤ m`，

```text
‖D^{i::α}ū(t)‖² + ‖D^αū(t)‖² ≤ (2/T + 2(n+1)) ∫_0^T F_α ,   0 ≤ t ≤ T .
```

一阶能量与零阶能量的能量恒等式分别由 `energyIdentity_H1`（第 5 步）与
`exists_energyIdentity_L2`（定理 2，`X = L²`）提供；两者相加后用 `S09m` 的 `t₀` 手法。
端点 `t = 0, T` 处 `timeCurve` 取 `0`，故由两个连续代表元与 `t ↦ [D^γū(t)]` 的连续性
取极限（第 41 条的端点处理）。

连续性假设只需对 `|γ| ≤ m+1` 成立：证明只在 `γ = α`（`|α| ≤ m`）与 `γ = i :: α`
（`|i :: α| ≤ m+1`）两处引用 `hcont`。`|γ| = m+2` 层的连续性不在 `Step 2` 的交付范围内
（本步骤只从 `MemLpTime` 得到 `L²(0,T;L²)` 归属，不产生更高层的连续性），故不列为假设。 -/
theorem layer_energy_bound (hT : 0 < T) {m : ℕ} {α : MultiIndex n} (hα : α.length ≤ m)
    {W V : MultiIndex n → ℝ → En → ℝ}
    (hWmem : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hVmem : ∀ α s, MemLp (V α s) 2 Vol)
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hVtime : ∀ α, α.length ≤ m → MemLpTime 2 T (fun s => h1ZeroLpVol (V α s)))
    (hcont : ∀ γ, γ.length ≤ m + 1 →
      ContinuousOn (fun s => h1ZeroLpVol (W γ s)) (Set.Icc 0 T))
    (hdW : ∀ α, α.length ≤ m → ∀ s γ, γ.length ≤ 2 →
      HasWeakDerivMulti (W α s) γ (W (γ ++ α) s))
    (hderiv : ∀ α, α.length ≤ m → HasWeakDerivTime T (fun s => h1ZeroLpVol (W α s))
      (fun s => h1ZeroLpVol (V α s))) :
    ∀ t ∈ Set.Icc 0 T,
      (∑ i : Fin n, ‖h1ZeroLpVol (W (i :: α) t)‖ ^ 2) + ‖h1ZeroLpVol (W α t)‖ ^ 2
        ≤ layerBound T W V α := by
  classical
  -- ── 一阶能量：第 5 步的能量恒等式 + `L¹` 连续代表元 ──
  have hweak : HasWeakDerivTime T (Phi0 T W α) (G0 T W (fun s => V α s) α) :=
    energyIdentity_H1 (T := T) hT hWmem hWtime (hVtime α hα) (hdW α hα) (hderiv α hα)
  have hΦint : Integrable (Phi0 T W α) (volume.restrict (Set.Ioo 0 T)) :=
    integrable_limEnergy (T := T) (α := α) hWtime
  have hGint : Integrable (G0 T W (fun s => V α s) α) (volume.restrict (Set.Ioo 0 T)) := by
    have h := (integrable_limEnergyDeriv (T := T) (α := α) hWtime (hVtime α hα)).const_mul (-2)
    have hfun : G0 T W (fun s => V α s) α
        = fun t => -2 * ∑ i : Fin n,
            ⟪timeCurve T (fun s => W (i :: i :: α) s) t, timeCurve T (fun s => V α s) t⟫ := by
      funext t
      rfl
    rw [hfun]
    exact h
  obtain ⟨Ψ, hΨC, hΨae, hΨFTC⟩ :=
    exists_continuous_of_hasWeakDerivTime_L1 hT hΦint hGint hweak
  -- ── 零阶能量：定理 2 用于 `X = L²` ──
  have huT : MemLpTime 2 T (fun t => (hWmem α t).toLp (W α t)) := by
    have hfun : (fun t => (hWmem α t).toLp (W α t)) = fun t => h1ZeroLpVol (W α t) := by
      funext t
      exact (h1ZeroLpVol_eq_toLp (hWmem α t)).symm
    rw [hfun]
    exact hWtime α
  have hvT : MemLpTime 2 T (fun t => (hVmem α t).toLp (V α t)) := by
    have hfun : (fun t => (hVmem α t).toLp (V α t)) = fun t => h1ZeroLpVol (V α t) := by
      funext t
      exact (h1ZeroLpVol_eq_toLp (hVmem α t)).symm
    rw [hfun]
    exact hVtime α hα
  have hderiv' : HasWeakDerivTime T (fun t => (hWmem α t).toLp (W α t))
      (fun t => (hVmem α t).toLp (V α t)) := by
    have hf1 : (fun t => (hWmem α t).toLp (W α t)) = fun t => h1ZeroLpVol (W α t) := by
      funext t
      exact (h1ZeroLpVol_eq_toLp (hWmem α t)).symm
    have hf2 : (fun t => (hVmem α t).toLp (V α t)) = fun t => h1ZeroLpVol (V α t) := by
      funext t
      exact (h1ZeroLpVol_eq_toLp (hVmem α t)).symm
    rw [hf1, hf2]
    exact hderiv α hα
  obtain ⟨ut, hutC, hutae, _hutAC, hutFTC⟩ :=
    exists_energyIdentity_L2 (T := T) (u := W α) (v := V α) hT
      (fun t => hWmem α t) (fun t => hVmem α t) huT hvT hderiv'
  -- ── 两个连续代表元在内部时刻就是能量本身 ──
  have hΨeq : ∀ t ∈ Set.Ioo 0 T, Ψ t = ∑ i : Fin n, ‖h1ZeroLpVol (W (i :: α) t)‖ ^ 2 := by
    intro t ht
    have hf : ContinuousOn Ψ (Set.Ioo 0 T) := hΨC.mono Set.Ioo_subset_Icc_self
    have hg : ContinuousOn
        (fun t => ∑ i : Fin n, ‖h1ZeroLpVol (W (i :: α) t)‖ ^ 2) (Set.Ioo 0 T) := by
      refine (continuousOn_finset_sum' Finset.univ ?_).mono Set.Ioo_subset_Icc_self
      intro i _
      exact (hcont (i :: α) (by simp only [List.length_cons]; omega)).norm.pow 2
    have hae : Ψ =ᵐ[volume.restrict (Set.Ioo 0 T)]
        (fun t => ∑ i : Fin n, ‖h1ZeroLpVol (W (i :: α) t)‖ ^ 2) := by
      refine hΨae.symm.trans ?_
      refine (ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun t ht => ?_)
      show Phi0 T W α t = ∑ i : Fin n, ‖h1ZeroLpVol (W (i :: α) t)‖ ^ 2
      unfold Phi0
      exact Finset.sum_congr rfl fun i _ => by rw [timeCurve_apply_of_mem ht]
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hf hg ht
  have hΨ0eq : ∀ t ∈ Set.Ioo 0 T, ‖ut t‖ ^ 2 = ‖h1ZeroLpVol (W α t)‖ ^ 2 := by
    intro t ht
    have hf : ContinuousOn (fun t => ‖ut t‖ ^ 2) (Set.Ioo 0 T) :=
      (hutC.norm.pow 2).mono Set.Ioo_subset_Icc_self
    have hg : ContinuousOn (fun t => ‖h1ZeroLpVol (W α t)‖ ^ 2) (Set.Ioo 0 T) :=
      ((hcont α (by omega)).norm.pow 2).mono Set.Ioo_subset_Icc_self
    have hae1 : ut =ᵐ[volume.restrict (Set.Ioo 0 T)] (fun t => h1ZeroLpVol (W α t)) := by
      refine hutae.symm.trans ?_
      exact Filter.Eventually.of_forall fun t => (h1ZeroLpVol_eq_toLp (hWmem α t)).symm
    have hae : (fun t => ‖ut t‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        (fun t => ‖h1ZeroLpVol (W α t)‖ ^ 2) := by
      filter_upwards [hae1] with t ht
      rw [ht]
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hf hg ht
  -- ── 配对函数的可积性 ──
  have hutMemLp : MemLp ut 2 (volume.restrict (Set.Ioo 0 T)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hutC
    refine MemLp.of_bound
      ((hutC.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t ⟨ht.1.le, ht.2.le⟩
  have hHint : Integrable (layerH W V α ut) (volume.restrict (Set.Ioo 0 T)) := by
    have hbase : Integrable (fun τ => ⟪h1ZeroLpVol (V α τ), ut τ⟫)
        (volume.restrict (Set.Ioo 0 T)) :=
      integrable_inner_of_memLp (hVtime α hα) hutMemLp
    have h2 := hbase.const_mul 2
    have hfun : layerH W V α ut = fun τ => 2 * ⟪h1ZeroLpVol (V α τ), ut τ⟫ := rfl
    rw [hfun]
    exact h2
  -- ── 零阶能量的牛顿–莱布尼茨公式（把核 `toLp` 换回 `h1ZeroLpVol`）──
  have hHid : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ‖ut t‖ ^ 2 = ‖ut s‖ ^ 2 + ∫ τ in s..t, layerH W V α ut τ := by
    intro s t hs hst htT
    have h0 := hutFTC s t hs hst htT
    have hcongr : (∫ τ in s..t, 2 * ⟪(hVmem α τ).toLp (V α τ), ut τ⟫)
        = ∫ τ in s..t, layerH W V α ut τ := by
      refine intervalIntegral.integral_congr fun τ _ => ?_
      simp only [layerH]
      rw [h1ZeroLpVol_eq_toLp (hVmem α τ)]
    rw [h0, hcongr]
  -- ── `t₀` 手法：两式相加 ──
  have hmain : ∀ t ∈ Set.Icc 0 T,
      Ψ t + ‖ut t‖ ^ 2 ≤ (2 / T + 2 * ((n : ℝ) + 1)) * (∫ τ in (0 : ℝ)..T,
        layerF T W V α τ) := by
    intro t ht
    refine h1_estimate_of_energyIdentities (T := T) (hT := hT)
      (Φ := Ψ) (Ψ := fun t => ‖ut t‖ ^ 2)
      (g := G0 T W (fun s => V α s) α) (h := layerH W V α ut)
      (F := layerF T W V α) (C := (n : ℝ) + 1)
      (hΦcont := hΨC) (hΨcont := hutC.norm.pow 2)
      (hΦid := hΨFTC) (hΨid := hHid)
      (hg := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hGint)
      (hh := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hHint)
      (hFint := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
        (integrable_layerF (T := T) hWtime (hVtime α hα)))
      (hgb := fun τ hτ => abs_G0_le_layerF hτ)
      (hhb := fun τ hτ => abs_layerH_le_layerF hτ (hΨ0eq τ hτ))
      (hΦF := fun τ hτ => by rw [hΨeq τ hτ]; exact sum_first_le_layerF hτ)
      (hΨF := fun τ hτ => by rw [hΨ0eq τ hτ]; exact norm_sq_le_layerF hτ)
      (ht := ht)
  -- ── 由内部延拓到闭区间（端点取极限）──
  have hcontL : ContinuousOn
      (fun t => (∑ i : Fin n, ‖h1ZeroLpVol (W (i :: α) t)‖ ^ 2)
        + ‖h1ZeroLpVol (W α t)‖ ^ 2) (Set.Icc 0 T) := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_finset_sum' Finset.univ fun i _ => (hcont (i :: α) (by simp only [List.length_cons]; omega)).norm.pow 2
    · exact (hcont α (by omega)).norm.pow 2
  have hcontR : ContinuousOn (fun t => Ψ t + ‖ut t‖ ^ 2) (Set.Icc 0 T) :=
    hΨC.add (hutC.norm.pow 2)
  have hle : ∀ s ∈ Set.Ioo 0 T,
      (∑ i : Fin n, ‖h1ZeroLpVol (W (i :: α) s)‖ ^ 2) + ‖h1ZeroLpVol (W α s)‖ ^ 2
        ≤ Ψ s + ‖ut s‖ ^ 2 := by
    intro s hs
    rw [hΨeq s hs, hΨ0eq s hs]
  intro t ht
  have hclos : t ∈ closure (Set.Ioo 0 T) := by
    rw [closure_Ioo (ne_of_lt hT)]
    exact ht
  have hfin : (∑ i : Fin n, ‖h1ZeroLpVol (W (i :: α) t)‖ ^ 2)
      + ‖h1ZeroLpVol (W α t)‖ ^ 2 ≤ Ψ t + ‖ut t‖ ^ 2 :=
    le_on_closure hle (by rw [closure_Ioo (ne_of_lt hT)]; exact hcontL)
      (by rw [closure_Ioo (ne_of_lt hT)]; exact hcontR) hclos
  exact hfin.trans (hmain t ht)

/-- 全部层的控制和 `∑_{|α|≤m} C(T,n)∫_0^T F_α`。 -/
noncomputable def totalBound (T : ℝ) (m : ℕ)
    (W V : MultiIndex n → ℝ → En → ℝ) : ℝ :=
  ∑ α ∈ listsUpTo (n := n) m, layerBound T W V α

/-- 单层的界不超过总和。 -/
theorem layerBound_le_totalBound (hT : 0 < T) {m : ℕ}
    {W V : MultiIndex n → ℝ → En → ℝ} {α : MultiIndex n} (hα : α.length ≤ m) :
    layerBound T W V α ≤ totalBound T m W V := by
  show layerBound T W V α ≤ ∑ β ∈ listsUpTo (n := n) m, layerBound T W V β
  exact Finset.single_le_sum
    (f := fun β : MultiIndex n => layerBound T W V β)
    (fun β _ => layerBound_nonneg (W := W) (V := V) (α := β) hT)
    (mem_listsUpTo.mpr hα)

/-- 任一 `|γ| ≤ m+1` 的 `L²` 范数的平方被 `totalBound` 控制。

`γ = []` 时用零阶能量 `‖ū‖²`；`γ = i :: α` 时用第 `α` 层的一阶能量
`∑ᵢ‖DᵢD^αū‖²`，两者都由 `layer_energy_bound` 控制。 -/
theorem norm_sq_le_totalBound (hT : 0 < T) {m : ℕ}
    {W V : MultiIndex n → ℝ → En → ℝ}
    (hWmem : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hVmem : ∀ α s, MemLp (V α s) 2 Vol)
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hVtime : ∀ α, α.length ≤ m → MemLpTime 2 T (fun s => h1ZeroLpVol (V α s)))
    (hcont : ∀ γ, γ.length ≤ m + 1 →
      ContinuousOn (fun s => h1ZeroLpVol (W γ s)) (Set.Icc 0 T))
    (hdW : ∀ α, α.length ≤ m → ∀ s γ, γ.length ≤ 2 →
      HasWeakDerivMulti (W α s) γ (W (γ ++ α) s))
    (hderiv : ∀ α, α.length ≤ m → HasWeakDerivTime T (fun s => h1ZeroLpVol (W α s))
      (fun s => h1ZeroLpVol (V α s)))
    {γ : MultiIndex n} (hγ : γ.length ≤ m + 1) :
    ∀ t ∈ Set.Icc 0 T, ‖h1ZeroLpVol (W γ t)‖ ^ 2 ≤ totalBound T m W V := by
  intro t ht
  cases γ with
  | nil =>
      have h0 : (0 : ℝ) ≤ ∑ i : Fin n,
          ‖h1ZeroLpVol (W (i :: ([] : MultiIndex n)) t)‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hb := layer_energy_bound (T := T) (m := m) (α := ([] : MultiIndex n)) hT
        (by simp) hWmem hVmem hWtime hVtime hcont hdW hderiv t ht
      have hnil : ‖h1ZeroLpVol (W ([] : MultiIndex n) t)‖ ^ 2
          ≤ (∑ i : Fin n, ‖h1ZeroLpVol (W (i :: ([] : MultiIndex n)) t)‖ ^ 2)
            + ‖h1ZeroLpVol (W ([] : MultiIndex n) t)‖ ^ 2 :=
        le_add_of_nonneg_left h0
      exact le_trans hnil (le_trans hb (layerBound_le_totalBound hT (by simp)))
  | cons i α =>
      have hα : α.length ≤ m := by
        simp only [List.length_cons] at hγ
        omega
      have hb := layer_energy_bound (T := T) (m := m) (α := α) hT hα
        hWmem hVmem hWtime hVtime hcont hdW hderiv t ht
      have hterm : ‖h1ZeroLpVol (W (i :: α) t)‖ ^ 2
          ≤ ∑ j : Fin n, ‖h1ZeroLpVol (W (j :: α) t)‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun j : Fin n => ‖h1ZeroLpVol (W (j :: α) t)‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hb' : (∑ j : Fin n, ‖h1ZeroLpVol (W (j :: α) t)‖ ^ 2) ≤ layerBound T W V α :=
        le_trans (le_add_of_nonneg_right (sq_nonneg _)) hb
      exact le_trans hterm (le_trans hb' (layerBound_le_totalBound hT hα))

/-- **定理 4 (ii)**（消去 `S09o` 的 `hB`）：逐层极大值估计 ⟹ `H^{m+1}` 极大值估计。

假设 `W` 是 `ū` 的各阶空间弱导数代表、`V α` 是 `W α` 的时间弱导数（`|α| ≤ m`），
各层满足 `S09s`/`S09o` 的接口条件（`Step 2` 的输出接口），其中连续性只对 `|γ| ≤ m+1`
的各层要求（`|γ| = m+2` 层的连续性不在接口内，见 `layer_energy_bound` 的说明），`hder0`
是 `(i)` 的逐点弱导数关系。则

```text
max_{0≤t≤T} ‖W ∅ t‖_{H^{m+1}} ≤ #(m+1 层) · √(∑_{|α|≤m} C(T,n)·∫_0^T F_α) ,
```

右端只依赖 `T`、`n`、`m` 与各阶能量的 `L¹(0,T)` 积分（即
`‖ū‖_{L²(0,T;H^{m+2})}` 与 `‖ū'‖_{L²(0,T;H^m)}` 的平方和）；`hB` 已被消去。 -/
theorem theorem4_ii [NeZero n] (hT : 0 < T) {m : ℕ}
    {W V : MultiIndex n → ℝ → En → ℝ}
    (hWmem : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hVmem : ∀ α s, MemLp (V α s) 2 Vol)
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hVtime : ∀ α, α.length ≤ m → MemLpTime 2 T (fun s => h1ZeroLpVol (V α s)))
    (hcont : ∀ γ, γ.length ≤ m + 1 →
      ContinuousOn (fun s => h1ZeroLpVol (W γ s)) (Set.Icc 0 T))
    (hdW : ∀ α, α.length ≤ m → ∀ s γ, γ.length ≤ 2 →
      HasWeakDerivMulti (W α s) γ (W (γ ++ α) s))
    (hderiv : ∀ α, α.length ≤ m → HasWeakDerivTime T (fun s => h1ZeroLpVol (W α s))
      (fun s => h1ZeroLpVol (V α s)))
    (hder0 : ∀ t ∈ Set.Icc 0 T, ∀ γ : ↥(listsUpTo (n := n) (m + 1)),
      HasWeakDerivMulti (W ([] : MultiIndex n) t) γ.1 (W γ.1 t)) :
    ∀ t ∈ Set.Icc 0 T,
      (hmENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1)
        (W ([] : MultiIndex n) t)).toReal
        ≤ ((listsUpTo (n := n) (m + 1)).card : ℝ) * Real.sqrt (totalBound T m W V) := by
  classical
  have hB : ∀ γ : ↥(listsUpTo (n := n) (m + 1)), ∀ t ∈ Set.Icc 0 T,
      (eLpNorm (W γ.1 t) 2 Vol).toReal ≤ Real.sqrt (totalBound T m W V) := by
    intro γ t ht
    rw [toReal_eLpNorm_eq_norm_h1ZeroLpVol (hWmem γ.1 t)]
    have hsq := norm_sq_le_totalBound (T := T) (m := m) hT
      hWmem hVmem hWtime hVtime hcont hdW hderiv (mem_listsUpTo.mp γ.2) t ht
    exact le_of_eq_of_le (Real.sqrt_sq (norm_nonneg _)).symm (Real.sqrt_le_sqrt hsq)
  intro t ht
  have hred := theorem4_ii_reduction (T := T) (m := m)
    (F := fun t => W ([] : MultiIndex n) t)
    (W := fun γ : ↥(listsUpTo (n := n) (m + 1)) => W γ.1)
    (fun t ht γ => hder0 t ht γ)
    (fun γ τ => hWmem γ.1 τ)
    (B := fun _ => Real.sqrt (totalBound T m W V))
    (fun γ t ht => hB γ t ht) t ht
  have hsum : (∑ γ : ↥(listsUpTo (n := n) (m + 1)), Real.sqrt (totalBound T m W V))
      = ((listsUpTo (n := n) (m + 1)).card : ℝ) * Real.sqrt (totalBound T m W V) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
  rw [hsum] at hred
  exact hred

/-- `∫_0^T ‖timeCurve T f t‖² = ‖[f]‖²_{L²(0,T;L²)}`。 -/
theorem integral_timeCurve_norm_sq_eq {T : ℝ} (hT : 0 < T) {f : ℝ → En → ℝ}
    (hf : MemLpTime 2 T (fun s => h1ZeroLpVol (f s))) :
    ∫ t in (0 : ℝ)..T, ‖timeCurve T f t‖ ^ 2
      = (eLpNorm (fun s => h1ZeroLpVol (f s)) 2
          (volume.restrict (Set.Ioo 0 T))).toReal ^ 2 := by
  classical
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hg : MemLp (timeCurve T f) 2 (volume : Measure ℝ) := timeCurve_memLp hf
  have hgsupp : Function.support (fun t => ‖timeCurve T f t‖ ^ 2) ⊆ Set.Ioo 0 T := by
    intro t ht
    by_contra hcon
    rw [Function.mem_support] at ht
    exact ht (by rw [timeCurve_apply_of_notMem hcon, norm_zero, zero_pow two_ne_zero])
  have hintOn : Integrable (fun t => ‖timeCurve T f t‖ ^ 2)
      (volume.restrict (Set.Ioo 0 T)) :=
    integrable_timeCurve_norm_sq hf
  have hint : Integrable (fun t => ‖timeCurve T f t‖ ^ 2) (volume : Measure ℝ) :=
    (integrableOn_iff_integrable_of_support_subset hgsupp).mp hintOn
  have hleft : (∫ t in (0 : ℝ)..T, ‖timeCurve T f t‖ ^ 2)
      = ∫ t, ‖timeCurve T f t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      by_contra h
      exact ht (hgsupp (Function.mem_support.mpr h)))
  have hmain : ∫ t, ‖timeCurve T f t‖ ^ 2
      = (eLpNorm (timeCurve T f) 2 (volume : Measure ℝ)).toReal ^ 2 := by
    have hnonneg : 0 ≤ᵐ[volume] (fun t => ‖timeCurve T f t‖ ^ 2) :=
      Eventually.of_forall fun t => sq_nonneg _
    have h1 : ENNReal.ofReal (∫ t, ‖timeCurve T f t‖ ^ 2)
        = ∫⁻ t, ENNReal.ofReal (‖timeCurve T f t‖ ^ 2) :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnonneg
    have h2 : (∫⁻ t, ENNReal.ofReal (‖timeCurve T f t‖ ^ 2))
        = ∫⁻ t, ‖timeCurve T f t‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr fun t => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ← ofReal_norm (timeCurve T f t)]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
    have h3 : (∫⁻ t, ‖timeCurve T f t‖ₑ ^ (2 : ℝ))
        = eLpNorm (timeCurve T f) 2 (volume : Measure ℝ) ^ (2 : ℝ) := by
      have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (μ := (volume : Measure ℝ))
        (f := timeCurve T f) (by norm_num) hg.aestronglyMeasurable
      have hp : (((2 : NNReal)) : ℝ) = (2 : ℝ) := by norm_num
      rw [hp] at h
      exact h.symm
    have h4 : ENNReal.ofReal (∫ t, ‖timeCurve T f t‖ ^ 2)
        = eLpNorm (timeCurve T f) 2 (volume : Measure ℝ) ^ (2 : ℝ) := by
      rw [h1, h2, h3]
    have h5 := congrArg ENNReal.toReal h4
    rw [ENNReal.toReal_ofReal (integral_nonneg fun t => sq_nonneg _)] at h5
    rw [← ENNReal.toReal_rpow] at h5
    simpa [Real.rpow_natCast] using h5
  have hnorm : eLpNorm (timeCurve T f) 2 (volume : Measure ℝ)
      = eLpNorm (fun s => h1ZeroLpVol (f s)) 2 (volume.restrict (Set.Ioo 0 T)) := by
    show eLpNorm ((Set.Ioo 0 T).indicator (fun s => h1ZeroLpVol (f s))) 2
        (volume : Measure ℝ) = _
    exact eLpNorm_indicator_eq_eLpNorm_restrict (μ := (volume : Measure ℝ)) (p := 2)
      (f := fun s => h1ZeroLpVol (f s)) (s := Set.Ioo 0 T) measurableSet_Ioo.nullMeasurableSet
  rw [hleft, hmain, hnorm]

/-- 时间方向 `L²(0,T;L²)` 的范数。 -/
noncomputable def tNorm (T : ℝ) (f : ℝ → En → ℝ) : ℝ :=
  (eLpNorm (fun s => h1ZeroLpVol (f s)) 2 (volume.restrict (Set.Ioo 0 T))).toReal

theorem tNorm_nonneg (T : ℝ) (f : ℝ → En → ℝ) : 0 ≤ tNorm T f :=
  ENNReal.toReal_nonneg

/-- `W` 的各阶 `L²(0,T;L²)` 范数之和（`‖ū‖_{L²(0,T;H^{m+2})}` 的等价形式）。 -/
noncomputable def WnormSum (T : ℝ) (m : ℕ) (W : MultiIndex n → ℝ → En → ℝ) : ℝ :=
  ∑ γ ∈ listsUpTo (n := n) (m + 2), tNorm T (W γ)

/-- `V` 的各阶 `L²(0,T;L²)` 范数之和（`‖ū'‖_{L²(0,T;H^m)}` 的等价形式）。 -/
noncomputable def VnormSum (T : ℝ) (m : ℕ) (V : MultiIndex n → ℝ → En → ℝ) : ℝ :=
  ∑ α ∈ listsUpTo (n := n) m, tNorm T (V α)

/-- `∫_0^T F_α` 的逐项展开。 -/
theorem intervalIntegral_layerF {W V : MultiIndex n → ℝ → En → ℝ} {α : MultiIndex n}
    (hT : 0 < T)
    (hW : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hV : MemLpTime 2 T (fun s => h1ZeroLpVol (V α s))) :
    ∫ t in (0 : ℝ)..T, layerF T W V α t
      = (∑ i : Fin n, ∫ t in (0 : ℝ)..T, ‖timeCurve T (fun s => W (i :: α) s) t‖ ^ 2)
        + (∫ t in (0 : ℝ)..T, ‖timeCurve T (fun s => W α s) t‖ ^ 2)
        + (∑ i : Fin n, ∫ t in (0 : ℝ)..T,
            ‖timeCurve T (fun s => W (i :: i :: α) s) t‖ ^ 2)
        + (∫ t in (0 : ℝ)..T, ‖timeCurve T (fun s => V α s) t‖ ^ 2) := by
  classical
  have hInt : ∀ (f : ℝ → En → ℝ), MemLpTime 2 T (fun s => h1ZeroLpVol (f s)) →
      IntervalIntegrable (fun t => ‖timeCurve T f t‖ ^ 2) volume 0 T :=
    fun f hf => (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (integrable_timeCurve_norm_sq hf)
  have hAi : IntervalIntegrable (fun t => ∑ i : Fin n,
      ‖timeCurve T (fun s => W (i :: α) s) t‖ ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact integrable_finset_sum' _ (fun i _ => integrable_timeCurve_norm_sq (hW (i :: α)))
  have hBi : IntervalIntegrable (fun t => ‖timeCurve T (fun s => W α s) t‖ ^ 2) volume 0 T :=
    hInt _ (hW α)
  have hCi : IntervalIntegrable (fun t => ∑ i : Fin n,
      ‖timeCurve T (fun s => W (i :: i :: α) s) t‖ ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact integrable_finset_sum' _ (fun i _ => integrable_timeCurve_norm_sq (hW (i :: i :: α)))
  have hDi : IntervalIntegrable (fun t => ‖timeCurve T (fun s => V α s) t‖ ^ 2) volume 0 T :=
    hInt _ hV
  have hlayer : layerF T W V α
      = fun t => (∑ i : Fin n, ‖timeCurve T (fun s => W (i :: α) s) t‖ ^ 2)
        + ‖timeCurve T (fun s => W α s) t‖ ^ 2
        + (∑ i : Fin n, ‖timeCurve T (fun s => W (i :: i :: α) s) t‖ ^ 2)
        + ‖timeCurve T (fun s => V α s) t‖ ^ 2 := rfl
  rw [hlayer]
  rw [intervalIntegral.integral_add (hAi.add hBi |>.add hCi) hDi]
  rw [intervalIntegral.integral_add (hAi.add hBi) hCi]
  rw [intervalIntegral.integral_add hAi hBi]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hInt _ (hW (i :: α)))]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hInt _ (hW (i :: i :: α)))]

/-- `∫_0^T F_α ≤ (2n+2)(S+S')²`。 -/
theorem intervalIntegral_layerF_le {m : ℕ} {W V : MultiIndex n → ℝ → En → ℝ}
    (hT : 0 < T) {α : MultiIndex n} (hα : α.length ≤ m)
    (hW : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hV : ∀ α, α.length ≤ m → MemLpTime 2 T (fun s => h1ZeroLpVol (V α s))) :
    ∫ t in (0 : ℝ)..T, layerF T W V α t
      ≤ (2 * (n : ℝ) + 2) * (WnormSum T m W + VnormSum T m V) ^ 2 := by
  classical
  set S := WnormSum T m W with hS
  set S' := VnormSum T m V with hS'
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun γ _ => tNorm_nonneg T (W γ)
  have hS'0 : 0 ≤ S' := Finset.sum_nonneg fun α _ => tNorm_nonneg T (V α)
  have hmemW : ∀ (β : MultiIndex n), β.length ≤ m + 2 → β ∈ listsUpTo (n := n) (m + 2) :=
    fun β hβ => mem_listsUpTo.mpr hβ
  have hleW : ∀ (β : MultiIndex n), β.length ≤ m + 2 → tNorm T (W β) ≤ S := by
    intro β hβ
    exact Finset.single_le_sum (f := fun β : MultiIndex n => tNorm T (W β))
      (fun β _ => tNorm_nonneg T (W β)) (hmemW β hβ)
  have hleV : ∀ (β : MultiIndex n), β.length ≤ m → tNorm T (V β) ≤ S' := by
    intro β hβ
    exact Finset.single_le_sum (f := fun β : MultiIndex n => tNorm T (V β))
      (fun β _ => tNorm_nonneg T (V β)) (mem_listsUpTo.mpr hβ)
  -- 各分量的界
  have hstepW : ∀ (β : MultiIndex n), β.length ≤ m + 2 →
      ∫ t in (0 : ℝ)..T, ‖timeCurve T (fun s => W β s) t‖ ^ 2 ≤ (S + S') ^ 2 := by
    intro β hβ
    rw [integral_timeCurve_norm_sq_eq hT (hW β)]
    change tNorm T (W β) ^ 2 ≤ (S + S') ^ 2
    have h1 : tNorm T (W β) ≤ S + S' := le_trans (hleW β hβ) (le_add_of_nonneg_right hS'0)
    have h2 : 0 ≤ tNorm T (W β) := tNorm_nonneg T (W β)
    nlinarith [h1, h2, hS0, hS'0]
  have hstepV : ∫ t in (0 : ℝ)..T, ‖timeCurve T (fun s => V α s) t‖ ^ 2 ≤ (S + S') ^ 2 := by
    rw [integral_timeCurve_norm_sq_eq hT (hV α hα)]
    change tNorm T (V α) ^ 2 ≤ (S + S') ^ 2
    have h1 : tNorm T (V α) ≤ S + S' := le_trans (hleV α hα) (le_add_of_nonneg_left hS0)
    have h2 : 0 ≤ tNorm T (V α) := tNorm_nonneg T (V α)
    nlinarith [h1, h2, hS0, hS'0]
  -- 四个部分的界
  have hA : (∑ i : Fin n, ∫ t in (0 : ℝ)..T,
      ‖timeCurve T (fun s => W (i :: α) s) t‖ ^ 2) ≤ (n : ℝ) * (S + S') ^ 2 := by
    calc (∑ i : Fin n, ∫ t in (0 : ℝ)..T,
        ‖timeCurve T (fun s => W (i :: α) s) t‖ ^ 2)
        ≤ ∑ i : Fin n, (S + S') ^ 2 := by
          refine Finset.sum_le_sum fun i _ => hstepW (i :: α) ?_
          rw [List.length_cons]
          omega
      _ = (n : ℝ) * (S + S') ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB : (∫ t in (0 : ℝ)..T, ‖timeCurve T (fun s => W α s) t‖ ^ 2) ≤ (S + S') ^ 2 :=
    hstepW α (by omega)
  have hC : (∑ i : Fin n, ∫ t in (0 : ℝ)..T,
      ‖timeCurve T (fun s => W (i :: i :: α) s) t‖ ^ 2) ≤ (n : ℝ) * (S + S') ^ 2 := by
    calc (∑ i : Fin n, ∫ t in (0 : ℝ)..T,
        ‖timeCurve T (fun s => W (i :: i :: α) s) t‖ ^ 2)
        ≤ ∑ i : Fin n, (S + S') ^ 2 := by
          refine Finset.sum_le_sum fun i _ => hstepW (i :: i :: α) ?_
          simp only [List.length_cons]
          omega
      _ = (n : ℝ) * (S + S') ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hD : (∫ t in (0 : ℝ)..T, ‖timeCurve T (fun s => V α s) t‖ ^ 2) ≤ (S + S') ^ 2 := hstepV
  rw [intervalIntegral_layerF hT hW (hV α hα)]
  nlinarith [hA, hB, hC, hD, hS0, hS'0]

/-- `totalBound ≤ K·(S+S')²`。 -/
theorem totalBound_le {m : ℕ} {W V : MultiIndex n → ℝ → En → ℝ}
    (hT : 0 < T)
    (hW : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hV : ∀ α, α.length ≤ m → MemLpTime 2 T (fun s => h1ZeroLpVol (V α s))) :
    totalBound T m W V
      ≤ ((listsUpTo (n := n) m).card : ℝ) * (2 / T + 2 * ((n : ℝ) + 1)) *
          (2 * (n : ℝ) + 2) * (WnormSum T m W + VnormSum T m V) ^ 2 := by
  classical
  have hcoef : (0 : ℝ) ≤ 2 / T + 2 * ((n : ℝ) + 1) := by positivity
  have hstep : ∀ α ∈ listsUpTo (n := n) m, layerBound T W V α
      ≤ (2 / T + 2 * ((n : ℝ) + 1)) *
          ((2 * (n : ℝ) + 2) * (WnormSum T m W + VnormSum T m V) ^ 2) := by
    intro α hα
    have hα' : α.length ≤ m := mem_listsUpTo.mp hα
    have h := intervalIntegral_layerF_le (T := T) (m := m) (W := W) (V := V) hT hα' hW hV
    have hl : layerBound T W V α
        = (2 / T + 2 * ((n : ℝ) + 1)) * ∫ t in (0 : ℝ)..T, layerF T W V α t := rfl
    rw [hl]
    have h2 : (0 : ℝ) ≤ (2 * (n : ℝ) + 2) * (WnormSum T m W + VnormSum T m V) ^ 2 := by
      have h1 : (0 : ℝ) ≤ WnormSum T m W + VnormSum T m V := by
        rw [WnormSum, VnormSum]
        exact add_nonneg
          (Finset.sum_nonneg fun γ _ => tNorm_nonneg T (W γ))
          (Finset.sum_nonneg fun α _ => tNorm_nonneg T (V α))
      positivity
    exact mul_le_mul_of_nonneg_left h hcoef
  calc (∑ α ∈ listsUpTo (n := n) m, layerBound T W V α)
      ≤ ∑ α ∈ listsUpTo (n := n) m,
          (2 / T + 2 * ((n : ℝ) + 1)) *
            ((2 * (n : ℝ) + 2) * (WnormSum T m W + VnormSum T m V) ^ 2) :=
        Finset.sum_le_sum hstep
    _ = ((listsUpTo (n := n) m).card : ℝ) * ((2 / T + 2 * ((n : ℝ) + 1)) *
          ((2 * (n : ℝ) + 2) * (WnormSum T m W + VnormSum T m V) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((listsUpTo (n := n) m).card : ℝ) * (2 / T + 2 * ((n : ℝ) + 1)) *
          (2 * (n : ℝ) + 2) * (WnormSum T m W + VnormSum T m V) ^ 2 := by
        ring

/-- **定理 4 (ii)，`L²` 范数形式**（消去 `hB` 后的最终极大值估计）。

```text
max_{0≤t≤T} ‖W ∅ t‖_{H^{m+1}}
  ≤ #(m+1 层) · √(#(m 层) · C(T,n) · (2n+2)) · ( ∑_{|γ|≤m+2} ‖W γ‖_{L²(0,T;L²)}
      + ∑_{|α|≤m} ‖V α‖_{L²(0,T;L²)} ) .
```

即 Evans `align:ch05-H1-m阶估计` 的（常数等价）形式：右端是
`‖ū‖_{L²(0,T;H^{m+2})} + ‖ū'‖_{L²(0,T;H^m)}` 的等价范数，常数只依赖 `T`、`n`、`m`。 -/
theorem theorem4_ii_norm [NeZero n] (hT : 0 < T) {m : ℕ}
    {W V : MultiIndex n → ℝ → En → ℝ}
    (hWmem : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hVmem : ∀ α s, MemLp (V α s) 2 Vol)
    (hWtime : ∀ γ, MemLpTime 2 T (fun s => h1ZeroLpVol (W γ s)))
    (hVtime : ∀ α, α.length ≤ m → MemLpTime 2 T (fun s => h1ZeroLpVol (V α s)))
    (hcont : ∀ γ, γ.length ≤ m + 1 →
      ContinuousOn (fun s => h1ZeroLpVol (W γ s)) (Set.Icc 0 T))
    (hdW : ∀ α, α.length ≤ m → ∀ s γ, γ.length ≤ 2 →
      HasWeakDerivMulti (W α s) γ (W (γ ++ α) s))
    (hderiv : ∀ α, α.length ≤ m → HasWeakDerivTime T (fun s => h1ZeroLpVol (W α s))
      (fun s => h1ZeroLpVol (V α s)))
    (hder0 : ∀ t ∈ Set.Icc 0 T, ∀ γ : ↥(listsUpTo (n := n) (m + 1)),
      HasWeakDerivMulti (W ([] : MultiIndex n) t) γ.1 (W γ.1 t)) :
    ∀ t ∈ Set.Icc 0 T,
      (hmENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1)
        (W ([] : MultiIndex n) t)).toReal
        ≤ ((listsUpTo (n := n) (m + 1)).card : ℝ) *
          Real.sqrt (((listsUpTo (n := n) m).card : ℝ) * (2 / T + 2 * ((n : ℝ) + 1)) *
            (2 * (n : ℝ) + 2)) *
          (WnormSum T m W + VnormSum T m V) := by
  classical
  have hSS0 : 0 ≤ WnormSum T m W + VnormSum T m V := by
    rw [WnormSum, VnormSum]
    exact add_nonneg
      (Finset.sum_nonneg fun γ _ => tNorm_nonneg T (W γ))
      (Finset.sum_nonneg fun α _ => tNorm_nonneg T (V α))
  have hK0 : 0 ≤ ((listsUpTo (n := n) m).card : ℝ) * (2 / T + 2 * ((n : ℝ) + 1)) *
      (2 * (n : ℝ) + 2) := by
    have h1 : (0 : ℝ) ≤ 2 / T + 2 * ((n : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) ≤ 2 * (n : ℝ) + 2 := by positivity
    positivity
  intro t ht
  have hbase := theorem4_ii (T := T) (m := m) hT hWmem hVmem hWtime hVtime
    hcont hdW hderiv hder0 t ht
  have hTb := totalBound_le (T := T) (m := m) (W := W) (V := V) hT hWtime hVtime
  have hsqrt : Real.sqrt (totalBound T m W V) ≤
      Real.sqrt (((listsUpTo (n := n) m).card : ℝ) * (2 / T + 2 * ((n : ℝ) + 1)) *
        (2 * (n : ℝ) + 2)) * (WnormSum T m W + VnormSum T m V) := by
    have h1 := Real.sqrt_le_sqrt hTb
    have h2 : Real.sqrt (((listsUpTo (n := n) m).card : ℝ) * (2 / T + 2 * ((n : ℝ) + 1)) *
        (2 * (n : ℝ) + 2) * (WnormSum T m W + VnormSum T m V) ^ 2)
        = Real.sqrt (((listsUpTo (n := n) m).card : ℝ) * (2 / T + 2 * ((n : ℝ) + 1)) *
          (2 * (n : ℝ) + 2)) * (WnormSum T m W + VnormSum T m V) := by
      rw [Real.sqrt_mul hK0, Real.sqrt_sq hSS0]
    rwa [h2] at h1
  have hstep : ((listsUpTo (n := n) (m + 1)).card : ℝ) * Real.sqrt (totalBound T m W V)
      ≤ ((listsUpTo (n := n) (m + 1)).card : ℝ) *
          Real.sqrt (((listsUpTo (n := n) m).card : ℝ) * (2 / T + 2 * ((n : ℝ) + 1)) *
            (2 * (n : ℝ) + 2)) * (WnormSum T m W + VnormSum T m V) := by
    have h := mul_le_mul_of_nonneg_left hsqrt (by positivity :
      (0 : ℝ) ≤ ((listsUpTo (n := n) (m + 1)).card : ℝ))
    calc ((listsUpTo (n := n) (m + 1)).card : ℝ) * Real.sqrt (totalBound T m W V)
        ≤ ((listsUpTo (n := n) (m + 1)).card : ℝ) *
            (Real.sqrt (((listsUpTo (n := n) m).card : ℝ) * (2 / T + 2 * ((n : ℝ) + 1)) *
              (2 * (n : ℝ) + 2)) * (WnormSum T m W + VnormSum T m V)) := h
      _ = ((listsUpTo (n := n) (m + 1)).card : ℝ) *
            Real.sqrt (((listsUpTo (n := n) m).card : ℝ) * (2 / T + 2 * ((n : ℝ) + 1)) *
              (2 * (n : ℝ) + 2)) * (WnormSum T m W + VnormSum T m V) := by ring
  exact le_trans hbase hstep

end Layer

end ch05s09

end LeanProject.PDE
