import MathNote.PDE.Holder.Holder

/-!
# Evans 第 5 章 §1：`examples:例在gamma上的例子`（`u(x) = |x|^γ`）

对应 LaTeX：`Chapter-05/section-01.tex:109`，`\label{examples:例在gamma上的例子}`。

设 `U = (-1,1)`、`u(x) = |x|^γ`（`0 < γ < 1`）。笔记要证两件事：
1. `u` 在 `U` 上 `γ` 阶 Hölder 连续，即 `u ∈ C^{0,γ}(\overline U)`；
2. `u` 在原点不可微，即 `u ∉ C^1(\overline U)`。

## 证明要点

1. **Hölder 估计**（笔记 `section-01.tex:116`–`119`）：`t ↦ t^γ`（`0 < γ ≤ 1`）次可加，
   即 `(a+b)^γ ≤ a^γ + b^γ`（Mathlib：`Real.rpow_add_le_add_rpow`）。
   取 `a = min(|x|,|y|)`、`b = ||x|-|y||` 得
   `||x|^γ - |y|^γ| ≤ ||x|-|y||^γ ≤ |x-y|^γ`
   （末步用反三角不等式 `|a| - |b| ≤ |a - b|`）。
   于是 `HolderOn U γ u` 的常数取 `C = 1`。

2. **不可微性**（笔记 `section-01.tex:122`–`126`）：若 `u` 在 `0` 可微，差商
   `(u(t) - u(0))/(t - 0)` 在 `t → 0⁺` 时有有限极限。但对 `t > 0`，
   `(u(t)-u(0))/t = t^γ/t = t^{γ-1}`，而 `γ - 1 < 0` 时
   `t^{γ-1} → +∞`（Mathlib：`tendsto_rpow_neg_nhdsGT_zero`）。`atTop` 与 `𝓝 c` 不能并存，矛盾。

## 与笔记的差别（如实记录）

笔记把 `|x|^γ` 直接看作 `U = (-1,1)` 上的一元函数；本库的 `HolderOn` 定义在
`EuclideanSpace ℝ (Fin 1)` 上，故用 `fun x => |x 0| ^ γ`（定义域取 `gammaU`），
并把 `‖x - y‖` 化成 `|x 0 - y 0|`。不可微性部分直接在 `ℝ` 上陈述
（`EuclideanSpace ℝ (Fin 1)` 与 `ℝ` 等距，但本文件不铺设该等距）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

/-! ## 1. Hölder 估计 -/

/-- **`t ↦ t^γ`（`0 < γ ≤ 1`）的次可加性给出的差估计**：
若 `0 ≤ a ≤ b` 且 `b - a ≤ d`，则 `b^γ - a^γ ≤ d^γ`。

这是笔记 `section-01.tex:116` 的 `a^γ - b^γ ≤ (a-b)^γ` 的一般形式。 -/
theorem rpow_sub_le_of_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbd : b - a ≤ d) :
    b ^ γ - a ^ γ ≤ d ^ γ := by
  have hba : 0 ≤ b - a := by linarith
  have hkey : (a + (b - a)) ^ γ ≤ a ^ γ + (b - a) ^ γ :=
    Real.rpow_add_le_add_rpow ha hba hγ0.le hγ1
  have hsum : a + (b - a) = b := by ring
  rw [hsum] at hkey
  have hmono : (b - a) ^ γ ≤ d ^ γ := Real.rpow_le_rpow hba hbd hγ0.le
  linarith

/-- **核心 Hölder 估计**（笔记 `section-01.tex:118`）：
`0 < γ ≤ 1` 时，`||x|^γ - |y|^γ| ≤ |x - y|^γ` 对一切 `x, y ∈ ℝ` 成立。 -/
theorem abs_rpow_sub_abs_rpow_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (x y : ℝ) :
    |(|x| ^ γ - |y| ^ γ)| ≤ |x - y| ^ γ := by
  rcases le_total |x| |y| with hle | hle
  · -- `|x| ≤ |y|`
    have h1 : |y| - |x| ≤ |x - y| := by
      have h := abs_sub_abs_le_abs_sub y x
      rwa [abs_sub_comm y x] at h
    have hd := rpow_sub_le_of_le hγ0 hγ1 (abs_nonneg x) hle h1
    have hnonpos : |x| ^ γ - |y| ^ γ ≤ 0 := by
      have h2 : |x| ^ γ ≤ |y| ^ γ := Real.rpow_le_rpow (abs_nonneg x) hle hγ0.le
      linarith
    rw [abs_of_nonpos hnonpos]
    linarith
  · -- `|y| ≤ |x|`
    have h1 : |x| - |y| ≤ |x - y| :=
      abs_sub_abs_le_abs_sub x y
    have hd := rpow_sub_le_of_le hγ0 hγ1 (abs_nonneg y) hle h1
    have hnonneg : 0 ≤ |x| ^ γ - |y| ^ γ := by
      have h2 : |y| ^ γ ≤ |x| ^ γ := Real.rpow_le_rpow (abs_nonneg y) hle hγ0.le
      linarith
    rw [abs_of_nonneg hnonneg]
    exact hd

/-- `EuclideanSpace ℝ (Fin 1)` 的范数就是坐标绝对值。 -/
theorem euclid_one_norm_eq_abs (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- 例子的定义域：`EuclideanSpace ℝ (Fin 1)` 中对应 `(-1,1)` 的集合。 -/
def gammaU : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 1}

set_option maxHeartbeats 1000000 in
/-- **`\label{examples:例在gamma上的例子}` 的 Hölder 部分**（笔记 `section-01.tex:120`）：
`0 < γ ≤ 1` 时，`u(x) = |x|^γ` 在 `U = (-1,1)` 上 `γ` 阶 Hölder 连续，
即 `u ∈ C^{0,γ}(\overline U)`，且 Hölder 常数可取 `1`。 -/
theorem gamma_holderOn {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    HolderOn gammaU γ (fun x : EuclideanSpace ℝ (Fin 1) => |x 0| ^ γ) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro x _ y _
  have hnorm : ‖x - y‖ = |x 0 - y 0| := by
    rw [euclid_one_norm_eq_abs (x - y)]
    rfl
  rw [hnorm, one_mul]
  exact abs_rpow_sub_abs_rpow_le hγ0 hγ1 (x 0) (y 0)

/-! ## 2. 原点不可微 -/

set_option maxHeartbeats 1000000 in
/-- **`\label{examples:例在gamma上的例子}` 的不可微部分**（笔记 `section-01.tex:122`–`126`）：
`0 < γ < 1` 时，`x ↦ |x|^γ` 在原点不可微。

证：若可微且导数为 `c`，则差商 `(u(t) - u(0))/t` 沿 `t → 0⁺` 趋于 `c`；
但对 `t > 0` 该差商等于 `t^{γ-1}`，而 `γ - 1 < 0` 时 `t^{γ-1} → +∞`。
`atTop` 与 `𝓝 c` 不能同时成立。 -/
theorem gamma_not_differentiableAt {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ¬ DifferentiableAt ℝ (fun x : ℝ => |x| ^ γ) 0 := by
  intro hdiff
  set c : ℝ := fderiv ℝ (fun x : ℝ => |x| ^ γ) 0 1 with hc
  -- 差商极限
  have hderiv : HasDerivAt (fun x : ℝ => |x| ^ γ) c 0 := by
    have h := hdiff.hasFDerivAt.hasDerivAt
    simpa [hc] using h
  have hslope := hderiv.tendsto_slope_zero_right
  -- 在 `𝓝[>] 0` 上斜率等于 `t^(γ-1)`
  have hEq : (fun t : ℝ => t⁻¹ • (|0 + t| ^ γ - |0| ^ γ)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t => t ^ (γ - 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    simp only [zero_add, abs_zero, sub_zero, smul_eq_mul, abs_of_pos ht0]
    rw [Real.zero_rpow (ne_of_gt hγ0)]
    rw [Real.rpow_sub ht0 γ 1, Real.rpow_one, div_eq_inv_mul]
    ring
  have hslope' : Tendsto (fun t : ℝ => t ^ (γ - 1)) (𝓝[>] (0 : ℝ)) (𝓝 c) :=
    hslope.congr' hEq
  -- 另一侧：`t^(γ-1) → +∞`
  have htop : Tendsto (fun t : ℝ => t ^ (γ - 1)) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith : γ - 1 < 0)
  -- 取公共点得矛盾
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), |c| + 1 ≤ t ^ (γ - 1) :=
    htop.eventually (eventually_ge_atTop (|c| + 1))
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ^ (γ - 1) < |c| + 1 :=
    hslope'.eventually (eventually_lt_nhds (by linarith [le_abs_self c] : c < |c| + 1))
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  linarith

end LeanProject.PDE
