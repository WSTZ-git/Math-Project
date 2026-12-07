import Mathlib
import MathNote.PDE.WeakDeriv.Sobolev

/-!
# Hölder 空间 `C^{k,γ}(Ū)`（§1）

对应 LaTeX：`Chapter-05/section-01.tex`。

本文建立 Evans《偏微分方程》第 5 章第 1 节的 H"older 空间：

* `HolderOn U γ u`：以 `γ` 为指数的 Hölder 连续函数（`align:ch05-holder`）
* `holderSeminorm U γ u`：`[u]_{C^{0,γ}(Ū)}`（`definition:ch05-holder范数` (ii)）
* `supNormOn U u`：`‖u‖_{C(Ū)}`（`definition:ch05-holder范数` (i)）
* `MemCkClosure k U u`：`C^k(Ū)`
* `MemCkGamma k γ U u`：Hölder 空间 `C^{k,γ}(Ū)`（`definition:ch05-Ckgamma`）

## 表示选择

`C^k(Ū)` 的 LaTeX 定义是「`D^α u`（`|α| ≤ k`）在 `U` 的任意有界子集上一致连续」。
在 `EuclideanSpace ℝ (Fin n)` 上，有界子集都落在某个 `Metric.ball 0 R` 内，故等价于:
对每个 `R ≥ 0`，`D^α u` 在 `U ∩ ball 0 R` 上一致连续。本文采用 `ε-δ` 形式
（`UniformContinuousOnBdd`），它不必谈论闭包上的延拓函数。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- `U` 上「有界子集一致连续」（`ε-δ` 形式）。 -/
def UniformContinuousOnBdd (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ δ > 0, ∀ x ∈ U ∩ Metric.ball 0 R,
    ∀ y ∈ U ∩ Metric.ball 0 R, dist x y < δ → dist (f x) (f y) < ε

theorem UniformContinuousOnBdd.add {U : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : UniformContinuousOnBdd U f)
    (hg : UniformContinuousOnBdd U g) : UniformContinuousOnBdd U (fun x => f x + g x) := by
  intro R hR ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf R hR (ε / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg R hR (ε / 2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy hxy => ?_⟩
  have h1 := h₁ x hx y hy (lt_of_lt_of_le hxy (min_le_left _ _))
  have h2 := h₂ x hx y hy (lt_of_lt_of_le hxy (min_le_right _ _))
  rw [dist_eq_norm] at h1 h2 ⊢
  calc ‖(f x + g x) - (f y + g y)‖ = ‖(f x - f y) + (g x - g y)‖ := by ring_nf
    _ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

theorem UniformContinuousOnBdd.neg {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : UniformContinuousOnBdd U f) :
    UniformContinuousOnBdd U (fun x => -f x) := by
  intro R hR ε hε
  obtain ⟨δ, hδ, h⟩ := hf R hR ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  have := h x hx y hy hxy
  rw [dist_eq_norm] at this ⊢
  rwa [show -f x - -f y = -(f x - f y) by ring, norm_neg]

/-! ## Hölder 连续 -/

/-- **Hölder 连续**：存在常数 `C ≥ 0` 使 `|u x - u y| ≤ C * ‖x - y‖^γ`
（`align:ch05-holder`）。

**常数约定与笔记的差别（等价，非弱化）**：笔记 `align:ch05-holder` 写
`|u x - u y| \le C \|x-y\|^\gamma`，其中 `C \in \mathbb{R}`；Lean 写 `∃ C, 0 ≤ C`。
两者等价：

* Lean 的 `C` 也是实数，故 `∃ C, 0 ≤ C` 蕴含笔记的 `C \in \mathbb{R}`；
* 反之设笔记的 `C \in \mathbb{R}` 满足上式。取 `C' := max C 0`，则 `0 ≤ C'`。
  若 `C ≥ 0`，则 `C' = C`，不等式不变。若 `C < 0`，则对 `x ≠ y` 有
  `C \|x-y\|^\gamma < 0 \le |u x - u y|`，而不等式要求 `|u x - u y| ≤ C\|x-y\|^\gamma`，
  故必有 `|u x - u y| = 0`；对 `x = y` 两端同为 `0`。于是 `u` 在 `U` 上为常数，
  `|u x - u y| = 0 ≤ C'\|x-y\|^\gamma` 仍成立。

故两种写法定义出同一个谓词；Lean 取 `0 ≤ C` 只是为了后续估计中省去讨论
`C` 的符号，并让「`C` 非负」这一常用事实随定义一起给出。 -/
def HolderOn (U : Set (EuclideanSpace ℝ (Fin n))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ C * ‖x - y‖ ^ γ

/-- Hölder 连续蕴含连续（`γ > 0`）。 -/
theorem HolderOn.continuousOn {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : HolderOn U γ u) (hγ : 0 < γ) :
    ContinuousOn u U := by
  obtain ⟨C, hC, hb⟩ := h
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · refine ⟨1, by norm_num, ?_⟩
    intro y hy _
    have h0 : |u y - u x| ≤ 0 := by
      have := hb y hy x hx
      rw [← hC0, zero_mul] at this
      exact this
    have hEq : u y = u x := by
      have := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
      linarith
    simp [hEq, hε]
  · have hεC : 0 < ε / (2 * C) := by positivity
    refine ⟨(ε / (2 * C)) ^ (1 / γ), Real.rpow_pos_of_pos hεC _, ?_⟩
    intro y hy hyx
    have hxy : |u y - u x| ≤ C * ‖y - x‖ ^ γ := hb y hy x hx
    have hdist : ‖y - x‖ ≤ (ε / (2 * C)) ^ (1 / γ) := le_of_lt hyx
    have hpow : ‖y - x‖ ^ γ ≤ ((ε / (2 * C)) ^ (1 / γ)) ^ γ :=
      Real.rpow_le_rpow (norm_nonneg _) hdist hγ.le
    have hsimp : ((ε / (2 * C)) ^ (1 / γ)) ^ γ = ε / (2 * C) := by
      rw [← Real.rpow_mul hεC.le]
      have : 1 / γ * γ = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [hsimp] at hpow
    have h1 : C * ‖y - x‖ ^ γ ≤ C * (ε / (2 * C)) :=
      mul_le_mul_of_nonneg_left hpow hC
    have h2 : C * (ε / (2 * C)) = ε / 2 := by field_simp
    rw [Real.dist_eq]
    calc |u y - u x| ≤ C * ‖y - x‖ ^ γ := hxy
      _ ≤ C * (ε / (2 * C)) := h1
      _ = ε / 2 := h2
      _ < ε := by linarith

/-- 常数函数是 Hölder 连续的。 -/
theorem holderOn_const (U : Set (EuclideanSpace ℝ (Fin n))) (γ : ℝ) (c : ℝ) :
    HolderOn U γ (fun _ => c) := by
  refine ⟨0, le_refl _, ?_⟩
  intro x _ y _
  simp

/-- Hölder 连续对数乘封闭。 -/
theorem HolderOn.const_mul {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) (h : HolderOn U γ u) :
    HolderOn U γ (fun x => c * u x) := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨|c| * C, by positivity, ?_⟩
  intro x hx y hy
  have h1 : |c * u x - c * u y| = |c| * |u x - u y| := by
    rw [← mul_sub, abs_mul]
  rw [h1]
  calc |c| * |u x - u y| ≤ |c| * (C * ‖x - y‖ ^ γ) :=
        mul_le_mul_of_nonneg_left (hb x hx y hy) (abs_nonneg _)
    _ = |c| * C * ‖x - y‖ ^ γ := by ring

/-- Hölder 连续对加法封闭。 -/
theorem HolderOn.add {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HolderOn U γ u) (hv : HolderOn U γ v) :
    HolderOn U γ (fun x => u x + v x) := by
  obtain ⟨Cu, hCu, hbu⟩ := hu
  obtain ⟨Cv, hCv, hbv⟩ := hv
  refine ⟨Cu + Cv, by positivity, ?_⟩
  intro x hx y hy
  have h1 : u x + v x - (u y + v y) = (u x - u y) + (v x - v y) := by ring
  rw [h1]
  calc |(u x - u y) + (v x - v y)| ≤ |u x - u y| + |v x - v y| := abs_add_le _ _
    _ ≤ Cu * ‖x - y‖ ^ γ + Cv * ‖x - y‖ ^ γ :=
        add_le_add (hbu x hx y hy) (hbv x hx y hy)
    _ = (Cu + Cv) * ‖x - y‖ ^ γ := by ring

/-- Hölder 连续对取负封闭。 -/
theorem HolderOn.neg {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : HolderOn U γ u) :
    HolderOn U γ (fun x => -u x) := by
  have := h.const_mul (-1)
  simpa using this

/-- Hölder 连续对减法封闭。 -/
theorem HolderOn.sub {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HolderOn U γ u) (hv : HolderOn U γ v) :
    HolderOn U γ (fun x => u x - v x) := by
  have := hu.add hv.neg
  simpa only [sub_eq_add_neg] using this

/-- 若两函数在 `U` 上相等，H"older 连续性互换。 -/
theorem holderOn_congr {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : ∀ x ∈ U, u x = v x) (hv : HolderOn U γ v) :
    HolderOn U γ u := by
  obtain ⟨C, hC, hb⟩ := hv
  refine ⟨C, hC, ?_⟩
  intro x hx y hy
  rw [h x hx, h y hy]
  exact hb x hx y hy

/-- **一致极限保持 Hölder 常数**：这是 `C^{k,γ}` 完备性的核心步骤。

若 `uₘ → u` 逐点收敛，且 `[uₘ]_{C^{0,γ}} ≤ C` 一致有界，则 `[u]_{C^{0,γ}} ≤ C`。 -/
theorem holderOn_of_tendsto {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ m, ∀ x ∈ U, ∀ y ∈ U, |u m x - u m y| ≤ C * ‖x - y‖ ^ γ)
    (hlim : ∀ x, Filter.Tendsto (fun m => u m x) Filter.atTop (nhds (u₀ x))) :
    HolderOn U γ u₀ := by
  refine ⟨C, hC, ?_⟩
  intro x hx y hy
  have h1 : Filter.Tendsto (fun m => |u m x - u m y|) Filter.atTop
      (nhds |u₀ x - u₀ y|) := by
    have h2 : Filter.Tendsto (fun m => u m x - u m y) Filter.atTop (nhds (u₀ x - u₀ y)) :=
      (hlim x).sub (hlim y)
    exact h2.abs
  exact le_of_tendsto h1 (Filter.Eventually.of_forall fun m => hb m x hx y hy)

/-! ## Hölder 半范数与范数 -/

/-- `γ` 阶 Hölder 半范数 `[u]_{C^{0,γ}(Ū)}`（`definition:ch05-holder范数` (ii)）。 -/
noncomputable def holderSeminorm (U : Set (EuclideanSpace ℝ (Fin n))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {r : ℝ | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ r = |u x - u y| / ‖x - y‖ ^ γ})

/-- 一致范数 `‖u‖_{C(Ū)} = sup_{x∈U} |u x|`（`definition:ch05-holder范数` (i)）。 -/
noncomputable def supNormOn (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ⨆ x : U, ENNReal.ofReal |u x|

/-- 半范数有限则 H"older 连续。 -/
theorem holderOn_of_holderSeminorm_lt_top {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : holderSeminorm U γ u < ⊤) :
    HolderOn U γ u := by
  have hle : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ γ) ≤ holderSeminorm U γ u := by
    intro x hx y hy hxy
    exact le_sSup ⟨|u x - u y| / ‖x - y‖ ^ γ, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
  have htop : holderSeminorm U γ u ≠ ⊤ := ne_of_lt h
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ holderSeminorm U γ u = ENNReal.ofReal C :=
    ⟨(holderSeminorm U γ u).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal htop).symm⟩
  refine ⟨C, hC.1, ?_⟩
  intro x hx y hy
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, abs_zero, norm_zero]
    exact mul_nonneg hC.1 (Real.rpow_nonneg le_rfl γ)
  · have h1 : ENNReal.ofReal (|u x - u y| / ‖x - y‖ ^ γ) ≤ ENNReal.ofReal C := by
      rw [← hC.2]; exact hle x hx y hy hxy
    rw [ENNReal.ofReal_le_ofReal_iff hC.1] at h1
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hdpos : 0 < ‖x - y‖ ^ γ := Real.rpow_pos_of_pos (by rwa [norm_pos_iff]) _
    rw [div_le_iff₀ hdpos] at h1
    exact h1

/-! ## `C^k(Ū)` 与 Hölder 空间 `C^{k,γ}(Ū)` -/

/-- `C^k(Ū)`：`k` 次连续可微，且所有 `|α| ≤ k` 阶导数在有界子集上一致连续。 -/
def MemCkClosure (k : ℕ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ (k : ℕ∞) u U ∧
    ∀ α : MultiIndex n, α.length ≤ k → UniformContinuousOnBdd U (iterDeriv u α)

/-- Hölder 空间 `C^{k,γ}(Ū)`（`definition:ch05-Ckgamma`）。 -/
def MemCkGamma (k : ℕ) (γ : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemCkClosure k U u ∧ ∀ α : MultiIndex n, α.length = k → HolderOn U γ (iterDeriv u α)

/-- `C^{0,γ}(Ū)` 就是 H"older 连续且一致连续到边界。 -/
theorem memCkGamma_zero_iff {γ : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemCkGamma 0 γ U u ↔ MemCkClosure 0 U u ∧ HolderOn U γ u := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := h2 [] (by simp)
    simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro α hα
    have hnil : α = [] := List.eq_nil_of_length_eq_zero hα
    subst hnil
    simpa using h2

/-- `C^{k,γ}(Ū) ⊆ C^k(Ū)`。 -/
theorem MemCkGamma.toMemCkClosure {k : ℕ} {γ : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemCkGamma k γ U u) : MemCkClosure k U u :=
  h.1


/-! ## 补充：`C^{k,γ}(Ū)` 完备性的**凸区域加强版**

本节的 `MemCkGamma.banach_of_convex` 与文件末尾的 `MemCkGamma.banach` 都多出假设
`Convex ℝ U`（`banach` 还多 `Bornology.IsBounded U`），结论只给逐点收敛。
它们**不是**笔记 `theorem:ch05-holder空间Banach`（`section-01.tex` 388–390，证明 391–516）
的对应声明 —— 笔记只要求 `U` 开，且要求的是「Cauchy 列按范数收敛」。这两条是
**凸区域的加强版**（多出凸性假设；结论只到逐点收敛，不给范数收敛），只作参考，
引用笔记环境时不要用它们。

笔记环境的忠实声明是 `Ch05/S01_Holder.lean:1521` 的 `MemCkGamma.banach_of_cauchy`
（假设只有 `IsOpen U`，Cauchy 条件按 `‖·‖_{C^{k,γ}}` 逐项展开，结论含范数收敛）；
另有 `Holder/HolderNorm.lean:140` 的 `MemCkGamma.banach_of_uniformCauchy`（同样不要求凸，
Cauchy 条件按「各阶导数的上确界部分 + 最高阶 Hölder 半范数」分列）。逐条核验见
`Ch05/ENV_AUDIT.md` §1 #17 与 §16 第 8 条。

本文件保留凸加强版的理由：这里走的是「一致有界 `hbound` + 逐点收敛 `hconv` ⟹
一致收敛」的路线，需要各阶导数族在 `U` 上的**等度连续性**；对凸 `U` 由中值定理从
`hbound` 得到一致 Lipschitz 界（`banach_of_convex` 的 `hequi`），对非凸 `U`
两点间的线段会跑出 `U`，这一步不成立。笔记的路线不经此步：它从**范数 Cauchy** 出发，
一致 Cauchy 本身就给出各阶导数在 `U` 的有界子集上的一致连续性，无需凸性
（见 `banach_of_cauchy` 的 Step 5–8）。 -/

variable {n : ℕ}

/-- ℝⁿ 的简写。 -/
abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- 对偶基元素  ↦ ⟪single i 1, v⟫。 -/
noncomputable def dualBasis (n : ℕ) : Fin n → (Euclid n →L[ℝ] ℝ) :=
  fun i => innerSL ℝ (EuclideanSpace.single i (1 : ℝ))

/-- 候选导数 Σ_i L(i::α) x • dualBasis i。 -/
noncomputable def fderivCand (L : MultiIndex n → Euclid n → ℝ) (α : MultiIndex n) (x : Euclid n) :
    Euclid n →L[ℝ] ℝ :=
  ∑ i : Fin n, L (i :: α) x • dualBasis n i

theorem dualBasis_apply (i : Fin n) (v : Euclid n) :
    dualBasis n i v = v i := by
  simp [dualBasis, innerSL_apply_apply, EuclideanSpace.inner_single_left]

theorem sum_dualBasis_apply (c : Fin n → ℝ) (v : Euclid n) :
    (∑ i : Fin n, c i • dualBasis n i) v = ∑ i : Fin n, c i * v i := by
  rw [sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_apply, smul_eq_mul, dualBasis_apply]

theorem fderivCand_apply (L : MultiIndex n → Euclid n → ℝ) (α : MultiIndex n) (x : Euclid n)
    (v : Euclid n) : fderivCand L α x v = ∑ i : Fin n, L (i :: α) x * v i :=
  sum_dualBasis_apply _ _

/-- 连续线性泛函在 single 对偶基下的展开。 -/
theorem clm_eq_sum_innerSL (T : Euclid n →L[ℝ] ℝ) :
    T = ∑ i : Fin n, T (EuclideanSpace.single i 1) • dualBasis n i := by
  ext v
  have hv : (∑ i : Fin n, (v i) • EuclideanSpace.single i 1) = v := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one,
      one_mul] using h
  have hL : T v = ∑ i : Fin n, (v i) * T (EuclideanSpace.single i 1) := by
    conv_lhs => rw [← hv, map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_smul, smul_eq_mul]
  have hR : (∑ i : Fin n, T (EuclideanSpace.single i 1) • dualBasis n i) v
      = ∑ i : Fin n, (v i) * T (EuclideanSpace.single i 1) := by
    rw [sum_dualBasis_apply]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hL, hR]

/-- deriv (iterDeriv g α) 的展开。 -/
theorem fderiv_iterDeriv_eq_sum (g : Euclid n → ℝ) (α : MultiIndex n) (x : Euclid n) :
    fderiv ℝ (iterDeriv g α) x = ∑ i : Fin n, iterDeriv g (i :: α) x • dualBasis n i :=
  clm_eq_sum_innerSL (fderiv ℝ (iterDeriv g α) x)

/-- 算子范数上界。 -/
theorem norm_fderiv_iterDeriv_le (g : Euclid n → ℝ) (α : MultiIndex n) (x : Euclid n)
    (C : Fin n → ℝ) (hC : ∀ i, |iterDeriv g (i :: α) x| ≤ C i) :
    ‖fderiv ℝ (iterDeriv g α) x‖ ≤ ∑ i : Fin n, C i := by
  rw [fderiv_iterDeriv_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have h1 : ‖dualBasis n i‖ = 1 := by
    simp [dualBasis, innerSL_apply_norm]
  calc ‖iterDeriv g (i :: α) x • dualBasis n i‖
      = ‖iterDeriv g (i :: α) x‖ * ‖dualBasis n i‖ := norm_smul _ _
    _ = ‖iterDeriv g (i :: α) x‖ * 1 := by rw [h1]
    _ = ‖iterDeriv g (i :: α) x‖ := mul_one _
    _ ≤ C i := by
        rw [Real.norm_eq_abs]; exact hC i

/-- 迭代导数的分级正则性。 -/
theorem contDiffOn_iterDeriv {k : ℕ} {U : Set (Euclid n)} (hU : IsOpen U)
    {g : Euclid n → ℝ} (hg : ContDiffOn ℝ (k : ℕ∞) g U) :
    ∀ (α : MultiIndex n), α.length ≤ k →
      ContDiffOn ℝ ((k - α.length : ℕ) : ℕ∞) (iterDeriv g α) U := by
  intro α
  induction α with
  | nil =>
      intro _
      simpa using hg
  | cons i α ih =>
      intro hα
      have hα' : α.length ≤ k := by
        simp only [List.length_cons] at hα
        omega
      have hlt : α.length < k := by
        simp only [List.length_cons] at hα
        omega
      have hk1 : (((k - α.length - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1
          = (((k - α.length : ℕ) : ℕ∞) : WithTop ℕ∞) := by
        have hsub : k - α.length - 1 + 1 = k - α.length :=
          Nat.sub_add_cancel (by omega : 1 ≤ k - α.length)
        rw [← hsub]
        push_cast
        ring
      have hfd := (ih hα').fderiv_of_isOpen hU
        (m := ((k - α.length - 1 : ℕ) : ℕ∞)) (le_of_eq hk1)
      have h2 : ContDiffOn ℝ ((k - α.length - 1 : ℕ) : ℕ∞)
          (fun x => (fderiv ℝ (iterDeriv g α) x) (EuclideanSpace.single i (1 : ℝ))) U :=
        hfd.clm_apply (contDiffOn_const (c := EuclideanSpace.single i (1 : ℝ)) (s := U) (𝕜 := ℝ))
      have hkm : k - (i :: α).length = k - α.length - 1 := by
        simp only [List.length_cons]
        omega
      rw [← hkm] at h2
      simpa only [iterDeriv_cons] using h2

/-- 有界集完全有界（有限维）。 -/
theorem totallyBounded_of_isBounded {U : Set (Euclid n)} (h : Bornology.IsBounded U) :
    TotallyBounded U := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Euclid n)).mp h
  exact (isCompact_closedBall (0 : Euclid n) r).totallyBounded.subset hr

/-- 有界集包含在某个球内。 -/
theorem exists_ball_subset {U : Set (Euclid n)} (h : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 ≤ R ∧ U ⊆ Metric.ball (0 : Euclid n) R := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Euclid n)).mp h
  refine ⟨max r 0 + 1, by positivity, ?_⟩
  intro x hx
  rw [Metric.mem_ball]
  have h1 : dist x 0 ≤ r := by
    simpa using hr hx
  calc dist x 0 ≤ r := h1
    _ ≤ max r 0 := le_max_left _ _
    _ < max r 0 + 1 := by linarith

/-- 完全有界集上的等度连续 + 逐点收敛 ⟹ 一致收敛（ε/3 论证）。 -/
theorem tendstoUniformlyOn_of_totallyBounded {U : Set (Euclid n)}
    (hU : TotallyBounded U) {f : ℕ → Euclid n → ℝ} {f₀ : Euclid n → ℝ}
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ m, ∀ x ∈ U, ∀ y ∈ U, dist x y < δ → dist (f m x) (f m y) < ε)
    (hpt : ∀ x ∈ U, Tendsto (fun m => f m x) atTop (𝓝 (f₀ x))) :
    TendstoUniformlyOn f f₀ atTop U := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨δ, hδ, hδeq⟩ := heq (ε / 3) hε3
  have hδ2 : (0 : ℝ) < δ / 2 := by linarith
  have hdne : (⟨δ / 2, le_of_lt hδ2⟩ : ℝ≥0) ≠ 0 :=
    ne_of_gt (show (0 : ℝ≥0) < ⟨δ / 2, le_of_lt hδ2⟩ from hδ2)
  obtain ⟨N, hNU, hNfin, hNcov⟩ := Metric.exists_finite_isCover_of_totallyBounded
    (ε := (⟨δ / 2, le_of_lt hδ2⟩ : ℝ≥0)) hdne hU
  have hNev : ∀ y ∈ N, ∀ᶠ m in atTop, dist (f₀ y) (f m y) < ε / 3 := by
    intro y hy
    have h1 : Tendsto (fun m => dist (f₀ y) (f m y)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun _ : ℕ => f₀ y) atTop (𝓝 (f₀ y)) := tendsto_const_nhds
      simpa using h0.dist (hpt y (hNU hy))
    exact (tendsto_order.1 h1).2 (ε / 3) hε3
  have hev : ∀ᶠ m in atTop, ∀ y ∈ N, dist (f₀ y) (f m y) < ε / 3 :=
    hNfin.eventually_all.mpr hNev
  filter_upwards [hev] with m hm
  intro x hx
  obtain ⟨y, hyN, hxy⟩ := hNcov hx
  have hxy' : dist x y < δ := by
    have h1 : nndist x y ≤ (⟨δ / 2, le_of_lt hδ2⟩ : ℝ≥0) := edist_le_coe.mp hxy
    have h2 : dist x y ≤ δ / 2 := NNReal.coe_le_coe.mp h1
    linarith
  have h1 : dist (f m x) (f m y) < ε / 3 := hδeq m x hx y (hNU hyN) hxy'
  have h2 : dist (f₀ x) (f₀ y) ≤ ε / 3 := by
    have hlim : Tendsto (fun m => dist (f m x) (f m y)) atTop (𝓝 (dist (f₀ x) (f₀ y))) :=
      (hpt x hx).dist (hpt y (hNU hyN))
    exact le_of_tendsto hlim (Eventually.of_forall fun m => le_of_lt (hδeq m x hx y (hNU hyN) hxy'))
  have h3 : dist (f m y) (f m x) < ε / 3 := by rw [dist_comm]; exact h1
  have h4 : dist (f₀ y) (f m y) < ε / 3 := hm y hyN
  calc dist (f₀ x) (f m x)
      ≤ dist (f₀ x) (f₀ y) + dist (f₀ y) (f m y) + dist (f m y) (f m x) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- 一致收敛极限保持连续。 -/
theorem continuousOn_of_tendstoUniformlyOn {U : Set (Euclid n)}
    {f : ℕ → Euclid n → ℝ} {f₀ : Euclid n → ℝ}
    (hconv : TendstoUniformlyOn f f₀ atTop U) (hc : ∀ m, ContinuousOn (f m) U) :
    ContinuousOn f₀ U := by
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨m, hm⟩ : ∃ m, ∀ y ∈ U, dist (f₀ y) (f m y) < ε / 3 :=
    (hconv (ε / 3) hε3).exists
  have hcm : ContinuousWithinAt (f m) U x := (hc m) x hx
  rw [Metric.continuousWithinAt_iff] at hcm
  obtain ⟨δ, hδ, hδ'⟩ := hcm (ε / 3) hε3
  refine ⟨δ, hδ, fun y hy hxy => ?_⟩
  have h1 : dist (f₀ y) (f m y) < ε / 3 := hm y hy
  have h2 : dist (f m y) (f m x) < ε / 3 := hδ' hy hxy
  have h3 : dist (f m x) (f₀ x) < ε / 3 := by rw [dist_comm]; exact hm x hx
  calc dist (f₀ y) (f₀ x)
      ≤ dist (f₀ y) (f m y) + dist (f m y) (f m x) + dist (f m x) (f₀ x) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- 一致收敛极限保持「有界子集上一致连续」。 -/
theorem uniformContinuousOnBdd_of_tendstoUniformlyOn {U : Set (Euclid n)}
    {f : ℕ → Euclid n → ℝ} {f₀ : Euclid n → ℝ}
    (hconv : TendstoUniformlyOn f f₀ atTop U)
    (huc : ∀ m, UniformContinuousOnBdd U (f m)) : UniformContinuousOnBdd U f₀ := by
  intro R hR ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨m, hm⟩ : ∃ m, ∀ y ∈ U, dist (f₀ y) (f m y) < ε / 3 :=
    (hconv (ε / 3) hε3).exists
  obtain ⟨δ, hδ, hδ'⟩ := huc m R hR (ε / 3) hε3
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  have h1 : dist (f₀ x) (f m x) < ε / 3 := hm x hx.1
  have h2 : dist (f m x) (f m y) < ε / 3 := hδ' x hx y hy hxy
  have h3 : dist (f m y) (f₀ y) < ε / 3 := by rw [dist_comm]; exact hm y hy.1
  calc dist (f₀ x) (f₀ y)
      ≤ dist (f₀ x) (f m x) + dist (f m x) (f m y) + dist (f m y) (f₀ y) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

theorem uniformContinuousOnBdd_congr {U : Set (Euclid n)} {f g : Euclid n → ℝ}
    (h : ∀ x ∈ U, f x = g x) (hf : UniformContinuousOnBdd U f) : UniformContinuousOnBdd U g := by
  intro R hR ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hf R hR ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  rw [← h x hx.1, ← h y hy.1]
  exact hδ' x hx y hy hxy

theorem continuousOn_congr {U : Set (Euclid n)} {f g : Euclid n → ℝ}
    (h : ∀ x ∈ U, f x = g x) (hf : ContinuousOn f U) : ContinuousOn g U := by
  intro x hx
  exact (hf x hx).congr (fun y hy => (h y hy).symm) (h x hx).symm

/-- 一致收敛对有限和封闭。 -/
theorem tendstoUniformlyOn_finset_sum {ι F : Type*} [NormedAddCommGroup F]
    {U : Set (Euclid n)} (s : Finset ι) {f : ι → ℕ → Euclid n → F} {g : ι → Euclid n → F}
    (h : ∀ i ∈ s, TendstoUniformlyOn (f i) (g i) atTop U) :
    TendstoUniformlyOn (fun m x => ∑ i ∈ s, f i m x) (fun x => ∑ i ∈ s, g i x) atTop U := by
  simp only [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  have hε' : 0 < ε / (s.card + 1) := by positivity
  have hev : ∀ᶠ m in atTop, ∀ i ∈ s, ∀ x ∈ U, dist (g i x) (f i m x) < ε / (s.card + 1) :=
    (Finset.eventually_all s).mpr fun i hi => h i hi _ hε'
  filter_upwards [hev] with m hm
  intro x hx
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ i ∈ s, (g i x - f i m x)‖ ≤ ∑ i ∈ s, ‖g i x - f i m x‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ε / (s.card + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        exact le_of_lt (by rw [← dist_eq_norm]; exact hm i hi x hx)
    _ = s.card * (ε / (s.card + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ < ε := by
        have hsp : (0:ℝ) < s.card + 1 := by positivity
        calc (s.card : ℝ) * (ε / (s.card + 1)) = ε * ((s.card : ℝ) / (s.card + 1)) := by ring
          _ < ε * 1 := by
              apply mul_lt_mul_of_pos_left _ hε
              rw [div_lt_one hsp]
              linarith
          _ = ε := by ring

/-- 一致收敛在常数标量乘法下保持。 -/
theorem tendstoUniformlyOn_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Euclid n)} {f : ℕ → Euclid n → ℝ} {g : Euclid n → ℝ} (c : F)
    (h : TendstoUniformlyOn f g atTop U) :
    TendstoUniformlyOn (fun m x => f m x • c) (fun x => g x • c) atTop U := by
  simp only [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  rcases eq_or_lt_of_le (norm_nonneg c) with hc | hc
  · have hc0 : c = 0 := norm_eq_zero.mp hc.symm
    filter_upwards with m
    intro x hx
    rw [dist_eq_norm, hc0]
    simp only [smul_zero, sub_self, norm_zero]
    exact hε
  · have hε' : 0 < ε / (‖c‖ + 1) := by positivity
    filter_upwards [h (ε / (‖c‖ + 1)) hε'] with m hm
    intro x hx
    rw [dist_eq_norm, ← sub_smul, norm_smul]
    have h1 : ‖g x - f m x‖ < ε / (‖c‖ + 1) := by
      have hh := hm x hx
      rw [dist_eq_norm] at hh
      exact hh
    have h3 : ‖c‖ * (ε / (‖c‖ + 1)) < ε := by
      have hsp : (0:ℝ) < ‖c‖ + 1 := by positivity
      calc ‖c‖ * (ε / (‖c‖ + 1)) = ε * (‖c‖ / (‖c‖ + 1)) := by ring
        _ < ε * 1 := by
            apply mul_lt_mul_of_pos_left _ hε
            rw [div_lt_one hsp]
            linarith
        _ = ε := by ring
    calc ‖g x - f m x‖ * ‖c‖ = ‖c‖ * ‖g x - f m x‖ := mul_comm _ _
      _ < ‖c‖ * (ε / (‖c‖ + 1)) := mul_lt_mul_of_pos_left h1 hc
      _ < ε := h3


/-- Hölder 连续蕴含「有界子集上一致连续」。 -/
theorem holderOn_uniformContinuousOnBdd {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    (hγ : 0 < γ) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : HolderOn U γ f) :
    UniformContinuousOnBdd U f := by
  obtain ⟨C, hC, hb⟩ := hf
  intro R hR ε hε
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · refine ⟨1, one_pos, fun x hx y hy _ => ?_⟩
    have h0 : |f x - f y| ≤ 0 := by
      have h := hb x hx.1 y hy.1
      rw [← hC0, zero_mul] at h
      exact h
    have heq : f x = f y := by
      have h1 : |f x - f y| = 0 := le_antisymm h0 (abs_nonneg _)
      have h2 := abs_eq_zero.mp h1
      linarith
    rw [dist_eq_norm, heq, sub_self, norm_zero]
    exact hε
  · have hεC : 0 < ε / (2 * C) := by positivity
    refine ⟨(ε / (2 * C)) ^ (1 / γ), Real.rpow_pos_of_pos hεC _, fun x hx y hy hxy => ?_⟩
    have hxy' : ‖y - x‖ ≤ (ε / (2 * C)) ^ (1 / γ) := by
      rw [← dist_eq_norm, dist_comm]
      exact le_of_lt hxy
    have hpow : ‖y - x‖ ^ γ ≤ ((ε / (2 * C)) ^ (1 / γ)) ^ γ :=
      Real.rpow_le_rpow (norm_nonneg _) hxy' hγ.le
    have hsimp : ((ε / (2 * C)) ^ (1 / γ)) ^ γ = ε / (2 * C) := by
      rw [← Real.rpow_mul hεC.le]
      have h1 : 1 / γ * γ = 1 := by field_simp
      rw [h1, Real.rpow_one]
    rw [hsimp] at hpow
    have h1 : |f x - f y| ≤ C * (ε / (2 * C)) := by
      calc |f x - f y| ≤ C * ‖x - y‖ ^ γ := hb x hx.1 y hy.1
        _ = C * ‖y - x‖ ^ γ := by rw [norm_sub_rev]
        _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hpow hC
    have h2 : C * (ε / (2 * C)) = ε / 2 := by field_simp
    have h3 : |f x - f y| < ε := by rw [h2] at h1; linarith
    rwa [Real.dist_eq]

/-- **`k = 0` 情形的完备性**（凸加强版 `MemCkGamma.banach` 在 `k = 0` 时不再需要 `Convex`）。

`k = 0` 时假设只涉及函数本身：`hholder` 直接给出 `u m` 的一致 Hölder 界，
故极限 `u₀` 是 Hölder 的（`holderOn_of_tendsto`），从而连续、且在 `U` 的有界子集上
一致连续。 -/
theorem MemCkGamma.banach_zero {γ : ℝ} (hγ : 0 < γ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ m, MemCkGamma 0 γ U (u m))
    (hbound : ∀ α : MultiIndex n, α.length ≤ 0 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin n)), x ∈ U → |iterDeriv (u m) α x| ≤ C)
    (hholder : ∀ α : MultiIndex n, α.length = 0 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin n)), x ∈ U → ∀ y ∈ U,
        |iterDeriv (u m) α x - iterDeriv (u m) α y| ≤ C * ‖x - y‖ ^ γ)
    (hconv : ∀ α : MultiIndex n, α.length ≤ 0 → ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ L : ℝ, Filter.Tendsto (fun m => iterDeriv (u m) α x) Filter.atTop (nhds L)) :
    ∃ u₀ : EuclideanSpace ℝ (Fin n) → ℝ, MemCkGamma 0 γ U u₀ ∧
      ∀ (α : MultiIndex n), α.length ≤ 0 → ∀ x ∈ U,
        Filter.Tendsto (fun m => iterDeriv (u m) α x) Filter.atTop
          (nhds (iterDeriv u₀ α x)) := by
  classical
  have hnil : ∀ α : MultiIndex n, α.length ≤ 0 → α = [] := fun α h =>
    List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
  let L : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Classical.choose (hconv [] (by simp) x)
  have hL : ∀ x : EuclideanSpace ℝ (Fin n),
      Filter.Tendsto (fun m => u m x) Filter.atTop (nhds (L x)) := fun x =>
    Classical.choose_spec (hconv [] (by simp) x)
  obtain ⟨C, hC, hb⟩ := hholder [] (by simp)
  have hHolder : HolderOn U γ L :=
    holderOn_of_tendsto hC (fun m x hx y hy => hb m x hx y hy) (fun x => hL x)
  have hUC : UniformContinuousOnBdd U L := holderOn_uniformContinuousOnBdd hγ hHolder
  have hCont : ContinuousOn L U := hHolder.continuousOn hγ
  refine ⟨L, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hz : (((0 : ℕ) : ℕ∞) : WithTop ℕ∞) = (0 : WithTop ℕ∞) := by simp
      rw [hz]
      exact contDiffOn_zero.mpr hCont
    · intro α hα
      have hα' : α = [] := hnil α hα
      subst hα'
      simpa using hUC
    · intro α hα
      have hα' : α = [] := List.eq_nil_of_length_eq_zero hα
      subst hα'
      simpa using hHolder
  · intro α hα x hx
    have hα' : α = [] := hnil α hα
    subst hα'
    simpa using hL x

/-! **凸区域的加强版（附加假设 `Convex ℝ U`）**

这是 `MemCkGamma.banach` 在附加假设 `U` 凸时的完整证明。凸性只用于从 `hbound`
推出各阶导数在 `U` 上的一致 Lipschitz 界（从而得到一族**等度连续**的导数，供
ε/3 一致收敛论证使用）；证明的其余部分（一致收敛、`ContDiffOn`、最高阶 `HolderOn`）
对一般开集都成立。

**本条不是笔记 `theorem:ch05-holder空间Banach` 的对应声明**（笔记只要求 `U` 开）：
笔记环境的忠实声明是 `Ch05/S01_Holder.lean:1521` 的 `MemCkGamma.banach_of_cauchy`，
它从范数 Cauchy 出发，既不需要等度连续性、也不需要凸性。 -/
theorem MemCkGamma.banach_of_convex {k : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {U : Set (Euclid n)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U)
    {u : ℕ → Euclid n → ℝ} (hu : ∀ m, MemCkGamma k γ U (u m))
    (hbound : ∀ α : MultiIndex n, α.length ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (x : Euclid n), x ∈ U → |iterDeriv (u m) α x| ≤ C)
    (hholder : ∀ α : MultiIndex n, α.length = k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (x : Euclid n), x ∈ U → ∀ y ∈ U,
        |iterDeriv (u m) α x - iterDeriv (u m) α y| ≤ C * ‖x - y‖ ^ γ)
    (hconv : ∀ α : MultiIndex n, α.length ≤ k → ∀ x : Euclid n,
      ∃ L : ℝ, Tendsto (fun m => iterDeriv (u m) α x) atTop (𝓝 L)) :
    ∃ u₀ : Euclid n → ℝ, MemCkGamma k γ U u₀ ∧
      ∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ U,
        Tendsto (fun m => iterDeriv (u m) α x) atTop (𝓝 (iterDeriv u₀ α x)) := by
  classical
  -- 常数界
  let Cb : MultiIndex n → ℝ := fun α =>
    if h : α.length ≤ k then Classical.choose (hbound α h) else 0
  have hCb : ∀ (α : MultiIndex n) (h : α.length ≤ k),
      0 ≤ Cb α ∧ ∀ (m : ℕ) (x : Euclid n), x ∈ U → |iterDeriv (u m) α x| ≤ Cb α := by
    intro α h
    have hval : Cb α = Classical.choose (hbound α h) := by
      simp only [Cb]
      rw [dif_pos h]
    rw [hval]
    exact Classical.choose_spec (hbound α h)
  -- 逐点极限
  let L : MultiIndex n → Euclid n → ℝ := fun α x =>
    if h : α.length ≤ k then Classical.choose (hconv α h x) else 0
  have hL : ∀ (α : MultiIndex n) (h : α.length ≤ k) (x : Euclid n),
      Tendsto (fun m => iterDeriv (u m) α x) atTop (𝓝 (L α x)) := by
    intro α h x
    simp only [L]
    rw [dif_pos h]
    exact Classical.choose_spec (hconv α h x)
  -- 完全有界
  have hUtb : TotallyBounded U := totallyBounded_of_isBounded hUb
  -- 等度连续
  have hequi : ∀ (α : MultiIndex n) (hα : α.length ≤ k), ∀ ε > 0, ∃ δ > 0,
      ∀ m, ∀ x ∈ U, ∀ y ∈ U, dist x y < δ →
        dist (iterDeriv (u m) α x) (iterDeriv (u m) α y) < ε := by
    intro α hα ε hε
    by_cases htop : α.length = k
    · -- Hölder 情形
      obtain ⟨C, hC, hb⟩ := hholder α htop
      rcases eq_or_lt_of_le hC with hC0 | hCpos
      · refine ⟨1, one_pos, fun m x hx y hy _ => ?_⟩
        have h0 : |iterDeriv (u m) α x - iterDeriv (u m) α y| ≤ 0 := by
          have h := hb m x hx y hy
          rw [← hC0, zero_mul] at h
          exact h
        have heq : iterDeriv (u m) α x = iterDeriv (u m) α y := by
          have h1 : |iterDeriv (u m) α x - iterDeriv (u m) α y| = 0 :=
            le_antisymm h0 (abs_nonneg _)
          have h2 := abs_eq_zero.mp h1
          linarith
        rw [dist_eq_norm, heq, sub_self, norm_zero]
        exact hε
      · have hεC : 0 < ε / (2 * C) := by positivity
        refine ⟨(ε / (2 * C)) ^ (1 / γ), Real.rpow_pos_of_pos hεC _, fun m x hx y hy hxy => ?_⟩
        have hxy' : ‖y - x‖ ≤ (ε / (2 * C)) ^ (1 / γ) := by
          rw [← dist_eq_norm, dist_comm]
          exact le_of_lt hxy
        have hpow : ‖y - x‖ ^ γ ≤ ((ε / (2 * C)) ^ (1 / γ)) ^ γ :=
          Real.rpow_le_rpow (norm_nonneg _) hxy' hγ.le
        have hsimp : ((ε / (2 * C)) ^ (1 / γ)) ^ γ = ε / (2 * C) := by
          rw [← Real.rpow_mul hεC.le]
          have h1 : 1 / γ * γ = 1 := by field_simp
          rw [h1, Real.rpow_one]
        rw [hsimp] at hpow
        have h1 : |iterDeriv (u m) α x - iterDeriv (u m) α y| ≤ C * (ε / (2 * C)) := by
          calc |iterDeriv (u m) α x - iterDeriv (u m) α y|
              ≤ C * ‖x - y‖ ^ γ := hb m x hx y hy
            _ = C * ‖y - x‖ ^ γ := by rw [norm_sub_rev]
            _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hpow hC
        have h2 : C * (ε / (2 * C)) = ε / 2 := by field_simp
        rw [h2] at h1
        have h1' : |iterDeriv (u m) α x - iterDeriv (u m) α y| < ε := by linarith
        rwa [Real.dist_eq]
    · -- Lipschitz 情形
      have hlt : α.length < k := by omega
      have hLb_nonneg : 0 ≤ ∑ i : Fin n, Cb (i :: α) :=
        Finset.sum_nonneg fun i _ => (hCb (i :: α) (by simp only [List.length_cons]; omega)).1
      have hfderiv_bound : ∀ m (x : Euclid n), x ∈ U →
          ‖fderiv ℝ (iterDeriv (u m) α) x‖ ≤ ∑ i : Fin n, Cb (i :: α) := by
        intro m x hx
        refine norm_fderiv_iterDeriv_le _ _ _ _ ?_
        intro i
        exact (hCb (i :: α) (by simp only [List.length_cons]; omega)).2 m x hx
      have hdiff : ∀ m (x : Euclid n), x ∈ U → DifferentiableAt ℝ (iterDeriv (u m) α) x := by
        intro m x hx
        have hcd := contDiffOn_iterDeriv hUo (hu m).1.1 α hα
        have hne : (((k - α.length : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
          have hk0 : k - α.length ≠ 0 := by omega
          intro h
          exact hk0 (by exact_mod_cast h)
        exact (hcd.differentiableOn hne).differentiableAt (hUo.mem_nhds hx)
      rcases eq_or_lt_of_le hLb_nonneg with hLb0 | hLbpos
      · refine ⟨1, one_pos, fun m x hx y hy _ => ?_⟩
        have h1 := hUc.norm_image_sub_le_of_norm_fderiv_le (f := iterDeriv (u m) α)
          (fun z hz => hdiff m z hz) (fun z hz => by
            have hb := hfderiv_bound m z hz
            rwa [← hLb0] at hb) hx hy
        have h2 : ‖iterDeriv (u m) α y - iterDeriv (u m) α x‖ = 0 := by
          have h0 : ‖iterDeriv (u m) α y - iterDeriv (u m) α x‖ ≤ 0 := by simpa using h1
          exact le_antisymm h0 (norm_nonneg _)
        rw [dist_eq_norm, norm_sub_rev, h2]
        exact hε
      · refine ⟨ε / (∑ i : Fin n, Cb (i :: α) + 1), by positivity, fun m x hx y hy hxy => ?_⟩
        have h1 := hUc.norm_image_sub_le_of_norm_fderiv_le (f := iterDeriv (u m) α)
          (fun z hz => hdiff m z hz) (fun z hz => hfderiv_bound m z hz) hx hy
        have hxy' : ‖y - x‖ < ε / (∑ i : Fin n, Cb (i :: α) + 1) := by
          rw [← dist_eq_norm, dist_comm]
          exact hxy
        have h2 : (∑ i : Fin n, Cb (i :: α)) * ‖y - x‖
            < (∑ i : Fin n, Cb (i :: α)) * (ε / (∑ i : Fin n, Cb (i :: α) + 1)) :=
          mul_lt_mul_of_pos_left hxy' hLbpos
        have h3 : (∑ i : Fin n, Cb (i :: α)) * (ε / (∑ i : Fin n, Cb (i :: α) + 1)) < ε := by
          have hsp : (0:ℝ) < ∑ i : Fin n, Cb (i :: α) + 1 := by positivity
          calc (∑ i : Fin n, Cb (i :: α)) * (ε / (∑ i : Fin n, Cb (i :: α) + 1))
              = ε * ((∑ i : Fin n, Cb (i :: α)) / (∑ i : Fin n, Cb (i :: α) + 1)) := by ring
            _ < ε * 1 := by
                apply mul_lt_mul_of_pos_left _ hε
                rw [div_lt_one hsp]
                linarith
            _ = ε := by ring
        rw [dist_eq_norm, norm_sub_rev]
        exact lt_of_le_of_lt h1 (lt_trans h2 h3)

  -- 一致收敛
  have hUnif : ∀ (α : MultiIndex n) (hα : α.length ≤ k),
      TendstoUniformlyOn (fun m => iterDeriv (u m) α) (L α) atTop U := by
    intro α hα
    exact tendstoUniformlyOn_of_totallyBounded hUtb (hequi α hα) (fun x hx => hL α hα x)

  -- 极限的连续性
  have hCont : ∀ (α : MultiIndex n) (hα : α.length ≤ k), ContinuousOn (L α) U := by
    intro α hα
    refine continuousOn_of_tendstoUniformlyOn (hUnif α hα) (fun m => ?_)
    exact (contDiffOn_iterDeriv hUo (hu m).1.1 α hα).continuousOn

  -- 可微性
  have hderiv : ∀ (α : MultiIndex n), α.length < k → ∀ x ∈ U,
      HasFDerivAt (L α) (fderivCand L α x) x := by
    intro α hα x hx
    have hαk : α.length ≤ k := le_of_lt hα
    have hfun : TendstoUniformlyOn
        (fun m y => ∑ i : Fin n, iterDeriv (u m) (i :: α) y • dualBasis n i)
        (fun y => ∑ i : Fin n, L (i :: α) y • dualBasis n i) atTop U := by
      have h1 : ∀ i : Fin n, TendstoUniformlyOn
          (fun m y => iterDeriv (u m) (i :: α) y • dualBasis n i)
          (fun y => L (i :: α) y • dualBasis n i) atTop U := by
        intro i
        exact tendstoUniformlyOn_const_smul (dualBasis n i)
          (hUnif (i :: α) (by simp only [List.length_cons]; omega))
      exact tendstoUniformlyOn_finset_sum Finset.univ (fun i _ => h1 i)
    have hm : HasFDerivAt (L α) (fderivCand L α x) x := by
      refine hasFDerivAt_of_tendstoUniformlyOn (f := fun m => iterDeriv (u m) α) (g := L α)
        hUo hfun ?_ ?_ hx
      · intro m y hy
        have hcd := contDiffOn_iterDeriv hUo (hu m).1.1 α hαk
        have hne : (((k - α.length : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
          have hk0 : k - α.length ≠ 0 := by omega
          intro h
          exact hk0 (by exact_mod_cast h)
        have hd : DifferentiableAt ℝ (iterDeriv (u m) α) y :=
          (hcd.differentiableOn hne).differentiableAt (hUo.mem_nhds hy)
        simpa only [fderiv_iterDeriv_eq_sum] using hd.hasFDerivAt
      · intro y hy
        exact hL α hαk y
    simpa only [fderivCand] using hm

  -- 分级正则性（对余维数 m = k - |α| 归纳）
  have hgrade : ∀ m : ℕ, m ≤ k → ∀ α : MultiIndex n, α.length = k - m →
      ContDiffOn ℝ ((m : ℕ) : ℕ∞) (L α) U := by
    intro m
    induction m with
    | zero =>
        intro _ α hα
        have hz : (((0 : ℕ) : ℕ∞) : WithTop ℕ∞) = (0 : WithTop ℕ∞) := by simp
        rw [hz]
        exact contDiffOn_zero.mpr (hCont α (by omega))
    | succ m ih =>
        intro hm α hα
        have hmk : m ≤ k := by omega
        have hlt : α.length < k := by omega
        have hαk : α.length ≤ k := le_of_lt hlt
        -- i :: α 的长度为 k - m
        have hlen : ∀ i : Fin n, (i :: α).length = k - m := by
          intro i
          simp only [List.length_cons]
          omega
        -- fderiv 的 C^m 性
        have hfdc : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fderiv ℝ (L α)) U := by
          have hsum : ContDiffOn ℝ ((m : ℕ) : ℕ∞)
              (fun x => ∑ i : Fin n, L (i :: α) x • dualBasis n i) U := by
            refine ContDiffOn.sum ?_
            intro i _
            exact ContDiffOn.smul (ih hmk (i :: α) (hlen i))
              (contDiffOn_const (c := dualBasis n i) (s := U) (𝕜 := ℝ))
          refine hsum.congr ?_
          intro x hx
          exact (hderiv α hlt x hx).fderiv
        -- 可微性
        have hdiffon : DifferentiableOn ℝ (L α) U :=
          fun x hx => (hderiv α hlt x hx).differentiableAt.differentiableWithinAt
        -- 指数加一
        have hcast : ((m : ℕ) : ℕ∞) + 1 = (((m + 1) : ℕ) : ℕ∞) := by
          rw [← Nat.cast_one, ← Nat.cast_add]
        rw [← hcast]
        have htop : (((m : ℕ) : ℕ∞) : WithTop ℕ∞) = ⊤ → AnalyticOn ℝ (L α) U := by
          intro h
          exact absurd h (by simp)
        exact (contDiffOn_succ_iff_fderiv_of_isOpen hUo).mpr ⟨hdiffon, htop, hfdc⟩

  -- iterDeriv (L []) α = L α（在 U 上）
  have hiter : ∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ U, iterDeriv (L []) α x = L α x := by
    intro α
    induction α with
    | nil =>
        intro _ x _
        rfl
    | cons i α ih =>
        intro hα x hx
        have hα' : α.length ≤ k := by simp only [List.length_cons] at hα; omega
        have hlt : α.length < k := by simp only [List.length_cons] at hα; omega
        rw [iterDeriv_cons]
        beta_reduce
        have heq : iterDeriv (L []) α =ᶠ[𝓝 x] L α := by
          filter_upwards [hUo.mem_nhds hx] with y hy
          exact ih hα' y hy
        have hfdeq : fderiv ℝ (iterDeriv (L []) α) x = fderiv ℝ (L α) x := heq.fderiv_eq
        rw [hfdeq, (hderiv α hlt x hx).fderiv, fderivCand_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          rw [PiLp.single_apply]
          simp [hji]
        · intro hi
          simp at hi

  -- 组装
  have hContDiff : ContDiffOn ℝ (k : ℕ∞) (L []) U := by
    have h := hgrade k le_rfl [] (by simp)
    simpa using h
  have hUnifc : ∀ α : MultiIndex n, α.length ≤ k →
      UniformContinuousOnBdd U (iterDeriv (L []) α) := by
    intro α hα
    exact uniformContinuousOnBdd_congr (fun x hx => (hiter α hα x hx).symm)
      (uniformContinuousOnBdd_of_tendstoUniformlyOn (hUnif α hα) (fun m => (hu m).1.2 α hα))
  have hHolder : ∀ α : MultiIndex n, α.length = k → HolderOn U γ (iterDeriv (L []) α) := by
    intro α hα
    have hαk : α.length ≤ k := by omega
    obtain ⟨C, hC, hb⟩ := hholder α hα
    have hH : HolderOn U γ (L α) :=
      holderOn_of_tendsto hC (fun m x hx y hy => hb m x hx y hy) (fun x => hL α hαk x)
    exact holderOn_congr (fun x hx => hiter α hαk x hx) hH
  refine ⟨L [], ⟨⟨hContDiff, hUnifc⟩, hHolder⟩, ?_⟩
  intro α hα x hx
  rw [hiter α hα x hx]
  exact hL α hα x



/-- **Hölder 空间的完备性（凸有界区域的加强版）**（`theorem:ch05-holder空间Banach`
的凸加强版，**不是**该笔记环境的对应声明）。

`C^{k,γ}(Ū)` 在 `‖u‖_{C^{k,γ}} = Σ_{|α|≤k} ‖D^α u‖_{C(Ū)} + Σ_{|α|=k} [D^α u]_{C^{0,γ}}`
下完备。这里把它陈述为“满足**一致有界 + 逐点收敛**的序列有 `C^{k,γ}` 中的极限”：
各阶导数一致有界、最高阶导数的 Hölder 常数一致有界、且各阶导数逐点收敛。

## 与笔记的对应（本条不是主声明）

笔记 `theorem:ch05-holder空间Banach`（`section-01.tex` 388–390，证明 391–516）只假设
`U` 开，且证明从**范数 Cauchy** 出发。该环境的忠实声明是
`Ch05/S01_Holder.lean:1521` 的 `MemCkGamma.banach_of_cauchy`（假设只有 `IsOpen U`，
结论含范数收敛）；另有 `Holder/HolderNorm.lean:140` 的
`MemCkGamma.banach_of_uniformCauchy`（同样不要求凸）。本条与
`banach_of_convex` 是**凸区域的加强版**：多 `Convex ℝ U`（本条还多
`Bornology.IsBounded U`），且结论只到逐点收敛、不给范数收敛。

## 与笔记陈述的差异（一）：结论限制在 `U` 上

原陈述的结论对**所有** `x : ℝⁿ` 要求 `iterDeriv (u m) α x → iterDeriv u₀ α x`。
但 `α = []` 那一条已迫使 `u₀` 是 `u m` 的**逐点极限**（在 `U` 之外也被确定），
而假设 `hu` 只约束 `u m` 在 `U` 上的行为；极限函数在 `U` 之外可以不可微，此时
`fderiv ℝ u₀ x` 取 junk 值 `0`（Mathlib 把不可微点的 `fderiv` 定义为 `0`），
与 `iterDeriv (u m) α x` 的极限不等。

反例（`n = 1`、`k = 1`、`γ = 1`、`U = (0,1)`）：取
`u m x = sqrt ((x - 2)² + c_m²) + x`，其中 `c_m = 1/(m+1)`。

* 每个 `u m` 是 `C^∞`；在 `U` 上 `|x - 2| ≥ 1`，故 `|u m| ≤ √5 + 1`、`|u m'| ≤ 2`、
  `|u m''| = c_m² / ((x-2)² + c_m²)^{3/2} ≤ c_m² ≤ 1`，于是 `u m'` 在 `U` 上 `1`-Lipschitz，
  `hbound`、`hholder`（`γ = 1`，取 `C = 1`）成立；
* `u m` 逐点收敛到 `u₀ x = |x - 2| + x`（因 `sqrt (t² + c²) → |t|`）；
* `iterDeriv (u m) [0] 2 = (2-2)/sqrt (0 + c_m²) + 1 = 1` 对一切 `m` 成立，
  故 `hconv` 在 `α = [0]`、`x = 2` 处给出 `L = 1`；
* 但 `u₀` 在 `x = 2` 不可微（左右导数分别为 `-1 + 1 = 0` 与 `1 + 1 = 2`），
  故 `iterDeriv u₀ [0] 2 = (fderiv ℝ u₀ 2) 1 = 0 ≠ 1`。

结论不成立。**最小修复**：把结论中的 `∀ x` 改为 `∀ x ∈ U`。`MemCkGamma k γ U u₀`
本来就只约束 `u₀` 在 `U` 上的行为，而 `U` 是开集、各 `u m` 在 `U` 上 `C^k`，
故 `U` 上的「一致收敛与求导交换」成立，修复后的陈述为真。下面按修复后的陈述表述。

## 与笔记陈述的差异（二）：多出 `Convex ℝ U`

见本节开头的说明与 `banach_of_convex` 的 docstring：凸性只服务于「一致有界 ⟹
等度连续」这一步；笔记的 Cauchy 路线不需要它，由 `banach_of_cauchy` 覆盖。

## 证明路线（凸区域版，已实现）

1. 由 `hUb` 取 `R` 使 `U ⊆ ball 0 R`；由 `hu` 中的 `MemCkClosure` 得每个
   `iterDeriv (u m) α`（`|α| ≤ k`）在 `U` 上一致连续（`UniformContinuousOnBdd`）；
2. `U` 完全有界（特征函数）+ 等度连续 + 逐点收敛（`hconv`）⟹ 每个
   `iterDeriv (u m) α` 在 `U` 上**一致收敛**到某 `L α : U → ℝ`（ε/3 论证）；
   等度连续性对 `|α| = k` 由 `hholder` 给出，对 `|α| < k` 由 `hbound` + 凸性
   （中值定理）给出；
3. 对 `|α| < k`：`iterDeriv (u m) α` 在 `U` 上可微（由 `ContDiffOn` 逐次降阶），且
   `fderiv ℝ (iterDeriv (u m) α) x = Σ_i (iterDeriv (u m) (i :: α) x) • innerSL ℝ x`
   是各 `iterDeriv (u m) (i :: α) x` 的线性组合，故其 `fderiv` 也一致收敛；
   由 `hasFDerivAt_of_tendstoUniformlyOn`
   （`Mathlib/Analysis/Calculus/UniformLimitsDeriv.lean`）得 `HasFDerivAt (L α) … x`，
   再对 `α` 归纳得 `iterDeriv u₀ α = L α`（在 `U` 上）；
4. 由 3 的逐次 `HasFDerivAt` 拼出 `ContDiffOn ℝ (k : ℕ∞) u₀ U`（对 `k` 归纳，
   用 `fderiv` 的 `ContDiffOn` 版本）；由 1、2 得 `UniformContinuousOnBdd U
   (iterDeriv u₀ α)`（一致收敛保持一致连续性）；
5. 最高阶导数的 Hölder 性用 `holderOn_of_tendsto`（本文件已证）。

## 非凸 `U` 时这条路线缺什么

1. **等度连续性（唯一缺口）**：对 `|α| < k`，需要族 `{iterDeriv (u m) α}` 在
   `U` 上有一致（不依赖 `m`）的连续模数。它同时是一致收敛（ε/3 论证所需）与
   极限的一致连续性（`UniformContinuousOnBdd`）的来源。
2. 对凸 `U`，缺口 1 的补法就是上面第 2 条的中值定理；凸性在此处是**本质的**：
   非凸开集中两点间的线段可能跑出 `U`，中值定理不适用。
3. 但**局部**（每个 `x ∈ U` 的小球内）等度连续性总成立：`U` 开，故可取球
   `B(x, ρ) ⊆ U`，球是凸的，于是在球上可用第 2 条。缺口 1 的实质是
   **把局部模数拼成全局模数**，需要对 `U` 的“绕行”几何作控制（例如 `U` 有细缝、
   或各连通分支以同一点为聚点时，“球内 Lipschitz 界”不能直接拼接），本文件未实现。
   注意 `UniformContinuousOnBdd` 只要求 `U ∩ ball 0 R` 上的一致连续性，故所需的是
   「局部模数在 `U ∩ ball 0 R` 上一致化」。
4. 一条**可能可行但未实现**的替代路线（假设比凸性弱）：先由 `hholder` 得最高阶导数在
   `U` 上的 Hölder 性，于是 `fderiv (iterDeriv u α)`（`|α| = k - 1`）有界且一致连续；
   再利用「`fderiv f` 有界且一致连续 + `U` 连通 ⟹ `f` 一致连续」（沿 `U` 内路径作反导数，
   `fderiv (f - F) = 0` 给出局部常值），对 `|α|` 向下归纳。该路线只需 `IsConnected U`，
   但需要 `U` 上的路径拼接与 `Euclid n →L[ℝ] ℝ` 值函数的区间积分，本文件未实现。
5. 说明：在假设 `hu`/`hbound`/`hholder` 下第 1 条的真假未能判定——`hu` 已要求每个
   `u m` 自身一致连续，这会排除“各连通分支取值交替”这类朴素反例（沿聚点方向的取值
   必须是 Cauchy 列），故本条**不宜**按字面判为假。这一问对本文件之外没有影响：
   笔记环境的完备性断言已由 Cauchy 路线的 `banach_of_cauchy` 证成。 -/
theorem MemCkGamma.banach {k : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : ∀ m, MemCkGamma k γ U (u m))
    (hbound : ∀ α : MultiIndex n, α.length ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin n)), x ∈ U → |iterDeriv (u m) α x| ≤ C)
    (hholder : ∀ α : MultiIndex n, α.length = k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin n)), x ∈ U → ∀ y ∈ U,
        |iterDeriv (u m) α x - iterDeriv (u m) α y| ≤ C * ‖x - y‖ ^ γ)
    (hconv : ∀ α : MultiIndex n, α.length ≤ k → ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ L : ℝ, Filter.Tendsto (fun m => iterDeriv (u m) α x) Filter.atTop (nhds L)) :
    ∃ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCkGamma k γ U u₀ ∧
        ∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ U,
          Filter.Tendsto (fun m => iterDeriv (u m) α x) Filter.atTop
            (nhds (iterDeriv u₀ α x)) :=
  MemCkGamma.banach_of_convex hγ hUo hUb hUc hu hbound hholder hconv

end LeanProject.PDE
