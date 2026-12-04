import Mathlib
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.Holder.Holder
import MathNote.PDE.WeakDeriv.WkpNorm

/-!
# Sobolev 指数与定义层（§5.6 的公共底座）

对应 LaTeX：`Chapter-05/section-06.tex`（Evans《偏微分方程》5.6 节）。

## 为什么单独成文件

本文件是 `SobolevInequality.lean` 与 `GNS.lean` 的**公共依赖**。原先这些定义与
算术引理都放在 `SobolevInequality.lean` 里，而 `GNS.lean`（Gagliardo–Nirenberg–Sobolev
不等式的完整证明）需要 `sobolevIneq.conjugateExponent` 与 `sobolevIneq.gradNorm`，
于是形成 `SobolevInequality.lean → GNS.lean → SobolevInequality.lean` 的循环。

把**只含定义与算术**的这一层抽出来单独成文件后，依赖关系变为

`SobolevExp.lean → { SobolevInequality.lean, GNS.lean }`，

`SobolevInequality.lean` 又可以 `import GNS` 从而把 GNS 不等式接入为
`sobolevIneq.gns`（见该文件）。

## 本文件的内容（全部已证，0 个 `sorry`）

* `sobolevIneq.conjugateExponent`：`p* = np/(n-p)`（`definition:ch05-Sobolev共轭`），
  及正性、`p* > p`、`1/p* = 1/p - 1/n`、`p = n` 退化、`p > n` 为负、
  `(0,n)` 上严格单调、`p → n⁻` 时 `p* → +∞`
* `sobolevIneq.gradNorm`：`‖Du(x)‖`（Fréchet 导数的算子范数）
* `sobolevIneq.weakGradENorm`：弱梯度范数（逐坐标 `eLpNorm` 之和）
* `sobolevIneq.generalExponent`：`q = np/(n-kp)`，`1/q = 1/p - k/n`，及其算术性质
* `sobolevIneq.regularityOrder`：`k - [n/p] - 1`
* `sobolevIneq.gammaIndex`：`[n/p] + 1 - n/p`，及 `γ ∈ (0,1)`
* `sobolevIneq.IsNonInteger`：`n/p ∉ ℤ`
* `sobolevIneq.morreyExponent`：`γ = 1 - n/p`，及 `γ ∈ (0,1)`、`p → ∞` 时 `γ → 1`
* `sobolevIneq.HasExtension`：Evans 扩张定理结论的抽象形式
  （`theorem:ch05-扩张定理`），用来替代「`∂U` 为 `C^1`」这一尚未形式化的边界假设
* `sobolevIneq.MemCinftyClosure`：`C^∞(Ū)`

## 与 `SobolevInequality.lean` 的依赖方向

**本文件不得 import `SobolevInequality.lean` 或 `GNS.lean`**（否则重新引入循环）。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

/-! ## 一、Sobolev 共轭指数 `p* = np/(n-p)` -/

/-- **Sobolev 共轭指数**（`definition:ch05-Sobolev共轭`）：`p* = np/(n-p)`。

对 `1 ≤ p < n`，`p*` 是唯一使得 `‖u‖_{L^q} ≤ C‖Du‖_{L^p}` 可能成立的指数 `q`；
由伸缩分析得 `1/q = 1/p - 1/n`。 -/
noncomputable def sobolevIneq.conjugateExponent (n : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) * p / ((n : ℝ) - p)

/-- `1 ≤ p < n` 时 `p* > 0`。 -/
theorem sobolevIneq.conjugateExponent_pos {n : ℕ} {p : ℝ} (hp : 0 < p) (hpn : p < n) :
    0 < sobolevIneq.conjugateExponent n p := by
  have hn : (0 : ℝ) < n := lt_trans hp hpn
  rw [sobolevIneq.conjugateExponent]
  exact div_pos (mul_pos hn hp) (sub_pos.mpr hpn)

/-- **`p* > p`**（`definition:ch05-Sobolev共轭` 的第二条性质）。 -/
theorem sobolevIneq.conjugateExponent_gt_self {n : ℕ} {p : ℝ} (hp : 0 < p) (hpn : p < n) :
    p < sobolevIneq.conjugateExponent n p := by
  have hn : (0 : ℝ) < n := lt_trans hp hpn
  rw [sobolevIneq.conjugateExponent, lt_div_iff₀ (sub_pos.mpr hpn)]
  nlinarith [hp, hn]

/-- `1 ≤ p < n` 时 `p* > 1`。 -/
theorem sobolevIneq.conjugateExponent_gt_one {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    1 < sobolevIneq.conjugateExponent n p :=
  lt_of_le_of_lt hp
    (sobolevIneq.conjugateExponent_gt_self (lt_of_lt_of_le zero_lt_one hp) hpn)

/-- **`1/p* = 1/p - 1/n`**（`definition:ch05-Sobolev共轭` 的第三条性质）。 -/
theorem sobolevIneq.one_div_conjugateExponent {n : ℕ} {p : ℝ} (hp : 0 < p) (hpn : p < n) :
    1 / sobolevIneq.conjugateExponent n p = 1 / p - 1 / (n : ℝ) := by
  have hn : (0 : ℝ) < n := lt_trans hp hpn
  have hne : (n : ℝ) - p ≠ 0 := (sub_pos.mpr hpn).ne'
  have hnp : (n : ℝ) * p ≠ 0 := (mul_pos hn hp).ne'
  rw [sobolevIneq.conjugateExponent]
  field_simp

/-- `n/p* = n/p - 1`（一般 Sobolev 不等式 `n/p* ` 计算的算术核心）。 -/
theorem sobolevIneq.n_div_conjugateExponent {n : ℕ} {p : ℝ} (hp : 0 < p) (hpn : p < n) :
    (n : ℝ) / sobolevIneq.conjugateExponent n p = (n : ℝ) / p - 1 := by
  have hn : (0 : ℝ) < n := lt_trans hp hpn
  have hne : (n : ℝ) - p ≠ 0 := (sub_pos.mpr hpn).ne'
  have hnp : (n : ℝ) * p ≠ 0 := (mul_pos hn hp).ne'
  rw [sobolevIneq.conjugateExponent]
  field_simp

/-- `p = 1` 时 `p* = n/(n-1)`（GNS 证明中 `p = 1` 的起始情形）。 -/
@[simp]
theorem sobolevIneq.conjugateExponent_one (n : ℕ) :
    sobolevIneq.conjugateExponent n 1 = (n : ℝ) / ((n : ℝ) - 1) := by
  simp [sobolevIneq.conjugateExponent]

/-- **`p = n` 时 `p*` 无定义**：LaTeX 中分母为零。

Lean 的除法约定 `x/0 = 0`，故此处 `p* = 0`；这正是 `p = n` 必须单独处理
（`align:ch05-情形2`，`corollary:Sobolev嵌入Lqq大于n`）的原因。 -/
theorem sobolevIneq.conjugateExponent_eq_zero {n : ℕ} {p : ℝ} (h : p = n) :
    sobolevIneq.conjugateExponent n p = 0 := by
  subst h
  simp [sobolevIneq.conjugateExponent]

/-- **`p > n` 时 `p* < 0`**：此时 `L^{p*}` 的嵌入没有意义，
必须改用 Morrey 不等式（`align:ch05-情形3`，`theorem:Morrey不等式`）。 -/
theorem sobolevIneq.conjugateExponent_neg_of_gt {n : ℕ} {p : ℝ} (hn : (0 : ℝ) < n)
    (hnp : (n : ℝ) < p) : sobolevIneq.conjugateExponent n p < 0 := by
  rw [sobolevIneq.conjugateExponent]
  exact div_neg_of_pos_of_neg (mul_pos hn (lt_trans hn hnp)) (sub_neg.mpr hnp)

/-- **`p*` 在 `(0,n)` 上严格单调递增**。 -/
theorem sobolevIneq.strictMonoOn_conjugateExponent {n : ℕ} (hn : 0 < n) :
    StrictMonoOn (sobolevIneq.conjugateExponent n) (Set.Ioo (0 : ℝ) (n : ℝ)) := by
  intro p hp q hq hpq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := hp.1
  have hpn : p < (n : ℝ) := hp.2
  have hqn : q < (n : ℝ) := hq.2
  rw [sobolevIneq.conjugateExponent, sobolevIneq.conjugateExponent,
    div_lt_div_iff₀ (sub_pos.mpr hpn) (sub_pos.mpr hqn)]
  have h1 : (n : ℝ) * p * ((n : ℝ) - q) < (n : ℝ) * p * ((n : ℝ) - p) :=
    mul_lt_mul_of_pos_left (by linarith) (mul_pos hn' hp0)
  have h2 : (n : ℝ) * p * ((n : ℝ) - p) < (n : ℝ) * q * ((n : ℝ) - p) := by
    apply mul_lt_mul_of_pos_right _ (sub_pos.mpr hpn)
    exact mul_lt_mul_of_pos_left hpq hn'
  linarith

/-- **`p → n⁻` 时 `p* → +∞`**（`align:ch05-H-1表示系数` 与 `align:ch05-情形2` 的过渡）。

这是「`p = n` 不能取有限指数」的定量版本：`p* = n²/(n-p) - n → +∞`。 -/
theorem sobolevIneq.tendsto_conjugateExponent {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto (sobolevIneq.conjugateExponent n) (𝓝[<] (n : ℝ)) Filter.atTop := by
  have heq : (fun p : ℝ => sobolevIneq.conjugateExponent n p) =ᶠ[𝓝[<] (n : ℝ)]
      (fun p : ℝ => (n : ℝ) ^ 2 * ((n : ℝ) - p)⁻¹ - (n : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hne : (n : ℝ) - p ≠ 0 := (sub_pos.mpr hp).ne'
    rw [sobolevIneq.conjugateExponent]
    field_simp
    ring
  have hq : Filter.Tendsto (fun p : ℝ => (n : ℝ) - p) (𝓝[<] (n : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Filter.Tendsto (fun p : ℝ => (n : ℝ) - p) (𝓝 (n : ℝ)) (𝓝 0) := by
        have hc : ContinuousAt (fun p : ℝ => (n : ℝ) - p) (n : ℝ) :=
          continuousAt_const.sub continuousAt_id
        simpa using hc.tendsto
      exact tendsto_nhdsWithin_of_tendsto_nhds h1
    · filter_upwards [self_mem_nhdsWithin] with p hp
      show (0 : ℝ) < (n : ℝ) - p
      exact sub_pos.mpr (by simpa using hp)
  have hinv : Filter.Tendsto (fun q : ℝ => q⁻¹) (𝓝[>] (0 : ℝ)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero
  have hmul : Filter.Tendsto (fun p : ℝ => (n : ℝ) ^ 2 * ((n : ℝ) - p)⁻¹) (𝓝[<] (n : ℝ))
      Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) (hinv.comp hq)
  have hsub : Filter.Tendsto (fun p : ℝ => (n : ℝ) ^ 2 * ((n : ℝ) - p)⁻¹ - (n : ℝ))
      (𝓝[<] (n : ℝ)) Filter.atTop := by
    refine Filter.tendsto_atTop.2 (fun b => ?_)
    filter_upwards [Filter.tendsto_atTop.1 hmul (b + (n : ℝ))] with p hp
    linarith
  exact (Filter.tendsto_congr' heq).mpr hsub

/-! ## 二、`L^p` 半范数与梯度 -/

/-- 梯度范数 `‖Du(x)‖`：`ℝ` 值函数的 Fréchet 导数的算子范数。 -/
noncomputable def sobolevIneq.gradNorm {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖fderiv ℝ u x‖

theorem sobolevIneq.gradNorm_nonneg {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ sobolevIneq.gradNorm u x :=
  norm_nonneg _

/-- 弱梯度的 `L^p` 半范数之和：`‖Du‖_{L^p(Ω)}` 的弱导数版本。

弱导数只在 a.e. 意义下确定，故必须从 `MemWkpOn` 的成员性证明中取代表；
`p ≥ 1` 时它与 `(Σ_i ‖D_i u‖_{L^p}^p)^{1/p}` 等价。 -/
noncomputable def sobolevIneq.weakGradENorm {n : ℕ} (p : ℝ≥0∞)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : MemWkpOn p 1 Ω u) : ℝ≥0∞ :=
  ∑ i : Fin n, eLpNorm (Classical.choose (h [i] (by simp))) p (volume.restrict Ω)

/-! ## 三、一般 Sobolev 不等式的指数 `1/q = 1/p - k/n` -/

/-- **一般 Sobolev 不等式的指数**（`theorem:ch05-一般Sobolev不等式` (i)）：
`1/q = 1/p - k/n`，即 `q = np/(n-kp)`。 -/
noncomputable def sobolevIneq.generalExponent (n k : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) * p / ((n : ℝ) - (k : ℝ) * p)

/-- `k = 1` 时 `q = p*`（一般 Sobolev 不等式退化为 GNS）。 -/
theorem sobolevIneq.generalExponent_one (n : ℕ) (p : ℝ) :
    sobolevIneq.generalExponent n 1 p = sobolevIneq.conjugateExponent n p := by
  simp [sobolevIneq.generalExponent, sobolevIneq.conjugateExponent]

/-- `k < n/p` 时 `q > 0`。 -/
theorem sobolevIneq.generalExponent_pos {n k : ℕ} {p : ℝ} (hp : 0 < p)
    (hk : (k : ℝ) * p < (n : ℝ)) : 0 < sobolevIneq.generalExponent n k p := by
  have hkp : (0 : ℝ) ≤ (k : ℝ) * p := by positivity
  have hn : (0 : ℝ) < n := lt_of_le_of_lt hkp hk
  rw [sobolevIneq.generalExponent]
  exact div_pos (mul_pos hn hp) (sub_pos.mpr hk)

/-- `k ≥ 1`、`k < n/p` 时 `q > p`（嵌入真的「变大」）。 -/
theorem sobolevIneq.generalExponent_gt_self {n k : ℕ} {p : ℝ} (hk0 : 1 ≤ k) (hp : 0 < p)
    (hk : (k : ℝ) * p < (n : ℝ)) : p < sobolevIneq.generalExponent n k p := by
  have hkp : (0 : ℝ) ≤ (k : ℝ) * p := by positivity
  have hn : (0 : ℝ) < n := lt_of_le_of_lt hkp hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  rw [sobolevIneq.generalExponent, lt_div_iff₀ (sub_pos.mpr hk)]
  nlinarith [hp, hk1, mul_pos hp hp]

/-- **`1/q = 1/p - k/n`**。 -/
theorem sobolevIneq.one_div_generalExponent {n k : ℕ} {p : ℝ} (hp : 0 < p)
    (hk : (k : ℝ) * p < (n : ℝ)) :
    1 / sobolevIneq.generalExponent n k p = 1 / p - (k : ℝ) / (n : ℝ) := by
  have hkp : (0 : ℝ) ≤ (k : ℝ) * p := by positivity
  have hn : (0 : ℝ) < n := lt_of_le_of_lt hkp hk
  have hne : (n : ℝ) - (k : ℝ) * p ≠ 0 := (sub_pos.mpr hk).ne'
  have hnp : (n : ℝ) * p ≠ 0 := (mul_pos hn hp).ne'
  rw [sobolevIneq.generalExponent]
  field_simp

/-- 一般 Sobolev 不等式中的正则性阶数 `k - [n/p] - 1`。 -/
noncomputable def sobolevIneq.regularityOrder (n k : ℕ) (p : ℝ) : ℕ :=
  k - Nat.floor ((n : ℝ) / p) - 1

/-- 一般 Sobolev 不等式中的 Hölder 指数 `[n/p] + 1 - n/p`（`n/p` 非整数时）。 -/
noncomputable def sobolevIneq.gammaIndex (n : ℕ) (p : ℝ) : ℝ :=
  (Nat.floor ((n : ℝ) / p) : ℝ) + 1 - (n : ℝ) / p

/-- `n/p` 不是整数。 -/
def sobolevIneq.IsNonInteger (n : ℕ) (p : ℝ) : Prop :=
  (Nat.floor ((n : ℝ) / p) : ℝ) < (n : ℝ) / p

/-- `n/p` 非整数时 `[n/p] + 1 - n/p ∈ (0,1)`：一般 Sobolev 不等式中的 Hölder
指数确实落在 `(0,1)` 内。（不需要 `p > 0`：`n/p` 非整数时其小数部分必在 `(0,1)`。） -/
theorem sobolevIneq.gammaIndex_mem_Ioo {n : ℕ} {p : ℝ}
    (hni : sobolevIneq.IsNonInteger n p) :
    sobolevIneq.gammaIndex n p ∈ Set.Ioo (0 : ℝ) 1 := by
  have h2 : (n : ℝ) / p < (Nat.floor ((n : ℝ) / p) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 : (Nat.floor ((n : ℝ) / p) : ℝ) < (n : ℝ) / p := hni
  rw [sobolevIneq.gammaIndex]
  constructor <;> linarith

/-! ## 四、扩张区域：Evans 扩张定理的抽象形式 -/

/-- **`U` 具有 `W^{k,p}` 延拓性质**（`theorem:ch05-扩张定理` 的结论）。

Evans 的扩张定理断言：若 `U` 有界开、`∂U` 为 `C^1`，则存在延拓算子
`E : W^{k,p}(U) → W^{k,p}(ℝⁿ)`，`Eu = u` 于 `U`、`Eu` 具紧支撑，且
`‖Eu‖_{W^{k,p}(ℝⁿ)} ≤ C‖u‖_{W^{k,p}(U)}`。

本库已形式化 `C^1` 边界（`IsC1Boundary`）与 `k = 1` 扩张定理的**存在性形式**
（`Extension.extension_exists`：`∃ ũ, MemWkpOn p 1 univ ũ ∧ ũ = u 于 U`），
但**尚未**给出该构造的**范数估计**与紧支撑：`k = 1` 的定量情形亦缺
（`Extension.lean` 的「存在性形式」一节记录了该缺口；半空间反射
`exists_reflectHalfSpace_memWkp` 同样不带范数界）。故把该定量结论
作为显式假设 `sobolevIneq.HasExtension` 携带。这是本文件中所有「有界开集 + `∂U` 为 `C^1`」
型定理（`theorem:ch05-W1p估计`、`theorem:ch05-W1p有界估计`、
`theorem:ch05-一般Sobolev不等式`）的唯一额外假设。 -/
def sobolevIneq.HasExtension {n : ℕ} (p : ℝ≥0∞) (k : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkpOn p k U u),
    ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
      MemWkpOn p k Set.univ u' ∧ (∀ x ∈ U, u' x = u x) ∧ HasCompactSupport u' ∧
        ∀ hu' : MemWkpOn p k Set.univ u',
          wkpENorm p k Set.univ u' hu' ≤ ENNReal.ofReal C * wkpENorm p k U u hu

/-- **等价形**（`definition:ch05-版本`）：若 `u' = u` 于 `U` 上 `a.e.`，则称 `u'` 是 `u`
的一个**等价形**（Evans 的 *version*）。

本库此前直接用 `=ᵐ[volume.restrict U]` 表达；此处给出命名版本，使
`theorem:ch05-W1p有界估计`、`theorem:ch05-一般Sobolev不等式` 等结论中的
「存在等价形 `u*`，且 …」可以按 LaTeX 的措辞陈述。 -/
def sobolevIneq.IsVersion {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (u u' : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  u' =ᵐ[volume.restrict U] u

/-! ## 五、Morrey 指数 `γ = 1 - n/p` -/

/-- **Morrey 指数** `γ = 1 - n/p`（`theorem:Morrey不等式`）。 -/
noncomputable def sobolevIneq.morreyExponent (n : ℕ) (p : ℝ) : ℝ :=
  1 - (n : ℝ) / p

/-- `n < p` 时 `γ > 0`。 -/
theorem sobolevIneq.morreyExponent_pos {n : ℕ} {p : ℝ} (hn : (0 : ℝ) < n)
    (hnp : (n : ℝ) < p) : 0 < sobolevIneq.morreyExponent n p := by
  have hp : (0 : ℝ) < p := lt_trans hn hnp
  rw [sobolevIneq.morreyExponent]
  have h : (n : ℝ) / p < 1 := (div_lt_one hp).mpr hnp
  linarith

/-- `γ < 1`。 -/
theorem sobolevIneq.morreyExponent_lt_one {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 < p) :
    sobolevIneq.morreyExponent n p < 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sobolevIneq.morreyExponent]
  have h : 0 < (n : ℝ) / p := div_pos hn' hp
  linarith

/-- `n < p` 时 `γ ∈ (0,1)`。 -/
theorem sobolevIneq.morreyExponent_mem_Ioo {n : ℕ} {p : ℝ} (hn : 0 < n) (hnp : (n : ℝ) < p) :
    sobolevIneq.morreyExponent n p ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < p := lt_trans hn' hnp
  exact ⟨sobolevIneq.morreyExponent_pos hn' hnp, sobolevIneq.morreyExponent_lt_one hn hp⟩

/-- **`p → ∞` 时 `γ = 1 - n/p → 1`**：这正是 Morrey 不等式 `p = ∞` 情形
（`sobolevIneq.morrey_top`）取 `γ = 1` 的定量依据。 -/
theorem sobolevIneq.tendsto_morreyExponent (n : ℕ) :
    Filter.Tendsto (fun p : ℝ => sobolevIneq.morreyExponent n p) Filter.atTop (𝓝 1) := by
  have hinv : Filter.Tendsto (fun p : ℝ => p⁻¹) Filter.atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Filter.Tendsto (fun p : ℝ => (n : ℝ) / p) Filter.atTop (𝓝 0) := by
    have h : Filter.Tendsto (fun p : ℝ => (n : ℝ) * p⁻¹) Filter.atTop (𝓝 ((n : ℝ) * 0)) :=
      hinv.const_mul (n : ℝ)
    simpa [div_eq_mul_inv] using h
  have h2 : Filter.Tendsto (fun p : ℝ => (1 : ℝ) - (n : ℝ) / p) Filter.atTop (𝓝 (1 - 0)) := by
    simpa using tendsto_const_nhds.sub h1
  simpa [sobolevIneq.morreyExponent] using h2

/-! ## 六、`C^∞(Ū)` 的记号 -/

/-- `C^∞(Ū)`：对每个 `k` 都是 `C^k(Ū)` 的成员。 -/
def sobolevIneq.MemCinftyClosure {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ k : ℕ, MemCkClosure k U u

end LeanProject.PDE
