import MathNote.PDE.Fourier.FourierEvansHkL2
import MathNote.PDE.Fourier.FourierHs
import MathNote.PDE.Fourier.HsHilbert

/-!
# 第 5 章 §8 附加课题

对应 LaTeX：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-08.tex`。

本文件按笔记顺序翻译 Bessel 权、复值 `H^k`、`N_{n,k}` 三处定义/引理；该节其余环境
（Poincaré、球上 Poincaré、BMO、`W^{1,n} ↪ BMO`、Hardy、Fourier `L²` 等距反演、
`theorem:Fourier刻画Hk` 及其严谨版、`H^k` 整数阶等价等）在 `S08b`–`S08p`。
逐环境的笔记 label ↔ Lean 声明对照（含行号与六条标准判定）以 `Ch05/ENV_AUDIT.md` §8（v4）
为权威来源，本文件不再手抄行号与状态。

Fourier 变换一律用 Evans 归一化 `fourierEvans`／`fourierEvansLp`
（`(2π)^{-n/2}∫e^{-ix·y}u`），故 `\widehat{D^αu}=(iy)^α\widehat u`，乘子不含 `2π`。

## 偏差登记

* **Hardy 的路线**：笔记用 Green 恒等式 + 边界积分优化常数
  `C = n/(2(n-2+√((n-3)(n-1))))`；库内 `HardyInequalityP` 走 `L²` 引擎 + Hardy 位势。
  本工程按笔记的散度定理路线重做（`S08k`–`S08p`），主声明 `theorem_ch05_Hardy` 的常数与笔记逐字一致。
* **Fourier `L²` 等距反演的归一化**：mathlib 的 `𝓕` 与笔记的 Evans `𝓕ₑ` 相差频率伸缩
  `ξ ↦ (2π)⁻¹ξ`；主声明用 mathlib 归一化的 `fourier_isometry_L2`／`fourier_inversion_L2`，
  Evans 归一化的等距同构 `fourierEvansIso` 另在 `S08g_FourierL2Iso.lean` 建立。
* **复值 `H^k` 的载体**：本库 `MemWkpOn` 只对实值函数建立，故 `MemHkComplex` 用实部/虚部分量
  定义（`definition:ch05-Hk-复值` 的约定）。
* **`H^k` 整数阶等价**：集合层面的双向在 `S08j_HsEvans2.lean`（`memHkComplex_iff_memHs`），
  `S08h_HkInteger.lean` 承担其中 (⟹) 方向。

## 笔记问题备忘（已修订）

`theorem:ch05-Hardy` 的假设在现行笔记（`section-08.tex` 第 137 行）已是
`u ∈ C^∞(\overline{B(0,r)})`：证明对 `∂B(0,r)` 使用 Green 恒等式并出现边界积分
`∫_{∂B(0,r)} u²/r dS`，这要求 `u` 在闭包上光滑；早期的 `u ∈ C^∞(B(0,r))` 不足以定义
边界项。Lean 侧按现行假设形式化（`S08o_HardyOK`、`S08p_HardyGen`）。
-/

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## Bessel 权（`definition:ch05-Bessel权`，`section-08.tex` 第 322–327 行） -/

/-- **Bessel 权**（`definition:ch05-Bessel权`，`\eqref{eq:ch05-Bessel权}`）：
`w_s(y) = (1+|y|²)^{s/2}`，`s ∈ ℝ`，`y ∈ ℝⁿ`。 -/
def besselWeight (s : ℝ) (y : fourierEuc n) : ℝ := (1 + ‖y‖ ^ 2) ^ (s / 2)

/-- `besselWeight` 与本库既有的 `fourierWeight` 是同一个函数（定义展开即得）。 -/
theorem besselWeight_eq_fourierWeight (s : ℝ) (y : fourierEuc n) :
    besselWeight s y = fourierWeight s y := rfl

/-- **`lemma:ch05-Bessel权性质`(i)**（LaTeX 315–318、327）：

`w_s(y) > 0`；`w_s(y)w_t(y) = w_{s+t}(y)`；`w_0(y) = 1`；`w_s(y)^{-1} = w_{-s}(y)`。 -/
theorem besselWeight_properties (s t : ℝ) (y : fourierEuc n) :
    0 < besselWeight s y ∧ besselWeight s y * besselWeight t y = besselWeight (s + t) y ∧
      besselWeight 0 y = 1 ∧ (besselWeight s y)⁻¹ = besselWeight (-s) y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fourierWeight_pos s y
  · exact fourierWeight_mul s t y
  · exact fourierWeight_zero y
  · exact fourierWeight_inv_eq s y

/-- **`lemma:ch05-Bessel权性质`(ii)**（LaTeX 319、329）：

`s ≥ 0 ⇒ w_s(y) ≥ 1`；`s' ≤ s ⇒ w_{s'}(y) ≤ w_s(y)`。 -/
theorem besselWeight_mono {s s' : ℝ} (hs : 0 ≤ s) (h : s' ≤ s) (y : fourierEuc n) :
    1 ≤ besselWeight s y ∧ besselWeight s' y ≤ besselWeight s y := by
  refine ⟨?_, fourierWeight_mono h y⟩
  simpa [besselWeight_eq_fourierWeight] using one_le_fourierWeight hs y

/-- **`lemma:ch05-Bessel权性质`(iii)**（LaTeX 320–323、331–335，`\eqref{eq:ch05-Bessel权-多项式控制}`）：

设 `k` 为非负整数，则
`1 + |y|^k ≤ 2 w_k(y) ≤ 2^{k/2+1}(1 + |y|^k)`。

两端的证明分别对应笔记第 331 行（「一方面」）与第 332–335 行（「另一方面」）。 -/
theorem besselWeight_poly_control (k : ℕ) (y : fourierEuc n) :
    1 + ‖y‖ ^ k ≤ 2 * besselWeight (k : ℝ) y ∧
      2 * besselWeight (k : ℝ) y ≤ (2 : ℝ) ^ ((k : ℝ) / 2 + 1) * (1 + ‖y‖ ^ k) := by
  refine ⟨?_, ?_⟩
  · simpa [besselWeight_eq_fourierWeight] using
      one_add_norm_pow_le_two_mul_fourierWeight (n := n) (k := k) y
  · simpa [besselWeight_eq_fourierWeight] using two_mul_fourierWeight_le (n := n) k y

/-! ## 复值 `H^k`（`definition:ch05-Hk-复值`，LaTeX 338–343） -/

/-- **复值 `H^k(ℝⁿ)`**（`definition:ch05-Hk-复值`）：

`u ∈ H^k(ℝⁿ)` 当且仅当 `u ∈ L²(ℝⁿ)` 且对每个 `|α| ≤ k` 的弱导数 `D^αu` 存在并属于 `L²`。

笔记第 339 行明确「复值函数的弱导数按实部与虚部分别定义」，故这里用实部、虚部的
`W^{k,2}(ℝⁿ)` 上的弱导数（本库的 `MemWkpOn` 只对实值函数建立）作为载体：
`u ∈ H^k ⟺ Re u ∈ W^{k,2}(ℝⁿ) ∧ Im u ∈ W^{k,2}(ℝⁿ)`。 -/
def MemHkComplex (k : ℕ) (u : fourierEuc n → ℂ) : Prop :=
  MemWkpOn 2 k Set.univ (fun x => (u x).re) ∧ MemWkpOn 2 k Set.univ (fun x => (u x).im)

/-- `MemHkComplex` 与本库既有的 `memHkComplex` 是同一个谓词。 -/
theorem memHkComplex_eq_MemHkComplex (k : ℕ) (u : fourierEuc n → ℂ) :
    MemHkComplex k u ↔ memHkComplex (n := n) k u := by
  rfl

/-- **`remark:ch05-Hk-与Wk2`**（LaTeX 344–353）：满足 `|α| ≤ k` 的多重指标个数 `N_{n,k}`。 -/
def Nnk (n k : ℕ) : ℕ := multiIndexCount (n := n) k

/-- **`remark:ch05-Hk-与Wk2`**：`N_{n,k} ≥ 1`（至少含 `α = 0`）。 -/
theorem one_le_Nnk (k : ℕ) : 1 ≤ Nnk n k := multiIndexCount_pos (n := n) k

end

end LeanProject.PDE
