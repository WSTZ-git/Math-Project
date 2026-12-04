/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Fourier 刻画与 `H^s`（`s > n/2`）的 Sobolev 嵌入

对应 Evans《偏微分方程》第 5 章 §5.8 / §5.10 的 Fourier 部分。
本文件**放弃** `AdditionalTopics.lean` 中自建的 `IsFourierTransform` 公理框架
（Plancherel + `𝓕² = 反射` 两条公理，不足以推出反演与卷积定理），
改用 mathlib 的 `Real.fourierIntegral`（记法 `𝓕`，见 `Mathlib/Analysis/Fourier/`），
它自带：

* 自伴性 `VectorFourier.integral_fourierIntegral_smul_eq_flip`；
* `L²` 上的 Plancherel 等距 `MeasureTheory.Lp.fourierTransformₗᵢ`；
* Schwartz 函数的反演 `FourierPair.fourierInv_fourier_eq`；
* 求导与 Fourier 变换交换 `Real.fourierIntegral_iteratedFDeriv`。

## 主要内容

* `fourierWeight`、`fourierMemHs`：`H^s(ℝⁿ)` 的 Fourier 侧定义
  `(1+|ξ|²)^{s/2} 𝓕u ∈ L²`；
* `integrable_fourier_of_memHs`：`s > n/2` 时 `𝓕u ∈ L¹`（Cauchy–Schwarz）；
* `integral_norm_fourier_le`：`‖𝓕u‖_{L¹} ≤ C_s ‖u‖_{H^s}` 的显式常数形式。
-/

import Mathlib

open MeasureTheory Filter
open scoped Topology ENNReal FourierTransform RealInnerProductSpace

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-- 底空间 `ℝⁿ`（与工程其余部分一致，用 `EuclideanSpace`）。 -/
abbrev fourierEuc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- 权函数 `w_s(ξ) = (1 + ‖ξ‖²)^{s/2}`。 -/
def fourierWeight (s : ℝ) (ξ : fourierEuc n) : ℝ := (1 + ‖ξ‖ ^ 2) ^ (s / 2)

/-- `w_s(ξ) > 0`。

**`\label{lemma:ch05-Bessel权性质-1}`**（LaTeX 引理 5.9 (i)）在 Lean 侧的四条：
`w_s(ξ) > 0`（本条 `fourierWeight_pos`）、`w_s·w_t = w_{s+t}`（`fourierWeight_mul`）、
`w_0 = 1`（`fourierWeight_zero`）、`w_s⁻¹ = w_{-s}`（`fourierWeight_inv_eq`，
由 `fourierWeight_mul s (-s)` 与 `fourierWeight_zero` 合成）。 -/
theorem fourierWeight_pos (s : ℝ) (ξ : fourierEuc n) : 0 < fourierWeight s ξ :=
  Real.rpow_pos_of_pos (by positivity) _

theorem fourierWeight_nonneg (s : ℝ) (ξ : fourierEuc n) : 0 ≤ fourierWeight s ξ :=
  (fourierWeight_pos s ξ).le

/-- `(1 + ‖ξ‖²)^{-s/2}` 是权函数的倒数。 -/
theorem fourierWeight_inv (s : ℝ) (ξ : fourierEuc n) :
    fourierWeight s ξ = ((1 + ‖ξ‖ ^ 2) ^ (-s / 2))⁻¹ := by
  rw [fourierWeight, ← Real.rpow_neg (by positivity)]
  congr 1
  ring

/-- 权函数的乘法性质：`w_s · w_t = w_{s+t}`。 -/
theorem fourierWeight_mul (s t : ℝ) (ξ : fourierEuc n) :
    fourierWeight s ξ * fourierWeight t ξ = fourierWeight (s + t) ξ := by
  rw [fourierWeight, fourierWeight, fourierWeight, ← Real.rpow_add (by positivity)]
  congr 1
  ring

/-- `w_s ≥ 1`（当 `s ≥ 0`），即 LaTeX 引理 5.9
`\label{lemma:ch05-Bessel权性质-2}` 的第一句。

同一标签的第二句（`s' ≤ s ⇒ w_{s'} ≤ w_s`）见 `FourierHs.lean` 的
`fourierWeight_mono`。 -/
theorem one_le_fourierWeight {s : ℝ} (hs : 0 ≤ s) (ξ : fourierEuc n) : 1 ≤ fourierWeight s ξ := by
  rw [fourierWeight]
  exact Real.one_le_rpow (by linarith [sq_nonneg ‖ξ‖]) (by linarith)


/-- `w_0 = 1`（LaTeX 引理 5.9 `\label{lemma:ch05-Bessel权性质-1}` 的一条）。 -/
theorem fourierWeight_zero (ξ : fourierEuc n) : fourierWeight 0 ξ = 1 := by
  rw [fourierWeight, zero_div, Real.rpow_zero]

/-- `w_s(ξ)⁻¹ = w_{-s}(ξ)`（LaTeX 引理 5.9 `\label{lemma:ch05-Bessel权性质-1}` 的一条）。 -/
theorem fourierWeight_inv_eq (s : ℝ) (ξ : fourierEuc n) :
    (fourierWeight s ξ)⁻¹ = fourierWeight (-s) ξ := by
  have h : fourierWeight s ξ * fourierWeight (-s) ξ = 1 := by
    rw [fourierWeight_mul, add_neg_cancel, fourierWeight_zero]
  calc (fourierWeight s ξ)⁻¹ = (fourierWeight s ξ)⁻¹ * 1 := (mul_one _).symm
    _ = (fourierWeight s ξ)⁻¹ * (fourierWeight s ξ * fourierWeight (-s) ξ) := by rw [h]
    _ = fourierWeight (-s) ξ := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (fourierWeight_pos s ξ)), one_mul]

/-- **`H^s(ℝⁿ)`（Fourier 侧定义）**：`u ∈ L²` 且 `(1+|ξ|²)^{s/2} 𝓕u ∈ L²`。

与 `AdditionalTopics.MemHs` 不同，这里的 `𝓕` 是 mathlib 的 `Real.fourierIntegral`，
是真正的 Fourier 变换，故反演、Plancherel、求导交换等定理都可用。

（`u ∈ L²` 这一条：当 `s ≥ 0` 时它由加权条件经 Plancherel 推出，
本文件不形式化该推导，直接列入定义。） -/
def fourierMemHs (s : ℝ) (u : fourierEuc n → ℂ) : Prop :=
  MemLp u 2 volume ∧ MemLp (fun ξ => (fourierWeight s ξ : ℂ) * 𝓕 u ξ) 2 volume

theorem fourierMemHs.memLp (s : ℝ) {u : fourierEuc n → ℂ} (h : fourierMemHs s u) : MemLp u 2 volume := h.1

theorem fourierMemHs.weighted (s : ℝ) {u : fourierEuc n → ℂ} (h : fourierMemHs s u) :
    MemLp (fun ξ => (fourierWeight s ξ : ℂ) * 𝓕 u ξ) 2 volume := h.2

/-- `H^s` 范数平方：`∫ ‖(1+|ξ|²)^{s/2} 𝓕u‖²`。 -/
def fourierHsNormSq (s : ℝ) (u : fourierEuc n → ℂ) : ℝ :=
  ∫ ξ, ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖ ^ 2

/-- `H^s` 范数：`‖u‖_{H^s} = (∫ ‖(1+|ξ|²)^{s/2} 𝓕u‖²)^{\frac{1}{2}}`。 -/
def fourierHsNorm (s : ℝ) (u : fourierEuc n → ℂ) : ℝ := (fourierHsNormSq s u) ^ (1 / 2 : ℝ)

/-! ### 加权 `L²` 给出 `𝓕u ∈ L¹`（Cauchy–Schwarz） -/

/-- `fun ξ : ℝⁿ => (1+‖ξ‖²)^{c}` 连续。 -/
theorem fourier_continuous_one_add_norm_sq_rpow (c : ℝ) :
    Continuous fun ξ : fourierEuc n => (1 + ‖ξ‖ ^ 2) ^ c :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ =>
    Or.inl (ne_of_gt (show (0 : ℝ) < 1 + ‖ξ‖ ^ 2 by nlinarith [sq_nonneg ‖ξ‖]))

/-- 权函数（作为复值函数）连续。 -/
theorem continuous_fourierWeight_complex (s : ℝ) :
    Continuous fun ξ : fourierEuc n => ((fourierWeight s ξ : ℂ)) :=
  Complex.continuous_ofReal.comp (fourier_continuous_one_add_norm_sq_rpow (s / 2))

/-- 权函数的倒数（作为复值函数）连续。 -/
theorem continuous_fourierWeight_complex_inv (s : ℝ) :
    Continuous fun ξ : fourierEuc n => ((fourierWeight s ξ : ℂ))⁻¹ :=
  (continuous_fourierWeight_complex s).inv₀ fun ξ =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (fourierWeight_pos s ξ))

/-- 加权后可测的 `𝓕u` 本身几乎处处可测。 -/
theorem aestronglyMeasurable_fourier {s : ℝ} {u : fourierEuc n → ℂ}
    (hu : MemLp (fun ξ => (fourierWeight s ξ : ℂ) * 𝓕 u ξ) 2 volume) :
    AEStronglyMeasurable (fun ξ : fourierEuc n => 𝓕 u ξ) volume :=
  ((continuous_fourierWeight_complex_inv s).aestronglyMeasurable.mul
      hu.aestronglyMeasurable).congr
    (Eventually.of_forall fun ξ => by
      have hne : ((fourierWeight s ξ : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (fourierWeight_pos s ξ))
      simp only [Pi.mul_apply]
      rw [inv_mul_cancel_left₀ hne])

/-- 权函数倒数的 `L²` 性：`2s > n` 时 `(1+|ξ|²)^{-s/2} ∈ L²(ℝⁿ)`。 -/
theorem memLp_fourierWeight_inv {s : ℝ} (hs : (n : ℝ) < 2 * s) :
    MemLp (fun ξ : fourierEuc n => (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) 2 volume := by
  have hfr : Module.finrank ℝ (fourierEuc n) = n := by simp [fourierEuc]
  have hint : Integrable (fun ξ : fourierEuc n => (1 + ‖ξ‖ ^ 2) ^ (-(2 * s) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by rw [hfr]; linarith)
  have hsq : ∀ ξ : fourierEuc n,
      ‖((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ)‖ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ (-(2 * s) / 2) := by
    intro ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [memLp_two_iff_integrable_sq_norm
    (fourier_continuous_one_add_norm_sq_rpow (-s / 2)).aestronglyMeasurable]
  simpa only [hsq] using hint

/-- 逐点恒等式：`(1+|ξ|²)^{-s/2} · |(1+|ξ|²)^{s/2} 𝓕u| = |𝓕u|`。 -/
theorem rpow_mul_norm_fourier {s : ℝ} (u : fourierEuc n → ℂ) (ξ : fourierEuc n) :
    (1 + ‖ξ‖ ^ 2) ^ (-s / 2) * ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖ = ‖𝓕 u ξ‖ := by
  have hw : fourierWeight s ξ = ((1 + ‖ξ‖ ^ 2) ^ (-s / 2))⁻¹ := fourierWeight_inv s ξ
  have hc : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ (-s / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_of_lt (inv_pos.mpr hc)), ← mul_assoc,
    mul_inv_cancel₀ (ne_of_gt hc), one_mul]

/-- **`s > n/2` 时 `𝓕u ∈ L¹`**（Evans §5.8 的主要计算）。

证明是 Cauchy–Schwarz：
`∫ |𝓕u| = ∫ (1+|ξ|²)^{-s/2} · |(1+|ξ|²)^{s/2}𝓕u| ≤ ‖(1+|ξ|²)^{-s/2}‖_{L²} ‖u‖_{H^s}`。 -/
theorem integrable_fourier_of_memHs {s : ℝ} (hs : (n : ℝ) < 2 * s) {u : fourierEuc n → ℂ}
    (hu : fourierMemHs (n := n) s u) : Integrable (𝓕 u) volume := by
  have hfg : MemLp
      (fun ξ : fourierEuc n => (1 + ‖ξ‖ ^ 2) ^ (-s / 2) * ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖)
      1 volume :=
    (memLp_fourierWeight_inv hs).mul hu.2.norm
  rw [memLp_one_iff_integrable] at hfg
  have hnorm : Integrable (fun ξ => ‖𝓕 u ξ‖) volume :=
    hfg.congr (Eventually.of_forall fun ξ => rpow_mul_norm_fourier u ξ)
  exact (integrable_norm_iff (aestronglyMeasurable_fourier hu.2)).mp hnorm

/-- **`L¹` 范数的显式界**：`‖𝓕u‖_{L¹} ≤ C_s ‖u‖_{H^s}`，其中
`C_s = (∫ (1+|ξ|²)^{-s})^{\frac{1}{2}}`。 -/
theorem integral_norm_fourier_le {s : ℝ} (hs : (n : ℝ) < 2 * s) {u : fourierEuc n → ℂ}
    (hu : fourierMemHs (n := n) s u) :
    ∫ ξ, ‖𝓕 u ξ‖ ≤
      (∫ ξ : fourierEuc n, ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫ ξ : fourierEuc n, ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hc : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    exact ⟨by norm_num, by norm_num⟩
  have hholder :
      ∫ ξ : fourierEuc n, (1 + ‖ξ‖ ^ 2) ^ (-s / 2) *
          ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖ ≤
        (∫ ξ : fourierEuc n, ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫ ξ : fourierEuc n, ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) hc
      (Eventually.of_forall fun ξ => by positivity)
      (Eventually.of_forall fun ξ => by positivity)
      (by simpa using memLp_fourierWeight_inv (n := n) hs)
      (by simpa using hu.2.norm)
  have hcongr :
      ∫ ξ : fourierEuc n, (1 + ‖ξ‖ ^ 2) ^ (-s / 2) *
          ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖ = ∫ ξ, ‖𝓕 u ξ‖ := by
    simp only [rpow_mul_norm_fourier u]
  rw [← hcongr]
  exact hholder

/-- **`s > n/2` 时 `𝓕⁻(𝓕u)` 的 `L^∞` 界**（Evans §5.8 的 Sobolev 嵌入）。

`𝓕⁻(𝓕u)` 是 `u` 的连续代表元（见 `fourierInv_fourier_ae_eq`），
且一致地被 `C_s ‖u‖_{H^s}` 控制，`C_s = (∫ (1+|ξ|²)^{-s})^{\frac{1}{2}}`。 -/
theorem norm_fourierInv_fourier_le {s : ℝ} (hs : (n : ℝ) < 2 * s) {u : fourierEuc n → ℂ}
    (hu : fourierMemHs (n := n) s u) (x : fourierEuc n) :
    ‖𝓕⁻ (𝓕 u) x‖ ≤
      (∫ ξ : fourierEuc n, ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫ ξ : fourierEuc n, ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hFu : Integrable (𝓕 u) volume := integrable_fourier_of_memHs hs hu
  calc ‖𝓕⁻ (𝓕 u) x‖ = ‖𝓕 (𝓕 u) (-x)‖ := by rw [Real.fourierInv_eq_fourier_neg]
    _ ≤ ∫ ξ, ‖𝓕 u ξ‖ := Real.norm_fourier_le_integral_norm (𝓕 u) (-x)
    _ ≤ _ := integral_norm_fourier_le hs hu

/-- `𝓕⁻(𝓕u)` 连续（`𝓕u ∈ L¹`）。 -/
theorem continuous_fourierInv_fourier {s : ℝ} (hs : (n : ℝ) < 2 * s) {u : fourierEuc n → ℂ}
    (hu : fourierMemHs (n := n) s u) : Continuous (𝓕⁻ (𝓕 u)) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner.neg
    (integrable_fourier_of_memHs hs hu)

/-! ### 习题 15(a)：`H^s ⊆ L^∞`（`s > n/2`） -/

set_option maxHeartbeats 1600000 in
/-- **习题 15(a)**（`H^s ⊆ L^∞`，`s > n/2`）：存在与 `u` 无关的常数
`C_s = (∫ (1+|ξ|²)^{-s})^{\frac{1}{2}}`，使一切 `u ∈ L¹ ∩ H^s(ℝⁿ)`（连续）满足
`‖u‖_{L^∞} ≤ C_s ‖u‖_{H^s}`，其中 `‖u‖_{H^s} = (∫ ‖(1+|ξ|²)^{s/2} 𝓕u‖²)^{\frac{1}{2}}`。

**TODO(statement fixed)**：相对 Evans 的原始陈述有两处改动：

1. 原工程的 `IsFourierTransform` 公理框架（Plancherel + `𝓕² = 反射`）给不出反演公式，
   此处改用 mathlib 的 `Real.fourierIntegral`（记法 `𝓕`）。
2. 增加 `Continuous u` 与 `Integrable u volume` 两个假设：
   * 反演公式 `𝓕⁻(𝓕u) = u` 需要 `u ∈ L¹`（`Continuous.fourier_fourierInv_eq`）；
   * `Continuous u` 用于把 `u` 与有界连续代表元 `𝓕⁻(𝓕u)` 逐点认同。

   **无条件版本**（仅 `u ∈ L²`）需要对 `u ∈ L²` 的函数级 Plancherel 认同
   `𝓕_{L²}(toLp u) = toLp (𝓕u)`；mathlib v4.36 只提供 `L²` 上的抽象等距
   `MeasureTheory.Lp.fourierTransformₗᵢ`，没有这条认同引理，故未形式化。

本文件已**无条件**证出的部分（不依赖上述两个假设）：
`integrable_fourier_of_memHs`（`𝓕u ∈ L¹`，即 Cauchy–Schwarz）、
`integral_norm_fourier_le`（`‖𝓕u‖_{L¹} ≤ C_s‖u‖_{H^s}`）、
`norm_fourierInv_fourier_le`（代表元 `𝓕⁻(𝓕u)` 的一致界）、
`continuous_fourierInv_fourier`（代表元连续）。 -/
theorem exercise15a_hs_embeds_Linfty {s : ℝ} (hs : (n : ℝ) < 2 * s)
    {u : fourierEuc n → ℂ} (hu : fourierMemHs (n := n) s u) (hu1 : Integrable u volume)
    (huc : Continuous u) (x : fourierEuc n) :
    ‖u x‖ ≤
      (∫ ξ : fourierEuc n, ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫ ξ : fourierEuc n, ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hFu : Integrable (𝓕 u) volume := integrable_fourier_of_memHs hs hu
  have hbound := norm_fourierInv_fourier_le hs hu x
  have hinv : 𝓕⁻ (𝓕 u) x = u x := hu1.fourierInv_fourier_eq hFu huc.continuousAt
  rwa [hinv] at hbound

end

end LeanProject.PDE
