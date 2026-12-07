import MathNote.PDE.Ch05.S08h_HkInteger

/-!
# 第 5 章 §8（续）：Evans 归一化的 `H^s`（`definition:ch05-Hs` 逐字版）

对应 LaTeX：`Chapter-05/section-08.tex` 第 637–739 行
（`\subsubsection{实数阶 Sobolev 空间 $H^s$}`）。

§5.8 的 `H^s` 按 **Evans 归一化**陈述（`eq:ch05-Fourier-约定`，第 268–270 行）

`𝓕u(y) = (2π)^{-n/2} ∫ e^{-ix·y} u(x) dx`，

而本库此前用 mathlib 的 `TemperedDistribution.MemSobolev`（mathlib 的 `𝓕` 约定是
`∫ e^{-2πiξ·x} u`）承载 `H^s`。两者的权相差频率伸缩 `ξ ↦ (2π)ξ`，故 `s ≠ 0` 时
`‖·‖_{H^s}` 差一个只依赖 `n, s` 的常数因子，陈述并不逐字一致。

本文件按笔记把 Evans 归一化的 `H^s` 自建起来：

* **(1) 分布级 Evans 变换**（第 639 行「`\mathcal F` 按对偶方式延拓」）：
  `fourierEvansCLM`（Schwartz 空间）、`fourierEvansDistCLM`（分布级，对偶
  `⟨𝓕ₑT, φ⟩ = ⟨T, 𝓕ₑφ⟩`）；mathlib v4.36 的 `TemperedDistribution` 是
  `𝓢(E,ℂ) →Lₚₜ[ℂ] F`，没有与一般线性映射的复合，故必须自建；
* 以及 `𝓕ₑT = (2π)^{-n/2} 𝓕(S_{(2π)^{-1}}T)`、`𝓕(S_aT) = |a^{-n}| S_{a^{-1}}(𝓕T)`；
## 本文件的范围

本文件建立 **(1) 分布级 Evans 变换**：`smulCLE`、`dilateSchwartz`、`fourierEvansCLM`
（Schwartz 空间上的 `𝓕ₑ`，与 `Fourier/FourierEvans.lean` 的 `fourierEvans` 逐点一致）、
`dilateDist`、`fourierEvansDistCLM`（分布级，对偶 `⟨𝓕ₑT, φ⟩ = ⟨T, 𝓕ₑφ⟩`）。
其余各条：(2) 等价 `memHsEvans_iff_memHs` 在 `S08l_HsEvans4.lean`；(3) 的 `MemHsEvans`、
`hsNormEvans` 与单调性在 `S08j_HsEvans2.lean`，范数等式与打包空间在 `S08l`／`S08m_HsEvans5.lean`；
(4) `theorem:ch05-Hk-整数阶等价` 的 (⟸) 在 `S08j`。
-/

set_option maxHeartbeats 8000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 基本常数与权 -/

theorem two_pi_pos_lt : (0 : ℝ) < 2 * Real.pi := by positivity

theorem two_pi_inv_ne_zero : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero two_pi_pos_lt.ne'

/-- Bessel 权 `w_s(ξ) = (1+|ξ|²)^{s/2}` 作为**实值**函数（`definition:ch05-Bessel权`）。 -/
noncomputable def besselW (s : ℝ) (ξ : fourierEuc n) : ℝ := (1 + ‖ξ‖ ^ 2) ^ (s / 2)

theorem besselW_pos (s : ℝ) (ξ : fourierEuc n) : 0 < besselW s ξ :=
  Real.rpow_pos_of_pos (by positivity) _

theorem besselW_ne_zero (s : ℝ) (ξ : fourierEuc n) : besselW s ξ ≠ 0 :=
  (besselW_pos s ξ).ne'

theorem hasTemperateGrowth_besselW (s : ℝ) :
    (besselW (n := n) s).HasTemperateGrowth :=
  Function.hasTemperateGrowth_one_add_norm_sq_rpow (H := fourierEuc n) (s / 2)

/-- `w_s w_t = w_{s+t}`（`lemma:ch05-Bessel权性质`(i)）。 -/
theorem besselW_add (s t : ℝ) (ξ : fourierEuc n) :
    besselW s ξ * besselW t ξ = besselW (s + t) ξ := by
  rw [besselW, besselW, besselW, ← Real.rpow_add (by positivity)]
  congr 1
  ring

/-- `w_{-s} = w_s^{-1}`（`lemma:ch05-Bessel权性质`(i)）。 -/
theorem besselW_neg_mul (s : ℝ) (ξ : fourierEuc n) :
    besselW s ξ * besselW (-s) ξ = 1 := by
  rw [besselW_add, show s + -s = 0 from by ring, besselW, zero_div, Real.rpow_zero]

/-- Bessel 权的 `ℂ`-值版本（`smulLeftCLM` 要求 `E → ℂ` 的乘子）。 -/
noncomputable def besselWC (s : ℝ) (ξ : fourierEuc n) : ℂ := ((besselW s ξ : ℝ) : ℂ)

theorem hasTemperateGrowth_besselWC (s : ℝ) :
    (besselWC (n := n) s).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_besselW s)

theorem norm_besselWC (s : ℝ) (ξ : fourierEuc n) : ‖besselWC s ξ‖ = besselW s ξ := by
  rw [besselWC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (besselW_pos s ξ)]

/-! ## (1) 分布级 Evans 归一化 Fourier 变换 -/

/-- 频率侧伸缩 `y ↦ a • y`（`a ≠ 0`）作为 `ℝ`-连续线性等价。 -/
noncomputable def smulCLE (a : ℝ) (ha : a ≠ 0) : fourierEuc n ≃L[ℝ] fourierEuc n where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ (fourierEuc n) a ha
  continuous_toFun := continuous_const_smul a
  continuous_invFun := continuous_const_smul a⁻¹

@[simp] theorem smulCLE_apply (a : ℝ) (ha : a ≠ 0) (x : fourierEuc n) :
    smulCLE a ha x = a • x := rfl

@[simp] theorem smulCLE_symm_apply (a : ℝ) (ha : a ≠ 0) (x : fourierEuc n) :
    (smulCLE a ha).symm x = a⁻¹ • x := rfl

/-- Schwartz 函数上的伸缩 `S_a φ = φ(a • ·)`（`a ≠ 0`）。 -/
noncomputable def dilateSchwartz (a : ℝ) (ha : a ≠ 0) :
    𝓢(fourierEuc n, ℂ) →L[ℂ] 𝓢(fourierEuc n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (smulCLE a ha)

/-- `S_a` 的函数表达。 -/
@[simp] theorem coe_dilateSchwartz (a : ℝ) (ha : a ≠ 0) (φ : 𝓢(fourierEuc n, ℂ)) :
    ⇑(dilateSchwartz a ha φ) = fun y => φ (a • y) := by
  funext y
  rw [dilateSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    smulCLE_apply]

@[simp] theorem dilateSchwartz_apply (a : ℝ) (ha : a ≠ 0) (φ : 𝓢(fourierEuc n, ℂ))
    (y : fourierEuc n) : (dilateSchwartz a ha φ : fourierEuc n → ℂ) y = φ (a • y) := by
  rw [coe_dilateSchwartz]

@[simp] theorem dilateSchwartz_one (φ : 𝓢(fourierEuc n, ℂ)) :
    dilateSchwartz 1 one_ne_zero φ = φ := by
  ext y
  simp

/-- `S_b S_a = S_{ab}`（Schwartz 级）。 -/
theorem dilateSchwartz_comp' (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (φ : 𝓢(fourierEuc n, ℂ)) :
    dilateSchwartz b hb (dilateSchwartz a ha φ) =
      dilateSchwartz (a * b) (mul_ne_zero ha hb) φ := by
  ext y
  simp only [dilateSchwartz_apply, smul_smul]

/-- `S_a S_{a^{-1}} = id`（Schwartz 级）。 -/
theorem dilateSchwartz_mul_inv (a : ℝ) (ha : a ≠ 0) (φ : 𝓢(fourierEuc n, ℂ)) :
    dilateSchwartz a ha (dilateSchwartz a⁻¹ (inv_ne_zero ha) φ) = φ := by
  ext y
  simp only [dilateSchwartz_apply, inv_smul_smul₀ ha]

/-- **Evans 归一化的 Fourier 变换**（Schwartz 空间，连续线性映射）：

`𝓕ₑφ(y) = (2π)^{-n/2} · 𝓕φ((2π)^{-1} • y)`，

与 `Fourier/FourierEvans.lean` 的 `fourierEvans` 函数逐点一致（`fourierEvansCLM_apply`）。 -/
noncomputable def fourierEvansCLM (n : ℕ) :
    𝓢(fourierEuc n, ℂ) →L[ℂ] 𝓢(fourierEuc n, ℂ) :=
  (evansConst n : ℂ) • (dilateSchwartz (2 * Real.pi)⁻¹ two_pi_inv_ne_zero ∘L
    SchwartzMap.fourierTransformCLM ℂ)

/-- `fourierEvansCLM` 就是 `Fourier/FourierEvans.lean` 的 `fourierEvans` 函数。 -/
theorem fourierEvansCLM_apply (φ : 𝓢(fourierEuc n, ℂ)) (y : fourierEuc n) :
    fourierEvansCLM n φ y = fourierEvans (⇑φ) y := by
  simp only [fourierEvansCLM, smul_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.fourierTransformCLM_apply, dilateSchwartz_apply, fourierEvans,
    SchwartzMap.fourier_coe, Real.fourier_eq]
  rfl

/-- **`𝓕ₑ` 与 mathlib 的 `𝓕` 的关系**：`𝓕ₑφ = (2π)^{-n/2} · S_{(2π)^{-1}}(𝓕φ)`。 -/
theorem fourierEvansCLM_eq (φ : 𝓢(fourierEuc n, ℂ)) :
    fourierEvansCLM n φ = (evansConst n : ℂ) •
      dilateSchwartz (2 * Real.pi)⁻¹ two_pi_inv_ne_zero (𝓕 φ) := by
  simp only [fourierEvansCLM, smul_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.fourierTransformCLM_apply]

/-- 分布级伸缩 `S_a`（对偶构造）：`⟨S_aT, φ⟩ = ⟨T, φ(a • ·)⟩`。 -/
noncomputable def dilateDist (a : ℝ) (ha : a ≠ 0) :
    𝓢'(fourierEuc n, ℂ) →L[ℂ] 𝓢'(fourierEuc n, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (dilateSchwartz a ha)

@[simp] theorem dilateDist_apply (a : ℝ) (ha : a ≠ 0) (T : 𝓢'(fourierEuc n, ℂ))
    (φ : 𝓢(fourierEuc n, ℂ)) :
    dilateDist a ha T φ = T (dilateSchwartz a ha φ) := rfl

/-- 分布级伸缩可逆：`S_{a^{-1}} S_a = id`。 -/
theorem dilateDist_inv_cancel (a : ℝ) (ha : a ≠ 0) (T : 𝓢'(fourierEuc n, ℂ)) :
    dilateDist a⁻¹ (inv_ne_zero ha) (dilateDist a ha T) = T := by
  ext φ
  rw [dilateDist_apply, dilateDist_apply, dilateSchwartz_mul_inv]

/-- `S_a S_b = S_{ab}`（分布级）。 -/
theorem dilateDist_comp (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (T : 𝓢'(fourierEuc n, ℂ)) :
    dilateDist a ha (dilateDist b hb T) = dilateDist (a * b) (mul_ne_zero ha hb) T := by
  ext φ
  rw [dilateDist_apply, dilateDist_apply, dilateDist_apply, dilateSchwartz_comp']

/-- **分布级 Evans 归一化 Fourier 变换**（`definition:ch05-Hs` 中 `û = 𝓕u` 的确切含义）。

LaTeX 第 639 行：「`\mathcal{F}` 按对偶方式延拓为 `\mathscr{S}'(\mathbb{R}^{n})` 到自身的
同构」。mathlib v4.36 没有 `TemperedDistribution` 与一般线性映射的复合，故按对偶自建：

`⟨𝓕ₑT, φ⟩ := ⟨T, 𝓕ₑφ⟩   (φ ∈ 𝓢)`。 -/
noncomputable def fourierEvansDistCLM (n : ℕ) :
    𝓢'(fourierEuc n, ℂ) →L[ℂ] 𝓢'(fourierEuc n, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (fourierEvansCLM n)

/-- `fourierEvansDistCLM` 的作用公式 `⟨𝓕ₑT, φ⟩ = ⟨T, 𝓕ₑφ⟩`。 -/
@[simp] theorem fourierEvansDistCLM_apply (T : 𝓢'(fourierEuc n, ℂ))
    (φ : 𝓢(fourierEuc n, ℂ)) : fourierEvansDistCLM n T φ = T (fourierEvansCLM n φ) := rfl

end

end LeanProject.PDE
