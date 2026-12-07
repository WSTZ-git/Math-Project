import MathNote.PDE.Ch05.S08l_HsEvans4

/-!
# 第 5 章 §8（续）：Evans 归一化 `H^s` 的打包空间、`Φ_s` 的满射性与 Schwartz 稠密

对应 LaTeX：`Chapter-05/section-08.tex` 第 637–800 行。

本文件完成 §5.8 `H^s` 族的最后三块（`S08l_HsEvans4.lean` 文件末登记的 1–3 条）：

* **(a) `theorem:ch05-Hs基本性质`(iii) 的「`Φ_s` 满射」**（第 1–2、4 节）：
  把 `fourierEvansCLM : 𝓢 →L 𝓢` 升级为 `fourierEvansCLE : 𝓢 ≃L[ℂ] 𝓢`（其逆为
  `fourierEvansInvCLM`，即 `𝓕ₑ⁻¹ψ = 𝓕⁻((2π)^{-n/2})⁻¹ • S_{2π}ψ)`），
  再取对偶（`PointwiseConvergenceCLM.precomp`）得分布级的同构
  `fourierEvansDistCLE : 𝓢' ≃L[ℂ] 𝓢'`。于是对每个 `g ∈ L²`，
  `u := 𝓕ₑ⁻¹(w_{-s}g)` 满足 `u ∈ H^s` 且 `w_s û = g`，即 `Φ_s` 满射。
* **(b) Evans 归一化下打包的 `H^s`：`HSpaceEvans`**（第 3 节）：结构同 mathlib 的
  `BesselPotentialSpace`（`toDistr`、`toLp`、以及二者的相容性，
  但相容性条件换成 Evans 归一化的 `smulLeftCLM w_s (𝓕ₑ toDistr) = ↑toLp`），
  沿 `toLpₗᵢ : HSpaceEvans ≃ₗᵢ[ℂ] L²` 搬运 `CompleteSpace` 与 `InnerProductSpace`。
* **(c) `theorem:ch05-Hs稠密`**（第 3 节末）：`C_c^∞ ⊆ H^s` 已由 `schwartz_memHsEvans` 给出；
  稠密性用 `toLpₗᵢ` 把 `H^s` 等距送到 `L²`，再用 Schwartz 函数在 `L²` 中稠密
  （`SchwartzMap.denseRange_toLpCLM`）搬运。

## 笔记原文的引用位置

* `theorem:ch05-Hs基本性质`(iii)（第 775–776 行）：
  「由 `lemma:ch05-Bessel权性质`(i)，`w_s > 0` 且 `w_{-s} = w_s^{-1}`。任取 `g∈L²`。
  因 `w_{-s}` 是光滑的缓增函数，`w_{-s}g ∈ 𝓢'` 有定义，故 `u := 𝓕⁻¹(w_{-s}g) ∈ 𝓢'`，
  且 `w_s û = w_s w_{-s} g = g ∈ L²`，即 `u ∈ H^s` 且 `Φ_s u = g`。这说明 `Φ_s` 是满射；
  又 `Φ_s` 保持范数，故为等距同构。`L²` 完备，故 `H^s` 完备。内积公式由极化恒等式从
  范数公式得到。」
* `theorem:ch05-Hs稠密`（第 780–800 行）。笔记的证明分三步：
  Step 1 `C_c^∞ ⊆ H^s`（已由 `schwartz_memHsEvans` 完成）；Step 2 `s ≥ 0` 时磨光 + 截断；
  Step 3 `s < 0` 时用 `(H^{-s})' = H^s` 与 Hahn–Banach 作对偶论证。
  **Lean 侧改用等距同构 `toLpₗᵢ` 搬运 `L²` 中 Schwartz 的稠密性**（同
  `Fourier/HsHilbert.lean` 的 `schwartz_dense_memHs` 对 mathlib 空间所做），
  因为 Step 2/3 的磨光与 Hahn–Banach 论证在 Lean 中需要另行形式化
  `H^s` 上的磨光逼近与对偶配对理论，与定理本身无关。
-/

set_option maxHeartbeats 4000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology LineDeriv

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 1. `𝓕ₑ` 升级为 `𝓢 ≃L[ℂ] 𝓢`

LaTeX 第 775 行：「`u := 𝓕⁻¹(w_{-s}g)`」。Lean 侧需要把 `fourierEvansCLM` 的逆写成
显式的连续线性映射：由 `fourierEvansCLM_eq`（`𝓕ₑφ = C·S_c(𝓕φ)`，`C = (2π)^{-n/2}`、
`c = (2π)^{-1}`），逆变换是 `𝓕ₑ⁻¹ψ = 𝓕⁻(S_{2π}(C⁻¹ψ))`。 -/

/-- **Schwartz 级 `𝓕ₑ⁻¹`**：`𝓕ₑ⁻¹ψ = 𝓕⁻((2π)^{-n/2})⁻¹ • S_{2π}ψ)`。 -/
noncomputable def fourierEvansInvCLM (n : ℕ) :
    𝓢(fourierEuc n, ℂ) →L[ℂ] 𝓢(fourierEuc n, ℂ) :=
  FourierTransform.fourierInvCLM ℂ (𝓢(fourierEuc n, ℂ)) ∘L
    dilateSchwartz (2 * Real.pi) two_pi_pos_lt.ne' ∘L
      ((evansConst n : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (𝓢(fourierEuc n, ℂ)))

/-- `fourierEvansInvCLM` 的展开形式。 -/
theorem fourierEvansInvCLM_apply (ψ : 𝓢(fourierEuc n, ℂ)) :
    fourierEvansInvCLM n ψ
      = 𝓕⁻ (dilateSchwartz (2 * Real.pi) two_pi_pos_lt.ne' (((evansConst n : ℂ)⁻¹) • ψ)) := by
  simp [fourierEvansInvCLM]

/-- `evansConst n ≠ 0` 的复值形式（`C = (2π)^{-n/2}`）。 -/
theorem evansConst_complex_ne_zero (n : ℕ) : ((evansConst n : ℝ) : ℂ) ≠ 0 := by
  rw [Ne, Complex.ofReal_eq_zero]
  exact evansConst_ne_zero n

/-- **右逆**：`𝓕ₑ(𝓕ₑ⁻¹ψ) = ψ`。 -/
theorem fourierEvansCLM_fourierEvansInvCLM (ψ : 𝓢(fourierEuc n, ℂ)) :
    fourierEvansCLM n (fourierEvansInvCLM n ψ) = ψ := by
  have hC : ((evansConst n : ℝ) : ℂ) ≠ 0 := evansConst_complex_ne_zero n
  have ha : (2 * Real.pi) ≠ 0 := two_pi_pos_lt.ne'
  have hc : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := two_pi_inv_ne_zero
  -- `S_c (S_{2π}(C⁻¹ψ)) = C⁻¹ψ`
  have hstep : dilateSchwartz ((2 * Real.pi)⁻¹) hc
      (dilateSchwartz (2 * Real.pi) ha (((evansConst n : ℂ)⁻¹) • ψ))
      = ((evansConst n : ℂ)⁻¹) • ψ := by
    ext y
    simp only [dilateSchwartz_apply]
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  calc fourierEvansCLM n (fourierEvansInvCLM n ψ)
      = ((evansConst n : ℝ) : ℂ) • dilateSchwartz ((2 * Real.pi)⁻¹) hc
          (𝓕 (fourierEvansInvCLM n ψ)) := fourierEvansCLM_eq _
    _ = ((evansConst n : ℝ) : ℂ) • dilateSchwartz ((2 * Real.pi)⁻¹) hc
          (dilateSchwartz (2 * Real.pi) ha (((evansConst n : ℂ)⁻¹) • ψ)) := by
        rw [fourierEvansInvCLM_apply, FourierTransform.fourier_fourierInv_eq]
    _ = ((evansConst n : ℝ) : ℂ) • (((evansConst n : ℂ)⁻¹) • ψ) := by rw [hstep]
    _ = ψ := by rw [smul_smul, mul_inv_cancel₀ hC, one_smul]

/-- **左逆**：`𝓕ₑ⁻¹(𝓕ₑφ) = φ`。 -/
theorem fourierEvansInvCLM_fourierEvansCLM (φ : 𝓢(fourierEuc n, ℂ)) :
    fourierEvansInvCLM n (fourierEvansCLM n φ) = φ := by
  have hC : ((evansConst n : ℝ) : ℂ) ≠ 0 := evansConst_complex_ne_zero n
  have ha : (2 * Real.pi) ≠ 0 := two_pi_pos_lt.ne'
  have hc : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := two_pi_inv_ne_zero
  -- `S_{2π}(S_c(𝓕φ)) = 𝓕φ`
  have hstep : dilateSchwartz (2 * Real.pi) ha
      (dilateSchwartz ((2 * Real.pi)⁻¹) hc (𝓕 φ)) = 𝓕 φ := by
    ext y
    simp only [dilateSchwartz_apply]
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  calc fourierEvansInvCLM n (fourierEvansCLM n φ)
      = 𝓕⁻ (dilateSchwartz (2 * Real.pi) ha
          (((evansConst n : ℂ)⁻¹) • fourierEvansCLM n φ)) := fourierEvansInvCLM_apply _
    _ = 𝓕⁻ (dilateSchwartz (2 * Real.pi) ha
          (((evansConst n : ℂ)⁻¹) • (((evansConst n : ℝ) : ℂ) •
            dilateSchwartz ((2 * Real.pi)⁻¹) hc (𝓕 φ)))) := by rw [fourierEvansCLM_eq]
    _ = 𝓕⁻ (dilateSchwartz (2 * Real.pi) ha
          (dilateSchwartz ((2 * Real.pi)⁻¹) hc (𝓕 φ))) := by
        rw [smul_smul, inv_mul_cancel₀ hC, one_smul]
    _ = 𝓕⁻ (𝓕 φ) := by rw [hstep]
    _ = φ := FourierTransform.fourierInv_fourier_eq φ

/-- **`fourierEvansCLM` 升级为线性同构** `𝓢 ≃L[ℂ] 𝓢`。 -/
noncomputable def fourierEvansCLE (n : ℕ) :
    𝓢(fourierEuc n, ℂ) ≃L[ℂ] 𝓢(fourierEuc n, ℂ) where
  __ := fourierEvansCLM n
  invFun := fourierEvansInvCLM n
  left_inv := fourierEvansInvCLM_fourierEvansCLM
  right_inv := fourierEvansCLM_fourierEvansInvCLM
  continuous_invFun := (fourierEvansInvCLM n).continuous

/-! ## 2. 分布级 `𝓕ₑ` 是同构，于是满射

`fourierEvansDistCLM` 是 `fourierEvansCLM` 的对偶（`PointwiseConvergenceCLM.precomp`），
对偶把 Schwartz 级的互逆性搬成分布级的互逆性。 -/

/-- **分布级 `𝓕ₑ⁻¹`**（`fourierEvansCLE` 的对偶）。 -/
noncomputable def fourierEvansDistInvCLM (n : ℕ) :
    𝓢'(fourierEuc n, ℂ) →L[ℂ] 𝓢'(fourierEuc n, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (fourierEvansInvCLM n)

/-- `fourierEvansDistInvCLM` 的作用公式 `⟨𝓕ₑ⁻¹T, φ⟩ = ⟨T, 𝓕ₑ⁻¹φ⟩`。 -/
theorem fourierEvansDistInvCLM_apply (T : 𝓢'(fourierEuc n, ℂ))
    (φ : 𝓢(fourierEuc n, ℂ)) :
    fourierEvansDistInvCLM n T φ = T (fourierEvansInvCLM n φ) := rfl

/-- **分布级右逆**：`𝓕ₑ(𝓕ₑ⁻¹T) = T`。 -/
theorem fourierEvansDistCLM_fourierEvansDistInvCLM (T : 𝓢'(fourierEuc n, ℂ)) :
    fourierEvansDistCLM n (fourierEvansDistInvCLM n T) = T := by
  ext φ
  rw [fourierEvansDistCLM_apply, fourierEvansDistInvCLM_apply,
    fourierEvansInvCLM_fourierEvansCLM]

/-- **分布级左逆**：`𝓕ₑ⁻¹(𝓕ₑT) = T`。 -/
theorem fourierEvansDistInvCLM_fourierEvansDistCLM (T : 𝓢'(fourierEuc n, ℂ)) :
    fourierEvansDistInvCLM n (fourierEvansDistCLM n T) = T := by
  ext φ
  rw [fourierEvansDistInvCLM_apply, fourierEvansDistCLM_apply,
    fourierEvansCLM_fourierEvansInvCLM]

/-- **`fourierEvansDistCLM` 升级为线性同构** `𝓢' ≃L[ℂ] 𝓢'`。 -/
noncomputable def fourierEvansDistCLE (n : ℕ) :
    𝓢'(fourierEuc n, ℂ) ≃L[ℂ] 𝓢'(fourierEuc n, ℂ) where
  __ := fourierEvansDistCLM n
  invFun := fourierEvansDistInvCLM n
  left_inv := fourierEvansDistInvCLM_fourierEvansDistCLM
  right_inv := fourierEvansDistCLM_fourierEvansDistInvCLM
  continuous_invFun := (fourierEvansDistInvCLM n).continuous

/-- **`theorem:ch05-Hs基本性质`(iii) 的前置**：分布级 `𝓕ₑ` 满射。 -/
theorem fourierEvansDistCLM_surjective : Function.Surjective (fourierEvansDistCLM (n := n)) :=
  fun T => ⟨fourierEvansDistInvCLM n T, fourierEvansDistCLM_fourierEvansDistInvCLM T⟩

/-! ## 2'. 权 `w_s` 与 `w_{-s}` 在分布级的互逆，以及 Schwartz 函数的自然性 -/

/-- `w_s · w_{-s} = 1`（复值形式）。 -/
theorem besselWC_mul_neg (s : ℝ) :
    besselWC (n := n) s * besselWC (n := n) (-s) = fun _ => (1 : ℂ) := by
  funext ξ
  simp only [Pi.mul_apply, besselWC, ← Complex.ofReal_mul, besselW_neg_mul, Complex.ofReal_one]

/-- **`w_s(w_{-s} T) = T`**：先乘 `w_{-s}` 再乘 `w_s` 还原。 -/
theorem smulLeftCLM_besselWC_smul_neg (s : ℝ) (T : 𝓢'(fourierEuc n, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s)
      (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) (-s)) T) = T := by
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
    (hasTemperateGrowth_besselWC (-s)) (hasTemperateGrowth_besselWC s)]
  rw [show besselWC (n := n) (-s) * besselWC (n := n) s = fun _ => (1 : ℂ) from by
    rw [mul_comm]; exact besselWC_mul_neg s,
    TemperedDistribution.smulLeftCLM_const, one_smul]

/-- **`w_{-s}(w_s T) = T`**：先乘 `w_s` 再乘 `w_{-s}` 还原。 -/
theorem smulLeftCLM_besselWC_neg_smul (s : ℝ) (T : 𝓢'(fourierEuc n, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) (-s))
      (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s) T) = T := by
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
    (hasTemperateGrowth_besselWC s) (hasTemperateGrowth_besselWC (-s))]
  rw [show besselWC (n := n) s * besselWC (n := n) (-s) = fun _ => (1 : ℂ) from besselWC_mul_neg s,
    TemperedDistribution.smulLeftCLM_const, one_smul]

/-- **Schwartz 函数上的 `𝓕ₑ` 与分布级 `𝓕ₑ` 一致**：`𝓕ₑ ↥φ = ↥(𝓕ₑφ)`。

由 `𝓕ₑ` 在 `𝓢` 上的自转置性 `integral_fourierEvansCLM_mul` 直接得到。 -/
theorem fourierEvansDistCLM_schwartz (φ : 𝓢(fourierEuc n, ℂ)) :
    fourierEvansDistCLM n (φ : 𝓢'(fourierEuc n, ℂ))
      = (fourierEvansCLM n φ : 𝓢'(fourierEuc n, ℂ)) := by
  ext ψ
  change (SchwartzMap.toTemperedDistributionCLM (fourierEuc n) ℂ volume φ)
      ((fourierEvansCLM n) ψ)
    = (SchwartzMap.toTemperedDistributionCLM (fourierEuc n) ℂ volume ((fourierEvansCLM n) φ)) ψ
  rw [show (SchwartzMap.toTemperedDistributionCLM (fourierEuc n) ℂ volume φ)
        ((fourierEvansCLM n) ψ)
      = ∫ x : fourierEuc n, ((fourierEvansCLM n) ψ : 𝓢(fourierEuc n, ℂ)) x
          • (φ : 𝓢(fourierEuc n, ℂ)) x from
      SchwartzMap.toTemperedDistributionCLM_apply_apply volume φ _,
    show (SchwartzMap.toTemperedDistributionCLM (fourierEuc n) ℂ volume
        ((fourierEvansCLM n) φ)) ψ
      = ∫ x : fourierEuc n, (ψ : 𝓢(fourierEuc n, ℂ)) x
          • ((fourierEvansCLM n) φ : 𝓢(fourierEuc n, ℂ)) x from
      SchwartzMap.toTemperedDistributionCLM_apply_apply volume ((fourierEvansCLM n) φ) ψ]
  simp only [smul_eq_mul]
  have e1 : ∫ x : fourierEuc n,
      ((fourierEvansCLM n) ψ : 𝓢(fourierEuc n, ℂ)) x * (φ : 𝓢(fourierEuc n, ℂ)) x
      = ∫ x : fourierEuc n,
        (φ : 𝓢(fourierEuc n, ℂ)) x * ((fourierEvansCLM n) ψ : 𝓢(fourierEuc n, ℂ)) x :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have e2 := integral_fourierEvansCLM_mul φ ψ
  have e3 : ∫ x : fourierEuc n,
      ((fourierEvansCLM n) φ : 𝓢(fourierEuc n, ℂ)) x * (ψ : 𝓢(fourierEuc n, ℂ)) x
      = ∫ x : fourierEuc n,
        (ψ : 𝓢(fourierEuc n, ℂ)) x * ((fourierEvansCLM n) φ : 𝓢(fourierEuc n, ℂ)) x :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [e1, ← e2, e3]

/-- **Schwartz 函数上的 `𝓕ₑ⁻¹` 与分布级 `𝓕ₑ⁻¹` 一致**：`𝓕ₑ⁻¹ ↥χ = ↥(𝓕ₑ⁻¹χ)`。 -/
theorem fourierEvansDistInvCLM_schwartz (χ : 𝓢(fourierEuc n, ℂ)) :
    fourierEvansDistInvCLM n (χ : 𝓢'(fourierEuc n, ℂ))
      = (fourierEvansInvCLM n χ : 𝓢'(fourierEuc n, ℂ)) := by
  refine fourierEvansDistCLM_injective ?_
  rw [fourierEvansDistCLM_fourierEvansDistInvCLM, fourierEvansDistCLM_schwartz,
    fourierEvansCLM_fourierEvansInvCLM]

/-- **Schwartz 函数上的乘子与分布级乘子一致**：`w_s ↥χ = ↥(w_s χ)`。 -/
theorem smulLeftCLM_schwartz (s : ℝ) (χ : 𝓢(fourierEuc n, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s) (χ : 𝓢'(fourierEuc n, ℂ))
      = (SchwartzMap.smulLeftCLM ℂ (besselWC (n := n) s) χ : 𝓢'(fourierEuc n, ℂ)) := by
  ext ψ
  change (SchwartzMap.toTemperedDistributionCLM (fourierEuc n) ℂ volume χ)
      (SchwartzMap.smulLeftCLM ℂ (besselWC (n := n) s) ψ)
    = (SchwartzMap.toTemperedDistributionCLM (fourierEuc n) ℂ volume
        (SchwartzMap.smulLeftCLM ℂ (besselWC (n := n) s) χ)) ψ
  rw [show (SchwartzMap.toTemperedDistributionCLM (fourierEuc n) ℂ volume χ)
        (SchwartzMap.smulLeftCLM ℂ (besselWC (n := n) s) ψ)
      = ∫ x : fourierEuc n,
          (SchwartzMap.smulLeftCLM ℂ (besselWC (n := n) s) ψ : 𝓢(fourierEuc n, ℂ)) x
            • (χ : 𝓢(fourierEuc n, ℂ)) x from
      SchwartzMap.toTemperedDistributionCLM_apply_apply volume χ _,
    show (SchwartzMap.toTemperedDistributionCLM (fourierEuc n) ℂ volume
        (SchwartzMap.smulLeftCLM ℂ (besselWC (n := n) s) χ)) ψ
      = ∫ x : fourierEuc n, (ψ : 𝓢(fourierEuc n, ℂ)) x
          • (SchwartzMap.smulLeftCLM ℂ (besselWC (n := n) s) χ : 𝓢(fourierEuc n, ℂ)) x from
      SchwartzMap.toTemperedDistributionCLM_apply_apply volume _ ψ]
  simp only [smul_eq_mul, SchwartzMap.smulLeftCLM_apply (hasTemperateGrowth_besselWC s)]
  apply integral_congr_ae
  filter_upwards with x
  ring

/-! ## 3. Evans 归一化打包的 `H^s`：`HSpaceEvans`

结构同 mathlib 的 `BesselPotentialSpace`：元素是一对 `(u, Φ_s u)`，其中 `u` 是缓增分布、
`Φ_s u = w_s û` 是 `L²` 函数，附带相容条件 `w_s û = Φ_s u`（`definition:ch05-Hs`）。
唯一的差别是归一化：mathlib 的 `besselPotential` 用 `𝓕⁻(w_s · 𝓕u)`，这里用 Evans 的 `𝓕ₑ`。 -/

/-- **打包的 `H^s(ℝⁿ)`（Evans 归一化）**。 -/
structure HSpaceEvans (n : ℕ) (s : ℝ) where
  /-- 底层缓增分布 `u`。 -/
  toDistr : 𝓢'(fourierEuc n, ℂ)
  /-- `Φ_s u = w_s û` 的 `L²` 类。 -/
  toLp : HkL2 n
  /-- 相容性条件：`w_s û = Φ_s u`。 -/
  smul_toDistr_eq_toLp :
    TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s) (fourierEvansDistCLM n toDistr)
      = (toLp : 𝓢'(fourierEuc n, ℂ))

namespace HSpaceEvans

variable {n : ℕ} {s : ℝ}

/-! ### 3.1 `L²` 到分布的嵌入在同态下的像 -/

/-- `L²` 到 `𝓢'` 的嵌入保持取负。 -/
theorem coe_lp_neg (G : HkL2 n) :
    ((-G : HkL2 n) : 𝓢'(fourierEuc n, ℂ)) = -(G : 𝓢'(fourierEuc n, ℂ)) :=
  map_neg (Lp.toTemperedDistributionCLM ℂ (volume : Measure (fourierEuc n)) 2) G

/-- `L²` 到 `𝓢'` 的嵌入保持减法。 -/
theorem coe_lp_sub (G₁ G₂ : HkL2 n) :
    ((G₁ - G₂ : HkL2 n) : 𝓢'(fourierEuc n, ℂ))
      = (G₁ : 𝓢'(fourierEuc n, ℂ)) - (G₂ : 𝓢'(fourierEuc n, ℂ)) :=
  map_sub (Lp.toTemperedDistributionCLM ℂ (volume : Measure (fourierEuc n)) 2) G₁ G₂

/-- `L²` 到 `𝓢'` 的嵌入保持 `ℕ`-数乘。 -/
theorem coe_lp_nsmul (k : ℕ) (G : HkL2 n) :
    ((k • G : HkL2 n) : 𝓢'(fourierEuc n, ℂ)) = k • (G : 𝓢'(fourierEuc n, ℂ)) :=
  map_nsmul (Lp.toTemperedDistributionCLM ℂ (volume : Measure (fourierEuc n)) 2) k G

/-- `L²` 到 `𝓢'` 的嵌入保持 `ℤ`-数乘。 -/
theorem coe_lp_zsmul (k : ℤ) (G : HkL2 n) :
    ((k • G : HkL2 n) : 𝓢'(fourierEuc n, ℂ)) = k • (G : 𝓢'(fourierEuc n, ℂ)) :=
  map_zsmul (Lp.toTemperedDistributionCLM ℂ (volume : Measure (fourierEuc n)) 2) k G

/-! ### 3.2 两个分量的互相确定 -/

/-- `MemHsEvans` 就是 `HSpaceEvans` 的非打包版本。 -/
theorem memHsEvans_iff_exists {f : 𝓢'(fourierEuc n, ℂ)} :
    MemHsEvans s f ↔ ∃ u : HSpaceEvans n s, u.toDistr = f where
  mp := by
    rintro ⟨g, hg⟩
    exact ⟨⟨f, g, hg⟩, rfl⟩
  mpr := by
    rintro ⟨u, rfl⟩
    exact ⟨u.toLp, u.smul_toDistr_eq_toLp⟩

/-- `toLp` 由特征性质唯一确定（`hsLpEvans_eq_of_spec`）。 -/
theorem toLp_eq_hsLpEvans (f : HSpaceEvans n s) :
    f.toLp = hsLpEvans s f.toDistr ⟨f.toLp, f.smul_toDistr_eq_toLp⟩ :=
  (hsLpEvans_eq_of_spec ⟨f.toLp, f.smul_toDistr_eq_toLp⟩ f.smul_toDistr_eq_toLp).symm

/-- `toDistr` 相等则 `toLp` 相等（`L² ↪ 𝓢'` 是单射）。 -/
theorem toLp_eq_of_toDistr_eq {f g : HSpaceEvans n s} (h : f.toDistr = g.toDistr) :
    f.toLp = g.toLp := by
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (E := fourierEuc n)
    (F := ℂ) (μ := volume) (p := 2)) ?_
  show Lp.toTemperedDistribution f.toLp = Lp.toTemperedDistribution g.toLp
  rw [← f.smul_toDistr_eq_toLp, ← g.smul_toDistr_eq_toLp, h]

/-- **`toDistr` 由 `toLp` 还原**：`u = 𝓕ₑ⁻¹(w_{-s}Φ_s u)`。 -/
theorem toDistr_eq_inv_smul_toLp (f : HSpaceEvans n s) :
    f.toDistr = fourierEvansDistInvCLM n
      (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) (-s))
        (f.toLp : 𝓢'(fourierEuc n, ℂ))) := by
  have h1 : TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) (-s))
      (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s)
        (fourierEvansDistCLM n f.toDistr))
      = TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) (-s))
          (f.toLp : 𝓢'(fourierEuc n, ℂ)) := by
    rw [f.smul_toDistr_eq_toLp]
  rw [smulLeftCLM_besselWC_neg_smul] at h1
  rw [← h1]
  exact (fourierEvansDistInvCLM_fourierEvansDistCLM f.toDistr).symm

/-- `toLp` 相等则 `toDistr` 相等。 -/
theorem toDistr_eq_of_toLp_eq {f g : HSpaceEvans n s} (h : f.toLp = g.toLp) :
    f.toDistr = g.toDistr := by
  rw [toDistr_eq_inv_smul_toLp f, toDistr_eq_inv_smul_toLp g, h]

/-- 两个分量相等则元素相等。 -/
theorem ext' {f g : HSpaceEvans n s} (h₁ : f.toDistr = g.toDistr) (h₂ : f.toLp = g.toLp) :
    f = g := by
  obtain ⟨fd, fl, fp⟩ := f
  obtain ⟨gd, gl, gp⟩ := g
  simp only at h₁ h₂
  subst h₁
  subst h₂
  rfl

/-- 打包元素由 `toDistr` 唯一确定。 -/
@[ext]
theorem ext {f g : HSpaceEvans n s} (h : f.toDistr = g.toDistr) : f = g :=
  ext' h (toLp_eq_of_toDistr_eq h)

/-- `toLp` 单射（因为 `toDistr = 𝓕ₑ⁻¹(w_{-s} · toLp)`）。 -/
theorem injective_toLp : Function.Injective (fun f : HSpaceEvans n s => f.toLp) :=
  fun _ _ h => ext (toDistr_eq_of_toLp_eq h)

/-! ### 3.3 加法群、模与范数结构 -/

instance : Zero (HSpaceEvans n s) :=
  ⟨⟨0, 0, by
    rw [map_zero (fourierEvansDistCLM n),
      map_zero (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s)), coe_lp_zero]⟩⟩

@[simp] theorem toDistr_zero : (0 : HSpaceEvans n s).toDistr = 0 := rfl
@[simp] theorem toLp_zero : (0 : HSpaceEvans n s).toLp = 0 := rfl

instance : Add (HSpaceEvans n s) :=
  ⟨fun f g => ⟨f.toDistr + g.toDistr, f.toLp + g.toLp, by
    rw [map_add (fourierEvansDistCLM n) f.toDistr g.toDistr,
      map_add (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s))
        (fourierEvansDistCLM n f.toDistr) (fourierEvansDistCLM n g.toDistr),
      f.smul_toDistr_eq_toLp, g.smul_toDistr_eq_toLp, coe_lp_add]⟩⟩

@[simp] theorem toDistr_add (f g : HSpaceEvans n s) : (f + g).toDistr = f.toDistr + g.toDistr := rfl
@[simp] theorem toLp_add (f g : HSpaceEvans n s) : (f + g).toLp = f.toLp + g.toLp := rfl

instance : Neg (HSpaceEvans n s) :=
  ⟨fun f => ⟨-f.toDistr, -f.toLp, by
    rw [map_neg (fourierEvansDistCLM n) f.toDistr,
      map_neg (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s))
        (fourierEvansDistCLM n f.toDistr),
      f.smul_toDistr_eq_toLp, coe_lp_neg]⟩⟩

@[simp] theorem toDistr_neg (f : HSpaceEvans n s) : (-f).toDistr = -f.toDistr := rfl
@[simp] theorem toLp_neg (f : HSpaceEvans n s) : (-f).toLp = -f.toLp := rfl

instance : Sub (HSpaceEvans n s) :=
  ⟨fun f g => ⟨f.toDistr - g.toDistr, f.toLp - g.toLp, by
    rw [map_sub (fourierEvansDistCLM n) f.toDistr g.toDistr,
      map_sub (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s))
        (fourierEvansDistCLM n f.toDistr) (fourierEvansDistCLM n g.toDistr),
      f.smul_toDistr_eq_toLp, g.smul_toDistr_eq_toLp, coe_lp_sub]⟩⟩

@[simp] theorem toDistr_sub (f g : HSpaceEvans n s) : (f - g).toDistr = f.toDistr - g.toDistr := rfl
@[simp] theorem toLp_sub (f g : HSpaceEvans n s) : (f - g).toLp = f.toLp - g.toLp := rfl

instance : SMul ℂ (HSpaceEvans n s) :=
  ⟨fun c f => ⟨c • f.toDistr, c • f.toLp, by
    rw [map_smul (fourierEvansDistCLM n) c f.toDistr,
      map_smul (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s)) c
        (fourierEvansDistCLM n f.toDistr),
      f.smul_toDistr_eq_toLp, coe_lp_smul]⟩⟩

@[simp] theorem toDistr_smul (c : ℂ) (f : HSpaceEvans n s) : (c • f).toDistr = c • f.toDistr := rfl
@[simp] theorem toLp_smul (c : ℂ) (f : HSpaceEvans n s) : (c • f).toLp = c • f.toLp := rfl

instance : SMul ℕ (HSpaceEvans n s) :=
  ⟨fun k f => ⟨k • f.toDistr, k • f.toLp, by
    rw [map_nsmul (fourierEvansDistCLM n) k f.toDistr,
      map_nsmul (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s)) k
        (fourierEvansDistCLM n f.toDistr),
      f.smul_toDistr_eq_toLp, coe_lp_nsmul]⟩⟩

instance : SMul ℤ (HSpaceEvans n s) :=
  ⟨fun k f => ⟨k • f.toDistr, k • f.toLp, by
    rw [map_zsmul (fourierEvansDistCLM n) k f.toDistr,
      map_zsmul (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s)) k
        (fourierEvansDistCLM n f.toDistr),
      f.smul_toDistr_eq_toLp, coe_lp_zsmul]⟩⟩

instance : AddCommGroup (HSpaceEvans n s) :=
  Function.Injective.addCommGroup (fun f : HSpaceEvans n s => f.toLp) injective_toLp rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- 取底层的分布，作为加法同态。 -/
def coeAddMonoidHom : HSpaceEvans n s →+ 𝓢'(fourierEuc n, ℂ) where
  toFun f := f.toDistr
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeAddMonoidHom_injective : Function.Injective (coeAddMonoidHom (n := n) (s := s)) :=
  fun _ _ h => ext h

instance : Module ℂ (HSpaceEvans n s) :=
  coeAddMonoidHom_injective.module ℂ (coeAddMonoidHom (n := n) (s := s)) (fun _ _ => rfl)

/-! ### 3.4 `Φ_s` 作为线性等距同构 -/

/-- `Φ_s : H^s → L²`（`u ↦ w_s û`）作为线性映射。 -/
def toLpₗ : HSpaceEvans n s →ₗ[ℂ] HkL2 n where
  toFun f := f.toLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 每个 `L²` 函数定义 `H^s` 元素：`f ↦ 𝓕ₑ⁻¹(w_{-s}f)`。

这正是 LaTeX 第 775 行的 `u := 𝓕⁻¹(w_{-s}g)`。 -/
noncomputable def ofLp (s : ℝ) (f : HkL2 n) : HSpaceEvans n s where
  toDistr := fourierEvansDistInvCLM n
    (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) (-s)) (f : 𝓢'(fourierEuc n, ℂ)))
  toLp := f
  smul_toDistr_eq_toLp := by
    rw [fourierEvansDistCLM_fourierEvansDistInvCLM, smulLeftCLM_besselWC_smul_neg]

@[simp] theorem toLp_ofLp (s : ℝ) (f : HkL2 n) : (ofLp s f).toLp = f := rfl

@[simp] theorem ofLp_toLp (s : ℝ) (f : HSpaceEvans n s) : ofLp s f.toLp = f :=
  injective_toLp rfl

instance : NormedAddCommGroup (HSpaceEvans n s) :=
  NormedAddCommGroup.induced (HSpaceEvans n s) (HkL2 n) (toLpₗ (n := n) (s := s)) injective_toLp

@[simp] theorem norm_toLp_eq (f : HSpaceEvans n s) : ‖f.toLp‖ = ‖f‖ := rfl

instance : NormedSpace ℂ (HSpaceEvans n s) where
  norm_smul_le c f := norm_smul_le c f.toLp

/-- **`Φ_s : H^s ≃ₗᵢ[ℂ] L²`**（`definition:ch05-Hs` 的 `Φ_s u = w_s û`）。 -/
noncomputable def toLpₗᵢ : HSpaceEvans n s ≃ₗᵢ[ℂ] HkL2 n where
  __ := toLpₗ (n := n) (s := s)
  invFun := ofLp s
  left_inv _ := injective_toLp rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[simp] theorem toLpₗᵢ_apply (f : HSpaceEvans n s) : toLpₗᵢ f = f.toLp := rfl

/-- **`theorem:ch05-Hs基本性质`(iii)：`H^s` 完备**（由 `Φ_s` 等距搬自 `L²` 的完备性）。 -/
instance : CompleteSpace (HSpaceEvans n s) :=
  (toLpₗᵢ (n := n) (s := s)).toIsometryEquiv.completeSpace

/-- **`theorem:ch05-Hs基本性质`(iii)：内积公式**（由范数公式经极化恒等式得到）。 -/
instance : InnerProductSpace ℂ (HSpaceEvans n s) where
  inner f g := inner ℂ f.toLp g.toLp
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner f.toLp
  conj_inner_symm f g := by simp
  add_left f g h := by simp [inner_add_left]
  smul_left f g c := by simp [inner_smul_left]

/-- **内积公式**的展开形式：`⟨u,v⟩_{H^s} = ⟨w_s û, w_s v̂⟩_{L²}`。 -/
theorem inner_eq (u v : HSpaceEvans n s) : inner ℂ u v = inner ℂ u.toLp v.toLp := rfl

/-- `HSpaceEvans` 的范数就是 `eq:ch05-Hs-范数` 的 `‖u‖_{H^s} = ‖w_s û‖_{L²}`。 -/
theorem norm_eq_hsNormEvans (f : HSpaceEvans n s) :
    ‖f‖ = hsNormEvans s f.toDistr ⟨f.toLp, f.smul_toDistr_eq_toLp⟩ := by
  have h : hsLpEvans s f.toDistr ⟨f.toLp, f.smul_toDistr_eq_toLp⟩ = f.toLp :=
    hsLpEvans_eq_of_spec ⟨f.toLp, f.smul_toDistr_eq_toLp⟩ f.smul_toDistr_eq_toLp
  show ‖f.toLp‖ = ‖hsLpEvans s f.toDistr ⟨f.toLp, f.smul_toDistr_eq_toLp⟩‖
  rw [h]

/-- Schwartz 函数（从而 `C_c^∞`）属于每个 `H^s`，作为打包元素。

对应 `theorem:ch05-Hs稠密` 第一步 `C_c^∞ ⊆ H^s`。 -/
noncomputable def ofSchwartz (s : ℝ) (φ : 𝓢(fourierEuc n, ℂ)) : HSpaceEvans n s :=
  ⟨(φ : 𝓢'(fourierEuc n, ℂ)),
    hsLpEvans s (φ : 𝓢'(fourierEuc n, ℂ)) (schwartz_memHsEvans s φ),
    hsLpEvans_spec s _ (schwartz_memHsEvans s φ)⟩

@[simp] theorem toDistr_ofSchwartz (s : ℝ) (φ : 𝓢(fourierEuc n, ℂ)) :
    (ofSchwartz s φ).toDistr = (φ : 𝓢'(fourierEuc n, ℂ)) := rfl

/-! ## 4. `theorem:ch05-Hs基本性质`(iii)：`Φ_s` 满射与等距同构

LaTeX 第 775–776 行：「任取 `g∈L²` …… `u := 𝓕⁻¹(w_{-s}g) ∈ 𝓢'`，且 `w_s û = g ∈ L²`，
即 `u ∈ H^s` 且 `Φ_s u = g`。这说明 `Φ_s` 是满射；又 `Φ_s` 保持范数，故为等距同构。」 -/

/-- **`Φ_s` 满射（分布层面）**：每个 `g ∈ L²` 都是某个 `u ∈ H^s` 的 `w_s û`。 -/
theorem hsLpEvans_surjective (s : ℝ) (g : HkL2 n) :
    ∃ (f : 𝓢'(fourierEuc n, ℂ)) (hf : MemHsEvans s f), hsLpEvans s f hf = g := by
  set f := fourierEvansDistInvCLM n
    (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) (-s)) (g : 𝓢'(fourierEuc n, ℂ)))
    with hf_def
  have hspec : TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) s)
      (fourierEvansDistCLM n f) = (g : 𝓢'(fourierEuc n, ℂ)) := by
    rw [hf_def, fourierEvansDistCLM_fourierEvansDistInvCLM, smulLeftCLM_besselWC_smul_neg]
  exact ⟨f, ⟨g, hspec⟩, hsLpEvans_eq_of_spec ⟨g, hspec⟩ hspec⟩

/-- **`Φ_s` 满射（打包层面）**。 -/
theorem toLp_surjective : Function.Surjective (fun f : HSpaceEvans n s => f.toLp) :=
  fun g => ⟨ofLp s g, rfl⟩

/-- **`theorem:ch05-Hs基本性质`(iii)（等距同构部分）**：存在线性等距同构
`Φ : H^s ≃ₗᵢ[ℂ] L²`，且 `Φ u = w_s û`。 -/
theorem memHsEvans_isometric_isomorphism (s : ℝ) :
    ∃ Φ : HSpaceEvans n s ≃ₗᵢ[ℂ] HkL2 n, ∀ u : HSpaceEvans n s, Φ u = u.toLp :=
  ⟨toLpₗᵢ, fun _ => rfl⟩

/-! ## 5. `theorem:ch05-Hs稠密`

LaTeX 第 780–800 行：`Step 1` 是 `C_c^∞ ⊆ H^s`（`schwartz_memHsEvans` / `ofSchwartz`）；
`Step 2`、`Step 3` 分别是 `s ≥ 0` 的磨光截断与 `s < 0` 的对偶论证。
Lean 侧改用等距同构 `toLpₗᵢ` 搬运 `L²` 中 Schwartz 的稠密性（`SchwartzMap.denseRange_toLpCLM`），
与 `Fourier/HsHilbert.lean` 的 `schwartz_dense_memHs` 对 mathlib 空间的处理一致。 -/

/-- **`theorem:ch05-Hs稠密`**：Schwartz 函数（从而 `C_c^∞`）在 `H^s(ℝⁿ)` 中稠密。

对每个 `u : H^s` 与 `ε > 0`，存在 Schwartz 函数 `φ` 与 `v : H^s`，使 `v` 的底层分布就是
`φ`（即 `v` 是 `φ` 在 `H^s` 中的类），且 `‖u - v‖_{H^s} < ε`。 -/
theorem schwartz_dense_HSpaceEvans (s : ℝ) (u : HSpaceEvans n s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : 𝓢(fourierEuc n, ℂ)) (v : HSpaceEvans n s),
      v.toDistr = (φ : 𝓢'(fourierEuc n, ℂ)) ∧ ‖u - v‖ < ε := by
  classical
  obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) (μ := volume)
      (E := fourierEuc n) ENNReal.ofNat_ne_top) u.toLp ε hε
  refine ⟨fourierEvansInvCLM n (SchwartzMap.smulLeftCLM ℂ (besselWC (n := n) (-s)) ψ),
    ofLp s (ψ : HkL2 n), ?_, ?_⟩
  · show (ofLp s (ψ : HkL2 n)).toDistr
      = (fourierEvansInvCLM n (SchwartzMap.smulLeftCLM ℂ (besselWC (n := n) (-s)) ψ)
          : 𝓢'(fourierEuc n, ℂ))
    rw [show (ofLp s (ψ : HkL2 n)).toDistr = fourierEvansDistInvCLM n
        (TemperedDistribution.smulLeftCLM ℂ (besselWC (n := n) (-s))
          ((ψ : HkL2 n) : 𝓢'(fourierEuc n, ℂ))) from rfl]
    rw [show ((ψ : HkL2 n) : 𝓢'(fourierEuc n, ℂ)) = (ψ : 𝓢'(fourierEuc n, ℂ)) from by
      rw [Lp.toTemperedDistribution_toLp_eq]]
    rw [smulLeftCLM_schwartz, fourierEvansDistInvCLM_schwartz]
  · have h1 : ‖u - ofLp s (ψ : HkL2 n)‖ = ‖u.toLp - (ψ : HkL2 n)‖ := rfl
    rw [h1]
    have h2 : dist u.toLp (ψ : HkL2 n) < ε := by simpa [dist_comm] using hψ
    rwa [dist_eq_norm] at h2

end HSpaceEvans

end

end LeanProject.PDE
