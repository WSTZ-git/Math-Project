import MathNote.PDE.Ch05.S08f_FourierHkIff

/-!
# 第 5 章 §8 附加课题（续）：`theorem:ch05-Fourier-L2等距反演`

对应 LaTeX：`Chapter-05/section-08.tex` 第 290–318 行。

笔记的三条：
(i) `𝓕u, 𝓕⁻u ∈ L²`，且 `‖𝓕u‖_{L²} = ‖u‖_{L²} = ‖𝓕⁻u‖_{L²}`，`∫ 𝓕u \overline{𝓕v} = ∫ u\overline{v}`；
(ii) `𝓕⁻𝓕u = u`、`𝓕𝓕⁻u = u`；
(iii) 求导交换 `\widehat{D^αu} = (iy)^α\widehat u`（`L²` 版即
`FourierEvansHkL2.fourierEvansLp_lpIterDeriv`，本文件不重复）。

本文件把 Evans 归一化的 `𝓕ₑ` 打包成 `Lp ℂ 2 volume` 上的**等距线性等价**
`fourierEvansIso`。做法：`𝓕ₑ = (2π)^{-n/2}·(𝓕 之后再作频率伸缩 c : ξ ↦ (2π)^{-1}ξ)`，
其中伸缩部分（乘上 `(2π)^{-n/2}` 后）本身是等距等价 `evansScaleEquiv`；
于是 `fourierEvansIso = 𝓕.trans evansScaleEquiv`，(i)(ii) 全部由 `≃ₗᵢ` 的性质得到。

`(2π)^{-n/2}` 与伸缩的 `(2π)^{n/2}` 因子恰好相消，这正是 Evans 归一化下
`𝓕ₑ` 保持 `L²` 范数（无 `2π` 因子）的原因。
-/

set_option maxHeartbeats 8000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 频率侧伸缩 `V ↦ V ∘ (c • ·)` -/

theorem two_pi_pos (n : ℕ) : (0 : ℝ) < 2 * Real.pi := by positivity

/-- `V ∘ (c • ·)` 属于 `L²`（`c ≠ 0`）。由伸缩公式
`∫‖V(c•y)‖²dy = |c^n|^{-1}∫‖V‖²` 得到。 -/
theorem memLp_lpScale (c : ℝ) (hc : c ≠ 0) (V : HkL2 n) :
    MemLp (fun y : fourierEuc n => (⇑V) (c • y)) 2 volume := by
  have hae : AEStronglyMeasurable (fun y : fourierEuc n => (⇑V) (c • y)) volume :=
    (Lp.aestronglyMeasurable V).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume hc)
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (p := 2) (by norm_num) (by norm_num) hae]
  have h := lintegral_comp_smul (n := n) hc (fun ξ : fourierEuc n => ‖(⇑V) ξ‖ₑ ^ (2 : ℝ))
    ((Lp.aestronglyMeasurable V).eNorm.pow aemeasurable_const)
  rw [show ENNReal.toReal 2 = (2 : ℝ) from by norm_num]
  rw [h, lintegral_eNorm_rpow_two_eq_ofReal_norm_sq]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **频率侧伸缩**：`lpScale c V = V ∘ (c • ·)`（`L²` 类层面）。 -/
noncomputable def lpScale (c : ℝ) (hc : c ≠ 0) (V : HkL2 n) : HkL2 n :=
  MemLp.toLp (fun y : fourierEuc n => (⇑V) (c • y)) (memLp_lpScale c hc V)

theorem lpScale_coeFn (c : ℝ) (hc : c ≠ 0) (V : HkL2 n) :
    ⇑(lpScale c hc V) =ᵐ[volume] fun y : fourierEuc n => (⇑V) (c • y) :=
  MemLp.coeFn_toLp _

@[simp] theorem lpScale_one (V : HkL2 n) : lpScale 1 one_ne_zero V = V := by
  refine Lp.ext ?_
  filter_upwards [lpScale_coeFn 1 one_ne_zero V] with y hy
  rw [hy, one_smul]

theorem lpScale_add (c : ℝ) (hc : c ≠ 0) (V W : HkL2 n) :
    lpScale c hc (V + W) = lpScale c hc V + lpScale c hc W := by
  refine Lp.ext ?_
  have hq := (Measure.quasiMeasurePreserving_smul volume hc).ae (Lp.coeFn_add V W)
  filter_upwards [lpScale_coeFn c hc (V + W), Lp.coeFn_add (lpScale c hc V) (lpScale c hc W),
    lpScale_coeFn c hc V, lpScale_coeFn c hc W, hq] with y h1 h2 h3 h4 h5
  rw [h1, h2, h5]
  simp only [Pi.add_apply, h3, h4]

theorem lpScale_smul (c : ℝ) (hc : c ≠ 0) (a : ℂ) (V : HkL2 n) :
    lpScale c hc (a • V) = a • lpScale c hc V := by
  refine Lp.ext ?_
  have hq := (Measure.quasiMeasurePreserving_smul volume hc).ae (Lp.coeFn_smul a V)
  filter_upwards [lpScale_coeFn c hc (a • V), Lp.coeFn_smul a (lpScale c hc V),
    lpScale_coeFn c hc V, hq] with y h1 h2 h3 h4
  rw [h1, h2, h4]
  simp only [Pi.smul_apply, h3]

theorem lpScale_comp (c d : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) (V : HkL2 n) :
    lpScale c hc (lpScale d hd V) = lpScale (c * d) (mul_ne_zero hc hd) V := by
  refine Lp.ext ?_
  have hq := (Measure.quasiMeasurePreserving_smul volume hc).ae (lpScale_coeFn d hd V)
  filter_upwards [lpScale_coeFn c hc (lpScale d hd V), hq,
    lpScale_coeFn (c * d) (mul_ne_zero hc hd) V] with y h1 h2 h3
  rw [h1, h2, h3, smul_smul, mul_comm]

/-- 伸缩的范数：`‖V(c•·)‖ = |c^n|^{-1/2}‖V‖`（平方形式）。 -/
theorem norm_lpScale_sq (c : ℝ) (hc : c ≠ 0) (V : HkL2 n) :
    ‖lpScale c hc V‖ ^ 2 = |(c ^ n)⁻¹| * ‖V‖ ^ 2 := by
  have h1 : ‖lpScale c hc V‖ ^ 2
      = (∫⁻ y, ‖(⇑(lpScale c hc V)) y‖ₑ ^ (2 : ℝ) ∂volume).toReal :=
    lp_norm_sq_eq_lintegral _
  have h2 : ∫⁻ y, ‖(⇑(lpScale c hc V)) y‖ₑ ^ (2 : ℝ) ∂volume
      = ∫⁻ y, ‖(⇑V) (c • y)‖ₑ ^ (2 : ℝ) ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [lpScale_coeFn c hc V] with y hy
    rw [hy]
  have h3 : ∫⁻ y, ‖(⇑V) (c • y)‖ₑ ^ (2 : ℝ) ∂volume
      = ENNReal.ofReal |(c ^ n)⁻¹| * ENNReal.ofReal (‖V‖ ^ 2) := by
    rw [lintegral_comp_smul (n := n) hc (fun ξ : fourierEuc n => ‖(⇑V) ξ‖ₑ ^ (2 : ℝ))
      ((Lp.aestronglyMeasurable V).eNorm.pow aemeasurable_const),
      lintegral_eNorm_rpow_two_eq_ofReal_norm_sq]
  rw [h1, h2, h3, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (by positivity)]

theorem norm_lpScale_two_pi_inv (V : HkL2 n) :
    ‖lpScale ((2 * Real.pi)⁻¹) (inv_ne_zero (two_pi_pos n).ne') V‖
      = Real.sqrt ((2 * Real.pi) ^ n) * ‖V‖ := by
  have h := norm_lpScale_sq ((2 * Real.pi)⁻¹) (inv_ne_zero (two_pi_pos n).ne') V
  have hcoef : |(((2 * Real.pi)⁻¹) ^ n)⁻¹| = (2 * Real.pi) ^ n := by
    rw [abs_of_pos (by positivity), inv_pow, inv_inv]
  rw [hcoef] at h
  have h2 : ‖lpScale ((2 * Real.pi)⁻¹) (inv_ne_zero (two_pi_pos n).ne') V‖
      = Real.sqrt ((2 * Real.pi) ^ n * ‖V‖ ^ 2) := by
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

/-! ## 伸缩乘常数：`C • lpScale (2π)⁻¹` 是等距等价 -/

theorem evansConst_mul_sqrt_two_pi_pow (n : ℕ) :
    evansConst n * Real.sqrt ((2 * Real.pi) ^ n) = 1 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := two_pi_pos n
  have hsq : Real.sqrt ((2 * Real.pi) ^ n) = (2 * Real.pi) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_mul hpi.le]
    congr 1
    ring
  rw [hsq, evansConst, ← Real.rpow_add hpi]
  have h0 : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
  rw [h0, Real.rpow_zero]

/-- **`C • lpScale (2π)⁻¹` 是 `L²` 上的等距等价**。

范数：`‖C·V((2π)⁻¹•·)‖ = C·√((2π)^n)·‖V‖ = ‖V‖`；
逆：`C⁻¹ • lpScale (2π)`。 -/
noncomputable def evansScaleEquiv : HkL2 n ≃ₗᵢ[ℂ] HkL2 n where
  toFun V := ((evansConst n : ℝ) : ℂ) • lpScale ((2 * Real.pi)⁻¹)
    (inv_ne_zero (two_pi_pos n).ne') V
  invFun V := (((evansConst n)⁻¹ : ℝ) : ℂ) • lpScale (2 * Real.pi) (two_pi_pos n).ne' V
  left_inv V := by
    dsimp only []
    have ha : (2 * Real.pi) * ((2 * Real.pi)⁻¹) = 1 :=
      mul_inv_cancel₀ (two_pi_pos n).ne'
    rw [lpScale_smul, lpScale_comp]
    simp only [ha, lpScale_one]
    rw [smul_smul]
    have hc : (((evansConst n)⁻¹ : ℝ) : ℂ) * ((evansConst n : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (evansConst_ne_zero n), Complex.ofReal_one]
    rw [hc, one_smul]
  right_inv V := by
    dsimp only []
    have ha : ((2 * Real.pi)⁻¹) * (2 * Real.pi) = 1 :=
      inv_mul_cancel₀ (two_pi_pos n).ne'
    rw [lpScale_smul, lpScale_comp]
    simp only [ha, lpScale_one]
    rw [smul_smul]
    have hc : ((evansConst n : ℝ) : ℂ) * (((evansConst n)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (evansConst_ne_zero n), Complex.ofReal_one]
    rw [hc, one_smul]
  map_add' V W := by
    rw [lpScale_add, smul_add]
  map_smul' a V := by
    rw [lpScale_smul, RingHom.id_apply, smul_comm]
  norm_map' V := by
    change ‖((evansConst n : ℝ) : ℂ) • lpScale ((2 * Real.pi)⁻¹)
      (inv_ne_zero (two_pi_pos n).ne') V‖ = ‖V‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (evansConst_pos n), norm_lpScale_two_pi_inv, ← mul_assoc,
      evansConst_mul_sqrt_two_pi_pow, one_mul]

/-! ## `𝓕ₑ` 作为等距等价 -/

/-- **`𝓕ₑ = C • (𝓕 之后作频率伸缩)**（`L²` 层面）。 -/
theorem fourierEvans_eq_scale (U : HkL2 n) :
    evansScaleEquiv (𝓕 U)
      = ((evansConst n : ℝ) : ℂ) • lpScale ((2 * Real.pi)⁻¹)
          (inv_ne_zero (two_pi_pos n).ne') (𝓕 U) := rfl

/-- `𝓕ₑ` 与 `C • lpScale (2π)⁻¹ ∘ 𝓕` 在函数层面几乎处处相等。 -/
theorem coeFn_fourierEvans_eq_scale (U : HkL2 n) :
    ⇑(evansScaleEquiv (𝓕 U)) =ᵐ[volume] fourierEvansLp U := by
  filter_upwards [lpScale_coeFn ((2 * Real.pi)⁻¹) (inv_ne_zero (two_pi_pos n).ne')
    (𝓕 U), Lp.coeFn_smul ((evansConst n : ℝ) : ℂ)
    (lpScale ((2 * Real.pi)⁻¹) (inv_ne_zero (two_pi_pos n).ne') (𝓕 U))]
    with y h1 h2
  rw [fourierEvans_eq_scale, h2, Pi.smul_apply, h1, fourierEvansLp_apply]
  rfl

/-- **`theorem:ch05-Fourier-L2等距反演`（把 `𝓕ₑ` 打包成等距线性等价）**：
`fourierEvansIso : L²(ℝⁿ) ≃ₗᵢ[ℂ] L²(ℝⁿ)`，`⇑fourierEvansIso U =ᵐ 𝓕ₑU`。 -/
noncomputable def fourierEvansIso : HkL2 n ≃ₗᵢ[ℂ] HkL2 n :=
  (Lp.fourierTransformₗᵢ (fourierEuc n) ℂ).trans evansScaleEquiv

theorem fourierEvansIso_coeFn (U : HkL2 n) :
    ⇑(fourierEvansIso U) =ᵐ[volume] fourierEvansLp U :=
  coeFn_fourierEvans_eq_scale U

/-! ## (i)(ii)：等距、内积、反演 -/

theorem memLp_fourierEvansLp (U : HkL2 n) : MemLp (fourierEvansLp U) 2 volume :=
  (Lp.memLp (fourierEvansIso U)).ae_eq (fourierEvansIso_coeFn U)

/-- **(i) `L²` 上的 Plancherel 等距**：`‖𝓕ₑu‖_{L²} = ‖u‖_{L²}`。 -/
theorem norm_fourierEvansIso (U : HkL2 n) : ‖fourierEvansIso U‖ = ‖U‖ :=
  fourierEvansIso.norm_map U

/-- **(i) 内积等式**：`⟪𝓕ₑu, 𝓕ₑv⟫ = ⟪u, v⟫`。 -/
theorem inner_fourierEvansIso (U V : HkL2 n) :
    inner ℂ (fourierEvansIso U) (fourierEvansIso V) = inner ℂ U V :=
  fourierEvansIso.inner_map_map U V

/-- **(ii) `𝓕ₑ⁻¹𝓕ₑ = id`**（在 `L²` 类层面）。 -/
theorem fourierEvansIso_symm_apply_apply (U : HkL2 n) :
    fourierEvansIso.symm (fourierEvansIso U) = U :=
  fourierEvansIso.symm_apply_apply U

/-- **(ii) `𝓕ₑ𝓕ₑ⁻¹ = id`**（在 `L²` 类层面）。 -/
theorem fourierEvansIso_apply_symm_apply (U : HkL2 n) :
    fourierEvansIso (fourierEvansIso.symm U) = U :=
  fourierEvansIso.apply_symm_apply U

end

end LeanProject.PDE
