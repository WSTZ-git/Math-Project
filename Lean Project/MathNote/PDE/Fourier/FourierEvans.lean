import MathNote.PDE.Fourier.FourierHkBoxNorm

/-!
# Evans 归一化的 Fourier 变换

本文件定义与 LaTeX 笔记 `eq:ch05-Fourier-约定` 完全一致的 Fourier 变换（Evans 归一化）

`𝓕u(y) = (2π)^{-n/2}∫e^{-ix·y}u(x)dx`，

在 Lean 里用 mathlib 的 `𝓕`（约定 `𝓕u(ξ)=∫e^{-2πiξ·x}u(x)dx`）**复合**实现：

`fourierEvans u y = (2π)^{-n/2} · 𝓕u(y/(2π))`。

这样 `\widehat{D^αu} = (iy)^α \widehat u`，不再出现 `2π` 因子；
`H^k` 刻画的常数即笔记里的 `C_{n,k}`（见 `FourierEvansHk.lean`）。

## 主要内容

* `evansConst`：常数 `(2π)^{-n/2}`；
* `fourierEvans`：函数层面的 Evans 变换；
* `fourierEvansLp`：`L²` 类上的 Evans 变换（对 `L²` 元素做 mathlib 的 `𝓕` 再伸缩）；
* `fourierEvansInv`：Evans 逆变换 `(2π)^{-n/2}𝓕⁻g(x/(2π))`；
* `lintegral_comp_smul`：Lebesgue 测度在 `x ↦ a • x` 下的伸缩公式；
* `lintegral_eNorm_sq_fourierEvansLp`：`L²` 上 Evans 变换的 Plancherel 等式
  `∫‖𝓕ₑU‖² = ‖U‖²`（无 `2π` 因子）；
* `fourierEvansLp_toLp_ae_eq`：`L²` 版与函数版在 Schwartz 函数上几乎处处一致。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ### 定义 -/

/-- Evans 归一化常数 `(2π)^{-n/2}`。 -/
noncomputable def evansConst (n : ℕ) : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2)

theorem evansConst_pos (n : ℕ) : 0 < evansConst n :=
  Real.rpow_pos_of_pos (by positivity) _

theorem evansConst_ne_zero (n : ℕ) : evansConst n ≠ 0 := (evansConst_pos n).ne'

/-- **Evans 归一化的 Fourier 变换**
`fourierEvans u y = (2π)^{-n/2} · 𝓕u(y/(2π))`。 -/
noncomputable def fourierEvans (u : fourierEuc n → ℂ) (y : fourierEuc n) : ℂ :=
  (evansConst n : ℂ) * ∫ x : fourierEuc n,
    Real.fourierChar (-(inner ℝ x ((2 * Real.pi)⁻¹ • y))) • u x

/-- **`L²` 类上的 Evans 变换**：先取 mathlib 的 `L²` Fourier 变换，再伸缩，
`fourierEvansLp U y = (2π)^{-n/2} · ⇑(𝓕U)(y/(2π))`。 -/
noncomputable def fourierEvansLp
    (U : Lp ℂ 2 (volume : Measure (fourierEuc n))) (y : fourierEuc n) : ℂ :=
  (evansConst n : ℂ) *
    ⇑(𝓕 U : Lp ℂ 2 (volume : Measure (fourierEuc n))) ((2 * Real.pi)⁻¹ • y)

/-- **Evans 逆变换** `fourierEvansInv g x = (2π)^{-n/2} · 𝓕⁻g(x/(2π))`。 -/
noncomputable def fourierEvansInv (g : fourierEuc n → ℂ) (x : fourierEuc n) : ℂ :=
  (evansConst n : ℂ) * 𝓕⁻ g ((2 * Real.pi)⁻¹ • x)

/-- ourierEvans 与 mathlib 的 𝓕 的复合写法一致（定义上）。 -/
theorem fourierEvans_eq_fourier (u : fourierEuc n → ℂ) (y : fourierEuc n) :
    fourierEvans u y = (evansConst n : ℂ) * 𝓕 u ((2 * Real.pi)⁻¹ • y) := rfl

@[simp] theorem fourierEvans_apply (u : fourierEuc n → ℂ) (y : fourierEuc n) :
    fourierEvans u y = (evansConst n : ℂ) * 𝓕 u ((2 * Real.pi)⁻¹ • y) := rfl

@[simp] theorem fourierEvansLp_apply
    (U : Lp ℂ 2 (volume : Measure (fourierEuc n))) (y : fourierEuc n) :
    fourierEvansLp U y = (evansConst n : ℂ) *
      ⇑(𝓕 U : Lp ℂ 2 (volume : Measure (fourierEuc n))) ((2 * Real.pi)⁻¹ • y) := rfl

theorem fourierEvansInv_apply (g : fourierEuc n → ℂ) (x : fourierEuc n) :
    fourierEvansInv g x = (evansConst n : ℂ) * 𝓕⁻ g ((2 * Real.pi)⁻¹ • x) := rfl

/-! ### 测度在伸缩下的变换 -/

/-- **Lebesgue 测度的伸缩公式**：
`∫⁻ y, φ (a • y) dy = |(a^n)⁻¹| · ∫⁻ y, φ y dy`（`a ≠ 0`）。 -/
theorem lintegral_comp_smul {a : ℝ} (ha : a ≠ 0) (φ : fourierEuc n → ℝ≥0∞)
    (hφ : AEMeasurable φ volume) :
    ∫⁻ y, φ (a • y) ∂volume
      = ENNReal.ofReal |(a ^ n)⁻¹| * ∫⁻ y, φ y ∂volume := by
  have hfr : Module.finrank ℝ (fourierEuc n) = n := by simp [fourierEuc]
  have hmap : Measure.map (fun y : fourierEuc n => a • y) volume
      = ENNReal.ofReal |(a ^ n)⁻¹| • volume := by
    simpa [hfr] using
      (Measure.map_addHaar_smul (volume : Measure (fourierEuc n)) ha)
  have hane : a ^ n ≠ 0 := pow_ne_zero n ha
  have hc0 : ENNReal.ofReal |(a ^ n)⁻¹| ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    exact abs_pos.mpr (inv_ne_zero hane)
  have hφ' : AEMeasurable φ (Measure.map (fun y : fourierEuc n => a • y) volume) := by
    rw [hmap]
    exact (aemeasurable_smul_measure_iff hc0).mpr hφ
  calc ∫⁻ y, φ (a • y) ∂volume
      = ∫⁻ y, φ y ∂(Measure.map (fun y : fourierEuc n => a • y) volume) :=
        (lintegral_map' hφ' (measurable_const_smul a).aemeasurable).symm
    _ = ∫⁻ y, φ y ∂(ENNReal.ofReal |(a ^ n)⁻¹| • volume) := by rw [hmap]
    _ = ENNReal.ofReal |(a ^ n)⁻¹| * ∫⁻ y, φ y ∂volume := lintegral_smul_measure _ _

/-! ### 常数与 `eNorm` 的乘法公式 -/

theorem eNorm_eq_ofReal_norm (z : ℂ) : (‖z‖ₑ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)]
  rfl

theorem eNorm_const_mul_ofReal (c : ℝ) (hc : 0 ≤ c) (z : ℂ) :
    ‖(c : ℂ) * z‖ₑ = ENNReal.ofReal c * ‖z‖ₑ := by
  rw [eNorm_eq_ofReal_norm]
  rw [show ‖(c : ℂ) * z‖ = c * ‖z‖ from by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]]
  rw [ENNReal.ofReal_mul hc, eNorm_eq_ofReal_norm]

/-- `‖z‖ₑ^(2:ℝ) = ofReal (‖z‖^2)`。 -/
theorem eNorm_rpow_two_eq_ofReal_norm_sq' (z : ℂ) :
    ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [show ‖z‖ₑ ^ (2:ℝ) = ‖z‖ₑ ^ (2:ℕ) from by simp]
  rw [eNorm_eq_ofReal_norm, ENNReal.ofReal_pow (norm_nonneg z)]

/-- `‖(c:ℂ)·z‖ₑ^(2:ℝ) = ofReal(c²)·‖z‖ₑ^(2:ℝ)`。 -/
theorem eNorm_const_mul_rpow_two (c : ℝ) (hc : 0 ≤ c) (z : ℂ) :
    ‖(c : ℂ) * z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (c ^ 2) * ‖z‖ₑ ^ (2 : ℝ) := by
  rw [show ‖(c : ℂ) * z‖ₑ ^ (2:ℝ) = ‖(c : ℂ) * z‖ₑ ^ (2:ℕ) from by simp,
      show ‖z‖ₑ ^ (2:ℝ) = ‖z‖ₑ ^ (2:ℕ) from by simp]
  rw [eNorm_const_mul_ofReal c hc, mul_pow, ← ENNReal.ofReal_pow hc 2]

/-! ### Plancherel -/

/-- `(2π)^n · (2π)^{-n} = 1`（用于 Plancherel 的伸缩常数）。 -/
theorem two_pi_pow_mul_evansConst_sq (n : ℕ) :
    ((2 * Real.pi) ^ n : ℝ) * ((evansConst n) ^ 2) = 1 := by
  have hsq : ((evansConst n) ^ 2) = ((2 * Real.pi) ^ n)⁻¹ := by
    rw [evansConst, pow_two, ← Real.rpow_add (by positivity)]
    have h1 : -(↑n : ℝ) / 2 + -(↑n : ℝ) / 2 = -(↑n : ℝ) := by ring_nf
    rw [h1, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hsq]
  have hne : ((2 * Real.pi) ^ n : ℝ) ≠ 0 := by positivity
  exact mul_inv_cancel₀ hne

/-- **Plancherel（Evans 归一化，`L²` 层面）**：
`∫‖𝓕ₑU‖² = ‖U‖²`，没有 `2π` 因子。 -/
theorem lintegral_eNorm_sq_fourierEvansLp
    (U : Lp ℂ 2 (volume : Measure (fourierEuc n))) :
    ∫⁻ y, ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ) ∂volume
      = ENNReal.ofReal (‖U‖ ^ 2) := by
  have hc : (0 : ℝ) ≤ evansConst n := (evansConst_pos n).le
  have hpt : ∀ y : fourierEuc n,
      ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
        = ENNReal.ofReal ((evansConst n) ^ 2) *
            ‖⇑(𝓕 U : Lp ℂ 2 (volume : Measure (fourierEuc n))) ((2 * Real.pi)⁻¹ • y)‖ₑ ^ (2 : ℝ) := by
    intro y
    rw [fourierEvansLp, eNorm_const_mul_rpow_two _ hc]
  have hmeas : AEMeasurable
      (fun ξ : fourierEuc n =>
        ‖⇑(𝓕 U : Lp ℂ 2 (volume : Measure (fourierEuc n))) ξ‖ₑ ^ (2 : ℝ)) volume :=
    (Lp.aestronglyMeasurable
      (𝓕 U : Lp ℂ 2 (volume : Measure (fourierEuc n)))).eNorm.pow aemeasurable_const
  have hscale := lintegral_comp_smul (n := n)
    (a := (2 * Real.pi)⁻¹) (by positivity : (2 * Real.pi)⁻¹ ≠ 0)
    (fun ξ : fourierEuc n =>
      ‖⇑(𝓕 U : Lp ℂ 2 (volume : Measure (fourierEuc n))) ξ‖ₑ ^ (2 : ℝ)) hmeas
  have hpin : |(((2 * Real.pi)⁻¹) ^ n)⁻¹| = (2 * Real.pi) ^ n := by
    rw [abs_of_pos]
    · rw [inv_pow, inv_inv]
    · positivity
  have hof : ENNReal.ofReal ((2 * Real.pi) ^ n : ℝ) *
      ENNReal.ofReal ((evansConst n) ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), two_pi_pow_mul_evansConst_sq n,
      ENNReal.ofReal_one]
  calc ∫⁻ y, ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ) ∂volume
      = ∫⁻ y, ENNReal.ofReal ((evansConst n) ^ 2) *
          ‖⇑(𝓕 U : Lp ℂ 2 (volume : Measure (fourierEuc n))) ((2 * Real.pi)⁻¹ • y)‖ₑ ^
            (2 : ℝ) ∂volume :=
        lintegral_congr fun y => hpt y
    _ = ENNReal.ofReal ((evansConst n) ^ 2) *
          ∫⁻ y, ‖⇑(𝓕 U : Lp ℂ 2 (volume : Measure (fourierEuc n))) ((2 * Real.pi)⁻¹ • y)‖ₑ ^
            (2 : ℝ) ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((evansConst n) ^ 2) *
          (ENNReal.ofReal ((2 * Real.pi) ^ n) *
            ∫⁻ ξ, ‖⇑(𝓕 U : Lp ℂ 2 (volume : Measure (fourierEuc n))) ξ‖ₑ ^ (2 : ℝ) ∂volume) := by
        rw [hscale, hpin]
    _ = (ENNReal.ofReal ((2 * Real.pi) ^ n) *
          ENNReal.ofReal ((evansConst n) ^ 2)) *
          ∫⁻ ξ, ‖⇑(𝓕 U : Lp ℂ 2 (volume : Measure (fourierEuc n))) ξ‖ₑ ^ (2 : ℝ) ∂volume := by
        ring
    _ = ∫⁻ ξ, ‖⇑(𝓕 U : Lp ℂ 2 (volume : Measure (fourierEuc n))) ξ‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [hof, one_mul]
    _ = ENNReal.ofReal (‖(𝓕 U : Lp ℂ 2 (volume : Measure (fourierEuc n)))‖ ^ 2) := by
        rw [lintegral_eNorm_rpow_two_eq_ofReal_norm_sq
          (𝓕 U : Lp ℂ 2 (volume : Measure (fourierEuc n)))]
    _ = ENNReal.ofReal (‖U‖ ^ 2) := by rw [Lp.norm_fourier_eq]

/-- **函数版与 `L²` 版的一致性**：对 Schwartz 函数 `f`，`fourierEvans ⇑f` 与
`fourierEvansLp (f.toLp 2)` 几乎处处相等。 -/
theorem fourierEvansLp_toLp_ae_eq (f : 𝓢(fourierEuc n, ℂ)) :
    fourierEvansLp (f.toLp 2) =ᵐ[volume] fourierEvans (⇑f) := by
  have hmain : ⇑(𝓕 (f.toLp 2) : Lp ℂ 2 (volume : Measure (fourierEuc n)))
      =ᵐ[volume] 𝓕 (⇑f) := by
    have h1 : ⇑(𝓕 (f.toLp 2) : Lp ℂ 2 (volume : Measure (fourierEuc n)))
        =ᵐ[volume] ⇑((𝓕 f).toLp 2 : Lp ℂ 2 (volume : Measure (fourierEuc n))) := by
      rw [SchwartzMap.toLp_fourier_eq]
    exact h1.trans (((𝓕 f).coeFn_toLp 2 volume).trans
      (Eventually.of_forall fun x => rfl))
  have hq : QuasiMeasurePreserving
      (fun y : fourierEuc n => (2 * Real.pi)⁻¹ • y) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by positivity)
  have hbridge : fourierEvans (⇑f) = fun y : fourierEuc n =>
      (evansConst n : ℂ) * 𝓕 (⇑f) ((2 * Real.pi)⁻¹ • y) := by
    funext y
    rw [fourierEvans_eq_fourier]
  rw [hbridge]
  filter_upwards [hq.ae hmain] with y hy
  rw [fourierEvansLp, hy]

end

end LeanProject.PDE
