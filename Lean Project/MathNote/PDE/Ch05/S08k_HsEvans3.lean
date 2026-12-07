import MathNote.PDE.Ch05.S08j_HsEvans2

/-!
# 第 5 章 §8（续）：`𝓕ₑ` 的自转置性、`H^0 = L²`，以及伸缩换元

对应 LaTeX：`Chapter-05/section-08.tex` 第 637–739 行
（`\subsubsection{实数阶 Sobolev 空间 $H^{s}$}`）。

本文件突破 `H^s` 族的核心瓶颈：**分布级 `𝓕ₑ` 与 `L²` 上的 `fourierEvansIso` 一致**，
即 `fourierEvansDistCLM n ↑G = ↑(fourierEvansIso G)`（`fourierEvansDistCLM_toLp`）。
它等价于 $\mathfrak F_e$ 的自转置性
$\int(\mathfrak F_e\varphi)\,G=\int\varphi\,(\mathfrak F_eG)$（$\varphi\in\mathscr S$，$G\in L^2$）。

内容：

* **(1) 伸缩积分换元**（`integral_dilateSchwartz_mul`）：mathlib 的
  `MeasureTheory.Measure.integral_comp_smul`（对 $R=0$ 与不可积情形同样成立）的直接改写；
* **(2) `𝓕` 与频率伸缩的交换**（`fourier_dilateSchwartz`）：
  `𝓕(S_aψ) = |(a^n)⁻¹| • S_{a⁻¹}(𝓕ψ)`（Schwartz 级，mathlib 归一化）；
* **(3) Schwartz 级自转置**（`integral_fourierEvansCLM_mul`）：
  `∫ (𝓕ₑu)·v = ∫ u·(𝓕ₑv)`，由 (1)(2) 与 mathlib 的
  `SchwartzMap.integral_fourier_mul_eq`（`𝓕` 自伴）拼成，常数逐项相消；
* **(4) 瓶颈**（`fourierEvansDistCLM_toLp`）：把 (3) 从 `𝓢` 提升到 `L²`。
  做法照 mathlib `Lp.fourier_toTemperedDistribution_eq` 的模式：两端都看成
  `L² → 𝓢'` 的连续线性映射，用 Schwartz 在 `L²` 中的稠密性
  （`SchwartzMap.denseRange_toLpCLM`）加 `isClosed_eq` 作归纳；
* **(5) `theorem:ch05-H0` 的集合等式**（`memHsEvans_zero_iff_memLp`）：
  $H^{0}(\mathbb R^{n})=L^{2}(\mathbb R^{n})$（Evans 归一化），用 (4) 与
  `fourierEvansDistCLM` 的单射性（`fourierEvansDistCLM_injective`）双向证明。

**与笔记的对应**：本文件的 (1)(2) 是笔记 `lemma:ch05-FourierEvans-自转置`（`section-08.tex` 第 652–665 行）证明的 Step 2（`eq:ch05-伸缩积分换元`，第 676–679 行）与 Step 3（第 681–688 行）；(3)(4) 是该引理第 (i) 条（Schwartz 级）与第 (ii)(iii) 条（`L²` 级、分布级）的 Lean 内部分条形式。

(2) `memHsEvans_iff_memHs` 在 `S08l_HsEvans4.lean`；(3) 的其余各条与打包空间在 `S08l`–`S08m_HsEvans5.lean`。
-/

set_option maxHeartbeats 4000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology LineDeriv

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 0. 提取常数：`∫ c·f = c·∫ f` -/

/-- `∫ x, c * f x = c * ∫ x, f x`（Bochner 积分对 `ℂ` 的数乘线性，写成乘法形式）。 -/
theorem integral_const_mul_cplx (c : ℂ) (f : fourierEuc n → ℂ) :
    ∫ x : fourierEuc n, c * f x = c * ∫ x : fourierEuc n, f x := by
  simp only [← smul_eq_mul]
  rw [integral_smul]

/-! ## 1. `𝓕(S_aψ) = |(a^n)⁻¹| • S_{a⁻¹}(𝓕ψ)`（Schwartz 级）

LaTeX：`lemma:ch05-FourierEvans-自转置`（`section-08.tex` 第 652–665 行）证明的 Step 3（第 681–688 行）；本文件把它单列为 Lean 内部的伸缩交换引理。

$(\mathfrak F\psi)(y)=\int_{\mathbb R^n}\mathbf e(-\langle x,y\rangle)\psi(x)\,\mathrm dx$，
故
$$
(\mathfrak F(S_a\psi))(y)=\int \mathbf e(-\langle x,y\rangle)\psi(ax)\,\mathrm dx
=\int \Big[\mathbf e(-\langle a^{-1}x',y\rangle)\psi(x')\Big]\,\mathrm dx'
=|a^{-n}|\int\mathbf e(-\langle x',a^{-1}y\rangle)\psi(x')\,\mathrm dx'
=|a^{-n}|\,(\mathfrak FS_{a^{-1}}\psi)(y),
$$
其中换元 $x'=ax$ 用的是 mathlib 的 `MeasureTheory.Measure.integral_comp_smul`
（对 `R = 0` 与不可积情形同样成立，本处直接可用）。 -/

theorem fourier_dilateSchwartz (a : ℝ) (ha : a ≠ 0) (ψ : 𝓢(fourierEuc n, ℂ)) :
    𝓕 (dilateSchwartz a ha ψ)
      = ((|(a ^ n)⁻¹| : ℝ) : ℂ) • dilateSchwartz a⁻¹ (inv_ne_zero ha) (𝓕 ψ) := by
  have hfr : Module.finrank ℝ (fourierEuc n) = n := by simp [fourierEuc]
  ext y
  set F : fourierEuc n → ℂ :=
    fun w => Real.fourierChar (-(inner ℝ w (a⁻¹ • y))) • (ψ : fourierEuc n → ℂ) w with hF
  have hinner : ∀ v : fourierEuc n, inner ℝ (a • v) (a⁻¹ • y) = inner ℝ v y := by
    intro v
    rw [real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hL : ((𝓕 (dilateSchwartz a ha ψ) : 𝓢(fourierEuc n, ℂ)) : fourierEuc n → ℂ) y
      = ∫ v, F (a • v) := by
    simp only [SchwartzMap.fourier_coe, Real.fourier_eq, dilateSchwartz_apply, hF]
    apply integral_congr_ae
    filter_upwards with v
    simp only [hinner v]
  have hcv : ∫ v : fourierEuc n, F (a • v) = (|(a ^ n)⁻¹| : ℝ) • ∫ v : fourierEuc n, F v := by
    rw [MeasureTheory.Measure.integral_comp_smul (μ := volume) F a, hfr]
  have hR : ∫ v : fourierEuc n, F v
      = ((dilateSchwartz a⁻¹ (inv_ne_zero ha) (𝓕 ψ) : 𝓢(fourierEuc n, ℂ)) :
          fourierEuc n → ℂ) y := by
    simp only [dilateSchwartz_apply, SchwartzMap.fourier_coe, Real.fourier_eq]
    rfl
  rw [hL, hcv, hR]
  rw [smul_apply, smul_eq_mul, Complex.real_smul]

/-! ## 2. 伸缩积分换元

LaTeX：`eq:ch05-伸缩积分换元`（`section-08.tex` 第 676–679 行，`lemma:ch05-FourierEvans-自转置` 证明的 Step 2）。对 `φ, ψ ∈ 𝓢`、`a ≠ 0`，
$$
\int_{\mathbb R^n}\psi(ax)\,\varphi(x)\,\mathrm dx
=|a^{-n}|\int_{\mathbb R^n}\psi(x)\,\varphi(a^{-1}x)\,\mathrm dx .
$$
把 `MeasureTheory.Measure.integral_comp_smul` 用在 `F(x) = ψ(x)φ(a⁻¹x)` 上即得。 -/

theorem integral_dilateSchwartz_mul (a : ℝ) (ha : a ≠ 0) (ψ φ : 𝓢(fourierEuc n, ℂ)) :
    ∫ x : fourierEuc n, (dilateSchwartz a ha ψ : fourierEuc n → ℂ) x * (φ : fourierEuc n → ℂ) x
      = ((|(a ^ n)⁻¹| : ℝ) : ℂ) * ∫ x : fourierEuc n, (ψ : fourierEuc n → ℂ) x *
          (dilateSchwartz a⁻¹ (inv_ne_zero ha) φ : fourierEuc n → ℂ) x := by
  have hfr : Module.finrank ℝ (fourierEuc n) = n := by simp [fourierEuc]
  set F : fourierEuc n → ℂ := fun w => (ψ : fourierEuc n → ℂ) w * (φ : fourierEuc n → ℂ) (a⁻¹ • w)
    with hF
  have key : ∫ x : fourierEuc n, (dilateSchwartz a ha ψ : fourierEuc n → ℂ) x *
        (φ : fourierEuc n → ℂ) x = ∫ x : fourierEuc n, F (a • x) := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [hF, dilateSchwartz_apply, inv_smul_smul₀ ha]
  have hEq : ∫ x : fourierEuc n, F x
      = ∫ x : fourierEuc n, (ψ : fourierEuc n → ℂ) x
          * (dilateSchwartz a⁻¹ (inv_ne_zero ha) φ : fourierEuc n → ℂ) x := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [hF, dilateSchwartz_apply]
  rw [key, MeasureTheory.Measure.integral_comp_smul (μ := volume) F a, hfr,
    Complex.real_smul, hEq]

/-! ## 3. 系数相消 `|((2π)⁻¹)^n)⁻¹|·|((2π)^n)⁻¹| = 1` -/

theorem two_pi_pow_mul_inv_pow_abs (n : ℕ) :
    |((((2 * Real.pi)⁻¹) ^ n)⁻¹)| * |(((2 * Real.pi) ^ n)⁻¹)| = 1 := by
  have h1 : (((2 * Real.pi)⁻¹) ^ n)⁻¹ = (2 * Real.pi) ^ n := by
    rw [inv_pow, inv_inv]
  rw [h1, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  exact mul_inv_cancel₀ (by positivity)

/-! ## 4. Schwartz 级自转置性

LaTeX：`lemma:ch05-FourierEvans-自转置` 第 (i) 条（`section-08.tex` 第 655–658 行）；本文件这条是 Lean 内部拆出的 Schwartz 级分条引理。记 `C = (2π)^{-n/2}`、
`c = (2π)⁻¹`、`a = 2π`，则 `𝓕ₑ = C·(S_c ∘ 𝓕)`，于是
$$
\int(\mathfrak F_eu)v
=C\int (S_c\mathfrak Fu)\,v
=C\,|(c^n)^{-1}|\int(\mathfrak Fu)\,(S_{c^{-1}}v)
=C\,|(c^n)^{-1}|\int u\,\mathfrak F(S_{c^{-1}}v),
$$
最后一步是 mathlib 的 `SchwartzMap.integral_fourier_mul_eq`（`𝓕` 自伴）。再用第 1 节
`𝓕(S_{c^{-1}}v) = |((c^{-1})^n)^{-1}|·S_c(𝓕v)`（注意 `(c^{-1})^{-1} = c` 把 `a⁻¹` 换回 `c`），
系数 `|(c^n)^{-1}|·|((2π)^n)^{-1}| = 1`（第 3 节），故 `= C\int u\,(S_c\mathfrak Fv) = \int u\,(\mathfrak F_ev)`。 -/

/-- **`𝓕ₑ` 在 Schwartz 函数上的自转置性**：`∫ (𝓕ₑu)·v = ∫ u·(𝓕ₑv)`。 -/
theorem integral_fourierEvansCLM_mul (u v : 𝓢(fourierEuc n, ℂ)) :
    ∫ x : fourierEuc n, ((fourierEvansCLM n u : 𝓢(fourierEuc n, ℂ)) : fourierEuc n → ℂ) x
        * (v : fourierEuc n → ℂ) x
      = ∫ y : fourierEuc n, (u : fourierEuc n → ℂ) y
        * ((fourierEvansCLM n v : 𝓢(fourierEuc n, ℂ)) : fourierEuc n → ℂ) y := by
  have ha : (2 * Real.pi) ≠ 0 := by positivity
  have hc : ((2 * Real.pi)⁻¹) ≠ 0 := inv_ne_zero ha
  -- ① `𝓕ₑu = C·(S_c(𝓕u))`（点值形式）
  have hcoe_u : ∀ x : fourierEuc n,
      ((fourierEvansCLM n u : 𝓢(fourierEuc n, ℂ)) : fourierEuc n → ℂ) x
        = ((evansConst n : ℝ) : ℂ) *
            (dilateSchwartz ((2 * Real.pi)⁻¹) hc (𝓕 u) : 𝓢(fourierEuc n, ℂ)) x := by
    intro x
    rw [fourierEvansCLM_eq]
    simp only [smul_apply, smul_eq_mul]
  have hcoe_v : ∀ x : fourierEuc n,
      ((fourierEvansCLM n v : 𝓢(fourierEuc n, ℂ)) : fourierEuc n → ℂ) x
        = ((evansConst n : ℝ) : ℂ) *
            (dilateSchwartz ((2 * Real.pi)⁻¹) hc (𝓕 v) : 𝓢(fourierEuc n, ℂ)) x := by
    intro x
    rw [fourierEvansCLM_eq]
    simp only [smul_apply, smul_eq_mul]
  -- ② 伸缩换元（第 2 节）
  have hstep2 : ∫ x : fourierEuc n,
        (dilateSchwartz ((2 * Real.pi)⁻¹) hc (𝓕 u) : 𝓢(fourierEuc n, ℂ)) x
          * (v : fourierEuc n → ℂ) x
      = ((|((((2 * Real.pi)⁻¹) ^ n)⁻¹)| : ℝ) : ℂ) *
          ∫ x : fourierEuc n, ((𝓕 u : 𝓢(fourierEuc n, ℂ)) : fourierEuc n → ℂ) x
            * (dilateSchwartz (2 * Real.pi) ha v : 𝓢(fourierEuc n, ℂ)) x := by
    have h := integral_dilateSchwartz_mul (n := n) ((2 * Real.pi)⁻¹) hc (𝓕 u) v
    simpa using h
  -- ③ mathlib：`𝓕` 自伴
  have hstep3 : ∫ x : fourierEuc n, ((𝓕 u : 𝓢(fourierEuc n, ℂ)) : fourierEuc n → ℂ) x
        * (dilateSchwartz (2 * Real.pi) ha v : 𝓢(fourierEuc n, ℂ)) x
      = ∫ x : fourierEuc n, (u : fourierEuc n → ℂ) x
        * ((𝓕 (dilateSchwartz (2 * Real.pi) ha v) : 𝓢(fourierEuc n, ℂ)) : fourierEuc n → ℂ) x := by
    simpa using SchwartzMap.integral_fourier_mul_eq u (dilateSchwartz (2 * Real.pi) ha v)
  -- ④ `𝓕` 与伸缩交换（第 1 节），并把 `(2π)⁻¹` 的非零性证明项对齐
  have hstep4 : ∫ x : fourierEuc n, (u : fourierEuc n → ℂ) x
        * ((𝓕 (dilateSchwartz (2 * Real.pi) ha v) : 𝓢(fourierEuc n, ℂ)) : fourierEuc n → ℂ) x
      = ((|(((2 * Real.pi) ^ n)⁻¹)| : ℝ) : ℂ) *
          ∫ x : fourierEuc n, (u : fourierEuc n → ℂ) x
            * (dilateSchwartz ((2 * Real.pi)⁻¹) hc (𝓕 v) : 𝓢(fourierEuc n, ℂ)) x := by
    have hfd := fourier_dilateSchwartz (n := n) (2 * Real.pi) ha v
    rw [hfd]
    rw [show dilateSchwartz ((2 * Real.pi)⁻¹) (inv_ne_zero ha)
        = dilateSchwartz ((2 * Real.pi)⁻¹) hc from dilateSchwartz_congr _ _ _]
    rw [← integral_const_mul_cplx]
    apply integral_congr_ae
    filter_upwards with x
    simp only [smul_apply, smul_eq_mul]
    ring
  -- ⑤ 系数
  have habs := two_pi_pow_mul_inv_pow_abs n
  have hcoef : ∀ Z : ℂ, ((evansConst n : ℝ) : ℂ) *
      ((((|((((2 * Real.pi)⁻¹) ^ n)⁻¹)| : ℝ) : ℂ)) *
        ((((|(((2 * Real.pi) ^ n)⁻¹)| : ℝ) : ℂ)) * Z))
      = ((evansConst n : ℝ) : ℂ) * Z := by
    intro Z
    rw [← mul_assoc (a := ((|((((2 * Real.pi)⁻¹) ^ n)⁻¹)| : ℝ) : ℂ)),
      ← Complex.ofReal_mul, habs, Complex.ofReal_one, one_mul]
  calc ∫ x : fourierEuc n, ((fourierEvansCLM n u : 𝓢(fourierEuc n, ℂ)) :
          fourierEuc n → ℂ) x * (v : fourierEuc n → ℂ) x
      = ((evansConst n : ℝ) : ℂ) * ∫ x : fourierEuc n,
          (dilateSchwartz ((2 * Real.pi)⁻¹) hc (𝓕 u) : 𝓢(fourierEuc n, ℂ)) x
            * (v : fourierEuc n → ℂ) x := by
        rw [← integral_const_mul_cplx]
        apply integral_congr_ae
        filter_upwards with x
        rw [hcoe_u x, mul_assoc]
    _ = ((evansConst n : ℝ) : ℂ) * (((|((((2 * Real.pi)⁻¹) ^ n)⁻¹)| : ℝ) : ℂ) *
          ∫ x : fourierEuc n, ((𝓕 u : 𝓢(fourierEuc n, ℂ)) : fourierEuc n → ℂ) x
            * (dilateSchwartz (2 * Real.pi) ha v : 𝓢(fourierEuc n, ℂ)) x) := by
        rw [hstep2]
    _ = ((evansConst n : ℝ) : ℂ) * (((|((((2 * Real.pi)⁻¹) ^ n)⁻¹)| : ℝ) : ℂ) *
          (((|(((2 * Real.pi) ^ n)⁻¹)| : ℝ) : ℂ) *
          ∫ x : fourierEuc n, (u : fourierEuc n → ℂ) x
            * (dilateSchwartz ((2 * Real.pi)⁻¹) hc (𝓕 v) : 𝓢(fourierEuc n, ℂ)) x)) := by
        rw [hstep3, hstep4]
    _ = ((evansConst n : ℝ) : ℂ) * ∫ x : fourierEuc n, (u : fourierEuc n → ℂ) x
            * (dilateSchwartz ((2 * Real.pi)⁻¹) hc (𝓕 v) : 𝓢(fourierEuc n, ℂ)) x := by
        exact hcoef _
    _ = ∫ y : fourierEuc n, (u : fourierEuc n → ℂ) y
        * ((fourierEvansCLM n v : 𝓢(fourierEuc n, ℂ)) : fourierEuc n → ℂ) y := by
        rw [← integral_const_mul_cplx]
        apply integral_congr_ae
        filter_upwards with y
        rw [hcoe_v y]
        ring

/-! ## 5. 瓶颈：分布级 `𝓕ₑ` 在 `L²` 上与 `fourierEvansIso` 一致

LaTeX：`lemma:ch05-FourierEvans-自转置` 第 (ii)(iii) 条（`section-08.tex` 第 659–663 行）；本文件这条是 Lean 内部拆出的分布级分条引理，即
`⟨𝓕ₑT, φ⟩ = ⟨T, 𝓕ₑφ⟩` 在 `T = ↑G`（`G ∈ L²`）时化为 `⟨↑G, 𝓕ₑφ⟩ = ⟨↑(𝓕ₑG), φ⟩`，
也就是 `fourierEvansDistCLM n ↑G = ↑(fourierEvansIso G)`。

证明照 mathlib `MeasureTheory.Lp.fourier_toTemperedDistribution_eq` 的写法：
两端都是 `L² → 𝓢'` 的连续线性映射，在 Schwartz 子空间（稠密）上由第 4 节相等，
故处处相等。 -/

/-- Schwartz 函数的 `L²` 类在 `fourierEvansIso` 下的像就是 `𝓕ₑ`（几乎处处）。 -/
theorem coeFn_fourierEvansIso_toLp (f : 𝓢(fourierEuc n, ℂ)) :
    ⇑(fourierEvansIso (f.toLp 2)) =ᵐ[volume]
      ⇑(fourierEvansCLM n f : 𝓢(fourierEuc n, ℂ)) := by
  filter_upwards [fourierEvansIso_coeFn (f.toLp 2), fourierEvansLp_toLp_ae_eq f] with y h1 h2
  rw [h1, h2, fourierEvansCLM_apply]

/-- **瓶颈恒等式**：`fourierEvansDistCLM n ↑G = ↑(fourierEvansIso G)`。

这同时给出分布级 `𝓕ₑ` 的自转置性
`∫ (𝓕ₑφ)·G = ∫ φ·(𝓕ₑG)`（`φ ∈ 𝓢`、`G ∈ L²`）：左端是
`⟨𝓕ₑ(↑G), φ⟩ = ⟨↑G, 𝓕ₑφ⟩`，右端是 `⟨↑(𝓕ₑG), φ⟩`。 -/
theorem fourierEvansDistCLM_toLp (G : HkL2 n) :
    fourierEvansDistCLM n (G : 𝓢'(fourierEuc n, ℂ))
      = (fourierEvansIso G : 𝓢'(fourierEuc n, ℂ)) := by
  set p := fun G : HkL2 n => fourierEvansDistCLM n (G : 𝓢'(fourierEuc n, ℂ))
    = (fourierEvansIso G : 𝓢'(fourierEuc n, ℂ)) with hp
  apply DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) G
  · apply isClosed_eq
    · exact (fourierEvansDistCLM n).continuous.comp
        (Lp.toTemperedDistributionCLM ℂ volume 2).continuous
    · exact (Lp.toTemperedDistributionCLM ℂ volume 2).continuous.comp fourierEvansIso.continuous
  · intro f
    simp only [p, SchwartzMap.toLpCLM_apply]
    ext φ
    rw [fourierEvansDistCLM_apply, Lp.toTemperedDistribution_apply,
      Lp.toTemperedDistribution_apply]
    have hL : ∫ x : fourierEuc n,
        (fourierEvansCLM n φ : 𝓢(fourierEuc n, ℂ)) x • ⇑(f.toLp 2 volume) x
        = ∫ x : fourierEuc n, (fourierEvansCLM n φ : 𝓢(fourierEuc n, ℂ)) x
            * (f : fourierEuc n → ℂ) x := by
      apply integral_congr_ae
      filter_upwards [f.coeFn_toLp 2 volume] with x hx
      rw [hx, smul_eq_mul]
    rw [hL, integral_fourierEvansCLM_mul]
    apply integral_congr_ae
    filter_upwards [coeFn_fourierEvansIso_toLp f] with x hx
    rw [hx, smul_eq_mul]

/-! ## 6. `𝓕ₑ` 在分布级可逆

`𝓕ₑ : 𝓢 → 𝓢` 是 `C·(S_c ∘ 𝓕)`，其中 `𝓕` 与 `S_c` 都可逆，故 `𝓕ₑ` 满射；
而 `⟨𝓕ₑT, φ⟩ = ⟨T, 𝓕ₑφ⟩` 的满射性给出 `𝓕ₑ` 在 `𝓢'` 上单射。 -/

/-- `fourierEvansCLM` 满射（`𝓢` 上的 `𝓕ₑ` 是同构）。 -/
theorem fourierEvansCLM_surjective : Function.Surjective (fourierEvansCLM (n := n)) := by
  intro ψ
  have ha : (2 * Real.pi) ≠ 0 := by positivity
  have hc : ((2 * Real.pi)⁻¹) ≠ 0 := inv_ne_zero ha
  have hCne : ((evansConst n : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact evansConst_ne_zero n
  have hcancel : dilateSchwartz ((2 * Real.pi)⁻¹) hc (dilateSchwartz (2 * Real.pi) ha ψ) = ψ := by
    ext y
    simp only [dilateSchwartz_apply, smul_smul, mul_inv_cancel₀ ha, one_smul]
  refine ⟨𝓕⁻ (dilateSchwartz (2 * Real.pi) ha (((evansConst n : ℝ) : ℂ)⁻¹ • ψ)),
    ?_⟩
  rw [fourierEvansCLM_eq, FourierTransform.fourier_fourierInv_eq, map_smul, map_smul, hcancel,
    smul_smul, mul_inv_cancel₀ hCne, one_smul]

/-- 分布级 `𝓕ₑ` 单射。 -/
theorem fourierEvansDistCLM_injective : Function.Injective (fourierEvansDistCLM (n := n)) := by
  intro T S h
  ext φ
  obtain ⟨ψ, rfl⟩ := fourierEvansCLM_surjective φ
  have h' := congrArg (fun L : 𝓢'(fourierEuc n, ℂ) => L ψ) h
  simpa only [fourierEvansDistCLM_apply] using h'

/-! ## 7. `theorem:ch05-H0` 的集合等式：`H^0 = L²`

LaTeX: `theorem:ch05-H0`（`section-08.tex` 第 723–736 行）：

> `theorem:ch05-H0`：`H^{0}(\mathbb R^{n})=L^{2}(\mathbb R^{n})`，且
> `‖u‖_{H^0} = ‖u‖_{L^2}`。
> 证明：`w_0 ≡ 1`，故 `u ∈ H^0` 当且仅当 `û ∈ L²`；由 `theorem:ch05-Fourier-L2等距反演`
> （`𝓕` 在 `L²` 上是等距同构）这又等价于 `u ∈ L²`。

本文件先把「`û = 𝓕ₑu ∈ L²` ⟺ `u ∈ L²`」这一步做实：`w_0 ≡ 1` 的一半已在
`S08j_HsEvans2.lean` 的 `memHsEvans_zero_iff` 证完；剩下的方向由第 5 节的瓶颈
`fourierEvansDistCLM_toLp` 加 `𝓕ₑ` 的单射性给出。**范数等式**（`‖u‖_{H^0} = ‖u‖_{L²}`）
需要 bundled 的 `H^s`，见文件末节。 -/

/-- **`theorem:ch05-H0` 的集合等式**：`H^0(ℝⁿ) = L²(ℝⁿ)`（Evans 归一化）。

假设对应：笔记 `u ∈ 𝒮'(ℝⁿ)` ↔ `f : 𝓢'(fourierEuc n, ℂ)`；
`u ∈ L²` ↔ `∃ G : HkL2 n, f = ↑G`。

结论对应：`u ∈ H^0(ℝⁿ) ↔ u ∈ L²(ℝⁿ)` ↔ `MemHsEvans 0 f ↔ ∃ G, f = ↑G`。
（范数等式那一半见 `S08l_HsEvans4.lean` 的 `hsNormEvans_zero_eq`。） -/
theorem memHsEvans_zero_iff_memLp {f : 𝓢'(fourierEuc n, ℂ)} :
    MemHsEvans (n := n) 0 f ↔ ∃ G : HkL2 n, f = (G : 𝓢'(fourierEuc n, ℂ)) := by
  rw [memHsEvans_zero_iff]
  constructor
  · -- `⟹`：`𝓕ₑf = ↑g`，由 `𝓕ₑ` 单射得 `f = ↑(𝓕ₑ⁻¹g)`
    rintro ⟨g, hg⟩
    refine ⟨fourierEvansIso.symm g, ?_⟩
    have hEQ : fourierEvansDistCLM n
        ((fourierEvansIso.symm g : HkL2 n) : 𝓢'(fourierEuc n, ℂ))
        = (g : 𝓢'(fourierEuc n, ℂ)) := by
      rw [fourierEvansDistCLM_toLp, fourierEvansIso.apply_symm_apply]
    exact fourierEvansDistCLM_injective (by rw [hEQ, hg])
  · -- `⟸`：`f = ↑G`，则 `𝓕ₑf = ↑(𝓕ₑG)`
    rintro ⟨G, rfl⟩
    exact ⟨fourierEvansIso G, fourierEvansDistCLM_toLp G⟩

/-! ## 8. (2) 的中间引理：`dilateDist` 在 `L²` 上的作用与 `𝓕` 和伸缩的交换

这两条是 `memHsEvans_iff_memHs`（(2)）的前置。

* `dilateDist_toLp`：`dilateDist a ha ↑G = ↑(|(a^n)⁻¹| • lpScale a⁻¹ G)`。
  由第 2 节的伸缩积分换元（`integral_dilateSchwartz_mul`）与
  `MeasureTheory.Measure.integral_comp_smul` 得到；
* `fourier_dilateDist`：`𝓕(S_aT) = |(a^n)⁻¹| • S_{a⁻¹}(𝓕T)`（分布级），
  核心是 Schwartz 级的 `fourier_dilateSchwartz`（第 1 节）。

LaTeX：`eq:ch05-伸缩积分换元`（`section-08.tex` 第 676–679 行）的推论。 -/

/-- **`dilateDist` 在 `L²` 上的显式作用**：`S_a(↑G) = ↑(|(a^n)⁻¹| • lpScale a⁻¹ G)`。

证明：对 `φ ∈ 𝓢`，
`⟨S_a(↑G), φ⟩ = ∫ (S_aφ)(x) G(x) dx = |(a^n)⁻¹| ∫ φ(x) G(a⁻¹x) dx`
（换元 `x ↦ ax`），而 `G(a⁻¹·) = lpScale a⁻¹ G`（几乎处处）。 -/
theorem dilateDist_toLp (a : ℝ) (ha : a ≠ 0) (G : HkL2 n) :
    dilateDist a ha (G : 𝓢'(fourierEuc n, ℂ))
      = (((((|(a ^ n)⁻¹| : ℝ) : ℂ)) • lpScale a⁻¹ (inv_ne_zero ha) G : HkL2 n) :
          𝓢'(fourierEuc n, ℂ)) := by
  have hfr : Module.finrank ℝ (fourierEuc n) = n := by simp [fourierEuc]
  ext φ
  rw [dilateDist_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  set F : fourierEuc n → ℂ :=
    fun w => (φ : fourierEuc n → ℂ) w • ⇑(lpScale a⁻¹ (inv_ne_zero ha) G) w with hF
  have key : ∫ x : fourierEuc n, (dilateSchwartz a ha φ : fourierEuc n → ℂ) x • ⇑G x
      = ∫ x : fourierEuc n, F (a • x) := by
    have hq : QuasiMeasurePreserving (fun y : fourierEuc n => a • y) volume volume :=
      Measure.quasiMeasurePreserving_smul volume ha
    apply integral_congr_ae
    filter_upwards [hq.ae (lpScale_coeFn a⁻¹ (inv_ne_zero ha) G)] with x hx
    simp only [hF, dilateSchwartz_apply, hx, inv_smul_smul₀ ha]
  rw [key, MeasureTheory.Measure.integral_comp_smul (μ := volume) F a, hfr, Complex.real_smul]
  rw [← integral_const_mul_cplx]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul (((|(a ^ n)⁻¹| : ℝ) : ℂ))
    (lpScale a⁻¹ (inv_ne_zero ha) G)] with x hx
  rw [hx, hF]
  simp only [Pi.smul_apply]
  ring

/-- **分布级 `𝓕` 与伸缩的交换**：`𝓕(S_aT) = |(a^n)⁻¹| • S_{a⁻¹}(𝓕T)`。

对 `φ ∈ 𝓢`，`⟨𝓕(S_aT), φ⟩ = ⟨T, S_a(𝓕φ)⟩`，而第 1 节的
`fourier_dilateSchwartz` 给出 `S_a(𝓕φ) = |(a^n)⁻¹| • 𝓕(S_{a⁻¹}φ)`，代回即得。 -/
theorem fourier_dilateDist (a : ℝ) (ha : a ≠ 0) (T : 𝓢'(fourierEuc n, ℂ)) :
    𝓕 (dilateDist a ha T)
      = ((|(a ^ n)⁻¹| : ℝ) : ℂ) • dilateDist a⁻¹ (inv_ne_zero ha) (𝓕 T) := by
  ext φ
  have h2 : dilateSchwartz a ha (𝓕 φ) = ((|(a ^ n)⁻¹| : ℝ) : ℂ) •
      𝓕 (dilateSchwartz a⁻¹ (inv_ne_zero ha) φ) := by
    have h := fourier_dilateSchwartz (n := n) a⁻¹ (inv_ne_zero ha) φ
    rw [h]
    have h3 : dilateSchwartz (a⁻¹)⁻¹ (inv_ne_zero (inv_ne_zero ha)) (𝓕 φ)
        = dilateSchwartz a ha (𝓕 φ) := by
      ext y
      simp only [dilateSchwartz_apply, inv_inv]
    rw [h3, smul_smul]
    have hca : |(a ^ n)⁻¹| * |((((a⁻¹) ^ n)⁻¹))| = 1 := by
      rw [show (((a⁻¹) ^ n)⁻¹) = (a ^ n) from by rw [inv_pow, inv_inv]]
      rw [abs_inv, inv_mul_cancel₀ (abs_ne_zero.mpr (pow_ne_zero n ha))]
    rw [← Complex.ofReal_mul, hca, Complex.ofReal_one, one_smul]
  rw [TemperedDistribution.fourier_apply, dilateDist_apply, smul_apply, dilateDist_apply,
    TemperedDistribution.fourier_apply, h2, map_smul]

/-! ## 后续文件

本文件原先在此登记的缺口已关闭：(2) 等价 `memHsEvans_iff_memHs` 在 `S08l_HsEvans4.lean`；
(3) 的范数等式、范数公理与 `HSpaceEvans` 的完备性/内积在 `S08l`，`Φ_s` 的满射性与
Schwartz 稠密在 `S08m_HsEvans5.lean`。状态见 `Ch05/ENV_AUDIT.md` §8 #19、#23、#24、#25。
-/

end

end LeanProject.PDE
