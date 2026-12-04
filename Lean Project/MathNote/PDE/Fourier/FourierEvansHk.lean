import MathNote.PDE.Fourier.FourierEvans

/-!
# Evans 归一化 Fourier 下的高阶求导法则与 `H^k` 刻画

本文件在 `FourierEvans.lean` 的 Evans 归一化 Fourier 变换
`fourierEvans u y = (2π)^{-n/2}·𝓕u(y/(2π))` 下证明两件事。

## 1. 迭代求导法则

`𝓕ₑ(∂^{is} f)(y) = (∏_{j∈is} i y_j)·𝓕ₑf(y)`，

其中 `∂^{is}` 是沿方向列表 `is` 的迭代方向导数（`iterDerivS`）。推导分两步：

* 单方向公式 `fourierEvans_lineDeriv`：由 mathlib 的
  `SchwartzMap.lineDerivOp_apply_eq_fderiv`（方向导数即 Fréchet 导数）、
  `Real.fourier_continuousLinearMap_apply`（Fourier 变换与求值交换）、
  `Real.fourier_fderiv`（`𝓕(fderiv f) = fourierSMulRight (-innerSL ℝ) (𝓕 f)`）
  逐点算出 `𝓕(∂_{eᵢ}f)(ξ) = 2πi·ξᵢ·𝓕f(ξ)`；
* 对方向列表归纳，每步用单方向公式并把常数收成纯交换环恒等式。

与 mathlib 的 `∫e^{-2πiξ·x}` 约定相比，Evans 归一化把 `2π` 因子吸收掉，故乘子恰为 `i y_j`。

## 2. `H^k` 刻画（常数恰为 `√C_{n,k}`）

对 Schwartz 函数 `f : 𝓢(ℝⁿ, ℂ)`，令
`‖f‖²_{H^k,box} = ∑_{|α|≤k}‖D^αf‖²_{L²}`（`evansHkNormSq`）。则

`(1/√C_{n,k})·‖f‖_{H^k} ≤ ‖(1+|y|^k)·𝓕ₑf‖_{L²} ≤ √C_{n,k}·‖f‖_{H^k}`，

其中 `C_{n,k} = polyConstUnif n k`、`D^α = iterDerivS (degVecList α)`。

证明链：逐点恒等式 `∑_{|α|≤k}‖𝓕ₑ(D^αf)(y)‖² = P(y)‖𝓕ₑf(y)‖²`
（`sum_eNorm_sq_fourierEvans_iterDerivS`，`P = polySum`）→ 用
`polyEquiv_unif` 把 `P` 与 `Q(y)=(1+|y|^k)²` 双向比较 → 逐项积分并用
Schwartz 版 Evans–Plancherel（`lintegral_eNorm_sq_fourierEvans_schwartz`）把
`∫‖𝓕ₑ(D^αf)‖²` 换成 `‖D^αf‖²_{L²}` → 开平方。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology LineDeriv

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ### 迭代方向导数 -/

/-- 沿第 `i` 个坐标方向的方向导数，作为 Schwartz 函数上的算子。 -/
noncomputable def lineDerivS (i : Fin n) (f : 𝓢(fourierEuc n, ℂ)) : 𝓢(fourierEuc n, ℂ) :=
  ∂_{EuclideanSpace.single i (1 : ℝ)} f

/-- 沿方向列表 `is` 的**迭代方向导数**：`is = [i₁,…,i_m]` 时
`iterDerivS [i₁,…,i_m] f = ∂_{i₁}⋯∂_{i_m} f`。 -/
noncomputable def iterDerivS : MultiIndex n → 𝓢(fourierEuc n, ℂ) → 𝓢(fourierEuc n, ℂ)
  | [], f => f
  | i :: is, f => lineDerivS i (iterDerivS is f)

/-- Evans 乘子 `∏_{j∈is} i y_j`。 -/
noncomputable def evansCharProd (is : MultiIndex n) (y : fourierEuc n) : ℂ :=
  (is.map (fun j => Complex.I * (y.ofLp j : ℂ))).prod

@[simp] theorem evansCharProd_nil (y : fourierEuc n) :
    evansCharProd (n := n) [] y = 1 := rfl

/-- 乘子在列表头部的展开：∏_{j∈(i::is)} i y_j = (i y_i)·∏_{j∈is} i y_j。 -/
theorem evansCharProd_cons (i : Fin n) (is : MultiIndex n) (y : fourierEuc n) :
    evansCharProd (n := n) (i :: is) y = Complex.I * (y.ofLp i : ℂ) * evansCharProd is y := by
  simp only [evansCharProd, List.map_cons, List.prod_cons, mul_assoc]

/-- **单方向求导法则（Evans 归一化）**：
`𝓕ₑ(∂_{eᵢ}f)(y) = i·yᵢ·𝓕ₑf(y)`。 -/
theorem fourierEvans_lineDeriv (f : 𝓢(fourierEuc n, ℂ)) (i : Fin n) (y : fourierEuc n) :
    fourierEvans (⇑(lineDerivS i f)) y
      = Complex.I * (y.ofLp i : ℂ) * fourierEvans (⇑f) y := by
  have hf_int : Integrable (⇑f) := f.integrable
  have hf_diff : Differentiable ℝ (⇑f) := f.differentiable
  have hdf_int : Integrable (fderiv ℝ (⇑f)) :=
    (SchwartzMap.fderivCLM ℝ (fourierEuc n) ℂ f).integrable
  have h1 : ⇑(lineDerivS i f)
      = fun x => fderiv ℝ (⇑f) x (EuclideanSpace.single i (1 : ℝ)) := by
    funext x
    rw [lineDerivS, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h2 : 𝓕 (fun x => fderiv ℝ (⇑f) x (EuclideanSpace.single i (1 : ℝ)))
      = fun z => 𝓕 (fderiv ℝ (⇑f)) z (EuclideanSpace.single i (1 : ℝ)) := by
    funext z
    exact (Real.fourier_continuousLinearMap_apply (f := fderiv ℝ (⇑f))
      (a := EuclideanSpace.single i (1 : ℝ)) (v := z) hdf_int).symm
  rw [fourierEvans_eq_fourier, h1, h2, Real.fourier_fderiv hf_int hf_diff hdf_int,
    fourierEvans_eq_fourier]
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply, smul_eq_mul]
  have hinner : ((innerSL ℝ) ((2 * Real.pi)⁻¹ • y)) (EuclideanSpace.single i (1 : ℝ))
      = (2 * Real.pi)⁻¹ * y.ofLp i := by
    rw [innerSL_apply_apply, real_inner_smul_left, EuclideanSpace.inner_single_right]
    simp
  rw [hinner]
  push_cast
  rw [Complex.real_smul]
  field_simp
  push_cast
  field_simp

/-- **迭代求导法则（Evans 归一化）**：
`𝓕ₑ(∂^{is}f)(y) = (∏_{j∈is} i y_j)·𝓕ₑf(y)`。 -/
theorem fourierEvans_iterDerivS (f : 𝓢(fourierEuc n, ℂ)) (is : MultiIndex n)
    (y : fourierEuc n) :
    fourierEvans (⇑(iterDerivS is f)) y
      = evansCharProd is y * fourierEvans (⇑f) y := by
  induction is with
  | nil => simp [iterDerivS, evansCharProd]
  | cons i is ih =>
      rw [show iterDerivS (i :: is) f = lineDerivS i (iterDerivS is f) from rfl,
        fourierEvans_lineDeriv, ih, evansCharProd_cons]
      ring

/-! ### 乘子的模 -/

/-- `‖∏_{j∈is} i y_j‖ = ∏_{j∈is} ‖y_j‖`。 -/
theorem evansCharProd_norm (is : MultiIndex n) (y : fourierEuc n) :
    ‖evansCharProd is y‖ = (is.map (fun j => ‖y.ofLp j‖)).prod := by
  induction is with
  | nil => simp [evansCharProd]
  | cons i is ih =>
      rw [evansCharProd_cons, norm_mul, ih, List.map_cons, List.prod_cons]
      congr 1
      simp

/-- 次数向量 `α` 的乘子模平方：`‖∏_{j∈degVecList α} i y_j‖² = ∏_i ‖y_i‖^{2α_i}`。 -/
theorem evansCharProd_degVecList_norm_sq (α : Fin n → ℕ) (y : fourierEuc n) :
    ‖evansCharProd (degVecList α) y‖ ^ 2 = ∏ i, ‖y.ofLp i‖ ^ (2 * α i) := by
  rw [evansCharProd_norm, prod_degVecList, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, Nat.mul_comm]

/-! ### `fourierEvans` 的连续性 -/

/-- Schwartz 函数的 Evans 变换连续。 -/
theorem continuous_fourierEvans_schwartz (f : 𝓢(fourierEuc n, ℂ)) :
    Continuous (fun y : fourierEuc n => fourierEvans (⇑f) y) := by
  have hcont : Continuous (𝓕 (⇑f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner f.integrable
  have h : (fun y : fourierEuc n => fourierEvans (⇑f) y)
      = fun y => (evansConst n : ℂ) * 𝓕 (⇑f) ((2 * Real.pi)⁻¹ • y) := by
    funext y
    rw [fourierEvans_eq_fourier]
  rw [h]
  exact continuous_const.mul (hcont.comp (continuous_const_smul _))

/-! ### Schwartz 函数上的 Evans–Plancherel -/

/-- **Schwartz 函数上的 Evans–Plancherel**（无 `2π` 因子）：
`∫‖𝓕ₑg‖² = ‖g‖²_{L²}`。 -/
theorem lintegral_eNorm_sq_fourierEvans_schwartz (g : 𝓢(fourierEuc n, ℂ)) :
    ∫⁻ y, ‖fourierEvans (⇑g) y‖ₑ ^ (2 : ℝ)
      = ENNReal.ofReal (‖g.toLp 2‖ ^ 2) := by
  have h : ∫⁻ y, ‖fourierEvans (⇑g) y‖ₑ ^ (2 : ℝ)
      = ∫⁻ y, ‖fourierEvansLp (g.toLp 2) y‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [fourierEvansLp_toLp_ae_eq g] with y hy
    rw [hy]
  rw [h, lintegral_eNorm_sq_fourierEvansLp]

/-! ### 逐点恒等式 -/

/-- **逐点恒等式**：对一切 `y`，
`∑_{|α|≤k}‖𝓕ₑ(D^αf)(y)‖² = P(y)·‖𝓕ₑf(y)‖²`，
其中 `P(y)=polySum k y=∑_{|α|≤k}|y^α|²`。 -/
theorem sum_eNorm_sq_fourierEvans_iterDerivS (k : ℕ) (f : 𝓢(fourierEuc n, ℂ))
    (y : fourierEuc n) :
    ∑ α ∈ multiIndexBox (n := n) k,
        ‖fourierEvans (⇑(iterDerivS (degVecList α) f)) y‖ₑ ^ (2 : ℝ)
      = ENNReal.ofReal (polySum k y) * ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ) := by
  have hpt : ∀ α ∈ multiIndexBox (n := n) k,
      ‖fourierEvans (⇑(iterDerivS (degVecList α) f)) y‖ₑ ^ (2 : ℝ)
        = ENNReal.ofReal (‖evansCharProd (degVecList α) y‖ ^ 2) *
            ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ) := by
    intro α _
    rw [fourierEvans_iterDerivS, eNorm_mul_rpow_two, eNorm_rpow_two_eq_ofReal_norm_sq]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun α _ => by positivity)]
  rw [show (∑ α ∈ multiIndexBox (n := n) k, ‖evansCharProd (degVecList α) y‖ ^ 2)
      = ∑ α ∈ multiIndexBox (n := n) k, ∏ i, ‖y.ofLp i‖ ^ (2 * α i) from
    Finset.sum_congr rfl fun α _ => evansCharProd_degVecList_norm_sq α y,
    polySum_eq]

/-! ### `H^k` 范数与加权 `L²` 范数的双边等价 -/

/-- Schwartz 函数的 Evans `H^k` 半范数平方：`∑_{|α|≤k}‖D^αf‖²_{L²}`。 -/
noncomputable def evansHkNormSq (k : ℕ) (f : 𝓢(fourierEuc n, ℂ)) : ℝ :=
  ∑ α ∈ multiIndexBox (n := n) k, ‖(iterDerivS (degVecList α) f).toLp 2‖ ^ 2

/-- Schwartz 函数的 Evans `H^k` 半范数 `√(∑_{|α|≤k}‖D^αf‖²)`。 -/
noncomputable def evansHkNorm (k : ℕ) (f : 𝓢(fourierEuc n, ℂ)) : ℝ :=
  Real.sqrt (evansHkNormSq k f)

/-- evansHkNormSq 非负：它是平方和。 -/
theorem evansHkNormSq_nonneg (k : ℕ) (f : 𝓢(fourierEuc n, ℂ)) :
    0 ≤ evansHkNormSq (n := n) k f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- P 侧的积分：∫ P·|𝓕ₑf|² = ∑_{|α|≤k}‖D^αf‖²_{L²}。 -/
theorem lintegral_polySum_mul_eNorm_sq_fourierEvans (k : ℕ) (f : 𝓢(fourierEuc n, ℂ)) :
    ∫⁻ y, ENNReal.ofReal (polySum k y) * ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ)
      = ENNReal.ofReal (evansHkNormSq k f) := by
  have hpt : ∀ y : fourierEuc n,
      ENNReal.ofReal (polySum k y) * ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ)
        = ∑ α ∈ multiIndexBox (n := n) k,
            ‖fourierEvans (⇑(iterDerivS (degVecList α) f)) y‖ₑ ^ (2 : ℝ) :=
    fun y => (sum_eNorm_sq_fourierEvans_iterDerivS k f y).symm
  have hmeas : ∀ α : Fin n → ℕ, AEMeasurable
      (fun y : fourierEuc n =>
        ‖fourierEvans (⇑(iterDerivS (degVecList α) f)) y‖ₑ ^ (2 : ℝ)) volume :=
    fun α => ((continuous_fourierEvans_schwartz
      (iterDerivS (degVecList α) f)).measurable.aemeasurable.eNorm).pow_const (2 : ℝ)
  have h1 : ∫⁻ y, ENNReal.ofReal (polySum k y) * ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ)
      = ∫⁻ y, ∑ α ∈ multiIndexBox (n := n) k,
            ‖fourierEvans (⇑(iterDerivS (degVecList α) f)) y‖ₑ ^ (2 : ℝ) :=
    lintegral_congr hpt
  have h2 : ∫⁻ y, ∑ α ∈ multiIndexBox (n := n) k,
            ‖fourierEvans (⇑(iterDerivS (degVecList α) f)) y‖ₑ ^ (2 : ℝ)
      = ∑ α ∈ multiIndexBox (n := n) k,
          ∫⁻ y, ‖fourierEvans (⇑(iterDerivS (degVecList α) f)) y‖ₑ ^ (2 : ℝ) :=
    lintegral_finset_sum _ _ hmeas
  have hfun : (fun α => ∫⁻ y, ‖fourierEvans (⇑(iterDerivS (degVecList α) f)) y‖ₑ ^ (2 : ℝ))
      = fun α => ENNReal.ofReal (‖(iterDerivS (degVecList α) f).toLp 2‖ ^ 2) := by
    funext α
    exact lintegral_eNorm_sq_fourierEvans_schwartz (iterDerivS (degVecList α) f)
  have h4 : (∑ α ∈ multiIndexBox (n := n) k,
        ENNReal.ofReal (‖(iterDerivS (degVecList α) f).toLp 2‖ ^ 2))
      = ENNReal.ofReal (evansHkNormSq k f) := by
    rw [evansHkNormSq, ENNReal.ofReal_sum_of_nonneg (fun α _ => by positivity)]
  exact h1.trans (h2.trans ((congrArg (fun F => ∑ α ∈ multiIndexBox (n := n) k, F α) hfun).trans h4))

/-- Q 侧的积分：∫ Q·|𝓕ₑf|² = ‖(1+|y|^k)·𝓕ₑf‖²_{L²}。 -/
theorem lintegral_weight_mul_eNorm_sq_fourierEvans (k : ℕ) (f : 𝓢(fourierEuc n, ℂ)) :
    ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) * ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ)
      = (eLpNorm (fun y : fourierEuc n =>
          (1 + ‖y‖ ^ k) * ‖fourierEvans (⇑f) y‖) 2 volume) ^ (2 : ℝ) := by
  have hGcont : Continuous (fun y : fourierEuc n =>
      (1 + ‖y‖ ^ k) * ‖fourierEvans (⇑f) y‖) :=
    (continuous_const.add (continuous_norm.pow k)).mul (continuous_fourierEvans_schwartz f).norm
  have hcongr : ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) *
        ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ)
      = ∫⁻ y, ‖((1 + ‖y‖ ^ k) * ‖fourierEvans (⇑f) y‖)‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr fun y => ?_
    rw [show ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ)
        = ENNReal.ofReal (‖fourierEvans (⇑f) y‖ ^ 2) from
      eNorm_rpow_two_eq_ofReal_norm_sq _]
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [show ‖((1 + ‖y‖ ^ k) * ‖fourierEvans (⇑f) y‖)‖ₑ ^ (2 : ℝ)
        = ENNReal.ofReal (‖((1 + ‖y‖ ^ k) * ‖fourierEvans (⇑f) y‖)‖ ^ 2) from
      eNorm_rpow_two_eq_ofReal_norm_sq _]
    congr 1
    rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1 + ‖y‖ ^ k) * ‖fourierEvans (⇑f) y‖)]
    ring
  rw [hcongr]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
    hGcont.aestronglyMeasurable]
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num,
    show (1 : ℝ) / (2 : ℝ) = (2 : ℝ)⁻¹ by ring]
  exact (ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0) _).symm

/-- **Evans 归一化下的 H^k 刻画**（常数恰为 √C_{n,k}，C_{n,k}=polyConstUnif n k）。

对 Schwartz 函数  : 𝓢(ℝⁿ, ℂ)，记
‖f‖²_{H^k,box} = ∑_{|α|≤k}‖D^αf‖²_{L²}（evansHkNormSq），𝓕ₑ 为 Evans 归一化
Fourier 变换，则
(1/√C_{n,k})·‖f‖_{H^k} ≤ ‖(1+|y|^k)·𝓕ₑf‖_{L²} ≤ √C_{n,k}·‖f‖_{H^k}。

这与 LaTeX 	heorem:Fourier刻画Hk（定理 5.28）的常数完全一致，不含
max{2^k,(2π)^{2k}} 等归一化因子。 -/
theorem norm_hkEvans_equiv (k : ℕ) (f : 𝓢(fourierEuc n, ℂ)) :
    (1 / Real.sqrt (polyConstUnif n k)) * evansHkNorm k f
        ≤ (eLpNorm (fun y : fourierEuc n =>
            (1 + ‖y‖ ^ k) * ‖fourierEvans (⇑f) y‖) 2 volume).toReal ∧
      (eLpNorm (fun y : fourierEuc n =>
            (1 + ‖y‖ ^ k) * ‖fourierEvans (⇑f) y‖) 2 volume).toReal
        ≤ Real.sqrt (polyConstUnif n k) * evansHkNorm k f := by
  classical
  set C : ℝ := polyConstUnif n k with hCdef
  have hC : 0 < C := by rw [hCdef]; exact polyConstUnif_pos n k
  have hC0 : (0 : ℝ) ≤ C := le_of_lt hC
  have hCI0 : (0 : ℝ) ≤ C⁻¹ := le_of_lt (inv_pos.mpr hC)
  set Ee : ℝ≥0∞ := eLpNorm (fun y : fourierEuc n =>
      (1 + ‖y‖ ^ k) * ‖fourierEvans (⇑f) y‖) 2 volume with hEedef
  set E : ℝ := Ee.toReal with hEdef
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  set I : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) *
      ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ) with hIdef
  have hQ := lintegral_weight_mul_eNorm_sq_fourierEvans k f
  have hP := lintegral_polySum_mul_eNorm_sq_fourierEvans k f
  have hIeq : I = Ee ^ (2 : ℝ) := hIdef.trans hQ
  have hchain1 : ENNReal.ofReal C⁻¹ * I ≤ ENNReal.ofReal (evansHkNormSq k f) := by
    rw [hIdef, ← hP, ← lintegral_const_mul' (ENNReal.ofReal C⁻¹) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    have hle : C⁻¹ * (1 + ‖y‖ ^ k) ^ 2 ≤ polySum k y := by
      rw [hCdef]; exact (polyEquiv_unif n k y).1
    calc ENNReal.ofReal C⁻¹ * (ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) *
          ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ))
        = (ENNReal.ofReal C⁻¹ * ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2)) *
            ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ) := by rw [mul_assoc]
      _ = ENNReal.ofReal (C⁻¹ * (1 + ‖y‖ ^ k) ^ 2) *
            ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ) := by
          rw [← ENNReal.ofReal_mul hCI0]
      _ ≤ ENNReal.ofReal (polySum k y) * ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) (by positivity)
  have hchain2 : ENNReal.ofReal (evansHkNormSq k f) ≤ ENNReal.ofReal C * I := by
    rw [hIdef, ← hP, ← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    have hle : polySum k y ≤ C * (1 + ‖y‖ ^ k) ^ 2 := by
      rw [hCdef]; exact (polyEquiv_unif n k y).2
    calc ENNReal.ofReal (polySum k y) * ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (C * (1 + ‖y‖ ^ k) ^ 2) * ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) (by positivity)
      _ = ENNReal.ofReal C * (ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) *
            ‖fourierEvans (⇑f) y‖ₑ ^ (2 : ℝ)) := by
          rw [ENNReal.ofReal_mul hC0, mul_assoc]
  have hIfin : I ≠ ⊤ := by
    have hle : I ≤ ENNReal.ofReal (C * evansHkNormSq k f) := by
      calc I = ENNReal.ofReal C * (ENNReal.ofReal C⁻¹ * I) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hC0, mul_inv_cancel₀ (ne_of_gt hC),
                ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (evansHkNormSq k f) :=
              mul_le_mul_of_nonneg_left hchain1 (by positivity)
        _ = ENNReal.ofReal (C * evansHkNormSq k f) := by rw [ENNReal.ofReal_mul hC0]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hEne : Ee ≠ ⊤ := by
    intro htop
    have htop2 : Ee ^ (2 : ℝ) = ⊤ := by
      rw [htop]; exact ENNReal.top_rpow_of_pos (by norm_num)
    rw [← hIeq] at htop2
    exact hIfin htop2
  have hEerepr : Ee = ENNReal.ofReal E := by
    rw [hEdef]
    exact (ENNReal.ofReal_toReal hEne).symm
  have hE2 : Ee ^ (2 : ℝ) = ENNReal.ofReal (E ^ 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, hEerepr,
      ← ENNReal.ofReal_pow hE0]
  have hIeq2 : I = ENNReal.ofReal (E ^ 2) := hIeq.trans hE2
  have hchain1' : ENNReal.ofReal C⁻¹ * ENNReal.ofReal (E ^ 2)
      ≤ ENNReal.ofReal (evansHkNormSq k f) := by
    rw [← hIeq2]; exact hchain1
  have hchain2' : ENNReal.ofReal (evansHkNormSq k f)
      ≤ ENNReal.ofReal C * ENNReal.ofReal (E ^ 2) := by
    rw [← hIeq2]; exact hchain2
  have h1 : C⁻¹ * E ^ 2 ≤ evansHkNormSq k f := by
    have key : ENNReal.ofReal (C⁻¹ * E ^ 2) ≤ ENNReal.ofReal (evansHkNormSq k f) := by
      rw [ENNReal.ofReal_mul hCI0]
      exact hchain1'
    exact (ENNReal.ofReal_le_ofReal_iff (evansHkNormSq_nonneg k f)).mp key
  have h2 : evansHkNormSq k f ≤ C * E ^ 2 := by
    have key : ENNReal.ofReal (evansHkNormSq k f) ≤ ENNReal.ofReal (C * E ^ 2) := by
      rw [ENNReal.ofReal_mul hC0]
      exact hchain2'
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : (0:ℝ) ≤ C * E ^ 2)).mp key
  constructor
  · have hsq : Real.sqrt (evansHkNormSq k f) ≤ Real.sqrt (C * E ^ 2) := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_mul hC0, Real.sqrt_sq hE0] at hsq
    rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hC)]
    exact hsq
  · have hsq : E ^ 2 ≤ C * evansHkNormSq k f := by
      rw [inv_mul_le_iff₀ hC] at h1
      exact h1
    calc E = Real.sqrt (E ^ 2) := (Real.sqrt_sq hE0).symm
      _ ≤ Real.sqrt (C * evansHkNormSq k f) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt C * Real.sqrt (evansHkNormSq k f) := Real.sqrt_mul hC0 _
      _ = Real.sqrt C * evansHkNorm k f := rfl

end

end LeanProject.PDE
