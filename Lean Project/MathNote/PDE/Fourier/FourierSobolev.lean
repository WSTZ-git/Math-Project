import MathNote.PDE.AdditionalTopics.AdditionalTopics
import Mathlib.Analysis.Distribution.Sobolev

/-!
# `H^k` 的 Fourier 刻画（Evans §5.8.2）：弱导数与分布导数的桥接

本文件给出 `H^k(ℝⁿ)` 的 Fourier 刻画（Evans §5.8.2）在 mathlib `MemSobolev` 框架下的
严格证明；主定理为 `fourierCharacterizationHk`。mathlib 中 `TemperedDistribution E F`
要求 `F` 是 `ℂ`-模（试验函数空间为 `𝓢(E, ℂ)`），所以实值函数先复值化为 `L²` 元素
`fsCplx` ／分布 `fsDist`。

## 已完成

* `fsCplx`、`fsDist`：实值 `L²` 函数的复值化与其 tempered distribution。
* `fsDist_apply`：配对公式 `(u : 𝓢') ψ = ∫ x, ψ x * u x`。
* `fs_lineDerivOp_apply_realTest`：`(∂_m (u : 𝓢')) ↑φ = -∫ x, (∂_m φ)(x) * u(x)`。
* `fs_integral_iff_lineDerivOp`：**分部积分恒等式（实值光滑紧支试验函数）⟺ 分布导数相等**。
* `hasWeakDeriv_iff_lineDerivOp`：**桥接定理**
  `HasWeakDeriv u g i ⟺ ∂_{eᵢ} (u : 𝓢') = (g : 𝓢')`（`u, g ∈ L²`）。
* `fsIterDeriv`：迭代分布导数 `∂^{is} U`。
* `fs_memSobolev_iterDeriv`、`fs_memSobolev_iterDeriv_exists_lp`：
  `MemSobolev k` 的每个 `|is| ≤ k` 分布导数都由 `L²` 函数表示。
* `fs_lpDist_apply`、`fs_lineDeriv_im_eq_zero`、`fs_fsCplx_eq_of_ae`、
  `fs_lineDeriv_real_rep`：实值分布的分布导数几乎处处取实值，并因此有实值弱导数代表。
* `fs_memSobolev_implies_memWkpOn`：**(⇐) 方向**——
  `MemSobolev k 2 (u : 𝓢')` 蕴含 `u ∈ W^{k,2}(ℝⁿ)`。
* `fs_fsDist_congr`、`fs_lineDerivOp_lineDerivOp`、`fsIterDeriv_lineDerivOp`、
  `fs_iterDeriv_eq_fsDist`、`fs_memWkpOn_iterDeriv_lp`、`fs_memWkpOn_of_iterDeriv_lp`：
  分布导数的可交换性（`∂_m ∂_m' = ∂_m' ∂_m`）与「迭代分布导数 = 迭代弱导数」，
  以及由「所有迭代分布导数都在 `L²` 中」反推 `MemWkpOn`。
* `fs_sum_clm_apply`、`fs_fmCLM_add`、`fs_fmCLM_sum`、`fs_memSobolev_finset_sum`、
  `fs_symbol_split`：乘子代数与 **Bessel 权的精确分解**
  `(1+|ξ|²)^{\frac{1}{2}} = m₀ + Σᵢ ξᵢ²m₀`（`m₀(ξ) = (1+|ξ|²)^{-\frac{1}{2}}`）。
* `fs_memSobolev_succ`：**一步提升**——`f ∈ H^k` 且各 `∂ᵢ f ∈ H^k` 蕴含 `f ∈ H^{k+1}`。
* `fs_weakDeriv_memWkpOn`：**弱导数降阶**——`W^{k+1,2}` 中函数沿 `eᵢ` 的弱导数属于
  `W^{k,2}`。
* `fs_forward_aux`、`fourierCharacterizationHk_forward`：**(⇒) 方向**——
  `MemWkpOn 2 k univ u` 蕴含 `MemSobolev k 2 (u : 𝓢')`。证明对 `k` 归纳：由归纳假设
  得 `u ∈ H^k`，由「弱导数降阶」+ 归纳假设得各 `∂ᵢu ∈ H^k`，再用 `fs_memSobolev_succ`。
* `fourierCharacterizationHk`：**完整刻画**
  `MemWkpOn 2 k univ u ↔ TemperedDistribution.MemSobolev (k:ℝ) 2 (u : 𝓢')`（`u ∈ L²`）。

## 说明

上述所有结果零 `sorry`、零 `axiom`。原 `AdditionalTopics.fourierCharacterizationHk`
（以参数 `𝓕` 与公理化的 `IsFourierTransform` 为框架）已按 `TODO(statement fixed)` 迁移到本文件。
-/


set_option maxHeartbeats 1000000

open MeasureTheory SchwartzMap LineDeriv Filter
open scoped SchwartzMap LineDeriv Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ### 复值化与配对公式 -/

/-- 实值 `L²` 函数的复值化（作为 `L²` 元素）。 -/
noncomputable def fsCplx {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  MemLp.toLp (fun x => (u x : ℂ)) (hu.ofReal (K := ℂ))

/-- `fsCplx hu` 作为函数几乎处处等于 `fun x => (u x : ℂ)`。 -/
theorem fsCplx_coeFn {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume) :
    (↑↑(fsCplx hu) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun x => (u x : ℂ) :=
  MemLp.coeFn_toLp (hf := hu.ofReal (K := ℂ))

/-- 实值 `L²` 函数对应的 tempered distribution。 -/
noncomputable def fsDist {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  (fsCplx hu : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))

/-- 配对公式：`(u : 𝓢') ψ = ∫ x, ψ x * u x`。 -/
theorem fsDist_apply {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    fsDist hu ψ = ∫ x, ψ x * (u x : ℂ) := by
  rw [fsDist, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [fsCplx_coeFn hu] with x hx
  rw [hx, smul_eq_mul]

/-! ### 实值光滑紧支函数作为 Schwartz 试验函数 -/

/-- 把实值光滑紧支函数看成复值 Schwartz 试验函数。 -/
noncomputable def fsRealTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) : 𝓢(E, ℂ) :=
  (hc.comp_left (by simp)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)

/-- `fsRealTest` 作为函数就是 `fun x => (φ x : ℂ)`。 -/
theorem fsRealTest_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) :
    (fsRealTest hφ hc : E → ℂ) = fun x => (φ x : ℂ) := rfl

/-- 复值化后的 Fréchet 导数：`fderiv ℝ (fun y => (φ y : ℂ)) x m = ↑((fderiv ℝ φ x) m)`。 -/
theorem fs_fderiv_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (x m : E) :
    (fderiv ℝ (fun y => (φ y : ℂ)) x) m = ((fderiv ℝ φ x) m : ℂ) := by
  have h1 : HasFDerivAt (fun y => (φ y : ℂ)) ((Complex.ofRealCLM).comp (fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hφ.differentiable (by simp) x).hasFDerivAt)
  rw [h1.fderiv]
  rfl

/-! ### 核心计算：对实值试验函数的分布配对 -/

/-- 方向导数分布作用在实值试验函数上：`(∂_m (u : 𝓢')) ↑φ = -∫ x, (∂_m φ)(x) * u(x)`。 -/
theorem fs_lineDerivOp_apply_realTest {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ)
    (m : EuclideanSpace ℝ (Fin n)) :
    (∂_{m} (fsDist hu)) (fsRealTest hφ hc) = -↑(∫ x, (fderiv ℝ φ x) m * u x) := by
  rw [TemperedDistribution.lineDerivOp_apply_apply, fsDist_apply]
  have hcongr : ∀ x : EuclideanSpace ℝ (Fin n),
      ((-∂_{m} (fsRealTest hφ hc) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
          EuclideanSpace ℝ (Fin n) → ℂ) x * (u x : ℂ)
        = (((-(((fderiv ℝ φ x) m) * u x)) : ℝ) : ℂ) := by
    intro x
    rw [neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, fsRealTest_coe,
      fs_fderiv_ofReal hφ x m]
    push_cast
    ring
  rw [show (∫ x, ((-∂_{m} (fsRealTest hφ hc) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
          EuclideanSpace ℝ (Fin n) → ℂ) x * (u x : ℂ))
      = ∫ x, (((-(((fderiv ℝ φ x) m) * u x)) : ℝ) : ℂ) from
    integral_congr_ae (Eventually.of_forall hcongr)]
  have key : (∫ x, (((-(((fderiv ℝ φ x) m) * u x)) : ℝ) : ℂ))
      = ↑(∫ x, (-(((fderiv ℝ φ x) m) * u x))) := integral_ofReal
  rw [key, integral_neg, Complex.ofReal_neg]

/-- 实值 `L²` 函数与实值试验函数的配对：`(g : 𝓢') ↑φ = ∫ x, φ x * g x`。 -/
theorem fsDist_apply_realTest {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : MemLp g 2 volume) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) :
    fsDist hg (fsRealTest hφ hc) = ↑(∫ x, φ x * g x) := by
  rw [fsDist_apply]
  have hcongr : ∀ x : EuclideanSpace ℝ (Fin n),
      (fsRealTest hφ hc : EuclideanSpace ℝ (Fin n) → ℂ) x * (g x : ℂ)
        = ((φ x * g x : ℝ) : ℂ) := by
    intro x
    rw [fsRealTest_coe]
    push_cast
    ring
  rw [show (∫ x, (fsRealTest hφ hc : EuclideanSpace ℝ (Fin n) → ℂ) x * (g x : ℂ))
      = ∫ x, ((φ x * g x : ℝ) : ℂ) from
    integral_congr_ae (Eventually.of_forall hcongr)]
  have key : (∫ x, ((φ x * g x : ℝ) : ℂ)) = ↑(∫ x, φ x * g x) := integral_ofReal
  rw [key]

/-! ### 桥接定理 -/

/-- **分部积分恒等式 ⟺ 分布导数相等**（实值光滑紧支试验函数）。

这是弱导数 ↔ 分布导数的核心桥接。 -/
theorem fs_integral_iff_lineDerivOp {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (m : EuclideanSpace ℝ (Fin n)) :
    (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
        ∫ x, u x * (fderiv ℝ φ x) m = -∫ x, g x * φ x)
      ↔ ∂_{m} (fsDist hu) = fsDist hg := by
  have hval : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
      (hc : HasCompactSupport φ),
      ((∂_{m} (fsDist hu)) (fsRealTest hφ hc) = fsDist hg (fsRealTest hφ hc))
        ↔ (∫ x, u x * (fderiv ℝ φ x) m = -∫ x, g x * φ x) := by
    intro φ hφ hc
    have hcomm1 : (∫ x, u x * (fderiv ℝ φ x) m) = ∫ x, (fderiv ℝ φ x) m * u x :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    have hcomm2 : (∫ x, g x * φ x) = ∫ x, φ x * g x :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [fs_lineDerivOp_apply_realTest hu hφ hc m, fsDist_apply_realTest hg hφ hc,
      ← Complex.ofReal_neg, Complex.ofReal_inj, neg_eq_iff_eq_neg, ← hcomm1, ← hcomm2]
  constructor
  · -- 分部积分恒等式 ⟹ 分布相等（用紧支 Schwartz 函数的稠密性）
    intro h
    have hzero : ∀ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
        (hχc : HasCompactSupport χ),
        (∂_{m} (fsDist hu) - fsDist hg) (fsRealTest hχ hχc) = 0 := by
      intro χ hχ hχc
      rw [sub_apply, sub_eq_zero]
      exact (hval χ hχ hχc).mpr (h χ hχ hχc)
    have hT : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        HasCompactSupport (ψ : EuclideanSpace ℝ (Fin n) → ℂ) →
        (∂_{m} (fsDist hu) - fsDist hg) ψ = 0 := by
      intro ψ hψc
      have hsm : ContDiff ℝ (↑(⊤ : ℕ∞)) (ψ : EuclideanSpace ℝ (Fin n) → ℂ) := ψ.smooth ⊤
      set reψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (ψ x).re with hreψ
      set imψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (ψ x).im with himψ
      have hre_sm : ContDiff ℝ (↑(⊤ : ℕ∞)) reψ := Complex.reCLM.contDiff.comp hsm
      have him_sm : ContDiff ℝ (↑(⊤ : ℕ∞)) imψ := Complex.imCLM.contDiff.comp hsm
      have hre_c : HasCompactSupport reψ := hψc.comp_left (by simp)
      have him_c : HasCompactSupport imψ := hψc.comp_left (by simp)
      have hdecomp : ψ = fsRealTest hre_sm hre_c + Complex.I • fsRealTest him_sm him_c := by
        ext x
        simp only [fsRealTest_coe, add_apply, smul_apply, smul_eq_mul]
        rw [mul_comm]
        exact (Complex.re_add_im (ψ x)).symm
      rw [hdecomp, map_add, map_smul, hzero reψ hre_sm hre_c, hzero imψ him_sm him_c,
        smul_zero, add_zero]
    have hclosed : IsClosed {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) |
        (∂_{m} (fsDist hu) - fsDist hg) ψ = 0} :=
      isClosed_eq (∂_{m} (fsDist hu) - fsDist hg).continuous continuous_const
    have hdense : Dense {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) |
        HasCompactSupport (f : EuclideanSpace ℝ (Fin n) → ℂ)} :=
      SchwartzMap.dense_hasCompactSupport
    have hsub : {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) |
          HasCompactSupport (f : EuclideanSpace ℝ (Fin n) → ℂ)}
        ⊆ {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) | (∂_{m} (fsDist hu) - fsDist hg) ψ = 0} := hT
    have hall : (Set.univ : Set 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
        ⊆ {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) | (∂_{m} (fsDist hu) - fsDist hg) ψ = 0} := by
      rw [← hdense.closure_eq]
      exact closure_minimal hsub hclosed
    have hzero' : ∂_{m} (fsDist hu) - fsDist hg = 0 := by
      ext ψ
      exact hall (Set.mem_univ ψ)
    exact sub_eq_zero.mp hzero'
  · -- 分布相等 ⟹ 分部积分恒等式（直接对试验函数取值）
    intro h φ hφ hc
    exact (hval φ hφ hc).mp (by rw [h])

/-- **桥接定理**：`HasWeakDeriv u g i` 当且仅当分布意义下
`∂_{eᵢ} (u : 𝓢') = (g : 𝓢')`（`u, g ∈ L²`）。 -/
theorem hasWeakDeriv_iff_lineDerivOp {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (i : Fin n) :
    HasWeakDeriv u g i ↔
      ∂_{(EuclideanSpace.single i (1 : ℝ))} (fsDist hu) = fsDist hg := by
  rw [HasWeakDeriv]
  constructor
  · intro h
    exact (fs_integral_iff_lineDerivOp hu hg _).mp h.2.2
  · intro h
    refine ⟨hu.locallyIntegrable (by norm_num), hg.locallyIntegrable (by norm_num), ?_⟩
    exact (fs_integral_iff_lineDerivOp hu hg _).mpr h


/-! ### 迭代分布导数 -/

/-- 迭代分布导数：`fsIterDeriv U [i₁,…,i_m] = ∂_{i₁} ⋯ ∂_{i_m} U`
（与 `HasWeakDerivMulti` 的顺序一致：列表首元素是最外层的导数）。 -/
noncomputable def fsIterDeriv (U : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    MultiIndex n → 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)
  | [] => U
  | i :: is => ∂_{(EuclideanSpace.single i (1 : ℝ))} (fsIterDeriv U is)

@[simp]
theorem fsIterDeriv_nil (U : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : fsIterDeriv U [] = U := rfl

theorem fsIterDeriv_cons (U : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (i : Fin n)
    (is : MultiIndex n) :
    fsIterDeriv U (i :: is) = ∂_{(EuclideanSpace.single i (1 : ℝ))} (fsIterDeriv U is) :=
  rfl

/-- `MemSobolev k` 的分布导数仍属于 `MemSobolev`，阶数按导数个数下降。 -/
theorem fs_memSobolev_iterDeriv {k : ℝ} {U : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (h : TemperedDistribution.MemSobolev k 2 U) (is : MultiIndex n) :
    TemperedDistribution.MemSobolev (k - (is.length : ℝ)) 2 (fsIterDeriv U is) := by
  induction is with
  | nil => simpa using h
  | cons i is ih =>
      have hstep : TemperedDistribution.MemSobolev (k - (is.length : ℝ) - 1) 2
          (∂_{(EuclideanSpace.single i (1 : ℝ))} (fsIterDeriv U is)) :=
        TemperedDistribution.MemSobolev.lineDerivOp ih
      rw [fsIterDeriv_cons]
      have harith : k - (((i :: is).length : ℕ) : ℝ) = k - (is.length : ℝ) - 1 := by
        push_cast [List.length_cons]
        ring
      rw [harith]
      exact hstep

/-- `MemSobolev k` 函数在分布意义下直到 `k` 阶的导数都由 `L²` 函数表示。 -/
theorem fs_memSobolev_iterDeriv_exists_lp {k : ℝ} {U : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (h : TemperedDistribution.MemSobolev k 2 U) {is : MultiIndex n}
    (his : (is.length : ℝ) ≤ k) :
    ∃ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      fsIterDeriv U is = (F : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  have h1 : TemperedDistribution.MemSobolev (k - (is.length : ℝ)) 2 (fsIterDeriv U is) :=
    fs_memSobolev_iterDeriv h is
  have h0 : TemperedDistribution.MemSobolev 0 2 (fsIterDeriv U is) :=
    h1.mono (by linarith)
  exact TemperedDistribution.memSobolev_zero_iff.mp h0


/-- 复值 `L²` 函数对应的分布的配对公式。 -/
theorem fs_lpDist_apply (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ((F : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) ψ = ∫ x, ψ x * (F x) := by
  rw [Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul])

/-- 实值分布的分布导数是「实」的。 -/
theorem fs_lineDeriv_im_eq_zero {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 volume)
    {m : EuclideanSpace ℝ (Fin n)} {F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hF : ∂_{m} (fsDist hg) = (F : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) :
    ∀ᵐ x, (F x).im = 0 := by
  have hFL : MemLp (⇑F : EuclideanSpace ℝ (Fin n) → ℂ) 2 volume := Lp.memLp F
  have hloc : LocallyIntegrable (fun x => (F x).im) volume := by
    have him : MemLp (fun x => (F x).im) 2 volume := by
      have h := Complex.imCLM.comp_memLp (p := 2) (μ := volume) F
      simpa [Function.comp_def, Complex.imCLM_apply] using h
    exact him.locallyIntegrable (by norm_num)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  intro φ hφ hc
  have hφL : MemLp (fsRealTest hφ hc : EuclideanSpace ℝ (Fin n) → ℂ) 2 volume :=
    (fsRealTest hφ hc).memLp 2 volume
  have hint : Integrable (fun x => (fsRealTest hφ hc : EuclideanSpace ℝ (Fin n) → ℂ) x * F x) :=
    hφL.integrable_mul hFL
  have hpair : (∫ x, (fsRealTest hφ hc : EuclideanSpace ℝ (Fin n) → ℂ) x * F x)
      = -↑(∫ x, (fderiv ℝ φ x) m * g x) := by
    rw [← fs_lpDist_apply, ← hF]
    exact fs_lineDerivOp_apply_realTest hg hφ hc m
  have him : (∫ x, (fsRealTest hφ hc : EuclideanSpace ℝ (Fin n) → ℂ) x * F x).im = 0 := by
    rw [hpair]
    simp
  have hswap : (∫ x, (fsRealTest hφ hc : EuclideanSpace ℝ (Fin n) → ℂ) x * F x).im
      = ∫ x, φ x * (F x).im := by
    conv_lhs => rw [← Complex.imCLM_apply]
    rw [← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [fsRealTest_coe, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
  calc ∫ x, φ x • (fun x => (F x).im) x = ∫ x, φ x * (F x).im := by
        exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul])
    _ = (∫ x, (fsRealTest hφ hc : EuclideanSpace ℝ (Fin n) → ℂ) x * F x).im := hswap.symm
    _ = 0 := him

/-- 若 `L²` 复值函数 `F` 与实值函数的复值化几乎处处相等，则它们在 `L²` 中相等。 -/
theorem fs_fsCplx_eq_of_ae {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 volume)
    {F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (h : ∀ᵐ x, F x = (g x : ℂ)) : fsCplx hg = F := by
  apply Lp.ext
  filter_upwards [fsCplx_coeFn hg, h] with x h1 h2
  rw [h1, h2]

/-- 实值分布导数的实值代表：若 `∂_{eᵢ} (g : 𝓢')` 由 `L²` 函数 `F` 表示，则存在实值 `g'` 及
`hg' : MemLp g' 2`，使 `F` 是 `g'` 的复值化，且 `g'` 是 `g` 沿 `eᵢ` 的弱导数。 -/
theorem fs_lineDeriv_real_rep {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 volume)
    {i : Fin n} {F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hF : ∂_{(EuclideanSpace.single i (1 : ℝ))} (fsDist hg)
      = (F : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) :
    ∃ (g' : EuclideanSpace ℝ (Fin n) → ℝ) (hg' : MemLp g' 2 volume),
      (F : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = fsDist hg' ∧ HasWeakDeriv g g' i := by
  have him := fs_lineDeriv_im_eq_zero hg hF
  set g' : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (F x).re with hg'_def
  have hg'L : MemLp g' 2 volume := by
    have h := Complex.reCLM.comp_memLp (p := 2) (μ := volume) F
    simpa [Function.comp_def, hg'_def] using h
  have hae : ∀ᵐ x, F x = (g' x : ℂ) := by
    filter_upwards [him] with x hx
    rw [hg'_def]
    rw [← Complex.re_add_im (F x), hx]
    simp
  have hFeq : (F : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = fsDist hg'L := by
    rw [fsDist, fs_fsCplx_eq_of_ae hg'L hae]
  refine ⟨g', hg'L, hFeq, ?_⟩
  refine (hasWeakDeriv_iff_lineDerivOp hg hg'L i).mpr ?_
  rw [← hFeq]
  exact hF

/-! ### 分布导数的可交换性与迭代分布导数 -/

/-- `fsDist` 与 `L²` 成员性的证明无关：同一个函数的两条 `MemLp` 证明给出同一个分布。 -/
theorem fs_fsDist_congr {u : EuclideanSpace ℝ (Fin n) → ℝ} (h1 h2 : MemLp u 2 volume) :
    fsDist h1 = fsDist h2 := by
  rw [Subsingleton.elim h1 h2]

/-- **分布的方向导数可交换**：`∂_m ∂_m' U = ∂_m' ∂_m U`。

证明走 Fourier 乘子：两次 `∂_m` 都是乘 `⟪·,m⟫` 的乘子复合，而符号乘法可交换。 -/
theorem fs_lineDerivOp_lineDerivOp (U : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (m m' : EuclideanSpace ℝ (Fin n)) :
    ∂_{m} (∂_{m'} U) = ∂_{m'} (∂_{m} U) := by
  conv_lhs => rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM m (∂_{m'} U)]
  conv_rhs => rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM m' (∂_{m} U)]
  conv_lhs => rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM m' U]
  conv_rhs => rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM m U]
  simp only [map_smul, smul_smul]
  congr 1
  rw [TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (F := ℂ)
        (g₁ := fun x => (inner ℝ x m' : ℂ)) (g₂ := fun x => (inner ℝ x m : ℂ))
        (by fun_prop) (by fun_prop),
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (F := ℂ)
        (g₁ := fun x => (inner ℝ x m : ℂ)) (g₂ := fun x => (inner ℝ x m' : ℂ))
        (by fun_prop) (by fun_prop)]
  congr 1
  congr 1
  funext x
  simp only [Pi.mul_apply]
  ring

/-- 迭代分布导数与「先求一次导」可交换：`fsIterDeriv (∂_i U) is = fsIterDeriv U (i :: is)`。 -/
theorem fsIterDeriv_lineDerivOp (U : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (i : Fin n) :
    ∀ is : MultiIndex n,
      fsIterDeriv (∂_{(EuclideanSpace.single i (1 : ℝ))} U) is
        = fsIterDeriv U (i :: is) := by
  intro is
  induction is with
  | nil => rfl
  | cons j is ih =>
      rw [fsIterDeriv_cons, ih, fsIterDeriv_cons, fsIterDeriv_cons]
      exact fs_lineDerivOp_lineDerivOp _ _ _

/-- **`W^{k,2}` 中函数的迭代分布导数就是对应代表元的分布**：
`fsIterDeriv (fsDist hu) is = fsDist hg` 对任意满足 `HasWeakDerivMulti u is g` 的 `g` 成立。

证明对 `is` 归纳，每一步用桥接定理 `hasWeakDeriv_iff_lineDerivOp` 把分布导数换回弱导数，
并用弱导数唯一性 `HasWeakDerivMulti.ae_eq` 对齐不同代表元的 `L²` 成员性。 -/
theorem fs_iterDeriv_eq_fsDist {m : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) (h : MemWkpOn 2 m Set.univ u) :
    ∀ (is : MultiIndex n), is.length ≤ m →
      ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : MemLp g 2 volume),
        HasWeakDerivMulti u is g → fsIterDeriv (fsDist hu) is = fsDist hg := by
  intro is
  induction is with
  | nil =>
      intro _ g hg hgm
      obtain rfl : g = u := hgm
      exact fs_fsDist_congr hu hg
  | cons i is ih =>
      intro his g hg hgm
      obtain ⟨g', hg'm, hg'w⟩ := hgm
      have his' : is.length ≤ m := by
        have := his
        rw [List.length_cons] at this
        omega
      obtain ⟨g'', hg''m, hg''L⟩ := h is his'
      have hg''L' : MemLp g'' 2 volume := by simpa [Measure.restrict_univ] using hg''L
      have hae : g' =ᵐ[volume] g'' := HasWeakDerivMulti.ae_eq hg'm hg''m
      have hg'L : MemLp g' 2 volume := hg''L'.ae_eq hae.symm
      have hIH := ih his' g' hg'L hg'm
      rw [fsIterDeriv_cons, hIH]
      exact (hasWeakDeriv_iff_lineDerivOp hg'L hg i).mp hg'w

/-- **`W^{k,2}` 中函数的每个低阶迭代分布导数都由 `L²` 函数表示**。 -/
theorem fs_memWkpOn_iterDeriv_lp {m : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) (h : MemWkpOn 2 m Set.univ u)
    (is : MultiIndex n) (his : is.length ≤ m) :
    ∃ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      fsIterDeriv (fsDist hu) is = (F : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  obtain ⟨g, hgm, hgL⟩ := h is his
  have hgL' : MemLp g 2 volume := by simpa [Measure.restrict_univ] using hgL
  exact ⟨fsCplx hgL', (fs_iterDeriv_eq_fsDist hu h is his g hgL' hgm).trans rfl⟩

/-- **由迭代分布导数的 `L²` 表示得到 `W^{k,2}`**：若 `u` 的所有 `|is| ≤ k` 迭代分布导数
`fsIterDeriv (fsDist hu) is` 都由 `L²` 函数表示，则 `u ∈ W^{k,2}(ℝⁿ)`。

这是 `(⇐)` 方向的核心：对 `is` 归纳，用 `fs_lineDeriv_real_rep` 把每个 `L²` 表示
「实值化」并搬回弱导数。 -/
theorem fs_memWkpOn_of_iterDeriv_lp {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume)
    (h : ∀ is : MultiIndex n, is.length ≤ k →
      ∃ F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
        fsIterDeriv (fsDist hu) is = (F : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) :
    MemWkpOn 2 k Set.univ u := by
  have key : ∀ is : MultiIndex n, is.length ≤ k →
      ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : MemLp g 2 volume),
        HasWeakDerivMulti u is g ∧ fsIterDeriv (fsDist hu) is = fsDist hg := by
    intro is
    induction is with
    | nil =>
        intro _
        exact ⟨u, hu, hasWeakDerivMulti_nil u, rfl⟩
    | cons i is ih =>
        intro his
        have his' : is.length ≤ k := by
          have hh := his
          rw [List.length_cons] at hh
          omega
        obtain ⟨g, hgL, hgm, hgeq⟩ := ih his'
        obtain ⟨F, hF⟩ := h (i :: is) his
        obtain ⟨g', hg'L, hFeq, hweak⟩ := fs_lineDeriv_real_rep hgL (i := i) (F := F) (by
          rw [← hF, fsIterDeriv_cons, hgeq])
        refine ⟨g', hg'L, ⟨g, hgm, hweak⟩, ?_⟩
        rw [hF, hFeq]
  intro is his
  obtain ⟨g, hgL, hgm, _⟩ := key is his
  exact ⟨g, hgm, by simpa [Measure.restrict_univ] using hgL⟩

/-- **`H^k` 的 Fourier 刻画（(⇐) 方向）**：若 `u ∈ L²` 且
`(1+|ξ|²)^{k/2} 𝓕u ∈ L²`（即 `u ∈ H^k` 的 Fourier 刻画条件成立），
则 `u ∈ W^{k,2}(ℝⁿ)`。 -/
theorem fs_memSobolev_implies_memWkpOn {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume)
    (h : TemperedDistribution.MemSobolev (k : ℝ) 2 (fsDist hu)) :
    MemWkpOn 2 k Set.univ u :=
  fs_memWkpOn_of_iterDeriv_lp hu (fun is his => fs_memSobolev_iterDeriv_exists_lp h (by exact_mod_cast his))

/-! ### 乘子代数 -/

/-- 连续线性算子的有限和在一点处的取值等于各算子取值之和。 -/
theorem fs_sum_clm_apply {ι : Type*} (s : Finset ι)
    (A : ι → 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∑ i ∈ s, A i) f = ∑ i ∈ s, A i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- 分布上的 Fourier 乘子对符号可加。 -/
theorem fs_fmCLM_add {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg₁ : g₁.HasTemperateGrowth) (hg₂ : g₂.HasTemperateGrowth)
    (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ (g₁ + g₂) f
      = TemperedDistribution.fourierMultiplierCLM ℂ g₁ f
        + TemperedDistribution.fourierMultiplierCLM ℂ g₂ f := by
  rw [TemperedDistribution.fourierMultiplierCLM_apply,
    TemperedDistribution.fourierMultiplierCLM_apply,
    TemperedDistribution.fourierMultiplierCLM_apply,
    TemperedDistribution.smulLeftCLM_add hg₁ hg₂, add_apply]
  exact map_add _ _ _

/-- 分布上的 Fourier 乘子对符号的有限和可加。 -/
theorem fs_fmCLM_sum {ι : Type*} (s : Finset ι) {g : ι → EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : ∀ i ∈ s, (g i).HasTemperateGrowth) (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ (fun ξ => ∑ i ∈ s, g i ξ) f
      = ∑ i ∈ s, TemperedDistribution.fourierMultiplierCLM ℂ (g i) f := by
  have h := TemperedDistribution.fourierMultiplierCLM_sum (F := ℂ) (s := s) (g := g) hg
  rw [h, fs_sum_clm_apply]

/-- `MemSobolev` 对有限和封闭。 -/
theorem fs_memSobolev_finset_sum {ι : Type*} (s : Finset ι) {k : ℝ}
    {G : ι → 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (h : ∀ i ∈ s, TemperedDistribution.MemSobolev k 2 (G i)) :
    TemperedDistribution.MemSobolev k 2 (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- **Bessel 权的精确分解**：`(1+|ξ|²)^{\frac{1}{2}} = m₀(ξ) + Σᵢ ξᵢ² m₀(ξ)`，
其中 `m₀(ξ) = (1+|ξ|²)^{-\frac{1}{2}}`。

这是归纳步的关键：`(1+|ξ|²)^{(k+1)/2} = (1+|ξ|²)^{\frac{1}{2}}·(1+|ξ|²)^{k/2}`，
而右端每一项要么乘有界符号 `m₀`，要么是 `ξᵢ² m₀ = ξᵢ·(ξᵢ m₀)`（一阶导数乘有界符号）。 -/
theorem fs_symbol_split (ξ : EuclideanSpace ℝ (Fin n)) :
    Complex.ofReal ((1 + ‖ξ‖ ^ 2 : ℝ) ^ ((1 : ℝ) / 2))
      = Complex.ofReal ((1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ))
        + ∑ i : Fin n, Complex.ofReal
            (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ))
              * inner ℝ ξ (EuclideanSpace.single i (1 : ℝ))
              * ((1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ))) := by
  rw [← Complex.ofReal_sum, ← Complex.ofReal_add]
  congr 1
  have hsq : ∑ i : Fin n,
      inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) * inner ℝ ξ (EuclideanSpace.single i (1 : ℝ))
        = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [EuclideanSpace.inner_single_right]
    simp [sq]
  have hsum2 : ∑ i : Fin n,
      inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) * inner ℝ ξ (EuclideanSpace.single i (1 : ℝ))
        * ((1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ))
      = ‖ξ‖ ^ 2 * ((1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ)) := by
    rw [← Finset.sum_mul, hsq]
  rw [hsum2]
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  calc (1 + ‖ξ‖ ^ 2 : ℝ) ^ ((1 : ℝ) / 2)
      = (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 + 1 : ℝ) := by norm_num
    _ = (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_add hpos _ _
    _ = (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2 : ℝ) := by rw [Real.rpow_one]
    _ = (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ)
          + ‖ξ‖ ^ 2 * ((1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ)) := by ring

/-! ### 弱导数把 `W^{k+1,2}` 送进 `W^{k,2}` -/

/-- **弱导数降阶**：`W^{k+1,2}` 中函数沿 `eᵢ` 的弱导数属于 `W^{k,2}`。

证明不用「混合偏导可交换」：直接对 `g` 的迭代分布导数验证 `L²` 表示——
由 `fs_iterDeriv_eq_fsDist` 与 `fsIterDeriv_lineDerivOp`，
`fsIterDeriv (fsDist hg) is = fsIterDeriv (∂ᵢ (fsDist hu)) is = fsIterDeriv (fsDist hu) (i :: is)`，
后者由 `fs_memWkpOn_iterDeriv_lp` 给出。 -/
theorem fs_weakDeriv_memWkpOn {k : ℕ} {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn 2 (k + 1) Set.univ u) {i : Fin n}
    (hweak : HasWeakDeriv u g i) (hg : MemLp g 2 volume) :
    MemWkpOn 2 k Set.univ g := by
  obtain ⟨u0, hu0m, hu0L⟩ := h [] (Nat.zero_le (k + 1))
  have hu0eq : u0 = u := hu0m
  have hu : MemLp u 2 volume := by
    rw [← hu0eq]
    simpa [Measure.restrict_univ] using hu0L
  have hweak' : ∂_{(EuclideanSpace.single i (1 : ℝ))} (fsDist hu) = fsDist hg :=
    (hasWeakDeriv_iff_lineDerivOp hu hg i).mp hweak
  refine fs_memWkpOn_of_iterDeriv_lp hg (fun is his => ?_)
  rw [← hweak', fsIterDeriv_lineDerivOp]
  exact fs_memWkpOn_iterDeriv_lp hu h (i :: is) (by
    simp only [List.length_cons]
    omega)

/-! ### 一步提升：`H^k` 加一阶导数给出 `H^{k+1}` -/

set_option maxHeartbeats 4000000 in
/-- **一步提升**：若 `f ∈ H^k` 且 `f` 的每个一阶分布导数都落在 `H^k` 中，则 `f ∈ H^{k+1}`。

证明：`besselPotential 1 f = m₀·f + Σᵢ ξᵢ²m₀·f`（`fs_symbol_split`），
其中 `m₀ = (1+|ξ|²)^{-\frac{1}{2}}` 有界、`ξᵢ m₀` 也有界，
而 `ξᵢ` 的乘子就是 `(2πi)^{-1}·∂ᵢ`；各项都在 `H^k` 中，故其和也在 `H^k` 中，
再由 `memSobolev_besselPotential_iff` 得 `f ∈ H^{k+1}`。 -/
theorem fs_memSobolev_succ {k : ℕ} {f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)}
    (h0 : TemperedDistribution.MemSobolev (k : ℝ) 2 f)
    (h1 : ∀ i : Fin n, TemperedDistribution.MemSobolev (k : ℝ) 2
      (∂_{(EuclideanSpace.single i (1 : ℝ))} f)) :
    TemperedDistribution.MemSobolev ((k : ℝ) + 1) 2 f := by
  set m0 : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun ξ => Complex.ofReal ((1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ)) with hm0
  set mi : Fin n → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun i ξ => Complex.ofReal (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ))
      * inner ℝ ξ (EuclideanSpace.single i (1 : ℝ))
      * ((1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ))) with hmi
  have htg0 : Function.HasTemperateGrowth m0 := by rw [hm0]; fun_prop
  have htgi : ∀ i, Function.HasTemperateGrowth (mi i) := by intro i; rw [hmi]; fun_prop
  have htgsum :
      Function.HasTemperateGrowth (fun ξ : EuclideanSpace ℝ (Fin n) => ∑ i : Fin n, mi i ξ) :=
    Function.HasTemperateGrowth.sum (fun i _ => htgi i)
  have hW : (fun ξ : EuclideanSpace ℝ (Fin n) =>
      Complex.ofReal ((1 + ‖ξ‖ ^ 2 : ℝ) ^ ((1 : ℝ) / 2)))
      = m0 + fun ξ => ∑ i : Fin n, mi i ξ := by
    funext ξ
    rw [Pi.add_apply, hm0]
    exact fs_symbol_split ξ
  have hmi_mem : ∀ i : Fin n, TemperedDistribution.MemSobolev (k : ℝ) 2
      (TemperedDistribution.fourierMultiplierCLM ℂ (mi i) f) := by
    intro i
    set a : EuclideanSpace ℝ (Fin n) → ℂ :=
      fun ξ => (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℂ) with ha
    set b : EuclideanSpace ℝ (Fin n) → ℂ :=
      fun ξ => Complex.ofReal (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ))
        * ((1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ))) with hbm
    have hmidecomp : mi i = a * b := by
      funext ξ
      rw [hmi, Pi.mul_apply, ha, hbm]
      simp only [Complex.ofReal_mul]
      ring
    have hcomp : TemperedDistribution.fourierMultiplierCLM ℂ (mi i) f
        = TemperedDistribution.fourierMultiplierCLM ℂ b
            (TemperedDistribution.fourierMultiplierCLM ℂ a f) := by
      rw [hmidecomp, ← TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (F := ℂ) (g₁ := a) (g₂ := b) (by rw [ha]; fun_prop) (by rw [hbm]; fun_prop) f]
    have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero h2 hpi) Complex.I_ne_zero
    have hlin : TemperedDistribution.fourierMultiplierCLM ℂ a f
        = ((2 * (Real.pi : ℂ) * Complex.I))⁻¹ • ∂_{(EuclideanSpace.single i (1 : ℝ))} f := by
      rw [ha]
      rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM]
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hbound : ∃ C, ∀ ξ : EuclideanSpace ℝ (Fin n), ‖b ξ‖ ≤ C := by
      refine ⟨1, fun ξ => ?_⟩
      have hs : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
      have hnn : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (le_of_lt hs) _
      have hinner : |inner ℝ ξ (EuclideanSpace.single i (1 : ℝ))| ≤ ‖ξ‖ := by
        have h := abs_real_inner_le_norm ξ (EuclideanSpace.single i (1 : ℝ))
        simpa using h
      have hle : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2 : ℝ) ^ ((1 : ℝ) / 2) := by
        have ht : (0 : ℝ) ≤ ‖ξ‖ := norm_nonneg ξ
        calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq ht).symm
          _ = (‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
          _ ≤ (1 + ‖ξ‖ ^ 2 : ℝ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h2 : ‖ξ‖ * (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := by
        calc ‖ξ‖ * (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ)
            ≤ (1 + ‖ξ‖ ^ 2 : ℝ) ^ ((1 : ℝ) / 2) * (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hle hnn
          _ = 1 := by
              rw [← Real.rpow_add hs, show (1 : ℝ) / 2 + (-1 / 2 : ℝ) = 0 by norm_num,
                Real.rpow_zero]
      rw [hbm]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact le_trans (mul_le_mul_of_nonneg_right hinner hnn) h2
    have hb_mem : TemperedDistribution.MemSobolev (k : ℝ) 2
        (TemperedDistribution.fourierMultiplierCLM ℂ a f) := by
      rw [hlin]
      exact TemperedDistribution.MemSobolev.smul _ (h1 i)
    rw [hcomp]
    exact TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_bounded hb_mem
      (by rw [hbm]; fun_prop) hbound
  have h0mem : TemperedDistribution.MemSobolev (k : ℝ) 2
      (TemperedDistribution.fourierMultiplierCLM ℂ m0 f) :=
    TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_bounded h0 htg0
      ⟨1, fun ξ => by
        rw [hm0]
        have hs : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
        have hnn : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-1 / 2 : ℝ) :=
          Real.rpow_nonneg (le_of_lt hs) _
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖ξ‖])
          (by norm_num : (-1 / 2 : ℝ) ≤ 0)⟩
  have hb : TemperedDistribution.MemSobolev (k : ℝ) 2
      (TemperedDistribution.fourierMultiplierCLM ℂ m0 f
        + ∑ i : Fin n, TemperedDistribution.fourierMultiplierCLM ℂ (mi i) f) :=
    h0mem.add (fs_memSobolev_finset_sum Finset.univ (fun i _ => hmi_mem i))
  rw [show (k : ℝ) + 1 = 1 + (k : ℝ) by ring,
    ← TemperedDistribution.memSobolev_besselPotential_iff (s := (k : ℝ)) (r := 1) (p := 2) (f := f)]
  rw [show TemperedDistribution.besselPotential (EuclideanSpace ℝ (Fin n)) ℂ 1 f
      = TemperedDistribution.fourierMultiplierCLM ℂ
          (fun ξ => Complex.ofReal ((1 + ‖ξ‖ ^ 2 : ℝ) ^ ((1 : ℝ) / 2))) f from rfl]
  rw [hW, fs_fmCLM_add htg0 htgsum, fs_fmCLM_sum Finset.univ (fun i _ => htgi i) f]
  exact hb

/-! ### (⇒) 方向：`W^{k,2}(ℝⁿ) ⊆ H^k` -/

set_option maxHeartbeats 4000000 in
/-- **逐阶提升（对 `k` 归纳的辅助函数）**：
`MemWkpOn 2 k univ u → MemSobolev (k:ℝ) 2 (u : 𝓢')`。

归纳步用 `fs_memSobolev_succ`：需要 `u ∈ H^k` 与 `∂ᵢu ∈ H^k` 两条，
前者由归纳假设给出，后者由「弱导数降阶」`fs_weakDeriv_memWkpOn` + 归纳假设给出，
再用桥接定理 `hasWeakDeriv_iff_lineDerivOp` 把 `∂ᵢ (u : 𝓢')` 换成弱导数的分布。 -/
theorem fs_forward_aux (k : ℕ) : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
    (hu : MemLp u 2 volume) → MemWkpOn 2 k Set.univ u →
      TemperedDistribution.MemSobolev (k : ℝ) 2 (fsDist hu) := by
  induction k with
  | zero =>
      intro u hu _
      exact ⟨fsCplx hu, by simp [fsDist]⟩
  | succ k ih =>
      intro u hu h
      have hk : MemWkpOn 2 k Set.univ u := h.mono (Nat.le_succ k)
      have h0 : TemperedDistribution.MemSobolev (k : ℝ) 2 (fsDist hu) := ih u hu hk
      have h1 : ∀ i : Fin n, TemperedDistribution.MemSobolev (k : ℝ) 2
          (∂_{(EuclideanSpace.single i (1 : ℝ))} (fsDist hu)) := by
        intro i
        obtain ⟨g, hgm, hgL⟩ := h [i] (by simp)
        have hgL' : MemLp g 2 volume := by simpa [Measure.restrict_univ] using hgL
        obtain ⟨g', hg'eq, hwg⟩ := hgm
        rw [hg'eq] at hwg
        have hwkp : MemWkpOn 2 k Set.univ g := fs_weakDeriv_memWkpOn h hwg hgL'
        have hMs : TemperedDistribution.MemSobolev (k : ℝ) 2 (fsDist hgL') :=
          ih g hgL' hwkp
        have hbr : ∂_{(EuclideanSpace.single i (1 : ℝ))} (fsDist hu) = fsDist hgL' :=
          (hasWeakDeriv_iff_lineDerivOp hu hgL' i).mp hwg
        exact hbr ▸ hMs
      have hstep : TemperedDistribution.MemSobolev ((k : ℝ) + 1) 2 (fsDist hu) :=
        fs_memSobolev_succ (k := k) (f := fsDist hu) h0 h1
      rw [Nat.cast_succ]
      exact hstep

/-- **`H^k` 的 Fourier 刻画，(⇒) 方向**：`u ∈ W^{k,2}(ℝⁿ)（即所有 `|α| ≤ k` 的弱导数
都在 `L²` 中）蕴含 `u ∈ H^k`，即 `(1+|ξ|²)^{k/2} 𝓕u ∈ L²(ℝⁿ)`。 -/
theorem fourierCharacterizationHk_forward {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) (h : MemWkpOn 2 k Set.univ u) :
    TemperedDistribution.MemSobolev (k : ℝ) 2 (fsDist hu) :=
  fs_forward_aux k u hu h

/-- **`H^k(ℝⁿ)` 的 Fourier 刻画**（`theorem:Fourier刻画Hk-严谨`）：设
`u ∈ L²(ℝⁿ)`。则 `u ∈ W^{k,2}(ℝⁿ)` 当且仅当 `(1+|ξ|²)^{k/2} 𝓕u ∈ L²(ℝⁿ)`，
后者用 mathlib 的 Bessel 位势 Sobolev 空间表述为
`TemperedDistribution.MemSobolev k 2 (u : 𝓢')`。

`(⇐)` 方向：`fs_memSobolev_implies_memWkpOn`；`(⇒)` 方向：
`fourierCharacterizationHk_forward`。两者均已严格证明（零 `sorry`）。 -/
theorem fourierCharacterizationHk {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) :
    MemWkpOn 2 k Set.univ u ↔
      TemperedDistribution.MemSobolev (k : ℝ) 2 (fsDist hu) :=
  ⟨fourierCharacterizationHk_forward hu, fun h => fs_memSobolev_implies_memWkpOn hu h⟩

end LeanProject.PDE
