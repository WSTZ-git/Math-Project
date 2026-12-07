import MathNote.PDE.Ch05.S05d_HalfSpaceTrace
import MathNote.PDE.Trace.BoundaryTools

/-!
# §5.5 半空间 Gauss–Green（Step 6）与高阶零迹（Step 7）

对应 LaTeX：`contents/Chapter-05/section-05.tex`

* 第 327–349 行：`T_m^+` 的算子化（`eq:ch05-证明-半空间迹估计`）；
* 第 487–547 行：Step 6（Gauss–Green 公式与半空间零延拓）；
* 第 549–666 行：Step 7（半空间高阶零迹，`eq:ch05-证明-高阶零迹`）。

## 本文件的四个部分

1. **切向散度定理**：`u ∈ C^1_c(ℝⁿ)`、`k ≠ i` 时 `∫_{xᵢ>0} ∂_k u = 0`。
   路线是沿 `e_k` 的平移不变性 + 一元微积分基本定理（不用旋转）。
2. **Step 6 半空间 Gauss–Green**：对 `v ∈ W^{1,p}(ℝⁿ₊)`、`φ ∈ C_c^∞(ℝⁿ)`，
   切向 `∫₊ ∂_k v φ = -∫₊ v ∂_k φ`；法向多出边界项，由迹算子给出。
3. **`T_m^+` 的算子化**：Cauchy 估计 + `L^p` 完备性。
4. **Step 7**：`T_m^+ v = 0` 且 `spt v` 紧含于 `ℝⁿ₊` 时 `v ∈ W^{m,p}_0(ℝⁿ₊)`。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 0. 配对：`L^p` 收敛蕴含积分收敛 -/

/-- **Hölder 积分界（`eLpNorm` 形式）**：`‖∫ f·g‖ ≤ ‖f‖_{Lᵖ}‖g‖_{Lᑫ}`。

这是「`L^p` 收敛 ⟹ 积分收敛」的核心工具，`p`、`q` 是 Hölder 共轭指数。 -/
theorem norm_integral_mul_le_eLpNorm {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {p q : ℝ≥0∞} [h : ENNReal.HolderTriple p q 1] {f g : α → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    ENNReal.ofReal ‖∫ x, f x * g x ∂μ‖ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have hfg : MemLp (fun x => f x * g x) 1 μ := MemLp.mul hf hg
  have h3 : eLpNorm (fun x => f x * g x) 1 μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm (fun a b : ℝ => a * b) 1
      (by fun_prop) hf.aestronglyMeasurable hg.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp)
  calc ENNReal.ofReal ‖∫ x, f x * g x ∂μ‖
      ≤ ENNReal.ofReal (∫ x, ‖f x * g x‖ ∂μ) := ENNReal.ofReal_le_ofReal
        (norm_integral_le_integral_norm _)
    _ = eLpNorm (fun x => f x * g x) 1 μ := by
        rw [← ENNReal.ofReal_toReal hfg.eLpNorm_ne_top, toReal_eLpNorm,
          lpNorm_one_eq_integral_norm hfg.aestronglyMeasurable]
    _ ≤ eLpNorm f p μ * eLpNorm g q μ := h3

/-- **`L^p` 收敛蕴含积分收敛**：若 `F m → f` 在 `L^p` 中、`g ∈ L^q`（`p`、`q` Hölder 共轭），
则 `∫ F m · g → ∫ f · g`。 -/
theorem tendsto_integral_mul_of_tendsto_eLpNorm_gen {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} {p q : ℝ≥0∞} [h : ENNReal.HolderTriple p q 1]
    {F : ℕ → α → ℝ} {f g : α → ℝ}
    (hF : ∀ m, MemLp (F m) p μ) (hf : MemLp f p μ) (hg : MemLp g q μ)
    (hconv : Tendsto (fun m => eLpNorm (fun x => F m x - f x) p μ) atTop (nhds 0)) :
    Tendsto (fun m => ∫ x, F m x * g x ∂μ) atTop (nhds (∫ x, f x * g x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmem : ∀ m, MemLp (fun x => F m x - f x) p μ := fun m => (hF m).sub hf
  have hconv' : Tendsto (fun m => (eLpNorm (fun x => F m x - f x) p μ).toReal) atTop (nhds 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun m => (hmem m).eLpNorm_ne_top)).mpr hconv
  have hbound : ∀ m, ‖(∫ x, F m x * g x ∂μ) - ∫ x, f x * g x ∂μ‖
      ≤ (eLpNorm (fun x => F m x - f x) p μ).toReal * (eLpNorm g q μ).toReal := by
    intro m
    have h1 : Integrable (fun x => F m x * g x) μ :=
      memLp_one_iff_integrable.mp (MemLp.mul (hF m) hg)
    have h2 : Integrable (fun x => f x * g x) μ :=
      memLp_one_iff_integrable.mp (MemLp.mul hf hg)
    have hsub : (∫ x, F m x * g x ∂μ) - ∫ x, f x * g x ∂μ
        = ∫ x, (F m x - f x) * g x ∂μ := by
      rw [← integral_sub h1 h2]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hsub]
    have h3 := norm_integral_mul_le_eLpNorm (hmem m) hg
    rw [ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top (hmem m).eLpNorm_ne_top hg.eLpNorm_ne_top)] at h3
    rwa [ENNReal.toReal_mul] at h3
  have hlim : Tendsto (fun m =>
      (eLpNorm (fun x => F m x - f x) p μ).toReal * (eLpNorm g q μ).toReal) atTop (nhds 0) := by
    have := hconv'.mul_const ((eLpNorm g q μ).toReal)
    simpa using this
  exact squeeze_zero (fun m => norm_nonneg _) hbound hlim


/-- 单个坐标的链式法则：deriv (h ∘ (·ⱼ)) x v = deriv h (xⱼ) * vⱼ。 -/
theorem fderiv_comp_coord_apply_gen {h : ℝ → ℝ} (hh : Differentiable ℝ h) (x : traceRn n)
    (j : Fin n) (v : traceRn n) :
    fderiv ℝ (fun y : traceRn n => h (y j)) x v = deriv h (x j) * (v j) := by
  have hcomp : fderiv ℝ (fun y : traceRn n => h (y j)) x
      = (fderiv ℝ h (x j)).comp (fderiv ℝ (fun y : traceRn n => y j) x) := by
    have h1 : DifferentiableAt ℝ (fun y : traceRn n => y j) x := by fun_prop
    have h2 : DifferentiableAt ℝ h ((fun y : traceRn n => y j) x) := hh.differentiableAt
    have h := fderiv_comp (x := x) h2 h1
    simpa [Function.comp_def] using h
  rw [hcomp, ContinuousLinearMap.comp_apply]
  have h2 : (fderiv ℝ (fun y : traceRn n => y j) x) v = v j := by
    rw [show fderiv ℝ (fun y : traceRn n => y j) x
        = (EuclideanSpace.proj j : traceRn n →L[ℝ] ℝ) from
      (EuclideanSpace.proj j : traceRn n →L[ℝ] ℝ).fderiv]
    rfl
  rw [h2]
  have hsm : (fderiv ℝ h (x j)) (v j) = (v j) • ((fderiv ℝ h (x j)) (1 : ℝ)) := by
    conv_lhs => rw [show v j = (v j) • (1 : ℝ) by simp]
    rw [ContinuousLinearMap.map_smul]
  rw [hsm, smul_eq_mul, mul_comm]
  rfl

/-! ## 1. 半空间的截断函数 -/

/-- 半空间截断 `χ_m(x) = smoothTransition (m·xᵢ - 1)`：在 `{m·xᵢ ≤ 1}` 上为 `0`，
在 `{2 ≤ m·xᵢ}` 上为 `1`，取值于 `[0,1]`，且 `tsupport χ_m ⊆ {xᵢ > 0}`。 -/
noncomputable def halfSpaceCutoff (i : Fin n) (m : ℕ) : traceRn n → ℝ :=
  fun x => Real.smoothTransition ((m : ℝ) * x i - 1)

theorem halfSpaceCutoff_def (i : Fin n) (m : ℕ) :
    halfSpaceCutoff (n := n) i m
      = fun x : traceRn n => Real.smoothTransition ((m : ℝ) * x i - 1) := rfl

theorem contDiff_halfSpaceCutoff (i : Fin n) (m : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (halfSpaceCutoff (n := n) i m) := by
  rw [halfSpaceCutoff_def]
  refine Real.smoothTransition.contDiff.comp ?_
  fun_prop

theorem halfSpaceCutoff_nonneg (i : Fin n) (m : ℕ) (x : traceRn n) :
    0 ≤ halfSpaceCutoff (n := n) i m x :=
  Real.smoothTransition.nonneg _

theorem halfSpaceCutoff_le_one (i : Fin n) (m : ℕ) (x : traceRn n) :
    halfSpaceCutoff (n := n) i m x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- `m·xᵢ ≤ 1` 时截断为 `0`。 -/
theorem halfSpaceCutoff_eq_zero {i : Fin n} {m : ℕ} {x : traceRn n}
    (hx : (m : ℝ) * x i - 1 ≤ 0) : halfSpaceCutoff (n := n) i m x = 0 :=
  Real.smoothTransition.zero_of_nonpos hx

/-- `2 ≤ m·xᵢ` 时截断为 `1`。 -/
theorem halfSpaceCutoff_eq_one {i : Fin n} {m : ℕ} {x : traceRn n}
    (hx : 1 ≤ (m : ℝ) * x i - 1) : halfSpaceCutoff (n := n) i m x = 1 :=
  Real.smoothTransition.one_of_one_le hx

/-- 截断函数的支集含于半空间 `{xᵢ > 0}`（`m ≥ 1`）。 -/
theorem tsupport_halfSpaceCutoff_subset {i : Fin n} {m : ℕ} (hm : 0 < m) :
    tsupport (halfSpaceCutoff (n := n) i m) ⊆ traceHalfSpaceAt i := by
  have hsupp : Function.support (halfSpaceCutoff (n := n) i m)
      ⊆ {x : traceRn n | 0 ≤ (m : ℝ) * x i - 1} := by
    intro x hx
    by_contra hcon
    rw [Set.mem_ofPred_eq, not_le] at hcon
    exact hx (halfSpaceCutoff_eq_zero (le_of_lt hcon))
  have hclosed : IsClosed {x : traceRn n | 0 ≤ (m : ℝ) * x i - 1} := by
    apply isClosed_le
    · exact continuous_const
    · fun_prop
  have hts : tsupport (halfSpaceCutoff (n := n) i m)
      ⊆ {x : traceRn n | 0 ≤ (m : ℝ) * x i - 1} :=
    closure_minimal hsupp hclosed
  intro x hx
  have h1 : 0 ≤ (m : ℝ) * x i - 1 := hts hx
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  show 0 < x i
  nlinarith

/-- 截断函数沿切向 `e_k`（`k ≠ i`）的方向导数为零。 -/
theorem fderiv_halfSpaceCutoff_apply_of_ne {i k : Fin n} (hik : k ≠ i) (m : ℕ)
    (x : traceRn n) :
    (fderiv ℝ (halfSpaceCutoff (n := n) i m) x) (EuclideanSpace.single k 1) = 0 := by
  have hg : Differentiable ℝ (fun t : ℝ => Real.smoothTransition ((m : ℝ) * t - 1)) := by
    refine (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) |>.comp ?_
    fun_prop
  rw [halfSpaceCutoff_def, fderiv_comp_coord_apply_gen hg x i,
    show (EuclideanSpace.single k (1 : ℝ) : traceRn n) i = 0 by
      have hh : (EuclideanSpace.single k (1 : ℝ) : traceRn n) i
          = (Pi.single k (1 : ℝ) : Fin n → ℝ) i := rfl
      rw [hh, Pi.single_eq_of_ne hik.symm], mul_zero]

/-! ## 2. 切向散度定理（`C¹_c` 情形） -/

/-- 半空间沿切向平移不变：`k ≠ i` 时 `x ↦ x - c·e_k` 保持 `{xᵢ > 0}`。 -/
theorem sub_smul_single_mem_traceHalfSpaceAt_iff {i k : Fin n} (hik : k ≠ i) (c : ℝ)
    (x : traceRn n) :
    x - c • EuclideanSpace.single k 1 ∈ traceHalfSpaceAt i
      ↔ x ∈ traceHalfSpaceAt i := by
  have h0 : (EuclideanSpace.single k (1 : ℝ) : traceRn n) i = 0 := by
    have hh : (EuclideanSpace.single k (1 : ℝ) : traceRn n) i
        = (Pi.single k (1 : ℝ) : Fin n → ℝ) i := rfl
    rw [hh, Pi.single_eq_of_ne hik.symm]
  simp only [traceHalfSpaceAt, Set.mem_ofPred_eq, Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, h0, mul_zero, sub_zero]

/-- **半空间上的切向平移不改变积分**。 -/
theorem integral_halfSpace_comp_sub_smul_single {i k : Fin n} (hik : k ≠ i) (c : ℝ)
    (f : traceRn n → ℝ) :
    ∫ x in traceHalfSpaceAt i, f (x - c • EuclideanSpace.single k 1)
      = ∫ x in traceHalfSpaceAt i, f x := by
  have hmeas : MeasurableSet (traceHalfSpaceAt i) := by
    apply measurableSet_lt <;> fun_prop
  rw [← integral_indicator hmeas, ← integral_indicator hmeas]
  have hcongr : (fun x : traceRn n =>
      (traceHalfSpaceAt i).indicator (fun y => f (y - c • EuclideanSpace.single k 1)) x)
      = fun x => ((traceHalfSpaceAt i).indicator f) (x - c • EuclideanSpace.single k 1) := by
    funext x
    by_cases hx : x ∈ traceHalfSpaceAt i
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_mem ((sub_smul_single_mem_traceHalfSpaceAt_iff hik c x).mpr hx)]
    · rw [Set.indicator_of_notMem hx]
      have hx' : x - c • EuclideanSpace.single k 1 ∉ traceHalfSpaceAt i :=
        fun h => hx ((sub_smul_single_mem_traceHalfSpaceAt_iff hik c x).mp h)
      rw [Set.indicator_of_notMem hx']
  rw [hcongr, integral_sub_right_eq_self]

theorem measurableSet_traceHalfSpaceAt (i : Fin n) : MeasurableSet (traceHalfSpaceAt i) := by
  apply measurableSet_lt <;> fun_prop

/-- 截断函数在半空间外为 `0`。 -/
theorem halfSpaceCutoff_eq_zero_of_notMem {i : Fin n} {m : ℕ} (hm : 0 < m) {x : traceRn n}
    (hx : x ∉ traceHalfSpaceAt i) : halfSpaceCutoff (n := n) i m x = 0 := by
  rw [traceHalfSpaceAt, Set.mem_ofPred_eq, not_lt] at hx
  refine halfSpaceCutoff_eq_zero ?_
  have hm' : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have : (m : ℝ) * x i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm' hx
  linarith

/-- 截断函数沿半空间内的点趋于 `1`。 -/
theorem tendsto_halfSpaceCutoff {i : Fin n} {x : traceRn n} (hx : x ∈ traceHalfSpaceAt i) :
    Tendsto (fun m : ℕ => halfSpaceCutoff (n := n) i m x) atTop (nhds 1) := by
  have hxpos : 0 < x i := hx
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / x i)
  have hN2 : 2 < (N : ℝ) * x i := by
    rw [div_lt_iff₀ hxpos] at hN
    linarith
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : 2 < (m : ℝ) * x i := by nlinarith
  exact (halfSpaceCutoff_eq_one (by linarith)).symm

/-! ## 3. Step 6：半空间上的切向分部积分 -/

/-- **半空间上的切向分部积分**（LaTeX 第 524–528 行，`i < n` 的情形）：

设 `k ≠ i`，`g` 是 `v` 沿 `e_k` 的弱导数，`φ ∈ C_c^∞(ℝⁿ)`，则
`∫_{xᵢ>0} g φ = -∫_{xᵢ>0} v ∂_k φ`。

证明：取截断 `χ_m(x) = smoothTransition(m·xᵢ - 1)`（在 `{xᵢ ≤ 1/m}` 上为 `0`，
在 `{xᵢ ≥ 2/m}` 上为 `1`）。`ψ_m := φχ_m` 是支集含于半空间的试验函数，
`∂_k ψ_m = φ ∂_k χ_m + χ_m ∂_k φ = χ_m ∂_k φ`（因为 `χ_m` 只依赖 `xᵢ`、`k ≠ i`）。
对 `ψ_m` 用弱导数的分部积分，再令 `m → ∞`（控制收敛）。 -/
theorem halfSpace_integral_tangential {v g : traceRn n → ℝ} {i k : Fin n} (hik : k ≠ i)
    (hweak : HasWeakDeriv v g k)
    {φ : traceRn n → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hcφ : HasCompactSupport φ) :
    ∫ x in traceHalfSpaceAt i, g x * φ x
      = - ∫ x in traceHalfSpaceAt i, v x * (fderiv ℝ φ x) (EuclideanSpace.single k 1) := by
  classical
  set dφ : traceRn n → ℝ := fun x => (fderiv ℝ φ x) (EuclideanSpace.single k 1) with hdφ
  have hφdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdφcont : Continuous dφ := by
    rw [hdφ]; exact continuous_fderiv_apply hφ _
  have hg_loc : LocallyIntegrable g volume := hweak.2.1
  have hv_loc : LocallyIntegrable v volume := hweak.1
  -- 关键恒等式（每个 `m`）
  have key : ∀ m : ℕ, 0 < m →
      ∫ x in traceHalfSpaceAt i, g x * (φ x * halfSpaceCutoff i m x)
        = - ∫ x in traceHalfSpaceAt i, v x * (dφ x * halfSpaceCutoff i m x) := by
    intro m hm
    have hχcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (halfSpaceCutoff i m) := contDiff_halfSpaceCutoff i m
    have hχdiff : Differentiable ℝ (halfSpaceCutoff i m) := hχcd.differentiable (by simp)
    have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => φ x * halfSpaceCutoff i m x) := hφ.mul hχcd
    have hψc : HasCompactSupport (fun x => φ x * halfSpaceCutoff i m x) := hcφ.mul_right
    have hweak' := hweak.integral_eq_neg hψcd hψc
    -- 导数公式
    have hder : ∀ x : traceRn n,
        (fderiv ℝ (fun y => φ y * halfSpaceCutoff i m y) x) (EuclideanSpace.single k 1)
          = dφ x * halfSpaceCutoff i m x := by
      intro x
      have h1 : HasFDerivAt (fun y : traceRn n => φ y * halfSpaceCutoff i m y)
          ((φ x) • fderiv ℝ (halfSpaceCutoff i m) x + (halfSpaceCutoff i m x) • fderiv ℝ φ x)
          x := (hφdiff.differentiableAt).hasFDerivAt.mul (hχdiff.differentiableAt).hasFDerivAt
      rw [h1.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        fderiv_halfSpaceCutoff_apply_of_ne hik, mul_zero, zero_add, hdφ, mul_comm]
    -- 局部化：两边都只依赖半空间上的值
    have hloc₁ : ∫ x, g x * (φ x * halfSpaceCutoff i m x)
        = ∫ x in traceHalfSpaceAt i, g x * (φ x * halfSpaceCutoff i m x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [halfSpaceCutoff_eq_zero_of_notMem hm hx, mul_zero, mul_zero])).symm
    have hloc₂ : ∫ x, v x * (fderiv ℝ (fun y => φ y * halfSpaceCutoff i m y) x)
          (EuclideanSpace.single k 1)
        = ∫ x in traceHalfSpaceAt i, v x * (dφ x * halfSpaceCutoff i m x) := by
      have h1 : (fun x => v x * (fderiv ℝ (fun y => φ y * halfSpaceCutoff i m y) x)
            (EuclideanSpace.single k 1))
          = fun x => v x * (dφ x * halfSpaceCutoff i m x) := by
        funext x
        rw [hder x]
      rw [h1]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [halfSpaceCutoff_eq_zero_of_notMem hm hx, mul_zero, mul_zero])).symm
    rw [← hloc₁, ← hloc₂]
    linarith [hweak']
  -- 左端的极限
  have hInt_g : Integrable (fun x => ‖g x * φ x‖) (volume.restrict (traceHalfSpaceAt i)) := by
    have h := (hg_loc.integrable_smul_right_of_hasCompactSupport hφ.continuous hcφ).norm
    have h' : Integrable (fun x => ‖g x * φ x‖) volume := by simpa [smul_eq_mul] using h
    exact h'.integrableOn
  have hInt_v : Integrable (fun x => ‖v x * dφ x‖) (volume.restrict (traceHalfSpaceAt i)) := by
    have h := (hv_loc.integrable_smul_right_of_hasCompactSupport hdφcont
      (hasCompactSupport_fderiv_apply hcφ (EuclideanSpace.single k 1))).norm
    have h' : Integrable (fun x => ‖v x * dφ x‖) volume := by simpa [smul_eq_mul] using h
    exact h'.integrableOn
  have hmeas_g : ∀ m : ℕ, AEStronglyMeasurable
      (fun x => g x * (φ x * halfSpaceCutoff i m x)) (volume.restrict (traceHalfSpaceAt i)) := by
    intro m
    exact (hg_loc.aestronglyMeasurable.mul (hφ.continuous.mul
      (contDiff_halfSpaceCutoff i m).continuous).aestronglyMeasurable).mono_measure
        Measure.restrict_le_self
  have hmeas_v : ∀ m : ℕ, AEStronglyMeasurable
      (fun x => v x * (dφ x * halfSpaceCutoff i m x)) (volume.restrict (traceHalfSpaceAt i)) := by
    intro m
    exact (hv_loc.aestronglyMeasurable.mul (hdφcont.mul
      (contDiff_halfSpaceCutoff i m).continuous).aestronglyMeasurable).mono_measure
        Measure.restrict_le_self
  have hbound_g : ∀ m : ℕ, ∀ᵐ x ∂(volume.restrict (traceHalfSpaceAt i)),
      ‖g x * (φ x * halfSpaceCutoff i m x)‖ ≤ ‖g x * φ x‖ := by
    intro m
    filter_upwards with x
    have h0 := halfSpaceCutoff_nonneg i m x
    have h1 := halfSpaceCutoff_le_one i m x
    calc ‖g x * (φ x * halfSpaceCutoff i m x)‖
        = ‖g x * φ x‖ * ‖halfSpaceCutoff i m x‖ := by
          rw [← mul_assoc, norm_mul]
      _ = ‖g x * φ x‖ * halfSpaceCutoff i m x := by
          simp only [Real.norm_eq_abs, abs_of_nonneg h0]
      _ ≤ ‖g x * φ x‖ * 1 := by gcongr
      _ = ‖g x * φ x‖ := mul_one _
  have hbound_v : ∀ m : ℕ, ∀ᵐ x ∂(volume.restrict (traceHalfSpaceAt i)),
      ‖v x * (dφ x * halfSpaceCutoff i m x)‖ ≤ ‖v x * dφ x‖ := by
    intro m
    filter_upwards with x
    have h0 := halfSpaceCutoff_nonneg i m x
    have h1 := halfSpaceCutoff_le_one i m x
    calc ‖v x * (dφ x * halfSpaceCutoff i m x)‖
        = ‖v x * dφ x‖ * ‖halfSpaceCutoff i m x‖ := by
          rw [← mul_assoc, norm_mul]
      _ = ‖v x * dφ x‖ * halfSpaceCutoff i m x := by
          simp only [Real.norm_eq_abs, abs_of_nonneg h0]
      _ ≤ ‖v x * dφ x‖ * 1 := by gcongr
      _ = ‖v x * dφ x‖ := mul_one _
  have hlim_g : ∀ᵐ x ∂(volume.restrict (traceHalfSpaceAt i)),
      Tendsto (fun m : ℕ => g x * (φ x * halfSpaceCutoff i m x)) atTop (nhds (g x * φ x)) := by
    filter_upwards [ae_restrict_mem (measurableSet_traceHalfSpaceAt i)] with x hx
    have h := tendsto_halfSpaceCutoff hx
    have h2 : Tendsto (fun m : ℕ => φ x * halfSpaceCutoff i m x) atTop (nhds (φ x * 1)) :=
      h.const_mul (φ x)
    have h3 : Tendsto (fun m : ℕ => g x * (φ x * halfSpaceCutoff i m x)) atTop
        (nhds (g x * (φ x * 1))) := h2.const_mul (g x)
    simpa using h3
  have hlim_v : ∀ᵐ x ∂(volume.restrict (traceHalfSpaceAt i)),
      Tendsto (fun m : ℕ => v x * (dφ x * halfSpaceCutoff i m x)) atTop (nhds (v x * dφ x)) := by
    filter_upwards [ae_restrict_mem (measurableSet_traceHalfSpaceAt i)] with x hx
    have h := tendsto_halfSpaceCutoff hx
    have h2 : Tendsto (fun m : ℕ => dφ x * halfSpaceCutoff i m x) atTop (nhds (dφ x * 1)) :=
      h.const_mul (dφ x)
    have h3 : Tendsto (fun m : ℕ => v x * (dφ x * halfSpaceCutoff i m x)) atTop
        (nhds (v x * (dφ x * 1))) := h2.const_mul (v x)
    simpa using h3
  have hL : Tendsto (fun m : ℕ => ∫ x in traceHalfSpaceAt i, g x * (φ x * halfSpaceCutoff i m x))
      atTop (nhds (∫ x in traceHalfSpaceAt i, g x * φ x)) :=
    tendsto_integral_of_dominated_convergence (μ := volume.restrict (traceHalfSpaceAt i))
      (F := fun m x => g x * (φ x * halfSpaceCutoff i m x)) (f := fun x => g x * φ x)
      (fun x => ‖g x * φ x‖) hmeas_g hInt_g hbound_g hlim_g
  have hR : Tendsto (fun m : ℕ => ∫ x in traceHalfSpaceAt i, v x * (dφ x * halfSpaceCutoff i m x))
      atTop (nhds (∫ x in traceHalfSpaceAt i, v x * dφ x)) :=
    tendsto_integral_of_dominated_convergence (μ := volume.restrict (traceHalfSpaceAt i))
      (F := fun m x => v x * (dφ x * halfSpaceCutoff i m x)) (f := fun x => v x * dφ x)
      (fun x => ‖v x * dφ x‖) hmeas_v hInt_v hbound_v hlim_v
  -- 组装
  have heq : (fun m : ℕ => - ∫ x in traceHalfSpaceAt i, v x * (dφ x * halfSpaceCutoff i m x))
      =ᶠ[atTop] (fun m : ℕ =>
        ∫ x in traceHalfSpaceAt i, g x * (φ x * halfSpaceCutoff i m x)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact (key m hm).symm
  have hL' : Tendsto (fun m : ℕ => - ∫ x in traceHalfSpaceAt i,
      v x * (dφ x * halfSpaceCutoff i m x)) atTop
      (nhds (∫ x in traceHalfSpaceAt i, g x * φ x)) :=
    hL.congr' heq.symm
  exact tendsto_nhds_unique hL' hR.neg
/-! ## 4. Step 6：半空间上的法向分部积分（边界项用迹算子表示） -/

/-- **曲面测度与 Hausdorff 测度的归一化常数**：`bndSurfMeasure i 0` 与
`traceHyperplaneMeasure i` 只差一个非零有限常数 `a`。 -/
theorem exists_bndSurfMeasure_eq_smul_traceHyperplaneMeasure {N : ℕ} (i : Fin (N + 1)) :
    ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ⊤ ∧ bndSurfMeasure i 0 = a • traceHyperplaneMeasure i := by
  set a₀ : ℝ≥0∞ := ((Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin N)))
    (Measure.hausdorffMeasure (N : ℝ)) : NNReal) : ℝ≥0∞) with ha₀
  have ha0 : a₀ ≠ 0 := by
    simp only [ha₀, ne_eq, ENNReal.coe_eq_zero]
    exact Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero N
  have hatop : a₀ ≠ ⊤ := by simp [ha₀]
  have hbase : traceHyperplaneMeasure (n := N + 1) i
      = (Measure.hausdorffMeasure (N : ℝ)).restrict (bndHyperplane i 0) := by
    have hcast : ((N + 1 : ℕ) : ℝ) - 1 = (N : ℝ) := by push_cast; ring
    simp only [traceHyperplaneMeasure, traceHyperplaneAt, bndHyperplane, hcast]
  have hsurf : bndSurfMeasure (n := N) i 0 = a₀ • traceHyperplaneMeasure (n := N + 1) i := by
    rw [hbase, bndSurfMeasure_eq_smul_hausdorffMeasure i 0]
    exact congrArg (fun x : ℝ≥0∞ => x • (Measure.hausdorffMeasure (N : ℝ)).restrict
      (bndHyperplane i 0)) ha₀.symm
  exact ⟨a₀, ha0, hatop, hsurf⟩

theorem measurableSet_traceHyperplaneAt (i : Fin n) : MeasurableSet (traceHyperplaneAt i) := by
  have h : IsClosed (traceHyperplaneAt i) :=
    isClosed_eq (f := fun x : traceRn n => x i) (g := fun _ => (0 : ℝ)) (by fun_prop)
      continuous_const
  exact h.measurableSet

/-- 超平面测度在其支撑上的限制不变。 -/
theorem restrict_traceHyperplaneMeasure_self {N : ℕ} (i : Fin (N + 1)) :
    (traceHyperplaneMeasure (n := N + 1) i).restrict (traceHyperplaneAt i)
      = traceHyperplaneMeasure (n := N + 1) i := by
  rw [traceHyperplaneMeasure, Measure.restrict_restrict
    (measurableSet_traceHyperplaneAt i), Set.inter_self]

set_option maxHeartbeats 3200000 in
/-- **半空间上的法向分部积分**（LaTeX 第 518–535 行，Step 6 的法向情形）：

设 `v ∈ X₁`、`T_1^+ v = 0`、`φ ∈ C_c^∞(ℝⁿ)`，则
`∫_{xᵢ>0} ∂ᵢv · φ = -∫_{xᵢ>0} v · ∂ᵢφ`（边界项因 `T_1^+ v = 0` 消失）。

证明：对逼近序列 `ψ_j` 与乘积 `ψ_j φ` 用库内的半空间散度定理
`bnd_halfspace_divergence`，再令 `j → ∞`：体积分用 `L^p` 收敛 + Hölder，
边界积分用 `T_1^+ v = 0`（`L^p(∂)` 收敛）+ Hölder。 -/
theorem halfSpace_integral_normal_of_traceZero {p : ℝ≥0∞} (hp1 : 1 ≤ p) {i : Fin n}
    {v : traceRn n → ℝ} (hv : MemXm p 1 i v) (hzero : TmPlusZero p 1 i v)
    {φ : traceRn n → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hcφ : HasCompactSupport φ) :
    ∫ x in traceHalfSpaceAt i, cbJet hv.1 [i] x * φ x
      = - ∫ x in traceHalfSpaceAt i, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → traceRn n → ℝ, XmAdmissible p 1 i v ψ := hv.2
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N + 1 :=
    ⟨n - 1, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0))]⟩
  obtain ⟨a, ha0, hatop, haeq⟩ := exists_bndSurfMeasure_eq_smul_traceHyperplaneMeasure (N := N) i
  -- 共轭指数
  set q : ℝ≥0∞ := (1 - p⁻¹)⁻¹ with hq
  have hpq : ENNReal.HolderTriple p q 1 := by
    refine ⟨?h⟩
    simp only [inv_one, hq, inv_inv]
    have hp' : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hp1
    rw [add_comm]
    exact tsub_add_cancel_of_le hp'
  haveI : ENNReal.HolderTriple p q 1 := hpq
  -- 记号
  set diφ : traceRn (N + 1) → ℝ := fun x => (fderiv ℝ φ x) (bndAxisDir i) with hdiφ
  have hdiφcont : Continuous diφ := by
    rw [hdiφ, bndAxisDir]
    exact continuous_fderiv_apply hφ _
  have hdiφc : HasCompactSupport diφ := by
    rw [hdiφ, bndAxisDir]
    exact hasCompactSupport_fderiv_apply hcφ _
  -- `L^p` 成员性
  have hmem_diψ : ∀ j, MemLp (fun x => (fderiv ℝ (ψ j) x) (bndAxisDir i)) p
      (volume.restrict (traceHalfSpaceAt i)) := by
    intro j
    have h1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (fderiv ℝ (ψ j) x) (bndAxisDir i)) :=
      contDiff_iterDeriv (hψ.1 j).1 [i]
    have h2 : HasCompactSupport (fun x => (fderiv ℝ (ψ j) x) (bndAxisDir i)) :=
      hasCompactSupport_iterDeriv (hψ.1 j).2 [i]
    exact (h1.continuous.memLp_of_hasCompactSupport h2).mono_measure Measure.restrict_le_self
  have hmem_ψ : ∀ j, MemLp (ψ j) p (volume.restrict (traceHalfSpaceAt i)) := by
    intro j
    exact ((hψ.1 j).1.continuous.memLp_of_hasCompactSupport (hψ.1 j).2).mono_measure
      Measure.restrict_le_self
  have hmem_cb : MemLp (cbJet hv.1 [i]) p (volume.restrict (traceHalfSpaceAt i)) :=
    cbJet_memLp hv.1 (by simp)
  have hmem_v : MemLp v p (volume.restrict (traceHalfSpaceAt i)) := by
    have h := cbJet_memLp hv.1 (is := []) (by simp)
    rwa [cbJet_nil] at h
  have hmem_diφ : MemLp diφ q (volume.restrict (traceHalfSpaceAt i)) :=
    (hdiφcont.memLp_of_hasCompactSupport hdiφc).mono_measure Measure.restrict_le_self
  have hmem_φq : MemLp φ q (volume.restrict (traceHalfSpaceAt i)) :=
    (hφ.continuous.memLp_of_hasCompactSupport hcφ).mono_measure Measure.restrict_le_self
  have hconv_di : Tendsto (fun j => eLpNorm
      (fun x => (fderiv ℝ (ψ j) x) (bndAxisDir i) - cbJet hv.1 [i] x) p
      (volume.restrict (traceHalfSpaceAt i))) atTop (nhds 0) := by
    simpa [iterDeriv_cons, iterDeriv_nil, bndAxisDir] using
      (hψ.tendsto_cbJet hv.1 (is := [i]) (by simp))
  have hconv_v : Tendsto (fun j => eLpNorm (fun x => ψ j x - v x) p
      (volume.restrict (traceHalfSpaceAt i))) atTop (nhds 0) := by
    have h := hψ.tendsto_cbJet hv.1 (is := []) (by simp)
    rwa [cbJet_nil] at h
  have hL1 : Tendsto (fun j => ∫ x in traceHalfSpaceAt i,
      (fderiv ℝ (ψ j) x) (bndAxisDir i) * φ x) atTop
      (nhds (∫ x in traceHalfSpaceAt i, cbJet hv.1 [i] x * φ x)) :=
    tendsto_integral_mul_of_tendsto_eLpNorm_gen hmem_diψ hmem_cb hmem_φq hconv_di
  have hL2 : Tendsto (fun j => ∫ x in traceHalfSpaceAt i, ψ j x * diφ x) atTop
      (nhds (∫ x in traceHalfSpaceAt i, v x * diφ x)) :=
    tendsto_integral_mul_of_tendsto_eLpNorm_gen hmem_ψ hmem_v hmem_diφ hconv_v
  -- 边界项
  have hq1 : 1 ≤ q := by
    rw [hq, ENNReal.one_le_inv]
    exact tsub_le_self
  have hmem_ψσ : ∀ j, MemLp (ψ j) p (traceHyperplaneMeasure i) := by
    intro j
    have h := memLp_iterDeriv_traceHyperplane hp1 i (m := 1) le_rfl (is := [])
      (his := by simp) (hψ.1 j).1 (hψ.1 j).2
    simpa using h
  have hmem_φσ : MemLp φ q (traceHyperplaneMeasure i) := by
    have h := memLp_iterDeriv_traceHyperplane hq1 i (m := 1) le_rfl (is := [])
      (his := by simp) hφ hcφ
    simpa using h
  have hconv_ψσ : Tendsto (fun j => eLpNorm (fun x => ψ j x) p
      (traceHyperplaneMeasure i)) atTop (nhds 0) := by
    have h := hzero ψ hψ [] (by simp)
    exact h
  have h0σ : Tendsto (fun j => ∫ x, ψ j x * φ x ∂(traceHyperplaneMeasure i)) atTop (nhds 0) := by
    have h := tendsto_integral_mul_of_tendsto_eLpNorm_gen hmem_ψσ (MemLp.zero) hmem_φσ
      (by simpa using hconv_ψσ)
    simpa using h
  -- 每个 `j` 的 Gauss–Green
  have hgg : ∀ j, ∫ x in traceHalfSpaceAt i,
        ((fderiv ℝ (ψ j) x) (bndAxisDir i) * φ x + ψ j x * diφ x)
      = - a.toReal * (∫ x, ψ j x * φ x ∂(traceHyperplaneMeasure i)) := by
    intro j
    have hu_cd : ContDiff ℝ 1 (fun x => ψ j x * φ x) :=
      (hψ.1 j).1.mul hφ |>.of_le (by simp)
    have hu_c : HasCompactSupport (fun x => ψ j x * φ x) := (hψ.1 j).2.mul_right
    have hmain := bnd_halfspace_divergence (n := N) (i := i)
      (u := fun x => ψ j x * φ x) hu_cd hu_c
    have hderiv : ∀ x : traceRn (N + 1),
        (fderiv ℝ (fun y => ψ j y * φ y) x) (bndAxisDir i)
          = (fderiv ℝ (ψ j) x) (bndAxisDir i) * φ x + ψ j x * diφ x := by
      intro x
      have hdψ : DifferentiableAt ℝ (ψ j) x := (hψ.1 j).1.differentiable (by simp) x
      have hdφ : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
      have h1 : HasFDerivAt (fun y : traceRn (N + 1) => ψ j y * φ y)
          ((ψ j x) • fderiv ℝ φ x + (φ x) • fderiv ℝ (ψ j) x) x :=
        hdψ.hasFDerivAt.mul hdφ.hasFDerivAt
      rw [h1.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, hdiφ, bndAxisDir]
      ring
    have hset1 : bndHalfSpace (n := N) i = traceHalfSpaceAt i := rfl
    have hset2 : bndHyperplane (n := N) i 0 = traceHyperplaneAt i := rfl
    rw [hset1, hset2] at hmain
    simp only [hderiv] at hmain
    rw [haeq] at hmain
    -- 把标量倍测度的积分与超平面集积分化为全积分
    have hsm : ∀ f : traceRn (N + 1) → ℝ,
        (∫ x in traceHyperplaneAt i, f x ∂(a • traceHyperplaneMeasure i))
          = a.toReal * ∫ x, f x ∂(traceHyperplaneMeasure i) := by
      intro f
      rw [show (∫ x in traceHyperplaneAt i, f x ∂(a • traceHyperplaneMeasure i))
          = ∫ x, f x ∂((a • traceHyperplaneMeasure i).restrict (traceHyperplaneAt i)) from rfl]
      rw [Measure.restrict_smul]
      rw [integral_smul_measure, restrict_traceHyperplaneMeasure_self]
      rfl
    rw [hsm] at hmain
    rw [hmain]
    ring
  -- 极限
  have hsum : Tendsto (fun j => ∫ x in traceHalfSpaceAt i,
      ((fderiv ℝ (ψ j) x) (bndAxisDir i) * φ x + ψ j x * diφ x)) atTop
      (nhds ((∫ x in traceHalfSpaceAt i, cbJet hv.1 [i] x * φ x)
        + (∫ x in traceHalfSpaceAt i, v x * diφ x))) := by
    have h1 : (fun j => ∫ x in traceHalfSpaceAt i,
        ((fderiv ℝ (ψ j) x) (bndAxisDir i) * φ x + ψ j x * diφ x))
        = fun j => (∫ x in traceHalfSpaceAt i, (fderiv ℝ (ψ j) x) (bndAxisDir i) * φ x)
            + ∫ x in traceHalfSpaceAt i, ψ j x * diφ x := by
      funext j
      exact integral_add (memLp_one_iff_integrable.mp (MemLp.mul (hmem_diψ j) hmem_φq))
        (memLp_one_iff_integrable.mp (MemLp.mul (hmem_ψ j) hmem_diφ))
    rw [h1]
    simpa only using hL1.add hL2
  have hbnd_lim : Tendsto (fun j => - a.toReal * (∫ x, ψ j x * φ x
      ∂(traceHyperplaneMeasure i))) atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (-a.toReal))).mul h0σ
    simpa using h
  have heq : (fun j => ∫ x in traceHalfSpaceAt i,
      ((fderiv ℝ (ψ j) x) (bndAxisDir i) * φ x + ψ j x * diφ x))
      = fun j => - a.toReal * (∫ x, ψ j x * φ x ∂(traceHyperplaneMeasure i)) :=
    funext hgg
  rw [heq] at hsum
  have hzero' : ((∫ x in traceHalfSpaceAt i, cbJet hv.1 [i] x * φ x)
      + (∫ x in traceHalfSpaceAt i, v x * diφ x)) = 0 :=
    tendsto_nhds_unique hsum hbnd_lim
  have hdiφ' : diφ = fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    rw [hdiφ, bndAxisDir]
  rw [hdiφ'] at hzero'
  linear_combination hzero'
/-! ## 5. Step 6 的零延拓结论 -/

theorem tsupport_indicator_subset {s : Set (traceRn n)} {v : traceRn n → ℝ} :
    tsupport (s.indicator v) ⊆ tsupport v := by
  apply closure_mono
  intro x hx
  by_contra hxv
  rw [Function.mem_support] at hx
  rw [Function.notMem_support] at hxv
  refine hx ?_
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs, hxv]
  · exact Set.indicator_of_notMem hxs v

theorem hasCompactSupport_indicator {s : Set (traceRn n)} {v : traceRn n → ℝ}
    (hc : HasCompactSupport v) : HasCompactSupport (s.indicator v) :=
  hc.of_isClosed_subset (isClosed_tsupport _) tsupport_indicator_subset

/-- 半空间上的 `L^p` 函数零延拓后仍在 `L^p(ℝⁿ)` 中。 -/
theorem memLp_indicator_halfSpace {p : ℝ≥0∞} {i : Fin n} {v : traceRn n → ℝ}
    (hv : MemLp v p (volume.restrict (traceHalfSpaceAt i))) :
    MemLp (Set.indicator (traceHalfSpaceAt i) v) p volume :=
  (memLp_indicator_iff_restrict (measurableSet_traceHalfSpaceAt i).nullMeasurableSet).mpr hv

/-- **Step 6 的弱导数公式**（LaTeX 第 510–535 行 `eq:ch05-证明-零延拓`）：

设 `v ∈ X₁`、`T₁⁺ v = 0`、`k` 是任一坐标方向，则零延拓 `V := 1_{xᵢ>0}·v` 沿 `e_k` 的
弱导数是 `1_{xᵢ>0}·∂_k v`。

切向 `k ≠ i` 用 `halfSpace_integral_tangential`，法向 `k = i` 用
`halfSpace_integral_normal_of_traceZero`（后者用到了 `T₁⁺ v = 0`）。 -/
theorem hasWeakDeriv_indicator_of_traceZero {p : ℝ≥0∞} (hp1 : 1 ≤ p) {i : Fin n}
    {v : traceRn n → ℝ} (hv : MemXm p 1 i v) (hzero : TmPlusZero p 1 i v) (k : Fin n) :
    HasWeakDeriv (Set.indicator (traceHalfSpaceAt i) v)
      (Set.indicator (traceHalfSpaceAt i) (cbJet hv.1 [k])) k := by
  classical
  have hHmeas : MeasurableSet (traceHalfSpaceAt i) := measurableSet_traceHalfSpaceAt i
  have hvmem : MemLp v p (volume.restrict (traceHalfSpaceAt i)) := by
    have h := cbJet_memLp hv.1 (is := []) (by simp)
    rwa [cbJet_nil] at h
  have hgmem : MemLp (cbJet hv.1 [k]) p (volume.restrict (traceHalfSpaceAt i)) :=
    cbJet_memLp hv.1 (by simp)
  refine ⟨(memLp_indicator_halfSpace hvmem).locallyIntegrable hp1,
    (memLp_indicator_halfSpace hgmem).locallyIntegrable hp1, ?_⟩
  intro φ hφ hcφ
  set dφ : traceRn n → ℝ := fun x => (fderiv ℝ φ x) (EuclideanSpace.single k 1) with hdφ
  have hL : ∫ x, Set.indicator (traceHalfSpaceAt i) v x * dφ x
      = ∫ x in traceHalfSpaceAt i, v x * dφ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := traceHalfSpaceAt i)]
    · exact setIntegral_congr_fun hHmeas (fun x hx => by rw [Set.indicator_of_mem hx])
    · intro x hx
      rw [Set.indicator_of_notMem hx v, zero_mul]
  have hR : ∫ x, Set.indicator (traceHalfSpaceAt i) (cbJet hv.1 [k]) x * φ x
      = ∫ x in traceHalfSpaceAt i, cbJet hv.1 [k] x * φ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := traceHalfSpaceAt i)]
    · exact setIntegral_congr_fun hHmeas (fun x hx => by rw [Set.indicator_of_mem hx])
    · intro x hx
      rw [Set.indicator_of_notMem hx (cbJet hv.1 [k]), zero_mul]
  rw [hL, hR]
  by_cases hki : k = i
  · subst hki
    have h := halfSpace_integral_normal_of_traceZero hp1 hv hzero hφ hcφ
    rw [h]
    simp only [hdφ]
    ring_nf
  · obtain ⟨h', hh', hg'⟩ := cbJet_spec hv.1 (is := [k]) (by simp)
    have hg'' : HasWeakDeriv v (cbJet hv.1 [k]) k := hh' ▸ hg'
    have h := halfSpace_integral_tangential (n := n) (v := v) (g := cbJet hv.1 [k]) (i := i)
      (k := k) hki hg'' hφ hcφ
    rw [h]
    simp only [hdφ]
    ring_nf

/-- **Step 6 的零延拓结论**：`v ∈ X₁`、`T₁⁺ v = 0` 时，零延拓属于 `W^{1,p}(ℝⁿ)`。 -/
theorem memWkpOn_univ_indicator_of_traceZero {p : ℝ≥0∞} (hp1 : 1 ≤ p) {i : Fin n}
    {v : traceRn n → ℝ} (hv : MemXm p 1 i v) (hzero : TmPlusZero p 1 i v) :
    MemWkpOn p 1 Set.univ (Set.indicator (traceHalfSpaceAt i) v) := by
  intro is his
  match is with
  | [] =>
      refine ⟨Set.indicator (traceHalfSpaceAt i) v, rfl, ?_⟩
      have hvmem : MemLp v p (volume.restrict (traceHalfSpaceAt i)) := by
        have h := cbJet_memLp hv.1 (is := []) (by simp)
        rwa [cbJet_nil] at h
      simpa using memLp_indicator_halfSpace hvmem
  | [k] =>
      exact ⟨Set.indicator (traceHalfSpaceAt i) (cbJet hv.1 [k]),
        hasWeakDerivMulti_singleton (hasWeakDeriv_indicator_of_traceZero hp1 hv hzero k),
        by simpa using memLp_indicator_halfSpace (cbJet_memLp hv.1 (by simp))⟩

/-! ## 6. Step 7：半空间上的高阶零迹（`m = 1` 基例） -/

/-- **Step 7 的 `m = 1` 基例**（`theorem:ch05-零迹函数-一般`，`section-05.tex` 第 673 行）：

设 `v ∈ X₁`、`T₁⁺ v = 0`、`spt v` 紧致，则 `v`（取半空间外的零延拓）属于
`W^{1,p}_0(ℝⁿ₊)`。 -/
theorem memWkp0On_indicator_of_traceZero {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {i : Fin n} {v : traceRn n → ℝ} (hv : MemXm p 1 i v) (hzero : TmPlusZero p 1 i v)
    (hc : HasCompactSupport v) :
    MemWkp0On p 1 (traceHalfSpaceAt i) (Set.indicator (traceHalfSpaceAt i) v) := by
  have hV : MemWkpOn p 1 Set.univ (Set.indicator (traceHalfSpaceAt i) v) :=
    memWkpOn_univ_indicator_of_traceZero hp1 hv hzero
  have hVzero : ∀ x : traceRn n, x ∉ traceHalfSpaceAt i →
      Set.indicator (traceHalfSpaceAt i) v x = 0 := fun x hx => Set.indicator_of_notMem hx v
  exact memWkp0On_halfSpace_of_zeroExtension hp1 hptop le_rfl hV hVzero
    (hasCompactSupport_indicator hc)
/-! ## 7. 切向散度定理（`C¹_c` 情形） -/

/-- 一维微积分基本定理：紧支撑 `C¹` 函数的导数在整条实轴上的积分为零。 -/
theorem integral_deriv_eq_zero_of_hasCompactSupport {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) : ∫ t : ℝ, deriv g t = 0 := by
  have hInt : Integrable (deriv g) volume :=
    (hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport hgc.deriv
  have h1 : ∫ t in Set.Ioi (0 : ℝ), deriv g t = - g 0 :=
    hgc.integral_Ioi_deriv_eq hg 0
  have h2 : ∫ t in Set.Iic (0 : ℝ), deriv g t = g 0 :=
    hgc.integral_Iic_deriv_eq hg 0
  have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hInt
  rw [Set.compl_Ioi] at h
  rw [show (∫ t in Set.Ioi (0 : ℝ), deriv g t) = - g 0 from h1,
    show (∫ t in Set.Iic (0 : ℝ), deriv g t) = g 0 from h2] at h
  rw [← h]
  ring

/-- **全空间上的切向散度定理**：`w ∈ C¹_c(ℝⁿ)` 时 `∫_{ℝⁿ} ∂_k w = 0`。

证明：沿 `e_k` 的余面积分解 + 一维微积分基本定理（不用旋转）。 -/
theorem integral_fderiv_single_eq_zero_of_hasCompactSupport {N : ℕ} {w : traceRn N → ℝ}
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) (k : Fin N) :
    ∫ x, (fderiv ℝ w x) (EuclideanSpace.single k 1) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 :=
    ⟨N - 1, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (by rintro rfl; exact k.elim0))]⟩
  change ∫ x, (fderiv ℝ w x) (bndAxisDir k) = 0
  have hcont : Continuous fun x : traceRn (n + 1) => (fderiv ℝ w x) (bndAxisDir k) :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport fun x : traceRn (n + 1) => (fderiv ℝ w x) (bndAxisDir k) :=
    (hc.fderiv ℝ).comp_left (g := fun L : traceRn (n + 1) →L[ℝ] ℝ => L (bndAxisDir k))
      (by simp)
  have hint : Integrable fun x : traceRn (n + 1) => (fderiv ℝ w x) (bndAxisDir k) :=
    hcont.integrable_of_hasCompactSupport hcs
  have hslab := bnd_integral_slab' (n := n) k (s := Set.univ) MeasurableSet.univ
    (f := fun x : traceRn (n + 1) => (fderiv ℝ w x) (bndAxisDir k))
    (by simpa using hint.integrableOn)
  have hinner : ∀ y : bndParam n,
      ∫ t : ℝ, (fderiv ℝ w (bndPoint k t y)) (bndAxisDir k) = 0 := by
    intro y
    have hderiv : ∀ t : ℝ,
        (fderiv ℝ w (bndPoint k t y)) (bndAxisDir k) = deriv (fun s => w (bndPoint k s y)) t :=
      fun t => (deriv_line k hw y t).symm
    have hg : ContDiff ℝ 1 (fun s : ℝ => w (bndPoint k s y)) := contDiff_line k hw y
    have hgc : HasCompactSupport (fun s : ℝ => w (bndPoint k s y)) := hasCompactSupport_line k hc y
    calc ∫ t : ℝ, (fderiv ℝ w (bndPoint k t y)) (bndAxisDir k)
        = ∫ t : ℝ, deriv (fun s => w (bndPoint k s y)) t :=
          integral_congr_ae (Eventually.of_forall hderiv)
      _ = 0 := integral_deriv_eq_zero_of_hasCompactSupport hg hgc
  have hsimp : ∫ x, (fderiv ℝ w x) (bndAxisDir k)
      = ∫ y : bndParam n, ∫ t : ℝ, (fderiv ℝ w (bndPoint k t y)) (bndAxisDir k) := by
    have h1 : bndSlab (n := n) k Set.univ = Set.univ := by
      ext x
      simp [bndSlab]
    rw [← setIntegral_univ (μ := volume), ← h1, hslab]
    simp
  rw [hsimp]
  simp only [hinner, integral_zero]

/-- **切向散度定理**（LaTeX 第 524–528 行的工具）：`u ∈ C¹_c(ℝⁿ)`、`k ≠ i` 时
`∫_{xᵢ>0} ∂_k u = 0`。

证明：用截断 `χ_m(x) = smoothTransition(m·xᵢ - 1)` 把 `u` 压进半空间，
`∂_k(uχ_m) = (∂_k u)·χ_m`（`χ_m` 只依赖 `xᵢ`、`k ≠ i`），由全空间情形知该积分为零；
再令 `m → ∞`。 -/
theorem integral_halfSpace_tangential_deriv_eq_zero {N : ℕ} {u : traceRn N → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) {i k : Fin N} (hik : k ≠ i) :
    ∫ x in traceHalfSpaceAt i, (fderiv ℝ u x) (EuclideanSpace.single k 1) = 0 := by
  classical
  set f : traceRn N → ℝ := fun x => (fderiv ℝ u x) (EuclideanSpace.single k 1) with hf
  have hcont : Continuous f := by
    rw [hf]
    exact (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport f := by
    rw [hf]
    exact hasCompactSupport_fderiv_apply hc _
  have hint : Integrable f (volume.restrict (traceHalfSpaceAt i)) :=
    (hcont.integrable_of_hasCompactSupport hcs).integrableOn
  have key : ∀ m : ℕ, 0 < m →
      ∫ x in traceHalfSpaceAt i, f x * halfSpaceCutoff i m x = 0 := by
    intro m hm
    have hχcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (halfSpaceCutoff i m) := contDiff_halfSpaceCutoff i m
    have hχle : ContDiff ℝ 1 (halfSpaceCutoff i m) := hχcd.of_le (by simp)
    have hχdiff : Differentiable ℝ (halfSpaceCutoff i m) := hχcd.differentiable (by simp)
    have hudiff : Differentiable ℝ u := hu.differentiable (by simp)
    have hwcd : ContDiff ℝ 1 (fun x => u x * halfSpaceCutoff i m x) := hu.mul hχle
    have hwc : HasCompactSupport (fun x => u x * halfSpaceCutoff i m x) := hc.mul_right
    have hzero := integral_fderiv_single_eq_zero_of_hasCompactSupport hwcd hwc k
    have hder : ∀ x : traceRn N,
        (fderiv ℝ (fun y => u y * halfSpaceCutoff i m y) x) (EuclideanSpace.single k 1)
          = f x * halfSpaceCutoff i m x := by
      intro x
      have h1 : HasFDerivAt (fun y : traceRn N => u y * halfSpaceCutoff i m y)
          ((u x) • fderiv ℝ (halfSpaceCutoff i m) x + (halfSpaceCutoff i m x) • fderiv ℝ u x) x :=
        (hudiff.differentiableAt).hasFDerivAt.mul (hχdiff.differentiableAt).hasFDerivAt
      rw [h1.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, fderiv_halfSpaceCutoff_apply_of_ne hik,
        mul_zero, zero_add, hf, mul_comm]
    have hloc : ∫ x, (fderiv ℝ (fun y => u y * halfSpaceCutoff i m y) x)
          (EuclideanSpace.single k 1)
        = ∫ x in traceHalfSpaceAt i, f x * halfSpaceCutoff i m x := by
      have hcongr : (fun x => (fderiv ℝ (fun y => u y * halfSpaceCutoff i m y) x)
          (EuclideanSpace.single k 1)) = fun x => f x * halfSpaceCutoff i m x := funext hder
      rw [hcongr]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [halfSpaceCutoff_eq_zero_of_notMem hm hx, mul_zero])).symm
    rw [← hloc]
    exact hzero
  have hlim : Tendsto (fun m : ℕ => ∫ x in traceHalfSpaceAt i, f x * halfSpaceCutoff i m x)
      atTop (nhds (∫ x in traceHalfSpaceAt i, f x)) := by
    have hmeas : ∀ m : ℕ, AEStronglyMeasurable
        (fun x => f x * halfSpaceCutoff i m x) (volume.restrict (traceHalfSpaceAt i)) :=
      fun m => (hcont.aestronglyMeasurable.mul
        (contDiff_halfSpaceCutoff i m).continuous.aestronglyMeasurable).mono_measure
          Measure.restrict_le_self
    have hbound : ∀ m : ℕ, ∀ᵐ x ∂(volume.restrict (traceHalfSpaceAt i)),
        ‖f x * halfSpaceCutoff i m x‖ ≤ ‖f x‖ := by
      intro m
      filter_upwards with x
      have h0 := halfSpaceCutoff_nonneg i m x
      have h1 := halfSpaceCutoff_le_one i m x
      calc ‖f x * halfSpaceCutoff i m x‖
          = ‖f x‖ * ‖halfSpaceCutoff i m x‖ := norm_mul _ _
        _ = ‖f x‖ * halfSpaceCutoff i m x := by
            simp only [Real.norm_eq_abs, abs_of_nonneg h0]
        _ ≤ ‖f x‖ * 1 := by gcongr
        _ = ‖f x‖ := mul_one _
    have hlim' : ∀ᵐ x ∂(volume.restrict (traceHalfSpaceAt i)),
        Tendsto (fun m : ℕ => f x * halfSpaceCutoff i m x) atTop (nhds (f x)) := by
      filter_upwards [ae_restrict_mem (measurableSet_traceHalfSpaceAt i)] with x hx
      simpa using (tendsto_halfSpaceCutoff hx).const_mul (f x)
    exact tendsto_integral_of_dominated_convergence (μ := volume.restrict (traceHalfSpaceAt i))
      (F := fun m x => f x * halfSpaceCutoff i m x) (f := fun x => f x)
      (fun x => ‖f x‖) hmeas (hint.norm) hbound hlim'
  have heq : (fun m : ℕ => ∫ x in traceHalfSpaceAt i, f x * halfSpaceCutoff i m x)
      =ᶠ[atTop] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact key m hm
  have hzero : (∫ x in traceHalfSpaceAt i, f x) = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' heq.symm)
  rw [hf] at hzero
  exact hzero

end LeanProject.PDE
