import Mathlib
import MathNote.PDE.Tools.LpTools
import MathNote.PDE.WeakDeriv.Product
import MathNote.PDE.WeakDeriv.Completeness
import MathNote.PDE.Approximation.Approximation

/-!
# 标量链式法则：弱导数与 `C^1` 标量函数的复合（Evans §5.2）

对应 Evans, *Partial Differential Equations*, §5.2 定理 3（链式法则）的**标量特化**：
设 `u` 有弱导数 `g = ∂ᵢu`，`F : ℝ → ℝ` 满足 `F 0 = 0`、`F` 是 `C^1`、`|F'| ≤ C`
（从而 `F` 是 `C`-Lipschitz 的），则 `∂ᵢ(F ∘ u) = F'(u) · g`（弱意义）。

## 内容

* `scalarChain_abs_sub_le`：导数有界 ⟹ Lipschitz（中值定理）
* `scalarChain_continuous_of_hasDerivAt`：`C^1` 函数的导数连续
* `hasWeakDeriv_of_contDiff_one`：`C^1` 函数的方向导数就是它的弱导数
* `fderiv_scalar_comp_apply`：经典链式法则（Fréchet 导数形式）
* `scalarChainTau` / `scalarChainTau_tendsto`：标准磨光尺度序列 `ε_k = 1/(k+1)`
* `scalarChain_ae_tendsto_mollify`：沿**抽象**磨光序列的几乎处处收敛
* `scalarChain_tendsto_integral_norm_mollify`：`L^1` 函数的磨光在 `L^1` 中收敛
* `hasWeakDeriv_comp_scalar_of_memLp_aux`：整体可积情形的链式法则（抽象序列 `τ`）
* `hasWeakDeriv_comp_scalar_of_memLp`：整体可积情形的链式法则（标准序列）
* `hasWeakDeriv_comp_scalar`：**主定理**（一般情形，用光滑截断化归）

## 实现要点（性能）

上一版把磨光序列 `ε_k = 1/(k+1)` 及其正性证明**直接写进** `mollify` 的参数，导致
`whnf` 反复展开这些证明项，单个证明耗时超过 12M heartbeats、占用 13 GB 内存。
本版把序列 `τ : ℕ → {ε : ℝ // 0 < ε}` 作为**自由变量**传入辅助引理：证明中
`mollify (τ k).1 (τ k).2` 的 `whnf` 停在投影上、无法继续展开；具体序列只在
最后一处实例化一次。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 基本估计：导数有界 ⟹ Lipschitz -/

/-- **导数有界 ⟹ Lipschitz**：若 `F` 处处以 `F'` 为导数且 `|F'| ≤ C`，
则 `|F a - F b| ≤ C |a - b|`。由中值定理（`Convex.norm_image_sub_le_…`）得到。 -/
theorem scalarChain_abs_sub_le {F F' : ℝ → ℝ} {C : ℝ}
    (hF' : ∀ t, HasDerivAt F (F' t) t) (hC : ∀ t, |F' t| ≤ C) :
    ∀ a b : ℝ, |F a - F b| ≤ C * |a - b| := by
  intro a b
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := F) (f' := F') (C := C)
    (fun x _ => (hF' x).hasDerivWithinAt)
    (fun x _ => by simpa only [Real.norm_eq_abs] using hC x) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs] using h

/-- `C^1` 函数的导数连续：`F' t = deriv F t = (fderiv ℝ F t) 1`。 -/
theorem scalarChain_continuous_of_hasDerivAt {F F' : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hF' : ∀ t, HasDerivAt F (F' t) t) : Continuous F' := by
  have h1 : Continuous fun t : ℝ => (fderiv ℝ F t) (1 : ℝ) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  refine h1.congr fun t => ?_
  rw [fderiv_apply_one_eq_deriv, (hF' t).deriv]

/-! ## 2. `C^1` 函数的方向导数就是它的弱导数 -/

/-- **`C^1` 函数的方向导数就是它的弱导数**（`hasWeakDeriv_of_contDiff` 的 `C^1` 版本）。 -/
theorem hasWeakDeriv_of_contDiff_one {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 1 v) (i : Fin n) :
    HasWeakDeriv v (fun x => (fderiv ℝ v x) (EuclideanSpace.single i 1)) i := by
  have hdv : Continuous fun x => (fderiv ℝ v x) (EuclideanSpace.single i 1) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : Differentiable ℝ v := hv.differentiable (by simp)
  refine ⟨hv.continuous.locallyIntegrable, hdv.locallyIntegrable, ?_⟩
  intro φ hφ hc
  have hv_cont : Continuous fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
    continuous_fderiv_apply hφ _
  have hv_supp : HasCompactSupport fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
    hasCompactSupport_fderiv_apply hc _
  have hu_int : Integrable fun x => v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    simpa only [smul_eq_mul] using
      hv.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hv_cont hv_supp
  have hdu_int : Integrable fun x => (fderiv ℝ v x) (EuclideanSpace.single i 1) * φ x := by
    simpa only [smul_eq_mul] using
      hdv.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  have huphi_int : Integrable fun x => v x * φ x := by
    simpa only [smul_eq_mul] using
      hv.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume)
    (f := v) (f' := fun x => (fderiv ℝ v x) (EuclideanSpace.single i 1))
    (g := φ) (g' := fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1))
    (B := ContinuousLinearMap.mul ℝ ℝ) (v := EuclideanSpace.single i 1)
    hdu_int hu_int huphi_int
    (fun x _ => (hd.differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt _)
    (fun x _ =>
      ((hφ.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt _)

/-- **标量复合的经典链式法则**（Fréchet 导数形式）：
`(D(F ∘ u)(x))(v) = (deriv F (u x)) · (Du(x))(v)`。 -/
theorem fderiv_scalar_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ} {u : E → ℝ} {x : E} {v : E}
    (hF : DifferentiableAt ℝ F (u x)) (hu : DifferentiableAt ℝ u x) :
    (fderiv ℝ (fun y => F (u y)) x) v = deriv F (u x) * (fderiv ℝ u x) v := by
  have hcomp : HasFDerivAt (fun y => F (u y))
      ((fderiv ℝ F (u x)).comp (fderiv ℝ u x)) x :=
    hF.hasFDerivAt.comp x hu.hasFDerivAt
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-! ## 3. 磨光序列的几乎处处收敛 -/

/-- 标准磨光尺度序列 `ε_k = 1/(k+1)`（子类型形式）。 -/
noncomputable def scalarChainTau (k : ℕ) : {ε : ℝ // 0 < ε} :=
  ⟨1 / ((k : ℝ) + 1), by positivity⟩

/-- `ε_k = 1/(k+1)` 沿 `atTop` 趋于 `0`（同时 `ε_k < 1` 最终成立）。 -/
theorem scalarChainTau_tendsto :
    Tendsto scalarChainTau atTop
      (atBot ⊓ principal {ε : {ε : ℝ // 0 < ε} | ε.1 < 1}) := by
  rw [tendsto_inf]
  constructor
  · rw [tendsto_atBot]
    intro b
    refine eventually_atTop.mpr ⟨Nat.ceil (b.1)⁻¹, fun k hk => ?_⟩
    show (1 : ℝ) / ((k : ℝ) + 1) ≤ b.1
    have hb : (0 : ℝ) < b.1 := b.2
    have hk' : (b.1)⁻¹ ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hk1]
    have hinv : (b.1)⁻¹ * b.1 = 1 := inv_mul_cancel₀ hb.ne'
    nlinarith
  · rw [tendsto_principal]
    refine eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
    show (1 : ℝ) / ((k : ℝ) + 1) < 1
    rw [div_lt_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith

/-- 子类型 `{ε : ℝ // 0 < ε}` 的坐标沿 `atBot` 趋于 `0`。 -/
theorem tendsto_subtype_val_atBot_nhds_zero :
    Tendsto (fun ε : {ε : ℝ // 0 < ε} => ε.1) atBot (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  rw [eventually_atBot]
  refine ⟨⟨η / 2, by positivity⟩, fun b hb => ?_⟩
  have hb' : b.1 ≤ η / 2 := hb
  rw [Real.dist_eq, sub_zero, abs_of_pos b.2]
  linarith

/-- **沿抽象磨光序列的几乎处处收敛**。

对任意满足 `ε_k → 0`、`ε_k > 0`、最终 `ε_k < 1` 的序列 `τ`，
`u^{ε_k}(x) → u(x)` 几乎处处成立。由
`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable` 得到。 -/
theorem scalarChain_ae_tendsto_mollify
    (τ : ℕ → {ε : ℝ // 0 < ε})
    (hτ : Tendsto τ atTop (atBot ⊓ principal {ε : {ε : ℝ // 0 < ε} | ε.1 < 1}))
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : LocallyIntegrable v volume) :
    ∀ᵐ x ∂volume,
      Tendsto (fun k : ℕ => mollify (n := n) (τ k).1 (τ k).2 v x) atTop (nhds (v x)) := by
  have hτ0 : Tendsto (fun k : ℕ => (τ k).1) atTop (nhds 0) :=
    (tendsto_subtype_val_atBot_nhds_zero.mono_left inf_le_left).comp hτ
  have hφr : Tendsto (fun k : ℕ => (molBump (n := n) (τ k).1 (τ k).2).rOut) atTop (nhds 0) := by
    have h2 : (fun k : ℕ => (molBump (n := n) (τ k).1 (τ k).2).rOut) = fun k => 2 * (τ k).1 := by
      funext k
      exact molBump_rOut _ _
    rw [h2]
    simpa [mul_comm] using hτ0.const_mul 2
  have hφr' : ∀ᶠ k : ℕ in atTop,
      (molBump (n := n) (τ k).1 (τ k).2).rOut
        ≤ 2 * (molBump (n := n) (τ k).1 (τ k).2).rIn := by
    filter_upwards with k
    rw [molBump_rOut, molBump_rIn]
  have hmain := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) (φ := fun k : ℕ => molBump (n := n) (τ k).1 (τ k).2)
    (l := atTop) (K := 2) hφr hφr' hv
  have hker : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin n)),
      molKernel (n := n) (τ k).1 (τ k).2 y
        = (molBump (n := n) (τ k).1 (τ k).2).normed volume y := by
    intro k y
    rw [ContDiffBump.normed_def, molKernel, molNorm, div_eq_mul_inv]
  filter_upwards [hmain] with x hx
  have hfun : (fun k : ℕ => mollify (n := n) (τ k).1 (τ k).2 v x)
      = fun k : ℕ => ((molBump (n := n) (τ k).1 (τ k).2).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) x := by
    funext k
    have h1 : mollify (n := n) (τ k).1 (τ k).2 v
        = molKernel (n := n) (τ k).1 (τ k).2 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v :=
      mollify_eq_convolution _ _ _
    rw [h1, show molKernel (n := n) (τ k).1 (τ k).2
        = (molBump (n := n) (τ k).1 (τ k).2).normed volume from funext (hker k)]
  rw [hfun]
  exact hx

/-! ## 4. `L^1` 收敛 -/

/-- `‖f‖` 的实积分等于 `L^1` 半范数的 `toReal`。 -/
theorem scalarChain_integral_norm_eq_toReal_eLpNorm {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    ∫ x, ‖f x‖ = (eLpNorm f 1 volume).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf]
  refine (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => norm_nonneg (f x)) hf.norm).trans ?_
  congr 1
  apply lintegral_congr
  intro x
  rw [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs]

/-- **`L^1` 函数的磨光在全空间 `L^1` 范数下收敛**（沿抽象序列 `τ`）。 -/
theorem scalarChain_tendsto_integral_norm_mollify
    (τ : ℕ → {ε : ℝ // 0 < ε})
    (hτ : Tendsto τ atTop (atBot ⊓ principal {ε : {ε : ℝ // 0 < ε} | ε.1 < 1}))
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemLp v 1 volume) :
    Tendsto (fun k : ℕ => ∫ x, ‖mollify (n := n) (τ k).1 (τ k).2 v x - v x‖) atTop (nhds 0) := by
  have hLp : Tendsto (fun k : ℕ =>
      eLpNorm (fun x => mollify (n := n) (τ k).1 (τ k).2 v x - v x) 1 volume)
      atTop (nhds 0) :=
    (lpTools_mollify_tendsto_Lp (n := n) (p := 1) le_rfl (by simp) hv).comp hτ
  have hreal : Tendsto (fun k : ℕ =>
      (eLpNorm (fun x => mollify (n := n) (τ k).1 (τ k).2 v x - v x) 1 volume).toReal)
      atTop (nhds 0) := by
    have hc : ContinuousAt ENNReal.toReal (0 : ℝ≥0∞) := ENNReal.continuousAt_toReal (by simp)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hc.tendsto.comp hLp
  refine hreal.congr' ?_
  filter_upwards with k
  exact (scalarChain_integral_norm_eq_toReal_eLpNorm
    (((mollify_contDiff (hv.locallyIntegrable le_rfl) (τ k).1 (τ k).2).continuous).aestronglyMeasurable.sub
      hv.aestronglyMeasurable)).symm

/-! ## 5. 整体可积情形的链式法则 -/

set_option maxHeartbeats 1600000 in
/-- **整体可积情形的链式法则**（抽象磨光序列版本）。

`v`、`h` 都整体可积，`h` 是 `v` 沿 `eᵢ` 的弱导数，`F` 是 `C^1`、`F 0 = 0`、`|F'| ≤ C`，
则 `F'(v)·h` 是 `F ∘ v` 的弱导数。证明用磨光 `v^{ε_k} → v`、`h^{ε_k} → h`（`L^1` 收敛）
与 `HasWeakDeriv.of_tendsto_l1`。

**性能说明**：磨光序列 `τ` 是自由变量，其投影 `(τ k).1`、`(τ k).2` 不可展开，
故 `whnf` 不会进入 `mollify` 的定义体。 -/
theorem hasWeakDeriv_comp_scalar_of_memLp_aux
    (τ : ℕ → {ε : ℝ // 0 < ε})
    (hτ : Tendsto τ atTop (atBot ⊓ principal {ε : {ε : ℝ // 0 < ε} | ε.1 < 1}))
    {v h : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hv : HasWeakDeriv v h i) (hv_mem : MemLp v 1 volume) (hh_mem : MemLp h 1 volume)
    {F F' : ℝ → ℝ} (hF0 : F 0 = 0) (hF : ContDiff ℝ 1 F) {C : ℝ}
    (hC : ∀ t, |F' t| ≤ C) (hF' : ∀ t, HasDerivAt F (F' t) t) :
    HasWeakDeriv (fun x => F (v x)) (fun x => F' (v x) * h x) i := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (F' 0)) (hC 0)
  have hlip := scalarChain_abs_sub_le hF' hC
  have hF'cont : Continuous F' := scalarChain_continuous_of_hasDerivAt hF hF'
  have hv_int : Integrable v := memLp_one_iff_integrable.mp hv_mem
  have hh_int : Integrable h := memLp_one_iff_integrable.mp hh_mem
  have hae := scalarChain_ae_tendsto_mollify τ hτ hv.1
  have hL1v := scalarChain_tendsto_integral_norm_mollify τ hτ hv_mem
  have hL1h := scalarChain_tendsto_integral_norm_mollify τ hτ hh_mem
  -- 磨光后的 `L^1` 性
  have hmollv : ∀ k : ℕ, MemLp (mollify (n := n) (τ k).1 (τ k).2 v) 1 volume := fun k =>
    memLp_iff.mpr (lt_of_le_of_lt
      (lpTools_eLpNorm_mollify_le (τ k).1 (τ k).2 le_rfl (by simp) hv_mem)
      (memLp_iff.mp hv_mem))
  have hmollh : ∀ k : ℕ, MemLp (mollify (n := n) (τ k).1 (τ k).2 h) 1 volume := fun k =>
    memLp_iff.mpr (lt_of_le_of_lt
      (lpTools_eLpNorm_mollify_le (τ k).1 (τ k).2 le_rfl (by simp) hh_mem)
      (memLp_iff.mp hh_mem))
  -- 每一项都是弱导数（经典链式法则 + `hasWeakDeriv_of_contDiff_one`）
  have hstep : ∀ k : ℕ, HasWeakDeriv
      (fun x => F (mollify (n := n) (τ k).1 (τ k).2 v x))
      (fun x => F' (mollify (n := n) (τ k).1 (τ k).2 v x) *
        mollify (n := n) (τ k).1 (τ k).2 h x) i := by
    intro k
    have hcd : ContDiff ℝ 1 (fun x => F (mollify (n := n) (τ k).1 (τ k).2 v x)) :=
      hF.comp ((mollify_contDiff hv.1 (τ k).1 (τ k).2).of_le (by simp))
    have hwd := hasWeakDeriv_of_contDiff_one hcd i
    have hderiv : (fun x => (fderiv ℝ
          (fun x => F (mollify (n := n) (τ k).1 (τ k).2 v x)) x)
          (EuclideanSpace.single i 1))
        = fun x => F' (mollify (n := n) (τ k).1 (τ k).2 v x) *
            mollify (n := n) (τ k).1 (τ k).2 h x := by
      funext x
      rw [fderiv_scalar_comp_apply
        (F := F) (u := fun y => mollify (n := n) (τ k).1 (τ k).2 v y)
        (x := x) (v := EuclideanSpace.single i 1)
        ((hF' _).differentiableAt)
        (((mollify_contDiff hv.1 (τ k).1 (τ k).2).differentiable (by simp)).differentiableAt)]
      rw [(hF' _).deriv]
      congr 1
      have h' := congrFun (approx_iterDeriv_mollify_single hv (τ k).1 (τ k).2) x
      simpa only [iterDeriv_cons, iterDeriv_nil] using h'
    rwa [hderiv] at hwd
  -- 极限函数的可积性
  have hlim_mem : MemLp (fun x => F (v x)) 1 volume := by
    refine MemLp.of_le (hv_mem.const_mul C)
      (hF.continuous.comp_aestronglyMeasurable hv_mem.aestronglyMeasurable) ?_
    filter_upwards with x
    have hmain : ‖F (v x)‖ ≤ C * ‖v x‖ := by
      calc ‖F (v x)‖ = ‖F (v x) - F 0‖ := by rw [hF0, sub_zero]
        _ ≤ C * ‖v x - 0‖ := by simpa only [Real.norm_eq_abs] using hlip (v x) 0
        _ = C * ‖v x‖ := by rw [sub_zero]
    rw [show ‖C * v x‖ = C * ‖v x‖ from by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hC0]]
    exact hmain
  have hglim_mem : MemLp (fun x => F' (v x) * h x) 1 volume := by
    refine MemLp.of_le (hh_mem.const_mul C)
      ((hF'cont.comp_aestronglyMeasurable hv_mem.aestronglyMeasurable).mul
        hh_mem.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [show ‖C * h x‖ = C * ‖h x‖ from by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hC0], norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC (v x)) (norm_nonneg (h x))
  -- 每一项的可积性
  have hu_mem : ∀ k : ℕ,
      MemLp (fun x => F (mollify (n := n) (τ k).1 (τ k).2 v x)) 1 volume := by
    intro k
    refine MemLp.of_le ((hmollv k).const_mul C)
      (hF.continuous.comp_aestronglyMeasurable (hmollv k).aestronglyMeasurable) ?_
    filter_upwards with x
    have hmain : ‖F (mollify (n := n) (τ k).1 (τ k).2 v x)‖
        ≤ C * ‖mollify (n := n) (τ k).1 (τ k).2 v x‖ := by
      calc ‖F (mollify (n := n) (τ k).1 (τ k).2 v x)‖
          = ‖F (mollify (n := n) (τ k).1 (τ k).2 v x) - F 0‖ := by rw [hF0, sub_zero]
        _ ≤ C * ‖mollify (n := n) (τ k).1 (τ k).2 v x - 0‖ := by
            simpa only [Real.norm_eq_abs] using hlip (mollify (n := n) (τ k).1 (τ k).2 v x) 0
        _ = C * ‖mollify (n := n) (τ k).1 (τ k).2 v x‖ := by rw [sub_zero]
    rw [show ‖C * mollify (n := n) (τ k).1 (τ k).2 v x‖
        = C * ‖mollify (n := n) (τ k).1 (τ k).2 v x‖ from by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hC0]]
    exact hmain
  have hg_mem : ∀ k : ℕ, MemLp (fun x =>
      F' (mollify (n := n) (τ k).1 (τ k).2 v x) *
        mollify (n := n) (τ k).1 (τ k).2 h x) 1 volume := by
    intro k
    refine MemLp.of_le ((hmollh k).const_mul C)
      ((hF'cont.comp_aestronglyMeasurable (hmollv k).aestronglyMeasurable).mul
        (hmollh k).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [show ‖C * mollify (n := n) (τ k).1 (τ k).2 h x‖
        = C * ‖mollify (n := n) (τ k).1 (τ k).2 h x‖ from by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hC0], norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (hC (mollify (n := n) (τ k).1 (τ k).2 v x)) (norm_nonneg _)
  -- 左端收敛：`‖F(v^ε) - F(v)‖ ≤ C‖v^ε - v‖`
  have hconv1 : Tendsto (fun k : ℕ =>
      ∫ x, ‖F (mollify (n := n) (τ k).1 (τ k).2 v x) - F (v x)‖) atTop (nhds 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_)
      (by simpa only [mul_zero] using hL1v.const_mul C)
    calc ∫ x, ‖F (mollify (n := n) (τ k).1 (τ k).2 v x) - F (v x)‖
        ≤ ∫ x, C * ‖mollify (n := n) (τ k).1 (τ k).2 v x - v x‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) ?_
            (Eventually.of_forall fun x => ?_)
          · exact ((memLp_one_iff_integrable.mp ((hmollv k).sub hv_mem))).norm.const_mul C
          · show ‖F (mollify (n := n) (τ k).1 (τ k).2 v x) - F (v x)‖
              ≤ C * ‖mollify (n := n) (τ k).1 (τ k).2 v x - v x‖
            simpa only [Real.norm_eq_abs] using
              hlip (mollify (n := n) (τ k).1 (τ k).2 v x) (v x)
      _ = C * ∫ x, ‖mollify (n := n) (τ k).1 (τ k).2 v x - v x‖ := integral_const_mul C _
  -- 右端第一项：`‖F'(v^ε)(h^ε - h)‖ ≤ C‖h^ε - h‖`
  have hterm1 : Tendsto (fun k : ℕ => ∫ x, ‖F'
        (mollify (n := n) (τ k).1 (τ k).2 v x) *
        (mollify (n := n) (τ k).1 (τ k).2 h x - h x)‖) atTop (nhds 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_)
      (by simpa only [mul_zero] using hL1h.const_mul C)
    calc ∫ x, ‖F' (mollify (n := n) (τ k).1 (τ k).2 v x) *
          (mollify (n := n) (τ k).1 (τ k).2 h x - h x)‖
        ≤ ∫ x, C * ‖mollify (n := n) (τ k).1 (τ k).2 h x - h x‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) ?_
            (Eventually.of_forall fun x => ?_)
          · exact ((memLp_one_iff_integrable.mp ((hmollh k).sub hh_mem))).norm.const_mul C
          · show ‖F' (mollify (n := n) (τ k).1 (τ k).2 v x) *
                (mollify (n := n) (τ k).1 (τ k).2 h x - h x)‖
                ≤ C * ‖mollify (n := n) (τ k).1 (τ k).2 h x - h x‖
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              (hC (mollify (n := n) (τ k).1 (τ k).2 v x)) (abs_nonneg _)
      _ = C * ∫ x, ‖mollify (n := n) (τ k).1 (τ k).2 h x - h x‖ := integral_const_mul C _
  -- 右端第二项：控制收敛
  have hterm2 : Tendsto (fun k : ℕ => ∫ x, ‖(F'
        (mollify (n := n) (τ k).1 (τ k).2 v x) - F' (v x)) * h x‖)
      atTop (nhds 0) := by
    have hdom : Integrable fun x => (2 * C) * ‖h x‖ := hh_int.norm.const_mul (2 * C)
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun x => ‖(F'
        (mollify (n := n) (τ k).1 (τ k).2 v x) - F' (v x)) * h x‖) volume := by
      intro k
      exact (((hF'cont.comp_aestronglyMeasurable (hmollv k).aestronglyMeasurable).sub
        (hF'cont.comp_aestronglyMeasurable hv_mem.aestronglyMeasurable)).mul
        hh_mem.aestronglyMeasurable).norm
    have hbd : ∀ k : ℕ, ∀ᵐ x ∂volume,
        ‖‖(F' (mollify (n := n) (τ k).1 (τ k).2 v x) - F' (v x)) * h x‖‖
          ≤ (2 * C) * ‖h x‖ := by
      intro k
      filter_upwards with x
      have h1 : ‖F' (mollify (n := n) (τ k).1 (τ k).2 v x)‖ ≤ C := by
        simpa only [Real.norm_eq_abs] using hC (mollify (n := n) (τ k).1 (τ k).2 v x)
      have h2 : ‖F' (v x)‖ ≤ C := by simpa only [Real.norm_eq_abs] using hC (v x)
      have h3 : ‖F' (mollify (n := n) (τ k).1 (τ k).2 v x) - F' (v x)‖ ≤ 2 * C := by
        linarith [norm_sub_le (F' (mollify (n := n) (τ k).1 (τ k).2 v x)) (F' (v x))]
      calc ‖‖(F' (mollify (n := n) (τ k).1 (τ k).2 v x) - F' (v x)) * h x‖‖
          = ‖(F' (mollify (n := n) (τ k).1 (τ k).2 v x) - F' (v x)) * h x‖ :=
            Real.norm_of_nonneg (norm_nonneg _)
        _ = ‖F' (mollify (n := n) (τ k).1 (τ k).2 v x) - F' (v x)‖ * ‖h x‖ := norm_mul _ _
        _ ≤ (2 * C) * ‖h x‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    have hlim : ∀ᵐ x ∂volume, Tendsto (fun k : ℕ => ‖(F'
          (mollify (n := n) (τ k).1 (τ k).2 v x) - F' (v x)) * h x‖)
        atTop (nhds 0) := by
      filter_upwards [hae] with x hx
      have hinner : Tendsto
          (fun k : ℕ => F' (mollify (n := n) (τ k).1 (τ k).2 v x)) atTop (nhds (F' (v x))) :=
        (hF'cont.tendsto (v x)).comp hx
      have hsub : Tendsto (fun k : ℕ => F'
            (mollify (n := n) (τ k).1 (τ k).2 v x) - F' (v x)) atTop (nhds 0) := by
        simpa only [sub_self] using hinner.sub (tendsto_const_nhds (x := F' (v x)))
      have hmul : Tendsto (fun k : ℕ => (F'
            (mollify (n := n) (τ k).1 (τ k).2 v x) - F' (v x)) * h x) atTop (nhds 0) := by
        simpa only [zero_mul] using hsub.mul_const (h x)
      simpa only [norm_zero] using hmul.norm
    simpa using tendsto_integral_of_dominated_convergence (fun x => (2 * C) * ‖h x‖)
      hmeas hdom hbd hlim
  -- 两个加项的可积性（用于拆积分）
  have hA_mem : ∀ k : ℕ, MemLp (fun x => F'
      (mollify (n := n) (τ k).1 (τ k).2 v x) *
      (mollify (n := n) (τ k).1 (τ k).2 h x - h x)) 1 volume := by
    intro k
    have h0 : MemLp (fun x => mollify (n := n) (τ k).1 (τ k).2 h x - h x) 1 volume :=
      (hmollh k).sub hh_mem
    refine MemLp.of_le (h0.const_mul C)
      ((hF'cont.comp_aestronglyMeasurable (hmollv k).aestronglyMeasurable).mul
        h0.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [show ‖C * (mollify (n := n) (τ k).1 (τ k).2 h x - h x)‖
        = C * ‖mollify (n := n) (τ k).1 (τ k).2 h x - h x‖ from by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hC0], norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (hC (mollify (n := n) (τ k).1 (τ k).2 v x)) (norm_nonneg _)
  have hB_mem : ∀ k : ℕ, MemLp (fun x => (F'
      (mollify (n := n) (τ k).1 (τ k).2 v x) - F' (v x)) * h x) 1 volume := by
    intro k
    refine MemLp.of_le (hh_mem.const_mul (2 * C))
      (((hF'cont.comp_aestronglyMeasurable (hmollv k).aestronglyMeasurable).sub
        (hF'cont.comp_aestronglyMeasurable hv_mem.aestronglyMeasurable)).mul
        hh_mem.aestronglyMeasurable) ?_
    filter_upwards with x
    have h1 : ‖F' (mollify (n := n) (τ k).1 (τ k).2 v x)‖ ≤ C := by
      simpa only [Real.norm_eq_abs] using hC (mollify (n := n) (τ k).1 (τ k).2 v x)
    have h2 : ‖F' (v x)‖ ≤ C := by simpa only [Real.norm_eq_abs] using hC (v x)
    have h3 : ‖F' (mollify (n := n) (τ k).1 (τ k).2 v x) - F' (v x)‖ ≤ 2 * C := by
      linarith [norm_sub_le (F' (mollify (n := n) (τ k).1 (τ k).2 v x)) (F' (v x))]
    have hcs : ‖(2 * C) * h x‖ = (2 * C) * ‖h x‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * C)]
    rw [hcs, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have hconv2 : Tendsto (fun k : ℕ => ∫ x, ‖F'
        (mollify (n := n) (τ k).1 (τ k).2 v x) *
        mollify (n := n) (τ k).1 (τ k).2 h x - F' (v x) * h x‖)
      atTop (nhds 0) := by
    have hsplit : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)), F'
          (mollify (n := n) (τ k).1 (τ k).2 v x) *
          mollify (n := n) (τ k).1 (τ k).2 h x - F' (v x) * h x
        = F' (mollify (n := n) (τ k).1 (τ k).2 v x) *
              (mollify (n := n) (τ k).1 (τ k).2 h x - h x)
            + (F' (mollify (n := n) (τ k).1 (τ k).2 v x)
              - F' (v x)) * h x := by
      intro k x
      ring
    have hbound : ∀ k : ℕ, ∫ x, ‖F'
          (mollify (n := n) (τ k).1 (τ k).2 v x) *
          mollify (n := n) (τ k).1 (τ k).2 h x - F' (v x) * h x‖
        ≤ (∫ x, ‖F' (mollify (n := n) (τ k).1 (τ k).2 v x) *
              (mollify (n := n) (τ k).1 (τ k).2 h x - h x)‖)
          + ∫ x, ‖(F' (mollify (n := n) (τ k).1 (τ k).2 v x)
              - F' (v x)) * h x‖ := by
      intro k
      have hcongr : (∫ x, ‖F' (mollify (n := n) (τ k).1 (τ k).2 v x) *
            mollify (n := n) (τ k).1 (τ k).2 h x - F' (v x) * h x‖)
          = ∫ x, ‖F' (mollify (n := n) (τ k).1 (τ k).2 v x) *
              (mollify (n := n) (τ k).1 (τ k).2 h x - h x)
              + (F' (mollify (n := n) (τ k).1 (τ k).2 v x)
                - F' (v x)) * h x‖ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hsplit k x]
      rw [hcongr]
      calc ∫ x, ‖F' (mollify (n := n) (τ k).1 (τ k).2 v x) *
            (mollify (n := n) (τ k).1 (τ k).2 h x - h x)
            + (F' (mollify (n := n) (τ k).1 (τ k).2 v x)
              - F' (v x)) * h x‖
          ≤ ∫ x, (‖F' (mollify (n := n) (τ k).1 (τ k).2 v x) *
                (mollify (n := n) (τ k).1 (τ k).2 h x - h x)‖
              + ‖(F' (mollify (n := n) (τ k).1 (τ k).2 v x)
                - F' (v x)) * h x‖) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) ?_
              (Eventually.of_forall fun x => norm_add_le _ _)
            exact (memLp_one_iff_integrable.mp (hA_mem k)).norm.add
              (memLp_one_iff_integrable.mp (hB_mem k)).norm
        _ = (∫ x, ‖F' (mollify (n := n) (τ k).1 (τ k).2 v x) *
                (mollify (n := n) (τ k).1 (τ k).2 h x - h x)‖)
              + ∫ x, ‖(F' (mollify (n := n) (τ k).1 (τ k).2 v x)
                - F' (v x)) * h x‖ :=
          integral_add ((memLp_one_iff_integrable.mp (hA_mem k)).norm)
            ((memLp_one_iff_integrable.mp (hB_mem k)).norm)
    refine squeeze_zero (fun k => by positivity) hbound ?_
    simpa only [add_zero] using hterm1.add hterm2
  exact HasWeakDeriv.of_tendsto_l1 (u := fun k x =>
      F (mollify (n := n) (τ k).1 (τ k).2 v x))
    (g := fun k x => F' (mollify (n := n) (τ k).1 (τ k).2 v x) *
      mollify (n := n) (τ k).1 (τ k).2 h x)
    (uLim := fun x => F (v x)) (gLim := fun x => F' (v x) * h x) (i := i)
    hstep (fun k => memLp_one_iff_integrable.mp (hu_mem k))
    (memLp_one_iff_integrable.mp hlim_mem)
    (fun k => memLp_one_iff_integrable.mp (hg_mem k))
    (memLp_one_iff_integrable.mp hglim_mem) hconv1 hconv2

/-- **整体可积情形的链式法则**（标准磨光序列版本）。 -/
theorem hasWeakDeriv_comp_scalar_of_memLp
    {v h : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hv : HasWeakDeriv v h i) (hv_mem : MemLp v 1 volume) (hh_mem : MemLp h 1 volume)
    {F F' : ℝ → ℝ} (hF0 : F 0 = 0) (hF : ContDiff ℝ 1 F) {C : ℝ}
    (hC : ∀ t, |F' t| ≤ C) (hF' : ∀ t, HasDerivAt F (F' t) t) :
    HasWeakDeriv (fun x => F (v x)) (fun x => F' (v x) * h x) i :=
  hasWeakDeriv_comp_scalar_of_memLp_aux scalarChainTau scalarChainTau_tendsto
    hv hv_mem hh_mem hF0 hF hC hF'

/-! ## 6. 主定理：一般情形 -/

set_option maxHeartbeats 800000 in
/-- **标量链式法则**（Evans §5.2 定理 3 的标量特化）。

`u` 沿 `eᵢ` 有弱导数 `g`，`F : ℝ → ℝ` 满足 `F 0 = 0`、`F` 是 `C^1`、`|F'| ≤ C`，
则 `F ∘ u` 沿 `eᵢ` 的弱导数为 `F'(u) · g`。

证明：取光滑截断 `w`（`w ≡ 1` 于 `tsupport ψ` 的邻域），`v = w·u`、`h' = w·g + ∂ᵢw·u`
都整体可积，由 `hasWeakDeriv_comp_scalar_of_memLp` 得 `v` 情形的链式法则；
再利用 `w ≡ 1`、`∂ᵢw = 0` 于 `tsupport ψ` 上比较两边的积分。 -/
theorem hasWeakDeriv_comp_scalar {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) {F F' : ℝ → ℝ}
    (hF0 : F 0 = 0) (hF : ContDiff ℝ 1 F) {C : ℝ} (hC : ∀ t, |F' t| ≤ C)
    (hF' : ∀ t, HasDerivAt F (F' t) t) :
    HasWeakDeriv (fun x => F (u x)) (fun x => F' (u x) * g x) i := by
  classical
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (F' 0)) (hC 0)
  have hlip := scalarChain_abs_sub_le hF' hC
  have hF'cont : Continuous F' := scalarChain_continuous_of_hasDerivAt hF hF'
  refine ⟨?_, ?_, ?_⟩
  · refine (h.1.smul C).mono (hF.continuous.comp_aestronglyMeasurable h.1.aestronglyMeasurable) ?_
    filter_upwards with x
    have key : ‖F (u x)‖ ≤ C * ‖u x‖ := by
      calc ‖F (u x)‖ = ‖F (u x) - F 0‖ := by rw [hF0, sub_zero]
        _ ≤ C * ‖u x - 0‖ := by simpa only [Real.norm_eq_abs] using hlip (u x) 0
        _ = C * ‖u x‖ := by rw [sub_zero]
    rw [show ‖(C • u) x‖ = C * ‖u x‖ from by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hC0]]
    exact key
  · refine (h.2.1.smul C).mono
      ((hF'cont.comp_aestronglyMeasurable h.1.aestronglyMeasurable).mul
        h.2.1.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [show ‖(C • g) x‖ = C * ‖g x‖ from by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hC0],
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC (u x)) (abs_nonneg (g x))
  · intro ψ hψ hcψ
    obtain ⟨R, hRpos, hR⟩ := hcψ.isBounded.exists_pos_norm_le
    let κ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
      ⟨R + 1, R + 2, by linarith, by linarith⟩
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => κ x
    have hw_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) w := ContDiffBump.contDiff κ
    have hw_cs : HasCompactSupport w := ContDiffBump.hasCompactSupport κ
    have hw_one : ∀ x, ‖x‖ ≤ R + 1 → w x = 1 := by
      intro x hx
      exact ContDiffBump.one_of_mem_closedBall κ
        (by rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]; exact hx)
    have hdw_zero : ∀ x, ‖x‖ < R + 1 →
        (fderiv ℝ w x) (EuclideanSpace.single i 1) = 0 := by
      intro x hx
      have hopen : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + 1) ∈ nhds x :=
        IsOpen.mem_nhds Metric.isOpen_ball (by rwa [Metric.mem_ball, dist_zero_right])
      have heq : w =ᶠ[nhds x] fun _ => (1 : ℝ) := by
        filter_upwards [hopen] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact hw_one y (le_of_lt hy)
      rw [heq.fderiv_eq]
      simp
    set v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => w x * u x with hvdef
    set h' : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => w x * g x + (fderiv ℝ w x) (EuclideanSpace.single i 1) * u x with hh'def
    have hwd : HasWeakDeriv v h' i :=
      h.mul_left h.1 h.2.1 hw_cd
        (locallyIntegrable_mul_of_hasCompactSupport hw_cd.continuous hw_cs h.1)
        ((locallyIntegrable_mul_of_hasCompactSupport hw_cd.continuous hw_cs h.2.1).add
          (locallyIntegrable_mul_of_hasCompactSupport (continuous_fderiv_apply hw_cd _)
            (hasCompactSupport_fderiv_apply hw_cs _) h.1))
    have hInt_v : Integrable (fun x => w x * u x) :=
      h.1.integrable_smul_left_of_hasCompactSupport (𝕜 := ℝ) (f := u) (g := w)
        hw_cd.continuous hw_cs
    have hv_mem : MemLp v 1 volume := by
      rw [hvdef, memLp_one_iff_integrable]
      exact hInt_v
    have hInt_h' : Integrable (fun x =>
        w x * g x + (fderiv ℝ w x) (EuclideanSpace.single i 1) * u x) :=
      (h.2.1.integrable_smul_left_of_hasCompactSupport (𝕜 := ℝ) (f := g) (g := w)
        hw_cd.continuous hw_cs).add
        (h.1.integrable_smul_left_of_hasCompactSupport (𝕜 := ℝ) (f := u)
          (g := fun x => (fderiv ℝ w x) (EuclideanSpace.single i 1))
          (continuous_fderiv_apply hw_cd _) (hasCompactSupport_fderiv_apply hw_cs _))
    have hh'_mem : MemLp h' 1 volume := by
      rw [hh'def, memLp_one_iff_integrable]
      exact hInt_h'
    have hcomp := hasWeakDeriv_comp_scalar_of_memLp hwd hv_mem hh'_mem hF0 hF hC hF'
    have hmain := hcomp.integral_eq_neg hψ hcψ
    have hpt1 : ∀ x, F (v x) * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
        = F (u x) * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) := by
      intro x
      by_cases hx : x ∈ tsupport ψ
      · have hxR : ‖x‖ ≤ R := hR x hx
        have hvu : v x = u x := by
          simp only [hvdef]
          rw [hw_one x (by linarith), one_mul]
        rw [hvu]
      · have h0 : (fderiv ℝ ψ x) (EuclideanSpace.single i 1) = 0 := by
          have hopen : (tsupport ψ)ᶜ ∈ nhds x :=
            (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx
          have heq : ψ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
            filter_upwards [hopen] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          rw [heq.fderiv_eq]
          simp
        rw [h0, mul_zero, mul_zero]
    have hpt2 : ∀ x, F' (v x) * h' x * ψ x = F' (u x) * g x * ψ x := by
      intro x
      by_cases hx : x ∈ tsupport ψ
      · have hxR : ‖x‖ ≤ R := hR x hx
        have hvu : v x = u x := by
          simp only [hvdef]
          rw [hw_one x (by linarith), one_mul]
        have hwx : w x = 1 := hw_one x (by linarith)
        have hdw : (fderiv ℝ w x) (EuclideanSpace.single i 1) = 0 := hdw_zero x (by linarith)
        have hh'x : h' x = g x := by
          simp only [hh'def]
          rw [hwx, hdw, zero_mul, one_mul, add_zero]
        rw [hvu, hh'x]
      · have h0 : ψ x = 0 := by
          by_contra hne
          exact hx (subset_tsupport ψ (Function.mem_support.mpr hne))
        rw [h0, mul_zero, mul_zero]
    rw [show ∫ x, F (v x) * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
        = ∫ x, F (u x) * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) from
      integral_congr_ae (Eventually.of_forall hpt1)] at hmain
    rw [show ∫ x, F' (v x) * h' x * ψ x = ∫ x, F' (u x) * g x * ψ x from
      integral_congr_ae (Eventually.of_forall hpt2)] at hmain
    exact hmain

end LeanProject.PDE
