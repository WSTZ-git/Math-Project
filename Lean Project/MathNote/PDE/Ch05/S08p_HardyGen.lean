import MathNote.PDE.Ch05.S08o_HardyOK
import MathNote.PDE.Approximation.CbarDensity
import MathNote.PDE.Ch05.S06b_SobolevEmbedding

/-!
# 第 5 章 §8 Hardy 不等式：一般 `u ∈ H¹(B(0,r))` 情形

对应 LaTeX：`contents/Chapter-05/section-08.tex` 第 230–249 行（`theorem:ch05-Hardy` 第 5 步）。

`S08o_HardyOK.lean` 已证 `u ∈ C^∞(\overline{B(0,r)})` 情形。本文件在其上完成一般的
`u ∈ H¹(B(0,r))`：

1. 由「直到边界光滑」逼近定理取 `uₘ`（全空间 `C^∞`，从而 `uₘ ∈ C^∞(\overline{B(0,r)})`），
   且 `uₘ → u` 于 `H¹(B(0,r))`；
2. 对每个 `uₘ` 用 `theorem_ch05_Hardy_contDiff`；
3. 按 `NOTES_ISSUES` 第 40 条：由 Riesz 定理取子列 `u_{m_k} → u` a.e.，对该子列用 Fatou；
4. 右端的 `∫(|Duₘ|² + C uₘ²/r²)` 用 `eLpNorm` 的三角不等式与连续性收敛到
   `∫(|Du|² + C u²/r²)`（整列极限存在，故子列极限相同）。

## 载体

本库的「直到边界光滑」逼近定理（`CbarDensity.cbApprox_of_isC1Boundary_one`，
即 `theorem:ch05-直到边界光滑的函数整体逼近定理`）以 `MemWkpOn`（全空间弱导数载体）
为假设，故 `theorem_ch05_Hardy` 的假设写成 `MemWkpOn 2 1 (B(0,r))`；结论中的
`|Du|²` 取 `MemWkpOn` 的弱导数代表 `s08p_wgrad`（`|Du|² = Σᵢ (∂ᵢu)²`）。

## 环境清单

| LaTeX | Lean | 步数 |
|---|---|---|
| `theorem:ch05-Hardy` | `theorem_ch05_Hardy` | 4 |
-/

open MeasureTheory Filter Metric
open scoped ENNReal Topology NNReal RealInnerProductSpace

set_option maxHeartbeats 16000000

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 一、工具引理 -/

/-- `‖L‖ ^ 2 = Σ_i (L e_i) ^ 2`（`e_i` 为标准正交基）。 -/
theorem s08p_clm_norm_sq_eq_sum (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i : Fin n, (L (EuclideanSpace.single i 1)) ^ 2 := by
  classical
  set y : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm L with hy
  have hL : ‖L‖ = ‖y‖ := by
    rw [hy]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map L).symm
  have hinner : ∀ v : EuclideanSpace ℝ (Fin n), ⟪y, v⟫ = L v := by
    intro v
    rw [hy]
    exact InnerProductSpace.toDual_symm_apply
  rw [hL, ← OrthonormalBasis.sum_sq_inner_left (EuclideanSpace.basisFun (Fin n) ℝ) y]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [EuclideanSpace.basisFun_apply, hinner]

/-- `‖t‖ₑ ^ (2 : ℝ) = ofReal (t ^ 2)`（实数情形）。 -/
theorem s08p_eNorm_sq (t : ℝ) : ‖t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (t ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg t), sq_abs]

/-- `(‖g‖_{L²(μ)}) ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)`。 -/
theorem s08p_eLpNorm_two_sq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : AEStronglyMeasurable g μ) :
    (eLpNorm g 2 μ) ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
  have hmain : (eLpNorm g 2 μ) ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) hg]
    rw [show ((2 : ℝ≥0∞)).toReal = (2 : ℝ) by norm_num, one_div]
    exact ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0) _
  rw [show (eLpNorm g 2 μ) ^ 2 = (eLpNorm g 2 μ) ^ (2 : ℝ) from
    (ENNReal.rpow_natCast (eLpNorm g 2 μ) 2).symm]
  exact hmain

/-- `MemLp g 2 μ` 时 `(‖g‖_{L²(μ)}) ^ 2 = ofReal ∫ g²`。 -/
theorem s08p_eLpNorm_two_sq_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ) ^ 2 = ENNReal.ofReal (∫ x, (g x) ^ 2 ∂μ) := by
  rw [s08p_eLpNorm_two_sq_lintegral hg.aestronglyMeasurable]
  have hcongr : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ)
      = ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μ :=
    lintegral_congr fun x => s08p_eNorm_sq _
  rw [hcongr]
  exact (ofReal_integral_eq_lintegral_ofReal hg.integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm

/-- `iterDeriv v [i]` 连续（`v` 为 `C¹`）。 -/
theorem s08p_continuous_iterDeriv_single {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 1 v) (i : Fin n) : Continuous (iterDeriv v [i]) := by
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin n) => fderiv ℝ v x :=
    hv.continuous_fderiv (by norm_num)
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      (fderiv ℝ v x) (EuclideanSpace.single i 1) :=
    h1.clm_apply continuous_const
  exact h2

/-- `x ↦ (‖x‖ ^ 2)⁻¹` 可测。 -/
theorem s08p_measurable_inv_norm_sq :
    Measurable fun x : EuclideanSpace ℝ (Fin n) => (‖x‖ ^ 2)⁻¹ := by
  have h : Measurable fun x : EuclideanSpace ℝ (Fin n) => (1 : ℝ) / ‖x‖ ^ 2 :=
    measurable_const.div ((continuous_norm.pow 2).measurable)
  simpa [one_div] using h

/-- `x ↦ (‖x‖ ^ 2)⁻¹` 强可测。 -/
theorem s08p_aestronglyMeasurable_inv_norm_sq (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => (‖x‖ ^ 2)⁻¹) μ :=
  s08p_measurable_inv_norm_sq.aestronglyMeasurable

/-- `x ↦ ‖x‖⁻¹` 强可测。 -/
theorem s08p_aestronglyMeasurable_inv_norm (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => (‖x‖)⁻¹) μ := by
  have h : Measurable fun x : EuclideanSpace ℝ (Fin n) => (1 : ℝ) / ‖x‖ :=
    measurable_const.div continuous_norm.measurable
  exact (by simpa [one_div] using h : Measurable
    (fun x : EuclideanSpace ℝ (Fin n) => (‖x‖)⁻¹)).aestronglyMeasurable

/-- `u ∈ L²(μ)` 时 `x ↦ u x ^ 2 / ‖x‖ ^ 2` 强可测。 -/
theorem s08p_aestronglyMeasurable_sq_div_norm_sq {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hu : MemLp u 2 μ) :
    AEStronglyMeasurable (fun x => u x ^ 2 / ‖x‖ ^ 2) μ := by
  have hsq : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => u x * u x) μ :=
    (hu.aestronglyMeasurable.mul hu.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun x => rfl)
  have hinv : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => (‖x‖ ^ 2)⁻¹) μ :=
    s08p_aestronglyMeasurable_inv_norm_sq μ
  have hprod : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) => (u x * u x) * (‖x‖ ^ 2)⁻¹) μ :=
    (hsq.mul hinv).congr (Filter.Eventually.of_forall fun x => rfl)
  simpa only [div_eq_mul_inv, pow_two] using hprod

/-- `u` 强可测时 `x ↦ u x / ‖x‖` 强可测。 -/
theorem s08p_aestronglyMeasurable_div_norm {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x => u x / ‖x‖) μ := by
  have hprod : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) => u x * (‖x‖)⁻¹) μ :=
    (hu.mul (s08p_aestronglyMeasurable_inv_norm μ)).congr
      (Filter.Eventually.of_forall fun x => rfl)
  simpa only [div_eq_mul_inv] using hprod

/-- `∫⁻ x, ofReal ‖fderiv v x‖² = Σ_i (‖∂ᵢv‖_{L²(μ)})²`。 -/
theorem s08p_lintegral_norm_fderiv_sq {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 1 v) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ v x‖ ^ 2) ∂μ
      = ∑ i : Fin n, (eLpNorm (iterDeriv v [i]) 2 μ) ^ 2 := by
  classical
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (‖fderiv ℝ v x‖ ^ 2)
        = ∑ i : Fin n, ‖iterDeriv v [i] x‖ₑ ^ (2 : ℝ) := by
    intro x
    have h1 : ‖fderiv ℝ v x‖ ^ 2 = ∑ i : Fin n, (iterDeriv v [i] x) ^ 2 := by
      rw [s08p_clm_norm_sq_eq_sum (fderiv ℝ v x)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rfl
    rw [h1, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    exact Finset.sum_congr rfl (fun i _ => (s08p_eNorm_sq _).symm)
  have hmeas : ∀ i : Fin n, Measurable
      (fun x : EuclideanSpace ℝ (Fin n) => ‖iterDeriv v [i] x‖ₑ ^ (2 : ℝ)) := by
    intro i
    have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal ((iterDeriv v [i] x) ^ 2)) :=
      ENNReal.continuous_ofReal.comp ((s08p_continuous_iterDeriv_single hv i).pow 2)
    have hcongr : (fun x : EuclideanSpace ℝ (Fin n) => ‖iterDeriv v [i] x‖ₑ ^ (2 : ℝ))
        = fun x => ENNReal.ofReal ((iterDeriv v [i] x) ^ 2) := by
      funext x
      exact s08p_eNorm_sq _
    rw [hcongr]
    exact hc2.measurable
  calc ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ v x‖ ^ 2) ∂μ
      = ∫⁻ x, ∑ i : Fin n, ‖iterDeriv v [i] x‖ₑ ^ (2 : ℝ) ∂μ := lintegral_congr hpt
    _ = ∑ i : Fin n, ∫⁻ x, ‖iterDeriv v [i] x‖ₑ ^ (2 : ℝ) ∂μ :=
        lintegral_finsetSum (μ := μ) (s := Finset.univ) (f := fun i x =>
          ‖iterDeriv v [i] x‖ₑ ^ (2 : ℝ)) (fun i _ => hmeas i)
    _ = ∑ i : Fin n, (eLpNorm (iterDeriv v [i]) 2 μ) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (s08p_eLpNorm_two_sq_lintegral
          ((s08p_continuous_iterDeriv_single hv i).aestronglyMeasurable)).symm

/-- 有限个 `ℝ≥0∞` 序列之和的极限。 -/
theorem s08p_tendsto_sum_fin {ι : Type*} {l : Filter ι} {m : ℕ}
    {F : Fin m → ι → ℝ≥0∞} {A : Fin m → ℝ≥0∞}
    (h : ∀ i, Filter.Tendsto (F i) l (𝓝 (A i))) :
    Filter.Tendsto (fun t => ∑ i, F i t) l (𝓝 (∑ i, A i)) := by
  have key : ∀ s : Finset (Fin m),
      Filter.Tendsto (fun t => ∑ i ∈ s, F i t) l (𝓝 (∑ i ∈ s, A i)) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using tendsto_const_nhds
    | insert a s ha ih => simpa [Finset.sum_insert ha] using (h a).add ih
  simpa using key Finset.univ

/-! ## 二、单个 `C¹` 函数的 `∫⁻` 形式 Hardy 界 -/

/-- **光滑（`C¹`）函数的 Hardy 不等式的 `∫⁻` 形式**（球上，`n ≥ 3`）：
`∫⁻_{B} ofReal(u²/‖x‖²) ≤ 4(Σ_i ‖∂ᵢu‖²_{L²} + (C/r²)‖u‖²_{L²})`，
其中右端的 `L²` 半范数都取在 `B(0,r)` 上。 -/
theorem s08p_lintegral_bound_of_contDiff [NeZero n] {r M : ℝ} (hn : 3 ≤ n) (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v)
    (hM : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |v x| ≤ M) :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ENNReal.ofReal (v x ^ 2 / ‖x‖ ^ 2)
      ≤ 4 * ((∑ i : Fin n,
            (eLpNorm (iterDeriv v [i]) 2
              (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))) ^ 2)
          + ENNReal.ofReal (hardyBallC n / r ^ 2) *
              (eLpNorm v 2
                (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))) ^ 2) := by
  classical
  have hH := theorem_ch05_Hardy_contDiff (n := n) hn hr hv
  have hInt1 : IntegrableOn (fun x => v x ^ 2 / ‖x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
    integrableOn_hardy_u_sq_div_norm_sq (n := n) (r := r) (M := M) hn hv hM
  have hInt2 : IntegrableOn (fun x => ‖fderiv ℝ v x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
    integrableOn_hardy_norm_fderiv_sq (n := n) (r := r) hv
  have hInt3 : IntegrableOn (fun x => v x ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
    integrableOn_hardy_u_sq (n := n) (r := r) hv
  have hInt4 : IntegrableOn (fun x => hardyBallC n * v x ^ 2 / r ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume := by
    have h := hInt3.const_mul (hardyBallC n / r ^ 2)
    refine h.congr ?_
    filter_upwards with x
    ring
  -- 左端：`∫⁻ ofReal = ofReal ∫`
  have hLHS : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        ENNReal.ofReal (v x ^ 2 / ‖x‖ ^ 2)
      = ENNReal.ofReal (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          v x ^ 2 / ‖x‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hInt1
      (Filter.Eventually.of_forall fun x => by positivity)).symm
  rw [hLHS]
  refine (ENNReal.ofReal_le_ofReal hH).trans ?_
  -- 右端：拆分与换算
  have hsplit : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        (‖fderiv ℝ v x‖ ^ 2 + hardyBallC n * v x ^ 2 / r ^ 2)
      = (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖fderiv ℝ v x‖ ^ 2)
        + ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, hardyBallC n * v x ^ 2 / r ^ 2 :=
    integral_add hInt2 hInt4
  have hconst : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        hardyBallC n * v x ^ 2 / r ^ 2
      = hardyBallC n / r ^ 2 *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, v x ^ 2 := by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) => hardyBallC n * v x ^ 2 / r ^ 2)
        = fun x => (hardyBallC n / r ^ 2) * v x ^ 2 from by funext x; ring]
    exact integral_const_mul _ _
  have hC0 : (0 : ℝ) ≤ hardyBallC n / r ^ 2 := by
    have hc : 0 < hardyBallC n := by
      rw [hardyBallC_eq hn]
      exact mul_pos (by exact_mod_cast (by omega : 0 < n)) (hardyBallEps_pos hn)
    positivity
  have hJ0 : (0 : ℝ) ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖fderiv ℝ v x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hK0 : (0 : ℝ) ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, v x ^ 2 :=
    integral_nonneg fun x => by positivity
  have hvL2 : MemLp v 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) := by
    rw [memLp_two_iff_integrable_sq
      (hv.continuous.aestronglyMeasurable : AEStronglyMeasurable v
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)))]
    exact hInt3
  have hexp : ENNReal.ofReal (4 * ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          ‖fderiv ℝ v x‖ ^ 2)
        + hardyBallC n / r ^ 2 *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, v x ^ 2))
      = 4 * (ENNReal.ofReal (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            ‖fderiv ℝ v x‖ ^ 2)
          + ENNReal.ofReal (hardyBallC n / r ^ 2) *
              ENNReal.ofReal (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, v x ^ 2)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    rw [ENNReal.ofReal_add hJ0 (mul_nonneg hC0 hK0), ENNReal.ofReal_mul hC0]
  rw [hsplit, hconst, hexp]
  gcongr
  · rw [ofReal_integral_eq_lintegral_ofReal hInt2
      (Filter.Eventually.of_forall fun x => by positivity)]
    exact le_of_eq (s08p_lintegral_norm_fderiv_sq hv
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)))
  · rw [s08p_eLpNorm_two_sq_ofReal hvL2]

/-! ## 三、一阶弱导数的取定 -/

/-- 从 `MemWkpOn` 中取定的一阶弱导数 `∂ᵢu`。 -/
noncomputable def s08p_wgrad {r : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn 2 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) u) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  Classical.choose (hu [i] (by simp))

/-- 取定的 `∂ᵢu` 是弱导数且属于 `L²`。 -/
theorem s08p_wgrad_spec {r : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn 2 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) u) (i : Fin n) :
    HasWeakDerivMulti u [i] (s08p_wgrad hu i) ∧
      MemLp (s08p_wgrad hu i) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) :=
  Classical.choose_spec (hu [i] (by simp))

/-! ## 四、一般 `u ∈ H¹(B(0,r))` 情形（笔记 244–249 行） -/

/-- **`theorem:ch05-Hardy`**（LaTeX 123–132 行；证明的第 5 步在 244–249 行）：
设 `n ≥ 3`、`r > 0`，`u ∈ H¹(B(0,r))`。则 `u/‖x‖ ∈ L²(B(0,r))`，且
`∫_{B(0,r)} u²/‖x‖² ≤ 4∫_{B(0,r)}(|Du|² + C u²/r²)`，
`C = n/(2(n−2+√((n−3)(n−1))))`。

证明路线：光滑情形用 `S08l`–`S08o` 的散度定理路线（用光滑径向截断 `ψ_δ` 挖去球心，
等价于修订后笔记的环域 `A_ε` + Green 恒等式 + 令 `ε → 0`，见 `S08l_HardyDone.lean`
文件头「与修订后笔记环域路线的等价性」）；一般 `u ∈ H¹` 用边界光滑逼近、
Riesz 子列 a.e. 收敛、Fatou，与笔记第 244–249 行一致。 -/
theorem theorem_ch05_Hardy [NeZero n] {r : ℝ} (hn : 3 ≤ n) (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn 2 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) u) :
    MemLp (fun x => u x / ‖x‖) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) ∧
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2 / ‖x‖ ^ 2
      ≤ 4 * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          (∑ i : Fin n, (s08p_wgrad hu i x) ^ 2 + hardyBallC n * u x ^ 2 / r ^ 2) := by
  classical
  -- ── 第 1 步（LaTeX: 第 244 行）边界光滑逼近：`uₘ ∈ C^∞(ℝⁿ)`，`uₘ → u` 于 `H¹(B(0,r))`
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hptop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hBopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) := Metric.isOpen_ball
  have hBbdd : Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) :=
    Metric.isBounded_ball
  have hC1 : IsC1Boundary (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) :=
    Ch05.isCkBoundary_ball (0 : EuclideanSpace ℝ (Fin n)) hr (by norm_num)
  obtain ⟨uₘ, huₘ_cd, _huₘ_mem, huₘ_conv⟩ :=
    cbApprox_of_isC1Boundary_one (n := n) hBopen hBbdd hC1 hp1 hptop hu
  -- 收敛性
  have hconv_u : Tendsto
      (fun m => eLpNorm (fun x => uₘ m x - u x) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))) atTop (𝓝 0) := by
    obtain ⟨g0, hg0, hgt⟩ := huₘ_conv [] (by simp)
    rw [show g0 = u from hg0] at hgt
    simpa using hgt
  have hconv_deriv : ∀ i : Fin n, Tendsto
      (fun m => eLpNorm (fun x => iterDeriv (uₘ m) [i] x - s08p_wgrad hu i x) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))) atTop (𝓝 0) := by
    intro i
    obtain ⟨g, hg, hgt⟩ := huₘ_conv [i] (by simp)
    have hae : g =ᵐ[volume] s08p_wgrad hu i :=
      HasWeakDerivMulti.ae_eq hg (s08p_wgrad_spec hu i).1
    have hae' : g =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)]
        s08p_wgrad hu i := ae_restrict_of_ae hae
    have hcongr : (fun m => eLpNorm (fun x => iterDeriv (uₘ m) [i] x - g x) 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)))
        = fun m => eLpNorm (fun x => iterDeriv (uₘ m) [i] x - s08p_wgrad hu i x) 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) := by
      funext m
      refine eLpNorm_congr_ae ?_
      filter_upwards [hae'] with x hx
      rw [hx]
    rw [← hcongr]
    exact hgt
  -- ── 第 2 步（LaTeX: 第 244 行）`u ∈ L²(B)` 与每个 `uₘ` 在球上的界
  have hu_memLp : MemLp u 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) := by
    obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
    rwa [show g = u from hg] at hgm
  have hMbound : ∀ m, ∃ M : ℝ,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |uₘ m x| ≤ M := by
    intro m
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
      |>.exists_bound_of_continuousOn ((huₘ_cd m).continuous.continuousOn)
    exact ⟨M, fun x hx => by
      have h1 := hM x (Metric.ball_subset_closedBall hx)
      rwa [Real.norm_eq_abs] at h1⟩
  choose Mm hMm using hMbound
  -- ── 关键量
  set a0 : ℝ≥0∞ := eLpNorm u 2
    (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) with ha0
  set ai : Fin n → ℝ≥0∞ := fun i => eLpNorm (s08p_wgrad hu i) 2
    (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) with hai
  set d0 : ℕ → ℝ≥0∞ := fun m => eLpNorm (fun x => uₘ m x - u x) 2
    (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) with hd0
  set di : ℕ → Fin n → ℝ≥0∞ := fun m i =>
    eLpNorm (fun x => iterDeriv (uₘ m) [i] x - s08p_wgrad hu i x) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) with hdi
  set C : ℕ → ℝ≥0∞ := fun m =>
      4 * ((∑ i : Fin n, (di m i + ai i) ^ 2)
        + ENNReal.ofReal (hardyBallC n / r ^ 2) * (d0 m + a0) ^ 2) with hC
  set Clim : ℝ≥0∞ :=
      4 * ((∑ i : Fin n, (ai i) ^ 2)
        + ENNReal.ofReal (hardyBallC n / r ^ 2) * (a0) ^ 2) with hClim
  -- ── 第 3 步（LaTeX: 第 244 行）对每个 `uₘ` 用光滑情形的 Hardy 不等式
  have hstep : ∀ m, eLpNorm (fun x => (uₘ m x) ^ 2 / ‖x‖ ^ 2) 1
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) ≤ C m := by
    intro m
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
        (uₘ m x) ^ 2 / ‖x‖ ^ 2)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) :=
      (((huₘ_cd m).continuous.pow 2).measurable.div
        ((continuous_norm.pow 2).measurable)).aestronglyMeasurable
    have hconv : eLpNorm (fun x => (uₘ m x) ^ 2 / ‖x‖ ^ 2) 1
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))
        = ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            ENNReal.ofReal ((uₘ m x) ^ 2 / ‖x‖ ^ 2) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
      refine lintegral_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    rw [hconv]
    have hderiv : ∀ i : Fin n, eLpNorm (iterDeriv (uₘ m) [i]) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) ≤ di m i + ai i := by
      intro i
      have heq : iterDeriv (uₘ m) [i]
          = (fun x => iterDeriv (uₘ m) [i] x - s08p_wgrad hu i x) + s08p_wgrad hu i := by
        funext x
        simp only [Pi.add_apply]
        ring
      rw [heq]
      exact eLpNorm_add_le hp1
    have hu_le : eLpNorm (uₘ m) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) ≤ d0 m + a0 := by
      have heq : uₘ m = (fun x => uₘ m x - u x) + u := by
        funext x
        simp only [Pi.add_apply]
        ring
      rw [heq]
      exact eLpNorm_add_le hp1
    refine (s08p_lintegral_bound_of_contDiff (n := n) (r := r) (M := Mm m) hn hr
      ((huₘ_cd m).of_le (by simp)) (hMm m)).trans ?_
    change _ ≤ 4 * ((∑ i : Fin n, (di m i + ai i) ^ 2)
      + ENNReal.ofReal (hardyBallC n / r ^ 2) * (d0 m + a0) ^ 2)
    refine mul_le_mul_right ?_ 4
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ bot_le (hderiv i) 2
    · exact mul_le_mul_right (pow_le_pow_left₀ bot_le hu_le 2) _
  -- ── 第 4 步（LaTeX: 第 247–248 行）右端的极限
  have hd0_tend : Tendsto d0 atTop (𝓝 0) := by
    rw [hd0]
    exact hconv_u
  have hdi_tend : ∀ i : Fin n, Tendsto (fun m => di m i) atTop (𝓝 0) := by
    intro i
    rw [hdi]
    exact hconv_deriv i
  have hsum_tend : Tendsto (fun m => ∑ i : Fin n, (di m i + ai i) ^ 2) atTop
      (𝓝 (∑ i : Fin n, (ai i) ^ 2)) := by
    refine s08p_tendsto_sum_fin (fun i => ?_)
    have h1 : Tendsto (fun m => di m i + ai i) atTop (𝓝 (0 + ai i)) :=
      (hdi_tend i).add tendsto_const_nhds
    have h2 : Tendsto (fun x : ℝ≥0∞ => x ^ 2) (𝓝 (0 + ai i)) (𝓝 ((0 + ai i) ^ 2)) :=
      (ENNReal.continuous_pow 2).continuousAt.tendsto
    have h3 := h2.comp h1
    simpa [Function.comp_def, zero_add] using h3
  have hprod_tend : Tendsto (fun m => ENNReal.ofReal (hardyBallC n / r ^ 2)
        * (d0 m + a0) ^ 2) atTop (𝓝 (ENNReal.ofReal (hardyBallC n / r ^ 2) * (a0) ^ 2)) := by
    have h2 : Tendsto (fun m => d0 m + a0) atTop (𝓝 (0 + a0)) :=
      hd0_tend.add tendsto_const_nhds
    have h3 : Tendsto (fun m => (d0 m + a0) ^ 2) atTop (𝓝 ((a0) ^ 2)) := by
      have h4 : Tendsto (fun x : ℝ≥0∞ => x ^ 2) (𝓝 (0 + a0)) (𝓝 ((0 + a0) ^ 2)) :=
        (ENNReal.continuous_pow 2).continuousAt.tendsto
      have h5 := h4.comp h2
      simpa [Function.comp_def, zero_add] using h5
    have h5 : Tendsto (fun x : ℝ≥0∞ => ENNReal.ofReal (hardyBallC n / r ^ 2) * x)
        (𝓝 ((a0) ^ 2)) (𝓝 (ENNReal.ofReal (hardyBallC n / r ^ 2) * (a0) ^ 2)) :=
      (ENNReal.continuous_const_mul (a := ENNReal.ofReal (hardyBallC n / r ^ 2))
        ENNReal.ofReal_ne_top).tendsto _
    have h6 := h5.comp h3
    simpa [Function.comp_def] using h6
  have hC_tend : Tendsto C atTop (𝓝 Clim) := by
    rw [hC, hClim]
    have hinner : Tendsto (fun m => (∑ i : Fin n, (di m i + ai i) ^ 2)
        + ENNReal.ofReal (hardyBallC n / r ^ 2) * (d0 m + a0) ^ 2) atTop
        (𝓝 ((∑ i : Fin n, (ai i) ^ 2)
          + ENNReal.ofReal (hardyBallC n / r ^ 2) * (a0) ^ 2)) :=
      hsum_tend.add hprod_tend
    have h4 : Tendsto (fun x : ℝ≥0∞ => (4 : ℝ≥0∞) * x)
        (𝓝 ((∑ i : Fin n, (ai i) ^ 2)
          + ENNReal.ofReal (hardyBallC n / r ^ 2) * (a0) ^ 2))
        (𝓝 ((4 : ℝ≥0∞) * ((∑ i : Fin n, (ai i) ^ 2)
          + ENNReal.ofReal (hardyBallC n / r ^ 2) * (a0) ^ 2))) :=
      (ENNReal.continuous_const_mul (a := (4 : ℝ≥0∞)) (by norm_num)).tendsto _
    have h5 := h4.comp hinner
    simpa [Function.comp_def] using h5
  -- ── 第 5 步（LaTeX: 第 244 行）Riesz：取 a.e. 收敛子列
  have htends : TendstoInMeasure
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) uₘ atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hconv_u
  obtain ⟨ns, hns, hae⟩ := htends.exists_seq_tendsto_ae
  have hae' : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)),
      Tendsto (fun k => (uₘ (ns k) x) ^ 2 / ‖x‖ ^ 2) atTop (𝓝 (u x ^ 2 / ‖x‖ ^ 2)) := by
    filter_upwards [hae] with x hx
    exact (hx.pow 2).div_const _
  -- ── 第 6 步（LaTeX: 第 245–248 行）对子列用 Fatou
  have hfat : eLpNorm (fun x => u x ^ 2 / ‖x‖ ^ 2) 1
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) ≤ Clim := by
    refine s06_eLpNorm_le_of_tendsto_ae_of_eventually_le_aesm
      (n := n) (μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))
      (f := fun k => fun x => (uₘ (ns k) x) ^ 2 / ‖x‖ ^ 2)
      (g := fun x => u x ^ 2 / ‖x‖ ^ 2) (p := 1) (by norm_num)
      (C := fun k => C (ns k)) (Clim := Clim) ?_ ?_ hae'
      (Filter.Eventually.of_forall fun k => by simpa using hstep (ns k))
      (hC_tend.comp hns.tendsto_atTop)
    · intro k
      have h1 : Measurable fun x : EuclideanSpace ℝ (Fin n) => (uₘ (ns k) x) ^ 2 :=
        ((huₘ_cd (ns k)).continuous.pow 2).measurable
      exact (h1.div ((continuous_norm.pow 2).measurable)).aestronglyMeasurable
    · exact s08p_aestronglyMeasurable_sq_div_norm_sq hu_memLp
  -- ── 第 7 步 转回实积分
  have hE1 : eLpNorm (fun x => u x ^ 2 / ‖x‖ ^ 2) 1
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))
      = ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2) := by
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
        u x ^ 2 / ‖x‖ ^ 2)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) :=
      s08p_aestronglyMeasurable_sq_div_norm_sq hu_memLp
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
  have hsq : (eLpNorm (fun x => u x / ‖x‖) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))) ^ 2 ≤ Clim := by
    have hE2 : (eLpNorm (fun x => u x / ‖x‖) 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))) ^ 2
        = ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            ENNReal.ofReal (u x ^ 2 / ‖x‖ ^ 2) := by
      rw [s08p_eLpNorm_two_sq_lintegral]
      · refine lintegral_congr fun x => ?_
        rw [s08p_eNorm_sq]
        congr 1
        ring
      · exact s08p_aestronglyMeasurable_div_norm hu_memLp.aestronglyMeasurable
    rw [hE2, ← hE1]
    exact hfat
  -- ── 第 8 步 右端的实积分与 `Clim` 对应
  have hc : 0 < hardyBallC n := by
    rw [hardyBallC_eq hn]
    exact mul_pos (by exact_mod_cast (by omega : 0 < n)) (hardyBallEps_pos hn)
  have hC0 : (0 : ℝ) ≤ hardyBallC n / r ^ 2 := by positivity
  have hnn : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ ∑ i : Fin n, (s08p_wgrad hu i x) ^ 2
      + hardyBallC n * u x ^ 2 / r ^ 2 := by
    intro x
    apply add_nonneg
    · exact Finset.sum_nonneg fun i _ => sq_nonneg _
    · exact div_nonneg (mul_nonneg (le_of_lt hc) (sq_nonneg _)) (by positivity)
  have hInt_sum : IntegrableOn (fun x => ∑ i : Fin n, (s08p_wgrad hu i x) ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume := by
    have hterm : ∀ i : Fin n, Integrable (fun x => (s08p_wgrad hu i x) ^ 2)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) :=
      fun i => (s08p_wgrad_spec hu i).2.integrable_sq
    exact integrable_finsetSum Finset.univ (fun i _ => hterm i)
  have hInt_u2 : IntegrableOn (fun x => u x ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
    hu_memLp.integrable_sq
  have hInt_c : IntegrableOn (fun x => hardyBallC n * u x ^ 2 / r ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) volume := by
    have h := hInt_u2.const_mul (hardyBallC n / r ^ 2)
    refine h.congr ?_
    filter_upwards with x
    ring
  have hsum_int : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        (∑ i : Fin n, (s08p_wgrad hu i x) ^ 2 + hardyBallC n * u x ^ 2 / r ^ 2)
      = (∑ i : Fin n, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
            (s08p_wgrad hu i x) ^ 2)
        + hardyBallC n / r ^ 2 *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2 := by
    rw [integral_add hInt_sum hInt_c,
      integral_finsetSum Finset.univ (fun i _ => (s08p_wgrad_spec hu i).2.integrable_sq)]
    rw [show (fun x : EuclideanSpace ℝ (Fin n) => hardyBallC n * u x ^ 2 / r ^ 2)
        = fun x => (hardyBallC n / r ^ 2) * u x ^ 2 from by funext x; ring]
    rw [integral_const_mul]
  have hClim_eq : Clim = ENNReal.ofReal (4 *
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        (∑ i : Fin n, (s08p_wgrad hu i x) ^ 2 + hardyBallC n * u x ^ 2 / r ^ 2)) := by
    have hai : ∀ i : Fin n, (ai i) ^ 2 = ENNReal.ofReal
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          (s08p_wgrad hu i x) ^ 2) :=
      fun i => s08p_eLpNorm_two_sq_ofReal (s08p_wgrad_spec hu i).2
    have ha0' : (a0) ^ 2 = ENNReal.ofReal
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, u x ^ 2) :=
      s08p_eLpNorm_two_sq_ofReal hu_memLp
    rw [hClim, ha0', hsum_int]
    simp only [hai]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => integral_nonneg fun x => by positivity)
        (mul_nonneg hC0 (integral_nonneg fun x => by positivity)),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun x => by positivity),
      ENNReal.ofReal_mul hC0]
    norm_num
  have hClim_lt : Clim < ⊤ := by
    rw [hClim_eq]
    exact ENNReal.ofReal_lt_top
  have hElt : eLpNorm (fun x => u x / ‖x‖) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) < ⊤ := by
    by_contra h
    rw [not_lt] at h
    have htop : (eLpNorm (fun x => u x / ‖x‖) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r))) ^ 2 = ⊤ := by
      rw [top_le_iff.mp h]
      simp
    rw [htop] at hsq
    exact absurd hsq (not_le.mpr hClim_lt)
  refine ⟨?_, ?_⟩
  · rw [memLp_iff]
    exact hElt
  · have hIntE : Integrable (fun x => u x ^ 2 / ‖x‖ ^ 2)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) := by
      have hm : MemLp (fun x => u x / ‖x‖) 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) := hElt
      have h2 := hm.integrable_sq
      refine h2.congr ?_
      filter_upwards with x
      ring
    have h1 : ENNReal.ofReal (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
          u x ^ 2 / ‖x‖ ^ 2) ≤ Clim := by
      rw [ofReal_integral_eq_lintegral_ofReal hIntE
        (Filter.Eventually.of_forall fun x => by positivity), ← hE1]
      exact hfat
    rw [hClim_eq] at h1
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) (integral_nonneg hnn))).mp h1

end

end LeanProject.PDE
