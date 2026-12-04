import MathNote.PDE.DifferenceQuotient.DifferenceQuotient
import MathNote.PDE.Approximation.Approximation

/-!
# 平直边界附近的切向差商估计（`proposition:ch05-平直边界附近的切向差商估计`）

LaTeX（`section-04.tex` 行 749）：设 `0 < r < R`，
`U = B^0(0,R) ∩ {x_n > 0}`、`V = B^0(0,r) ∩ {x_n > 0}`，`1 ≤ p < ∞`，
`u ∈ W^{1,p}(U)`。对切向方向 `i < n` 与 `0 < |h| < R - r`，

`∫_V |D_i^h u|^p ≤ ∫_U |u_{x_i}|^p`。

## 证明路线

1. **几何**：`x ∈ V`、`t ∈ [0,1]` ⟹ `x + t h eᵢ ∈ U`（切向平移不改变第 `n` 个坐标，
   范数增大不超过 `t|h| < R - r`）。
2. **光滑情形**：`v ∈ C^∞` 时微积分基本定理给
   `D_i^h v(x) = ∫_0^1 ∂ᵢv(x + t h eᵢ) dt`，Jensen（`r = p.toReal ≥ 1`）与
   Tonelli、平移换元给出 `∫_V |D_i^h v|^p ≤ ∫_U |∂ᵢv|^p`。
3. **一般情形**：用 `exists_contDiffOn_approx_memWkp` 取 `u_m ∈ C^∞(U)`，
   `u_m → u` 于 `L^p(U)`、`∂ᵢu_m → g` 于 `L^p(U)`；对每个 `m` 用光滑情形，
   再令 `m → ∞`（`eLpNorm` 的三角不等式给出范数收敛）。
-/

set_option maxHeartbeats 1000000

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE
namespace TangentialDQ

variable {n : ℕ}

/-- `Fin n` 的最后一个指标（要求 `n ≥ 1`）；即 LaTeX 中的法向坐标 `x_n`。 -/
def lastIdx (n : ℕ) (hn : 1 ≤ n) : Fin n := ⟨n - 1, by omega⟩

/-- 平直边界附近的球：`B^0(0,R) ∩ {x | 0 < x tn}`，`tn` 为法向坐标。 -/
noncomputable def upperBall (tn : Fin n) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ {x | 0 < x tn}

theorem isOpen_upperBall (tn : Fin n) (R : ℝ) : IsOpen (upperBall tn R) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => x tn := by fun_prop
  exact Metric.isOpen_ball.inter (isOpen_lt continuous_const hcont)

theorem measurableSet_upperBall (tn : Fin n) (R : ℝ) : MeasurableSet (upperBall tn R) :=
  (isOpen_upperBall tn R).measurableSet

theorem upperBall_mono {tn : Fin n} {r R : ℝ} (hrR : r ≤ R) :
    upperBall tn r ⊆ upperBall tn R := by
  intro x hx
  exact ⟨Metric.ball_subset_ball hrR hx.1, hx.2⟩

/-- **切向平移后线段仍在 `U` 内**：`x ∈ upperBall tn r`、`t ∈ [0,1]`、
`|h| < R - r`、`i ≠ tn` ⟹ `x + t • shiftVec i h ∈ upperBall tn R`。 -/
theorem add_smul_shiftVec_mem_upperBall {tn i : Fin n} (hi : i ≠ tn)
    {R r h : ℝ} (hr0 : 0 ≤ r) (hRr : |h| < R - r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperBall tn r) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x + t • shiftVec i h ∈ upperBall tn R := by
  obtain ⟨hxr, hxn⟩ := hx
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have htn : (x + t • shiftVec i h) tn = x tn := by
    simp [shiftVec, Ne.symm hi]
  constructor
  · rw [Metric.mem_ball, dist_zero_right] at hxr ⊢
    have h1 : ‖x + t • shiftVec i h‖ ≤ ‖x‖ + ‖t • shiftVec i h‖ := norm_add_le _ _
    have h2 : ‖t • shiftVec i h‖ = |t| * |h| := by
      rw [shiftVec, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      simp
    have h3 : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
    have h4 : |t| * |h| ≤ 1 * |h| := mul_le_mul_of_nonneg_right h3 (abs_nonneg h)
    have h5 : ‖x‖ + |t| * |h| ≤ r + |h| := by linarith
    linarith
  · simp only [Set.mem_setOf_eq]
    rw [htn]
    exact hxn

/-- **光滑函数的差商等于导数沿线段之平均**（`ContDiffOn` 版本，微积分基本定理）。

设 `U` 开、`v` 在 `U` 上光滑、线段 `{x + t h eᵢ | t ∈ [0,1]}` 含于 `U`，则
`D_i^h v(x) = ∫_0^1 ∂ᵢv(x + t h eᵢ) dt`。 -/
theorem diffQuot_eq_intervalIntegral_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiffOn ℝ (↑(⊤ : ℕ∞)) v U) {i : Fin n} {h : ℝ} (hh : h ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • shiftVec i h ∈ U) :
    diffQuot i h v x = ∫ t in (0 : ℝ)..1, iterDeriv v [i] (x + t • shiftVec i h) := by
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le (by norm_num)
  have hcontU : ContinuousOn (iterDeriv v [i]) U := by
    have hv2 : ContDiffOn ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) v U := hv.of_le (by simp)
    have h := contDiffOn_iterDeriv hUo hv2 [i] (by simp)
    simpa using h.continuousOn
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => v (x + s • shiftVec i h))
      (h * iterDeriv v [i] (x + t • shiftVec i h)) t := by
    intro t ht
    have hmem : x + t • shiftVec i h ∈ U := hseg t ht
    have hcurve : HasDerivAt (fun s : ℝ => x + s • shiftVec i h) (shiftVec i h) t := by
      simpa using ((hasDerivAt_id (x := t)).smul_const (shiftVec i h)).const_add x
    have hF : HasFDerivAt v (fderiv ℝ v (x + t • shiftVec i h)) (x + t • shiftVec i h) :=
      ((hv.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hmem)).hasFDerivAt
    have hcomp := hF.comp_hasDerivAt t hcurve
    have hval : (fderiv ℝ v (x + t • shiftVec i h)) (shiftVec i h)
        = h * iterDeriv v [i] (x + t • shiftVec i h) := by
      rw [shiftVec, map_smul, smul_eq_mul]
      rfl
    rwa [hval] at hcomp
  have hcont' : ContinuousOn (fun t : ℝ => h * iterDeriv v [i] (x + t • shiftVec i h))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [huIcc]
    have hmap : ContinuousOn (fun t : ℝ => x + t • shiftVec i h) (Set.Icc (0 : ℝ) 1) := by
      fun_prop
    have h1 : ContinuousOn (fun _ : ℝ => h) (Set.Icc (0 : ℝ) 1) := continuousOn_const
    have h2 : ContinuousOn (fun t : ℝ => iterDeriv v [i] (x + t • shiftVec i h))
        (Set.Icc (0 : ℝ) 1) :=
      hcontU.comp hmap (fun t ht => hseg t ht)
    have hmul := h1.mul h2
    have hEq : ((fun _ : ℝ => h) * (fun t : ℝ => iterDeriv v [i] (x + t • shiftVec i h)))
        = fun t : ℝ => h * iterDeriv v [i] (x + t • shiftVec i h) := by
      funext t
      simp
    rwa [hEq] at hmul
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => v (x + s • shiftVec i h))
    (f' := fun t : ℝ => h * iterDeriv v [i] (x + t • shiftVec i h))
    (fun t ht => hderiv t (by rwa [huIcc] at ht)) hcont'.intervalIntegrable
  have hFTC' : ∫ t in (0 : ℝ)..1, h * iterDeriv v [i] (x + t • shiftVec i h)
      = v (x + shiftVec i h) - v x := by
    simpa using hFTC
  rw [diffQuot_def, ← hFTC', intervalIntegral.integral_const_mul, mul_div_cancel_left₀ _ hh]

/-- **可测版 Jensen + Tonelli（`hsec` 仅几乎处处要求）**。

`‖∫_0^1 F x t dt‖^r` 在 `K` 上的 `L^r` 积分被 `F` 的 `L^r` 二重积分控制
（`r ≥ 1`）。与 `diffQuot_avg_lintegral_le_ae` 相同，但截面可测性只要求在
`K` 上几乎处处成立（本文件用于 `F` 只在 `V` 上连续的情形）。 -/
theorem avg_lintegral_le_ae' {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} (hr : 1 ≤ r)
    (hsec : ∀ᵐ x ∂(volume.restrict K),
      AEMeasurable (fun t : ℝ => ‖F x t‖ₑ) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hjoint : AEMeasurable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) => ‖F x t‖ₑ ^ r)
      ((volume.restrict K).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))) :
    ∫⁻ x in K, ‖∫ t in (0 : ℝ)..1, F x t‖ₑ ^ r
      ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ x in K, ‖F x t‖ₑ ^ r := by
  have hpt : ∀ᵐ x ∂(volume.restrict K),
      ‖∫ t in (0 : ℝ)..1, F x t‖ₑ ^ r
        ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖F x t‖ₑ ^ r := by
    filter_upwards [hsec] with x hx
    have hrepr : ∫ t in (0 : ℝ)..1, F x t
        = ∫ t, F x t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      intervalIntegral.integral_of_le (by norm_num)
    rw [hrepr]
    refine le_trans (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by linarith)) ?_
    have hmass : ∫⁻ t, (1 : ℝ≥0∞) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) = 1 := by
      simp [Real.volume_Ioc]
    simpa using lpTools_rpow_lintegral_mul_le (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
      aemeasurable_const hx hmass hr
  exact le_trans (lintegral_mono_ae hpt) (le_of_eq (lintegral_lintegral_swap hjoint))

/-! ## 平移的可测性与范数估计 -/

/-- 平移映射 `x ↦ x + s` 在限制测度之间的拟测度保持性（`V + s ⊆ U`）。 -/
theorem quasiMeasurePreserving_add_restrict {V U : Set (EuclideanSpace ℝ (Fin n))}
    {s : EuclideanSpace ℝ (Fin n)} (hsub : ∀ x ∈ V, x + s ∈ U) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => x + s)
      (volume.restrict V) (volume.restrict U) :=
  (quasiMeasurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) s).restrict hsub

/-- 平移不破坏几乎处处强可测性（限制测度之间）。 -/
theorem aestronglyMeasurable_comp_add {V U : Set (EuclideanSpace ℝ (Fin n))}
    {s : EuclideanSpace ℝ (Fin n)} (hsub : ∀ x ∈ V, x + s ∈ U)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : AEStronglyMeasurable w (volume.restrict U)) :
    AEStronglyMeasurable (fun x => w (x + s)) (volume.restrict V) :=
  hw.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_restrict hsub)

/-- **平移的 `L^p` 压缩**：`V + s ⊆ U` ⟹ `‖w(·+s)‖_{L^p(V)} ≤ ‖w‖_{L^p(U)}`。 -/
theorem eLpNorm_comp_add_le {V U : Set (EuclideanSpace ℝ (Fin n))}
    (hVm : MeasurableSet V) (hUm : MeasurableSet U) {s : EuclideanSpace ℝ (Fin n)}
    (hsub : ∀ x ∈ V, x + s ∈ U) {w : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (hw : AEStronglyMeasurable w (volume.restrict U)) :
    eLpNorm (fun x => w (x + s)) p (volume.restrict V)
      ≤ eLpNorm w p (volume.restrict U) := by
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (aestronglyMeasurable_comp_add hsub hw),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hw]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  exact lintegral_restrict_add_right_le (f := fun y => ‖w y‖ₑ ^ p.toReal) hVm hUm s hsub

/-! ## 差商的 `eLpNorm` 估计 -/

/-- 差商对减法线性。 -/
theorem diffQuot_sub (i : Fin n) (h : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    diffQuot i h (fun x => u x - v x) = fun x => diffQuot i h u x - diffQuot i h v x := by
  funext x
  simp only [diffQuot_def]
  ring

/-- 差商保持几乎处处强可测性。 -/
theorem aestronglyMeasurable_diffQuot {V U : Set (EuclideanSpace ℝ (Fin n))}
    (hVm : MeasurableSet V) (hVU : V ⊆ U) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {i : Fin n} {h : ℝ} (hsub : ∀ x ∈ V, x + shiftVec i h ∈ U)
    (hw : AEStronglyMeasurable w (volume.restrict U)) :
    AEStronglyMeasurable (diffQuot i h w) (volume.restrict V) := by
  have hshift : AEStronglyMeasurable (fun x => w (x + shiftVec i h)) (volume.restrict V) :=
    aestronglyMeasurable_comp_add hsub hw
  have hwV : AEStronglyMeasurable w (volume.restrict V) :=
    hw.mono_measure (Measure.restrict_mono hVU le_rfl)
  have hsub' : AEStronglyMeasurable (fun x => w (x + shiftVec i h) - w x) (volume.restrict V) :=
    hshift.sub hwV
  have hdiv : AEStronglyMeasurable
      (fun x => (w (x + shiftVec i h) - w x) / h) (volume.restrict V) := by
    have hc : (fun x => (w (x + shiftVec i h) - w x) * (1 / h))
        = fun x => (w (x + shiftVec i h) - w x) / h := by
      funext x; ring
    rw [← hc]
    exact hsub'.mul_const (1 / h)
  have heq : diffQuot i h w = fun x => (w (x + shiftVec i h) - w x) / h := by
    funext x
    rw [diffQuot_def]
  rw [heq]
  exact hdiv

/-- **差商的 `L^p` 估计**：`V + h eᵢ ⊆ U` ⟹
`‖D_i^h w‖_{L^p(V)} ≤ (2‖1/h‖) ‖w‖_{L^p(U)}`。 -/
theorem eLpNorm_diffQuot_le {V U : Set (EuclideanSpace ℝ (Fin n))}
    (hVm : MeasurableSet V) (hUm : MeasurableSet U) (hVU : V ⊆ U)
    {i : Fin n} {h : ℝ} (hsub : ∀ x ∈ V, x + shiftVec i h ∈ U)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (hw : AEStronglyMeasurable w (volume.restrict U)) :
    eLpNorm (diffQuot i h w) p (volume.restrict V)
      ≤ (2 * ‖(1 / h : ℝ)‖ₑ) * eLpNorm w p (volume.restrict U) := by
  have hshift : AEStronglyMeasurable (fun x => w (x + shiftVec i h)) (volume.restrict V) :=
    aestronglyMeasurable_comp_add hsub hw
  have hwV : AEStronglyMeasurable w (volume.restrict V) :=
    hw.mono_measure (Measure.restrict_mono hVU le_rfl)
  have heq : diffQuot i h w = (1 / h : ℝ) • (fun x => w (x + shiftVec i h) - w x) := by
    funext x
    simp only [diffQuot_def, Pi.smul_apply, smul_eq_mul]
    ring
  calc eLpNorm (diffQuot i h w) p (volume.restrict V)
      = ‖(1 / h : ℝ)‖ₑ * eLpNorm (fun x => w (x + shiftVec i h) - w x) p
          (volume.restrict V) := by
        rw [heq, eLpNorm_const_smul]
    _ ≤ ‖(1 / h : ℝ)‖ₑ *
          (eLpNorm (fun x => w (x + shiftVec i h)) p (volume.restrict V)
            + eLpNorm w p (volume.restrict V)) := by
        gcongr
        exact eLpNorm_sub_le hp1
    _ ≤ ‖(1 / h : ℝ)‖ₑ *
          (eLpNorm w p (volume.restrict U) + eLpNorm w p (volume.restrict U)) :=
        mul_le_mul (le_refl _)
          (add_le_add (eLpNorm_comp_add_le hVm hUm hsub hp0 hptop hw)
            (eLpNorm_mono_measure w (Measure.restrict_mono hVU le_rfl)))
          (by positivity) (by positivity)
    _ = (2 * ‖(1 / h : ℝ)‖ₑ) * eLpNorm w p (volume.restrict U) := by
        ring

/-! ## `L^p` 范数的收敛 -/

/-- 由 `eLpNorm` 的差收敛推出 `eLpNorm` 本身的收敛（`toReal` + 三角不等式）。 -/
theorem tendsto_eLpNorm_of_tendsto_eLpNorm_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ m, eLpNorm (f m) p μ ≠ ⊤) (hg : eLpNorm g p μ ≠ ⊤)
    (hd : ∀ m, eLpNorm (fun x => f m x - g x) p μ ≠ ⊤)
    (h : Tendsto (fun m => eLpNorm (fun x => f m x - g x) p μ) atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm (f m) p μ) atTop (𝓝 (eLpNorm g p μ)) := by
  have hle1 : ∀ m, (eLpNorm (f m) p μ).toReal
      ≤ (eLpNorm (fun x => f m x - g x) p μ).toReal + (eLpNorm g p μ).toReal := by
    intro m
    have h1 : eLpNorm (f m) p μ
        ≤ eLpNorm (fun x => f m x - g x) p μ + eLpNorm g p μ := by
      have h2 := eLpNorm_add_le (μ := μ) (f := fun x => f m x - g x) (g := g) hp1
      have heq : ((fun x => f m x - g x) + g) = f m := by funext x; simp
      rwa [heq] at h2
    have hne : eLpNorm (fun x => f m x - g x) p μ + eLpNorm g p μ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hd m, hg⟩
    have := ENNReal.toReal_mono hne h1
    rwa [ENNReal.toReal_add (hd m) hg] at this
  have hle2 : ∀ m, (eLpNorm g p μ).toReal
      ≤ (eLpNorm (fun x => f m x - g x) p μ).toReal + (eLpNorm (f m) p μ).toReal := by
    intro m
    have h1 : eLpNorm g p μ
        ≤ eLpNorm (fun x => f m x - g x) p μ + eLpNorm (f m) p μ := by
      have h2 := eLpNorm_add_le (μ := μ) (f := fun x => g x - f m x) (g := f m) hp1
      have heq : ((fun x => g x - f m x) + f m) = g := by funext x; simp
      have heq2 : eLpNorm (fun x => g x - f m x) p μ
          = eLpNorm (fun x => f m x - g x) p μ :=
        eLpNorm_sub_comm g (f m) p μ
      rwa [heq, heq2] at h2
    have hne : eLpNorm (fun x => f m x - g x) p μ + eLpNorm (f m) p μ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hd m, hf m⟩
    have := ENNReal.toReal_mono hne h1
    rwa [ENNReal.toReal_add (hd m) (hf m)] at this
  have htri : ∀ m, |(eLpNorm (f m) p μ).toReal - (eLpNorm g p μ).toReal|
      ≤ (eLpNorm (fun x => f m x - g x) p μ).toReal := by
    intro m
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hle1 m], by linarith [hle2 m]⟩
  have h0 : Tendsto (fun m => (eLpNorm (fun x => f m x - g x) p μ).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff hd).mpr h
  have hreal : Tendsto (fun m => (eLpNorm (f m) p μ).toReal) atTop (𝓝 (eLpNorm g p μ).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun m => abs_nonneg _) (fun m => ?_) h0
    simpa only [Real.norm_eq_abs] using htri m
  exact (ENNReal.tendsto_toReal_iff hf hg).mp hreal

/-- `∫⁻ ‖f‖^q = (eLpNorm f p)^q`（`q = p.toReal`，`p ≠ 0, ⊤`）。 -/
theorem lintegral_eNorm_rpow_eq_eLpNorm_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ = (eLpNorm f p μ) ^ p.toReal := by
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf, ← ENNReal.rpow_mul]
  rw [one_div, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one]

/-! ## 光滑情形的切向差商估计 -/

/-- **光滑情形的切向差商估计**：

`v ∈ C^∞(U)`、`x ∈ V` 时线段 `{x + t h eᵢ | t ∈ [0,1]} ⊆ U`，则
`∫_V |D_i^h v|^p ≤ ∫_U |∂ᵢv|^p`。 -/
theorem smooth_tangential_diffQuot_le {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hVo : IsOpen V)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ (↑(⊤ : ℕ∞)) v U)
    {i : Fin n} {h : ℝ} (hh : h ≠ 0) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (hseg : ∀ x ∈ V, ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • shiftVec i h ∈ U) :
    ∫⁻ x in V, ‖diffQuot i h v x‖ₑ ^ p.toReal
      ≤ ∫⁻ x in U, ‖iterDeriv v [i] x‖ₑ ^ p.toReal := by
  have hr1 : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hptop hp1
    rwa [ENNReal.toReal_one] at h
  have hVmeas : MeasurableSet V := hVo.measurableSet
  have hUmeas : MeasurableSet U := hUo.measurableSet
  have hcontU : ContinuousOn (iterDeriv v [i]) U := by
    have hv2 : ContDiffOn ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) v U := hv.of_le (by simp)
    have h := contDiffOn_iterDeriv hUo hv2 [i] (by simp)
    simpa using h.continuousOn
  have hsec : ∀ᵐ x ∂(volume.restrict V),
      AEMeasurable (fun t : ℝ => ‖iterDeriv v [i] (x + t • shiftVec i h)‖ₑ)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    filter_upwards [ae_restrict_mem hVmeas] with x hx
    have hmap : ContinuousOn (fun t : ℝ => x + t • shiftVec i h) (Set.Ioc (0 : ℝ) 1) := by
      fun_prop
    have hcomp : ContinuousOn (fun t : ℝ => iterDeriv v [i] (x + t • shiftVec i h))
        (Set.Ioc (0 : ℝ) 1) :=
      hcontU.comp hmap (fun t ht => hseg x hx t ⟨le_of_lt ht.1, ht.2⟩)
    exact (hcomp.eNorm).aemeasurable measurableSet_Ioc
  have hjoint : AEMeasurable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) =>
        ‖iterDeriv v [i] (x + t • shiftVec i h)‖ₑ ^ p.toReal)
      ((volume.restrict V).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    have hmap : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.1 + p.2 • shiftVec i h)
        (V ×ˢ Set.Ioc (0 : ℝ) 1) := by fun_prop
    have hmaps : Set.MapsTo
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.1 + p.2 • shiftVec i h)
        (V ×ˢ Set.Ioc (0 : ℝ) 1) U := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      exact hseg x hx t ⟨le_of_lt ht.1, ht.2⟩
    have hcomp : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ => iterDeriv v [i] (p.1 + p.2 • shiftVec i h))
        (V ×ˢ Set.Ioc (0 : ℝ) 1) := hcontU.comp hmap hmaps
    have hcont2 : ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
          ‖iterDeriv v [i] (q.1 + q.2 • shiftVec i h)‖ₑ ^ p.toReal)
        (V ×ˢ Set.Ioc (0 : ℝ) 1) := by
      have hrpow := (ENNReal.continuous_rpow_const (y := p.toReal)).comp_continuousOn hcomp.eNorm
      have hEq : ((fun a : ℝ≥0∞ => a ^ p.toReal) ∘
          fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
            ‖iterDeriv v [i] (q.1 + q.2 • shiftVec i h)‖ₑ)
          = fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
            ‖iterDeriv v [i] (q.1 + q.2 • shiftVec i h)‖ₑ ^ p.toReal := by
        funext q; rfl
      rwa [hEq] at hrpow
    have hres := hcont2.aemeasurable (μ := volume) (hVmeas.prod measurableSet_Ioc)
    rw [Measure.prod_restrict]
    exact hres
  have hmain := avg_lintegral_le_ae'
    (F := fun x t => iterDeriv v [i] (x + t • shiftVec i h)) (K := V) hr1 hsec hjoint
  have hL : ∫⁻ x in V, ‖diffQuot i h v x‖ₑ ^ p.toReal
      = ∫⁻ x in V, ‖∫ t in (0 : ℝ)..1, iterDeriv v [i] (x + t • shiftVec i h)‖ₑ ^ p.toReal := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hVmeas] with x hx
    rw [diffQuot_eq_intervalIntegral_of_contDiffOn hUo hv hh (hseg x hx)]
  rw [hL]
  refine hmain.trans ?_
  have hstep : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ∫⁻ x in V, ‖iterDeriv v [i] (x + t • shiftVec i h)‖ₑ ^ p.toReal
        ≤ ∫⁻ x in U, ‖iterDeriv v [i] x‖ₑ ^ p.toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact lintegral_restrict_add_right_le (f := fun y => ‖iterDeriv v [i] y‖ₑ ^ p.toReal)
      hVmeas hUmeas (t • shiftVec i h)
      (fun x hx => hseg x hx t ⟨le_of_lt ht.1, ht.2⟩)
  refine (lintegral_mono_ae hstep).trans (le_of_eq ?_)
  rw [show (∫⁻ t in Set.Ioc (0 : ℝ) 1,
      ∫⁻ x in U, ‖iterDeriv v [i] x‖ₑ ^ p.toReal)
      = ∫⁻ t, (∫⁻ x in U, ‖iterDeriv v [i] x‖ₑ ^ p.toReal)
        ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) from rfl, lintegral_const]
  simp [Real.volume_Ioc]

/-! ## 一般情形的切向差商估计 -/

/-- **平直边界附近的切向差商估计**（`proposition:ch05-平直边界附近的切向差商估计`）。

设 `V = B^0(0,r) ∩ {x | 0 < x tn}`、`U = B^0(0,R) ∩ {x | 0 < x tn}`（`tn` 为法向坐标），
`0 < r < R`、`1 ≤ p < ∞`、`u ∈ W^{1,p}(U)`、`g` 是 `u` 沿切向 `i`（`i ≠ tn`）的弱导数，
`0 < |h| < R - r`。则

`∫_V |D_i^h u|^p ≤ ∫_U |u_{x_i}|^p`。

证明：几何上 `x ∈ V`、`t ∈ [0,1]` ⟹ `x + t h eᵢ ∈ U`；用
`exists_contDiffOn_approx_memWkp` 取光滑逼近 `uₘ → u`（`∂ᵢuₘ → g`），
对每个 `m` 用光滑情形 `smooth_tangential_diffQuot_le`，再令 `m → ∞`
（两端 `eLpNorm` 收敛由 `tendsto_eLpNorm_of_tendsto_eLpNorm_sub` 给出）。 -/
theorem tangential_diffQuot_estimate {tn : Fin n}
    {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} (hi : i ≠ tn)
    (hu : MemWkpOn p 1 (upperBall tn R) u)
    (hg : HasWeakDeriv u g i)
    (hgm : MemLp g p (volume.restrict (upperBall tn R)))
    {h : ℝ} (hh : h ≠ 0) (hR : |h| < R - r) :
    ∫⁻ x in upperBall tn r, ‖diffQuot i h u x‖ₑ ^ p.toReal
      ≤ ∫⁻ x in upperBall tn R, ‖g x‖ₑ ^ p.toReal := by
  classical
  have hR0 : 0 ≤ R := le_of_lt (lt_trans hr hrR)
  have hUo : IsOpen (upperBall tn R) := isOpen_upperBall tn R
  have hVo : IsOpen (upperBall tn r) := isOpen_upperBall tn r
  have hVm : MeasurableSet (upperBall tn r) := measurableSet_upperBall tn r
  have hUm : MeasurableSet (upperBall tn R) := measurableSet_upperBall tn R
  have hVU : upperBall tn r ⊆ upperBall tn R := upperBall_mono (le_of_lt hrR)
  have hseg : ∀ x ∈ upperBall tn r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x + t • shiftVec i h ∈ upperBall tn R :=
    fun x hx t ht => add_smul_shiftVec_mem_upperBall hi (le_of_lt hr) hR hx ht
  have hsubh : ∀ x ∈ upperBall tn r, x + shiftVec i h ∈ upperBall tn R := by
    intro x hx
    have h1 := hseg x hx 1 ⟨zero_le_one, le_refl 1⟩
    simpa using h1
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  -- `u ∈ L^p(U)`
  have hu_mem : MemLp u p (volume.restrict (upperBall tn R)) := by
    obtain ⟨g₀, hg₀, hg₀m⟩ := hu [] (by simp)
    rwa [show g₀ = u from hg₀] at hg₀m
  -- 光滑逼近
  obtain ⟨uₘ, huₘ_smooth, huₘ_mem, huₘ_conv⟩ :=
    exists_contDiffOn_approx_memWkp hp1 hptop hUo hu
  obtain ⟨g₀, hg₀, hconv₀⟩ := huₘ_conv [] (by simp)
  obtain ⟨g₁, hg₁, hconv₁⟩ := huₘ_conv [i] (by simp)
  have hg₀u : g₀ = u := hg₀
  have hg₁w : HasWeakDeriv u g₁ i := by
    obtain ⟨w, hw, hwg⟩ := hg₁
    rwa [show w = u from hw] at hwg
  have hg₁eq : g₁ =ᵐ[volume] g := HasWeakDeriv.ae_eq hg₁w hg
  have hconv₀' : Tendsto
      (fun m => eLpNorm (fun x => uₘ m x - u x) p
        (volume.restrict (upperBall tn R))) atTop (𝓝 0) := by
    simpa only [iterDeriv_nil, hg₀u] using hconv₀
  have hconv₁' : Tendsto
      (fun m => eLpNorm (fun x => iterDeriv (uₘ m) [i] x - g x) p
        (volume.restrict (upperBall tn R))) atTop (𝓝 0) := by
    refine hconv₁.congr' (Filter.Eventually.of_forall fun m => ?_)
    exact eLpNorm_congr_ae (by
      filter_upwards [ae_restrict_of_ae hg₁eq] with x hx
      rw [hx])
  -- 每个 `m` 的光滑估计（`eLpNorm` 形式）
  have hineq : ∀ m, eLpNorm (diffQuot i h (uₘ m)) p (volume.restrict (upperBall tn r))
      ≤ eLpNorm (iterDeriv (uₘ m) [i]) p (volume.restrict (upperBall tn R)) := by
    intro m
    have hsm := smooth_tangential_diffQuot_le hUo hVo (huₘ_smooth m) hh hp1 hptop hseg
    have hA : AEStronglyMeasurable (diffQuot i h (uₘ m))
        (volume.restrict (upperBall tn r)) :=
      aestronglyMeasurable_diffQuot hVm hVU hsubh
        (by simpa using (huₘ_mem m [] (by simp)).aestronglyMeasurable)
    have hB : AEStronglyMeasurable (iterDeriv (uₘ m) [i])
        (volume.restrict (upperBall tn R)) := (huₘ_mem m [i] (by simp)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hA,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hB]
    exact ENNReal.rpow_le_rpow hsm (by positivity)
  -- 右端收敛
  have hR_tendsto : Tendsto
      (fun m => eLpNorm (iterDeriv (uₘ m) [i]) p (volume.restrict (upperBall tn R)))
      atTop (𝓝 (eLpNorm g p (volume.restrict (upperBall tn R)))) :=
    tendsto_eLpNorm_of_tendsto_eLpNorm_sub hp1 hptop
      (fun m => (huₘ_mem m [i] (by simp)).eLpNorm_ne_top)
      hgm.eLpNorm_ne_top
      (fun m => ((huₘ_mem m [i] (by simp)).sub hgm).eLpNorm_ne_top)
      hconv₁'
  -- 左端收敛
  have hC : (2 * ‖(1 / h : ℝ)‖ₑ) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (by simp)
  have hDmem : ∀ m, MemLp (fun x => uₘ m x - u x) p
      (volume.restrict (upperBall tn R)) :=
    fun m => ((by simpa using (huₘ_mem m [] (by simp))) : MemLp (uₘ m) p
      (volume.restrict (upperBall tn R))).sub hu_mem
  have hL_tendsto : Tendsto
      (fun m => eLpNorm (diffQuot i h (uₘ m)) p (volume.restrict (upperBall tn r)))
      atTop (𝓝 (eLpNorm (diffQuot i h u) p (volume.restrict (upperBall tn r)))) := by
    have heqsub : ∀ m, (fun x => diffQuot i h (uₘ m) x - diffQuot i h u x)
        = diffQuot i h (fun x => uₘ m x - u x) := by
      intro m
      funext x
      rw [diffQuot_sub]
    refine tendsto_eLpNorm_of_tendsto_eLpNorm_sub hp1 hptop ?_ ?_ ?_ ?_
    · -- `D^h uₘ m` 的 `eLpNorm` 有限
      intro m
      have hb := eLpNorm_diffQuot_le hVm hUm hVU hsubh hp1 hp0 hptop
        (by simpa using (huₘ_mem m [] (by simp)).aestronglyMeasurable)
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (huₘ_mem m [] (by simp)).eLpNorm_ne_top) hb
    · -- `D^h u` 的 `eLpNorm` 有限
      have hb := eLpNorm_diffQuot_le hVm hUm hVU hsubh hp1 hp0 hptop
        hu_mem.aestronglyMeasurable
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hu_mem.eLpNorm_ne_top) hb
    · -- 差的 `eLpNorm` 有限
      intro m
      rw [heqsub m]
      have hb := eLpNorm_diffQuot_le hVm hUm hVU hsubh hp1 hp0 hptop
        (hDmem m).aestronglyMeasurable
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (hDmem m).eLpNorm_ne_top) hb
    · -- 差收敛到 `0`
      have hsmall : Tendsto
          (fun m => (2 * ‖(1 / h : ℝ)‖ₑ) * eLpNorm (fun x => uₘ m x - u x) p
            (volume.restrict (upperBall tn R))) atTop (𝓝 0) := by
        have h0 := ENNReal.Tendsto.mul_const hconv₀' (Or.inr hC)
        rw [zero_mul] at h0
        exact h0.congr' (Filter.Eventually.of_forall fun m => mul_comm _ _)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
        (fun m => zero_le) (fun m => ?_)
      rw [show (fun x => diffQuot i h (uₘ m) x - diffQuot i h u x)
          = diffQuot i h (fun x => uₘ m x - u x) from heqsub m]
      exact eLpNorm_diffQuot_le hVm hUm hVU hsubh hp1 hp0 hptop
        (hDmem m).aestronglyMeasurable
  -- 取极限
  have hmain : eLpNorm (diffQuot i h u) p (volume.restrict (upperBall tn r))
      ≤ eLpNorm g p (volume.restrict (upperBall tn R)) :=
    le_of_tendsto_of_tendsto hL_tendsto hR_tendsto (Filter.Eventually.of_forall hineq)
  -- 转回 `lintegral`
  have hAfin : AEStronglyMeasurable (diffQuot i h u)
      (volume.restrict (upperBall tn r)) :=
    aestronglyMeasurable_diffQuot hVm hVU hsubh hu_mem.aestronglyMeasurable
  calc ∫⁻ x in upperBall tn r, ‖diffQuot i h u x‖ₑ ^ p.toReal
      = (eLpNorm (diffQuot i h u) p (volume.restrict (upperBall tn r))) ^ p.toReal :=
        lintegral_eNorm_rpow_eq_eLpNorm_rpow hp0 hptop hAfin
    _ ≤ (eLpNorm g p (volume.restrict (upperBall tn R))) ^ p.toReal :=
        ENNReal.rpow_le_rpow hmain hr0.le
    _ = ∫⁻ x in upperBall tn R, ‖g x‖ₑ ^ p.toReal :=
        (lintegral_eNorm_rpow_eq_eLpNorm_rpow hp0 hptop hgm.aestronglyMeasurable).symm

/-- **LaTeX 原陈述的坐标形式**（法向坐标为最后一个 `x_n`，切向 `i` 满足 `i + 1 < n`）。 -/
theorem tangential_diffQuot_estimate_last {n : ℕ} (hn : 2 ≤ n)
    {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} (hi : (i : ℕ) + 1 < n)
    (hu : MemWkpOn p 1 (upperBall (lastIdx n (by omega)) R) u)
    (hg : HasWeakDeriv u g i)
    (hgm : MemLp g p (volume.restrict (upperBall (lastIdx n (by omega)) R)))
    {h : ℝ} (hh : h ≠ 0) (hR : |h| < R - r) :
    ∫⁻ x in upperBall (lastIdx n (by omega)) r, ‖diffQuot i h u x‖ₑ ^ p.toReal
      ≤ ∫⁻ x in upperBall (lastIdx n (by omega)) R, ‖g x‖ₑ ^ p.toReal := by
  have hne : i ≠ lastIdx n (by omega) := by
    intro hEq
    have h1 : (i : ℕ) = n - 1 := by
      rw [hEq]
      rfl
    omega
  exact tangential_diffQuot_estimate (tn := lastIdx n (by omega)) hr hrR hp1 hptop hne hu hg hgm hh hR

end TangentialDQ
end LeanProject.PDE


