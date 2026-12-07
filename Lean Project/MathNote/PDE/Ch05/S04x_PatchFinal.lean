import MathNote.PDE.Ch05.S04h_PatchFull
import MathNote.PDE.Ch05.S04p_Bridge

/-!
# 第 5 章 §4 两处遗留的收尾：片状 `W^{k,p}` 与边界拉直覆盖

对应 LaTeX `Chapter-05/section-04.tex`：

* `lemma:ch05-片状Wkp`（L1406–1940）；
* `lemma:ch05-边界拉直覆盖`（L2144–2507）。

前一文件（`S04h_PatchFull.lean`）已交付：`B^±`、`B^0` 的定义与测度分解、法向截断
`η_k = σ(c_k x_n − 1)`、`η⁻_k = σ(−c_k x_n − 1)` 及其方向导数、以及 Step 6 的
**边界层两项相消引理** `ext_tendsto_boundary_pair`。

本文件在此之上完成笔记的组装：

## 一、`lemma:ch05-片状Wkp`（`k = 1`，笔记 Step 1–6）

对 `φ ∈ C_c^∞(B)`、`k ∈ ℕ`：

1. `ψ_k := η_k φ` 的支撑含于开半空间 `B⁺`，故可代入 `f|_{B⁺} ∈ W^{1,p}(B⁺)` 的局部弱导数
   恒等式；`ψ⁻_k := η⁻_k φ` 同理用于 `B⁻`。
2. 把两式**相加**（笔记 Step 6 结尾），展开 `∂ᵢ(η_k φ) = η_k ∂ᵢφ + φ ∂ᵢη_k`：
   `∫_{B⁺} f η_k ∂ᵢφ + ∫_{B⁻} f η⁻_k ∂ᵢφ + (∫_{B⁺} f φ ∂ᵢη_k + ∫_{B⁻} f φ ∂ᵢη⁻_k)
   = −(∫_{B⁺} g⁺ η_k φ + ∫_{B⁻} g⁻ η⁻_k φ)`。
3. 主项取 `k → ∞`：`η_k → 1` 于 `B⁺`、`η⁻_k → 1` 于 `B⁻`（控制收敛）。
4. **边界项**：`i ≠ n` 时恒为 `0`；`i = n` 时经反射 `x ↦ (x', −x_n)` 配对成
   `∫_{ℝⁿ} (F − F∘R) c_k σ'(c_k x_n − 1)`（`F = fφ`），由
   `ext_tendsto_boundary_pair` 趋于 `0`。相加后两项自动抵消，不必分别算出
   `∫_{B⁰} fφ` 与 `−∫_{B⁰} fφ`。
5. 测度分解 `volume|_{B} = volume|_{B⁺} + volume|_{B⁻}`（`B^0` 零测）拼出
   `∫_B f ∂ᵢφ = −∫_B g φ`，其中 `g` 在 `B⁺`／`B⁻` 上分别取 `g⁺`／`g⁻`。

`k > 1`（笔记 Step 7）：对 `|β| = k−1` 令 `g = D^β f`，由「经典导数即弱导数」得
`g` 在 `B^±` 上的 `W^{1,p}` 归属，套用 `k = 1` 的结果。

## 二、`lemma:ch05-边界拉直覆盖`

用 `S04p_Bridge` 的反向桥 `isC1Boundary_to_traceIsC1Boundary` 得到 `∂U` 的局部图像表示
（线性等距 `Q`、只沿切向变化的 `C¹` 函数 `f`），再用 `GraphFlatten.lean` 的显式剪切
`Φ₀ = extGraphFlatten f ∘ Q`（`det DΦ₀ = 1`），最后平移到以原点为心的目标球，
补出笔记要求的 `Φᵢ(Wᵢ) = B(0,rᵢ)`、`Φᵢ(Wᵢ∩U) = B⁺(0,rᵢ)`、`Φᵢ(Wᵢ∩∂U) = B⁰(0,rᵢ)`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ} [NeZero n]

/-! ## 一、`lemma:ch05-片状Wkp`：通用工具 -/

/-- **`L^p(s)` 与紧支撑连续函数之积在 `s` 上可积**（`1 ≤ p`）。

支撑条件把问题化到 `s ∩ tsupport ψ`（有限测度），那里 `L^p ⊆ L¹`。 -/
theorem ext_integrableOn_mul_of_memLp' {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p (volume.restrict s))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ s) :
    IntegrableOn (fun x => f x * ψ x) s := by
  classical
  have hfin : IsFiniteMeasure (volume.restrict (s ∩ tsupport ψ)) :=
    ⟨by
      have h1 : volume (s ∩ tsupport ψ) ≤ volume (tsupport ψ) := measure_mono Set.inter_subset_right
      simpa using lt_of_le_of_lt h1 hc.isCompact.measure_lt_top⟩
  haveI := hfin
  have h1 : MemLp f p (volume.restrict (s ∩ tsupport ψ)) :=
    MemLp.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl) hf
  have h2 : MemLp f 1 (volume.restrict (s ∩ tsupport ψ)) := h1.mono_exponent hp1
  have h3 : IntegrableOn f (s ∩ tsupport ψ) := memLp_one_iff_integrable.mp h2
  obtain ⟨M, hM0, hM⟩ := ext_exists_abs_bound_of_continuous hψ hc
  have h4 : IntegrableOn (fun y => ψ y * f y) (s ∩ tsupport ψ) :=
    ext_integrableOn_mul_bounded h3 hψ (C := M) (fun x => by
      rw [Real.norm_eq_abs]; exact hM x)
  have h5 : IntegrableOn (fun y => f y * ψ y) (s ∩ tsupport ψ) :=
    h4.congr_fun (fun y _ => mul_comm _ _) (hs.inter hc.isClosed.measurableSet)
  refine h5.of_forall_sdiff_eq_zero hs ?_
  intro x hx
  have hx' : x ∉ tsupport ψ := fun hc' => hx.2 ⟨hx.1, hc'⟩
  simp [image_eq_zero_of_notMem_tsupport hx']

/-- **`L^p(s)` 与紧支撑连续函数之积在全空间可积**。 -/
theorem ext_integrable_mul_of_memLp' {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p (volume.restrict s))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ s) :
    Integrable (fun x => f x * ψ x) := by
  refine (ext_integrableOn_mul_of_memLp' hp1 hs hf hψ hc hsub).integrable_of_forall_notMem_eq_zero ?_
  intro x hx
  have hx' : x ∉ tsupport ψ := fun hc' => hx (hsub hc')
  simp [image_eq_zero_of_notMem_tsupport hx']

/-- 支撑含于 `s` 的函数在 `s` 上的积分等于全空间积分。 -/
theorem ext_setIntegral_eq_integral_of_tsupport_subset {s : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hsub : tsupport h ⊆ s) :
    ∫ x in s, h x = ∫ x, h x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun hm => hx (hsub hm)))

/-! ### `η_k` 与 `η⁻_k` 的逐点极限 -/

/-- 正半轴截断的逐点极限：`x_n > 0` 时为 `1`。 -/
theorem ext_tendsto_extPatchEta_one {x : EuclideanSpace ℝ (Fin n)}
    (hx : 0 < x (lastCoord (n := n))) :
    Tendsto (fun k : ℕ => extPatchEta (n := n) k x) atTop (𝓝 1) := by
  have hc : Tendsto (fun k : ℕ => extCutoffScale k * x (lastCoord (n := n))) atTop atTop :=
    extCutoffScale_tendsto_atTop.atTop_mul_const hx
  have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ extCutoffScale k * x (lastCoord (n := n)) - 1 := by
    have h2 := hc.eventually (Filter.eventually_ge_atTop 2)
    exact h2.mono fun k hk => by linarith
  refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
  exact (Real.smoothTransition.one_of_one_le hk).symm

/-- 正半轴截断在非正法向坐标处恒为零。 -/
theorem ext_extPatchEta_eq_zero {x : EuclideanSpace ℝ (Fin n)}
    (hx : x (lastCoord (n := n)) ≤ 0) (k : ℕ) : extPatchEta (n := n) k x = 0 := by
  show Real.smoothTransition (extCutoffScale k * x (lastCoord (n := n)) - 1) = 0
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : extCutoffScale k * x (lastCoord (n := n)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (extCutoffScale_pos k)) hx
  linarith

/-- 负半轴截断的逐点极限：`x_n < 0` 时为 `1`。 -/
theorem ext_tendsto_extPatchEtaNeg_one {x : EuclideanSpace ℝ (Fin n)}
    (hx : x (lastCoord (n := n)) < 0) :
    Tendsto (fun k : ℕ => extPatchEtaNeg (n := n) k x) atTop (𝓝 1) := by
  have hpos : (0 : ℝ) < -x (lastCoord (n := n)) := by linarith
  have hc : Tendsto (fun k : ℕ => extCutoffScale k * (-x (lastCoord (n := n)))) atTop atTop :=
    extCutoffScale_tendsto_atTop.atTop_mul_const hpos
  have hev : ∀ᶠ k : ℕ in atTop, 1 ≤ extCutoffScale k * (-x (lastCoord (n := n))) - 1 := by
    have h2 := hc.eventually (Filter.eventually_ge_atTop 2)
    exact h2.mono fun k hk => by linarith
  have harg : ∀ k : ℕ, -(extCutoffScale k * x (lastCoord (n := n))) - 1
      = extCutoffScale k * (-x (lastCoord (n := n))) - 1 := by
    intro k; ring
  refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
  show (1 : ℝ) = Real.smoothTransition (-(extCutoffScale k * x (lastCoord (n := n))) - 1)
  rw [harg k]
  exact (Real.smoothTransition.one_of_one_le hk).symm

/-- 负半轴截断在非负法向坐标处恒为零。 -/
theorem ext_extPatchEtaNeg_eq_zero {x : EuclideanSpace ℝ (Fin n)}
    (hx : 0 ≤ x (lastCoord (n := n))) (k : ℕ) : extPatchEtaNeg (n := n) k x = 0 := by
  show Real.smoothTransition (-(extCutoffScale k * x (lastCoord (n := n))) - 1) = 0
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 0 ≤ extCutoffScale k * x (lastCoord (n := n)) :=
    mul_nonneg (le_of_lt (extCutoffScale_pos k)) hx
  linarith

/-! ### 截断乘子下的控制收敛 -/

/-- **控制收敛（截断乘子版）**：`Ω` 上 `Lᵖ` 的函数乘以一族 `0 ≤ η_k ≤ 1`、
在 `Ω` 上逐点趋于 `1` 的连续乘子、再乘有界连续函数，积分收敛。

这里是 `∫_{B⁺} f η_k ∂ᵢφ → ∫_{B⁺} f ∂ᵢφ`（及其 `B⁻` 版、以及 `g` 版）的统一形式。 -/
theorem ext_tendsto_integral_mul_cutoff {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {s : Set (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure (volume.restrict s)]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p (volume.restrict s))
    {η : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hηcont : ∀ k, Continuous (η k))
    (hη0 : ∀ k x, 0 ≤ η k x) (hη1 : ∀ k x, η k x ≤ 1)
    (hηlim : ∀ᵐ x ∂(volume.restrict s), Tendsto (fun k : ℕ => η k x) atTop (𝓝 1))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ) {M : ℝ} (hM : ∀ x, ‖φ x‖ ≤ M) :
    Tendsto (fun k : ℕ => ∫ x in s, f x * η k x * φ x) atTop
      (𝓝 (∫ x in s, f x * φ x)) := by
  classical
  have hIntNorm : Integrable (fun x => ‖f x‖) (volume.restrict s) :=
    (memLp_one_iff_integrable.mp (hf.mono_exponent hp1)).norm
  have hIntBound : Integrable (fun x => M * ‖f x‖) (volume.restrict s) :=
    hIntNorm.const_mul M
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun x => f x * η k x * φ x)
      (volume.restrict s) := by
    intro k
    exact ((hf.aestronglyMeasurable.mul (hηcont k).aestronglyMeasurable).mul
      hφ.aestronglyMeasurable)
  have hbound : ∀ k : ℕ, ∀ᵐ x ∂(volume.restrict s),
      ‖f x * η k x * φ x‖ ≤ M * ‖f x‖ := by
    intro k
    filter_upwards with x
    have h1 : ‖f x * η k x * φ x‖ = ‖f x‖ * ‖η k x‖ * ‖φ x‖ := by
      rw [norm_mul, norm_mul]
    have h2 : ‖η k x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hη0 k x)]
      exact hη1 k x
    calc ‖f x * η k x * φ x‖ = ‖f x‖ * ‖η k x‖ * ‖φ x‖ := h1
      _ ≤ ‖f x‖ * 1 * M := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (hM x)
            (norm_nonneg _) ?_
          positivity
      _ = M * ‖f x‖ := by ring
  have hlim : ∀ᵐ x ∂(volume.restrict s),
      Tendsto (fun k : ℕ => f x * η k x * φ x) atTop (𝓝 (f x * φ x)) := by
    filter_upwards [hηlim] with x hx
    have h1 : Tendsto (fun k : ℕ => f x * η k x * φ x) atTop (𝓝 (f x * 1 * φ x)) :=
      ((tendsto_const_nhds.mul hx).mul_const (φ x))
    simpa using h1
  exact tendsto_integral_of_dominated_convergence (fun x => M * ‖f x‖) hmeas hIntBound hbound hlim


/-- 边界层两项的**反射配对**（`lemma:ch05-片状Wkp` Step 6 结尾的相消计算）：

`F` 连续紧支撑、`tsupport F ⊆ B(0,r)` 时，
`∫_{B⁺} F ∂_n η_k + ∫_{B⁻} F ∂_n η⁻_k = ∫_{ℝⁿ} (F − F∘R) · c_k σ'(c_k x_n − 1)`，
其中 `R = extShear 1` 是法向反射。

证明：第二项先在 `B⁻` 上用 `R` 换元（`R` 是自身的逆、`|det R| = 1`）化为
`−∫_{x_n>0} F(Rx) c_k σ'(c_k x_n − 1)`；再用两边的支撑条件把积分都放回全空间。 -/
theorem ext_patchBoundary_pair (k : ℕ) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFc : Continuous F) (hFb : HasCompactSupport F)
    (hFs : tsupport F ⊆ extPatchBall (n := n) r) :
    (∫ x in extPatchPlus (n := n) r, F x *
        (extCutoffScale k * deriv Real.smoothTransition (extCutoffScale k * x (lastCoord (n := n)) - 1)))
      + (∫ x in extPatchMinus (n := n) r, F x *
        (-(extCutoffScale k) * deriv Real.smoothTransition
          (-(extCutoffScale k * x (lastCoord (n := n))) - 1)))
      = ∫ x, (F x - F (extShear (1 : ℝ) x)) *
        (extCutoffScale k * deriv Real.smoothTransition
          (extCutoffScale k * x (lastCoord (n := n)) - 1)) := by
  classical
  set c : ℝ := extCutoffScale k with hcdef
  have hc0 : 0 < c := by rw [hcdef]; exact extCutoffScale_pos k
  have hderiv_cont : Continuous (fun s : ℝ => deriv Real.smoothTransition s) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  set G : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => F x * (c * deriv Real.smoothTransition (c * x (lastCoord (n := n)) - 1)) with hG
  set Gn : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => F x * (-c * deriv Real.smoothTransition (-(c * x (lastCoord (n := n))) - 1)) with hGn
  have hGc : Continuous G := by
    rw [hG]
    exact hFc.mul (continuous_const.mul (hderiv_cont.comp (by fun_prop)))
  have hGnc : Continuous Gn := by
    rw [hGn]
    exact hFc.mul (continuous_const.mul (hderiv_cont.comp (by fun_prop)))
  have hGcpt : HasCompactSupport G :=
    HasCompactSupport.intro hFb.isCompact (fun x hx => by
      have h0 : F x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hG, h0, zero_mul])
  have hGncpt : HasCompactSupport Gn :=
    HasCompactSupport.intro hFb.isCompact (fun x hx => by
      have h0 : F x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hGn, h0, zero_mul])
  have hGc_int : Integrable G := hGc.integrable_of_hasCompactSupport hGcpt
  have hGnc_int : Integrable Gn := hGnc.integrable_of_hasCompactSupport hGncpt
  -- 支撑事实（逐点消失）
  have hGzero : ∀ x : EuclideanSpace ℝ (Fin n), x ∉ extPatchPlus (n := n) r → G x = 0 := by
    intro x hx
    rcases not_and_or.mp (fun h => hx h) with h1 | h2
    · have h0 : F x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h1 (hFs hm))
      simp only [hG, h0, zero_mul]
    · have h2' : x (lastCoord (n := n)) ≤ 0 := not_lt.mp h2
      have hlt : c * x (lastCoord (n := n)) - 1 < 0 := by
        have hle : c * x (lastCoord (n := n)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc0) h2'
        linarith
      rw [hG]
      simp only [ext_deriv_smoothTransition_eq_zero_of_neg hlt, mul_zero]
  have hGnzero : ∀ x : EuclideanSpace ℝ (Fin n), x ∉ extPatchMinus (n := n) r → Gn x = 0 := by
    intro x hx
    rcases not_and_or.mp (fun h => hx h) with h1 | h2
    · have h0 : F x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h1 (hFs hm))
      simp only [hGn, h0, zero_mul]
    · have h2' : 0 ≤ x (lastCoord (n := n)) := le_of_not_gt h2
      have hlt : -(c * x (lastCoord (n := n))) - 1 < 0 := by
        have hle : 0 ≤ c * x (lastCoord (n := n)) := mul_nonneg (le_of_lt hc0) h2'
        linarith
      rw [hGn]
      simp only [ext_deriv_smoothTransition_eq_zero_of_neg hlt, mul_zero]
  have hGnzeroH : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∉ {y : EuclideanSpace ℝ (Fin n) | y (lastCoord (n := n)) < 0} → Gn x = 0 := by
    intro x hx
    have hx' : 0 ≤ x (lastCoord (n := n)) := le_of_not_gt hx
    have hlt : -(c * x (lastCoord (n := n))) - 1 < 0 := by
      have hle : 0 ≤ c * x (lastCoord (n := n)) := mul_nonneg (le_of_lt hc0) hx'
      linarith
    rw [hGn]
    simp only [ext_deriv_smoothTransition_eq_zero_of_neg hlt, mul_zero]
  have hGRzero : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∉ {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))} →
      F (extShear (1 : ℝ) x) * (c * deriv Real.smoothTransition
        (c * x (lastCoord (n := n)) - 1)) = 0 := by
    intro x hx
    have hx' : x (lastCoord (n := n)) ≤ 0 := le_of_not_gt hx
    have hlt : c * x (lastCoord (n := n)) - 1 < 0 := by
      have hle : c * x (lastCoord (n := n)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc0) hx'
      linarith
    simp only [ext_deriv_smoothTransition_eq_zero_of_neg hlt, mul_zero, mul_zero]
  have hGnRzero : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∉ {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))} →
      Gn (extShear (1 : ℝ) x) = 0 := by
    intro x hx
    have hx' : x (lastCoord (n := n)) ≤ 0 := le_of_not_gt hx
    have hcoord : extShear (1 : ℝ) x (lastCoord (n := n)) = -x (lastCoord (n := n)) := by
      rw [extShear_self_coord]; ring
    have hlt : c * x (lastCoord (n := n)) - 1 < 0 := by
      have hle : c * x (lastCoord (n := n)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc0) hx'
      linarith
    rw [hGn]
    simp only [hcoord]
    rw [show -(c * (-x (lastCoord (n := n)))) - 1 = c * x (lastCoord (n := n)) - 1 from by ring]
    simp only [ext_deriv_smoothTransition_eq_zero_of_neg hlt, mul_zero, mul_zero]
  have hGnRcont : Continuous (fun y => Gn (extShear (1 : ℝ) y)) :=
    hGnc.comp (extShear (1 : ℝ)).continuous
  have hGnRcpt : HasCompactSupport (fun y => Gn (extShear (1 : ℝ) y)) :=
    HasCompactSupport.intro (hGncpt.isCompact.image (extShear (1 : ℝ)).continuous)
      (fun y hy => by
        have h0 : extShear (1 : ℝ) y ∉ tsupport Gn :=
          fun hm => hy ⟨extShear (1 : ℝ) y, hm, extShear_one_involutive y⟩
        exact image_eq_zero_of_notMem_tsupport h0)
  have hGnRint : IntegrableOn (fun y => Gn (extShear (1 : ℝ) y))
      {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))} :=
    (hGnRcont.integrable_of_hasCompactSupport hGnRcpt).integrableOn
  have hGnR_int : Integrable (fun y => Gn (extShear (1 : ℝ) y)) :=
    hGnRcont.integrable_of_hasCompactSupport hGnRcpt
  -- ① `∫_{B⁺} G = ∫ G`
  have e1 : ∫ x in extPatchPlus (n := n) r, G x = ∫ x, G x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hGzero
  -- ② `∫_{B⁻} Gn = ∫_{x_n<0} Gn`
  have e2 : ∫ x in extPatchMinus (n := n) r, Gn x
      = ∫ x in {y : EuclideanSpace ℝ (Fin n) | y (lastCoord (n := n)) < 0}, Gn x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hGnzero,
      setIntegral_eq_integral_of_forall_compl_eq_zero hGnzeroH]
  -- ③ 反射换元
  have e3 : ∫ x in {y : EuclideanSpace ℝ (Fin n) | y (lastCoord (n := n)) < 0}, Gn x
      = ∫ x in {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))},
          Gn (extShear (1 : ℝ) x) := by
    have h := ext_integral_comp_extShear_one (n := n)
      (F := fun y => Gn (extShear (1 : ℝ) y)) hGnRint
    rw [show (∫ x in {y : EuclideanSpace ℝ (Fin n) | y (lastCoord (n := n)) < 0},
        Gn (extShear (1 : ℝ) (extShear (1 : ℝ) x)))
        = ∫ x in {y : EuclideanSpace ℝ (Fin n) | y (lastCoord (n := n)) < 0}, Gn x from
      setIntegral_congr_fun (measurableSet_lt (by fun_prop) measurable_const)
        (fun x _ => by rw [extShear_one_involutive])] at h
    exact h
  -- ④ 逐点：`Gn (R x) = − F (R x) · (c σ'(c x_n − 1))`
  have e4 : ∫ x in {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))},
      Gn (extShear (1 : ℝ) x)
      = -∫ x in {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))},
          F (extShear (1 : ℝ) x) *
            (c * deriv Real.smoothTransition (c * x (lastCoord (n := n)) - 1)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun (measurableSet_lt measurable_const (by fun_prop))
      (fun x _ => ?_)
    have hcoord : extShear (1 : ℝ) x (lastCoord (n := n)) = -x (lastCoord (n := n)) := by
      rw [extShear_self_coord]; ring
    rw [hGn]
    simp only [hcoord]
    rw [show -(c * (-x (lastCoord (n := n)))) - 1 = c * x (lastCoord (n := n)) - 1 from by ring]
    ring
  -- ⑤ `∫_{x_n>0} (F∘R)(cσ') = ∫ (F∘R)(cσ')`
  have e5 : ∫ x in {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))},
      F (extShear (1 : ℝ) x) * (c * deriv Real.smoothTransition
        (c * x (lastCoord (n := n)) - 1))
      = ∫ x, F (extShear (1 : ℝ) x) * (c * deriv Real.smoothTransition
        (c * x (lastCoord (n := n)) - 1)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hGRzero
  -- ⑥ `∫_{B⁻} Gn = −∫ (F∘R)(cσ')`
  have e234 : ∫ x in extPatchMinus (n := n) r, Gn x
      = -∫ x, F (extShear (1 : ℝ) x) * (c * deriv Real.smoothTransition
          (c * x (lastCoord (n := n)) - 1)) := by
    rw [e2, e3, e4, e5]
  -- ⑦ `∫ Gn∘R = −∫ (F∘R)(cσ')`
  have e7 : ∫ x, Gn (extShear (1 : ℝ) x)
      = -∫ x, F (extShear (1 : ℝ) x) * (c * deriv Real.smoothTransition
          (c * x (lastCoord (n := n)) - 1)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))}) hGnRzero,
      e4, e5]
  -- ⑧ 全空间拆分：`∫ (F − F∘R)(cσ') = ∫ G + ∫ Gn∘R`
  have e6 : ∫ x, (F x - F (extShear (1 : ℝ) x)) *
        (c * deriv Real.smoothTransition (c * x (lastCoord (n := n)) - 1))
      = (∫ x, G x) + ∫ x, Gn (extShear (1 : ℝ) x) := by
    have hsplit : ∫ x, (F x - F (extShear (1 : ℝ) x)) *
          (c * deriv Real.smoothTransition (c * x (lastCoord (n := n)) - 1))
        = ∫ x, (G x + Gn (extShear (1 : ℝ) x)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      have hcoord : extShear (1 : ℝ) x (lastCoord (n := n)) = -x (lastCoord (n := n)) := by
        rw [extShear_self_coord]; ring
      simp only [hG, hGn, hcoord]
      rw [show -(c * (-x (lastCoord (n := n)))) - 1 = c * x (lastCoord (n := n)) - 1 from by ring]
      ring
    rw [hsplit]
    exact integral_add hGc_int hGnR_int
  rw [e1, e234, e6, e7]



/-! ### 测度分解下的积分 -/

/-- `B = B⁺ ∪ B⁻`（`B⁰` 零测）上的积分分解。 -/
theorem ext_integral_extPatch_decomp {r : ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hI : Integrable h (volume.restrict (extPatchBall (n := n) r))) :
    ∫ x in extPatchBall (n := n) r, h x
      = (∫ x in extPatchPlus (n := n) r, h x)
        + ∫ x in extPatchMinus (n := n) r, h x := by
  have h1 : Integrable h (volume.restrict (extPatchPlus (n := n) r)) :=
    hI.mono_measure (Measure.restrict_mono (extPatchPlus_subset_ball (n := n) r) le_rfl)
  have h2 : Integrable h (volume.restrict (extPatchMinus (n := n) r)) :=
    hI.mono_measure (Measure.restrict_mono (extPatchMinus_subset_ball (n := n) r) le_rfl)
  rw [ext_restrict_ball_eq]
  exact integral_add_measure h1 h2

/-! ### 单侧展开后的弱导数恒等式 -/

/-- **`B⁺` 侧的展开恒等式**（笔记 Step 2／Step 4）。

`ψ := η_k φ` 的支撑含于开半空间 `B⁺`（因为 `tsupport η_k ⊆ {x_n > 0}` 且
`tsupport φ ⊆ B`），代入 `f|_{B⁺} ∈ W^{1,p}(B⁺)` 的局部弱导数并按乘积法则展开
`∂ᵢ(η_k φ) = η_k ∂ᵢφ + φ ∂ᵢη_k`，再把全空间积分用支撑条件换回 `B⁺` 上的积分。 -/
theorem ext_patch_side_identity_plus {r : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hf : MemLp f p (volume.restrict (extPatchPlus (n := n) r)))
    (hwd : extHasWeakDerivOn f g (extPatchPlus (n := n) r) i)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ extPatchBall (n := n) r) (k : ℕ) :
    (∫ x in extPatchPlus (n := n) r, f x * extPatchEta (n := n) k x *
        (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      + (∫ x in extPatchPlus (n := n) r, f x * φ x *
        (fderiv ℝ (extPatchEta (n := n) k) x) (EuclideanSpace.single i 1))
      = -∫ x in extPatchPlus (n := n) r,
          g x * extPatchEta (n := n) k x * φ x := by
  classical
  set dφ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) with hdφ
  set dη : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => (fderiv ℝ (extPatchEta (n := n) k) x) (EuclideanSpace.single i 1) with hdη
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => extPatchEta (n := n) k x * φ x with hψ
  have hcdφ : ContDiff ℝ (↑(⊤ : ℕ∞)) dφ :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const
  have hcdφ_c : HasCompactSupport dφ := hasCompactSupport_fderiv_apply hφc _
  have hcdη : ContDiff ℝ (↑(⊤ : ℕ∞)) dη :=
    ((contDiff_extPatchEta (n := n) k).fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply
      contDiff_const
  have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ := (contDiff_extPatchEta (n := n) k).mul hφ
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.intro hφc.isCompact (fun x hx => by
      have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hψ, h0, mul_zero])
  have hψtsub : tsupport ψ ⊆ extPatchPlus (n := n) r :=
    Set.subset_inter
      ((ext_tsupport_mul_subset_right (A := extPatchEta (n := n) k) (ψ := φ)).trans hφs)
      ((ext_tsupport_mul_subset_left (A := φ) (ψ := extPatchEta (n := n) k)).trans
        (tsupport_extPatchEta_subset (n := n) k))
  have hwd' := hwd ψ hψcd hψc hψtsub
  have hderiv : ∀ x : EuclideanSpace ℝ (Fin n),
      (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
        = extPatchEta (n := n) k x * dφ x + φ x * dη x :=
    fun x => fderiv_extPatchEta_mul hφ k x i
  -- 第一块 `f · η_k · ∂ᵢφ`
  have hsupp_a : tsupport (fun x => extPatchEta (n := n) k x * dφ x)
      ⊆ extPatchPlus (n := n) r :=
    Set.subset_inter
      ((ext_tsupport_mul_subset_right (A := extPatchEta (n := n) k) (ψ := dφ)).trans
        ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hφs))
      ((ext_tsupport_mul_subset_left (A := dφ) (ψ := extPatchEta (n := n) k)).trans
        (tsupport_extPatchEta_subset (n := n) k))
  have hcpt_a : HasCompactSupport (fun x => extPatchEta (n := n) k x * dφ x) :=
    HasCompactSupport.intro hcdφ_c.isCompact (fun x hx => by
      have h0 : dφ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [h0, mul_zero])
  have hcont_a : Continuous (fun x => extPatchEta (n := n) k x * dφ x) :=
    (contDiff_extPatchEta (n := n) k).continuous.mul hcdφ.continuous
  have hIa : Integrable (fun x => f x * extPatchEta (n := n) k x * dφ x) := by
    have h := ext_integrable_mul_of_memLp' (p := p) hp1
      (measurableSet_extPatchPlus (n := n) r) hf hcont_a hcpt_a hsupp_a
    simpa only [mul_assoc] using h
  -- 第二块 `f · φ · ∂ᵢη_k`
  have hdη_supp : tsupport dη ⊆ {x : EuclideanSpace ℝ (Fin n)
      | (extCutoffScale k)⁻¹ ≤ x (lastCoord (n := n))} := by
    have hsupp0 : Function.support dη ⊆ {x : EuclideanSpace ℝ (Fin n)
        | (extCutoffScale k)⁻¹ ≤ x (lastCoord (n := n))} := by
      intro x hx
      simp only [Function.mem_support, hdη] at hx
      beta_reduce at hx
      by_cases hin : i = lastCoord (n := n)
      · rw [fderiv_extPatchEta, if_pos hin] at hx
        have hne : deriv Real.smoothTransition
            (extCutoffScale k * x (lastCoord (n := n)) - 1) ≠ 0 := by
          intro h0; exact hx (by rw [h0, mul_zero])
        have hmem : extCutoffScale k * x (lastCoord (n := n)) ∈ Set.Icc (1 : ℝ) 2 := by
          by_contra hc
          exact hne (ext_deriv_smoothTransition_eq_zero_of_notMem hc)
        have hc0 : 0 < extCutoffScale k := extCutoffScale_pos k
        have h1 : 1 ≤ extCutoffScale k * x (lastCoord (n := n)) := by linarith [hmem.1]
        show (extCutoffScale k)⁻¹ ≤ x (lastCoord (n := n))
        rw [inv_le_iff_one_le_mul₀ hc0]
        calc (1 : ℝ) ≤ extCutoffScale k * x (lastCoord (n := n)) := h1
          _ = x (lastCoord (n := n)) * extCutoffScale k := mul_comm _ _
      · rw [fderiv_extPatchEta, if_neg hin] at hx
        exact absurd rfl hx
    refine (closure_mono hsupp0).trans ?_
    rw [(isClosed_le continuous_const (by fun_prop)).closure_eq]
  have hsupp_b : tsupport (fun x => φ x * dη x) ⊆ extPatchPlus (n := n) r := by
    have hle : {x : EuclideanSpace ℝ (Fin n) | (extCutoffScale k)⁻¹ ≤ x (lastCoord (n := n))}
        ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} := by
      intro x hx
      have hx' : (extCutoffScale k)⁻¹ ≤ x (lastCoord (n := n)) := hx
      have h0 : (0 : ℝ) < (extCutoffScale k)⁻¹ := inv_pos.mpr (extCutoffScale_pos k)
      show (0 : ℝ) < x (lastCoord (n := n))
      linarith
    exact Set.subset_inter ((ext_tsupport_mul_subset_left (A := dη) (ψ := φ)).trans hφs)
      ((ext_tsupport_mul_subset_right (A := φ) (ψ := dη)).trans (hdη_supp.trans hle))
  have hcpt_b : HasCompactSupport (fun x => φ x * dη x) :=
    HasCompactSupport.intro hφc.isCompact (fun x hx => by
      have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [h0, zero_mul])
  have hcont_b : Continuous (fun x => φ x * dη x) := hφ.continuous.mul hcdη.continuous
  have hIb : Integrable (fun x => f x * φ x * dη x) := by
    have h := ext_integrable_mul_of_memLp' (p := p) hp1
      (measurableSet_extPatchPlus (n := n) r) hf hcont_b hcpt_b hsupp_b
    simpa only [mul_assoc] using h
  -- 左端展开
  have hL : ∫ x, f x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
      = (∫ x, f x * extPatchEta (n := n) k x * dφ x)
        + ∫ x, f x * φ x * dη x := by
    rw [← integral_add hIa hIb]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only []
    rw [hderiv x]
    ring
  -- 全空间 → `B⁺`
  have hzero_a : ∀ x : EuclideanSpace ℝ (Fin n), x ∉ extPatchPlus (n := n) r →
      f x * extPatchEta (n := n) k x * dφ x = 0 := by
    intro x hx
    rcases not_and_or.mp (fun h => hx h) with h1 | h2
    · have h0 : dφ x = 0 := by
        rw [hdφ]
        simp only []
        rw [fderiv_of_notMem_tsupport ℝ (fun hm => h1 (hφs hm))]
        simp
      simp only [h0, mul_zero]
    · have h0 : extPatchEta (n := n) k x = 0 :=
        ext_extPatchEta_eq_zero (le_of_not_gt h2) k
      simp only [h0, mul_zero, zero_mul]
  have e_a : ∫ x in extPatchPlus (n := n) r, f x * extPatchEta (n := n) k x * dφ x
      = ∫ x, f x * extPatchEta (n := n) k x * dφ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero_a
  have hzero_b : ∀ x : EuclideanSpace ℝ (Fin n), x ∉ extPatchPlus (n := n) r →
      f x * φ x * dη x = 0 := by
    intro x hx
    rcases not_and_or.mp (fun h => hx h) with h1 | h2
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h1 (hφs hm))
      simp only [h0, zero_mul, mul_zero]
    · have h0 : dη x = 0 := by
        rw [hdη]
        simp only []
        rw [fderiv_extPatchEta]
        by_cases hin : i = lastCoord (n := n)
        · rw [if_pos hin]
          have hlt : extCutoffScale k * x (lastCoord (n := n)) - 1 < 0 := by
            have hle : extCutoffScale k * x (lastCoord (n := n)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt (extCutoffScale_pos k)) (le_of_not_gt h2)
            linarith
          rw [ext_deriv_smoothTransition_eq_zero_of_neg hlt, mul_zero]
        · rw [if_neg hin]
      simp only [h0, mul_zero]
  have e_b : ∫ x in extPatchPlus (n := n) r, f x * φ x * dη x
      = ∫ x, f x * φ x * dη x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero_b
  have hzero_c : ∀ x : EuclideanSpace ℝ (Fin n), x ∉ extPatchPlus (n := n) r →
      g x * ψ x = 0 := by
    intro x hx
    rcases not_and_or.mp (fun h => hx h) with h1 | h2
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h1 (hφs hm))
      rw [hψ]
      simp only [h0, mul_zero]
    · have h0 : extPatchEta (n := n) k x = 0 := ext_extPatchEta_eq_zero (le_of_not_gt h2) k
      rw [hψ]
      simp only [h0, zero_mul, mul_zero]
  have e_c : ∫ x in extPatchPlus (n := n) r, g x * ψ x
      = ∫ x, g x * ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero_c
  have e_c' : ∫ x in extPatchPlus (n := n) r, g x * ψ x
      = ∫ x in extPatchPlus (n := n) r, g x * extPatchEta (n := n) k x * φ x := by
    refine setIntegral_congr_fun (measurableSet_extPatchPlus (n := n) r) (fun x _ => ?_)
    rw [hψ]
    ring
  rw [hL, ← e_a, ← e_b, ← e_c, e_c'] at hwd'
  exact hwd'


/-- **`B⁻` 侧的展开恒等式**（笔记 Step 5／Step 6）。与 `B⁺` 侧逐字对应，只把
`B⁺`、`η_k`、`{x_n > 0}` 分别换成 `B⁻`、`η⁻_k`、`{x_n < 0}`。 -/
theorem ext_patch_side_identity_minus {r : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hf : MemLp f p (volume.restrict (extPatchMinus (n := n) r)))
    (hwd : extHasWeakDerivOn f g (extPatchMinus (n := n) r) i)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ extPatchBall (n := n) r) (k : ℕ) :
    (∫ x in extPatchMinus (n := n) r, f x * extPatchEtaNeg (n := n) k x *
        (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      + (∫ x in extPatchMinus (n := n) r, f x * φ x *
        (fderiv ℝ (extPatchEtaNeg (n := n) k) x) (EuclideanSpace.single i 1))
      = -∫ x in extPatchMinus (n := n) r,
          g x * extPatchEtaNeg (n := n) k x * φ x := by
  classical
  set dφ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) with hdφ
  set dη : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => (fderiv ℝ (extPatchEtaNeg (n := n) k) x) (EuclideanSpace.single i 1) with hdη
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => extPatchEtaNeg (n := n) k x * φ x with hψ
  have hcdφ : ContDiff ℝ (↑(⊤ : ℕ∞)) dφ :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const
  have hcdφ_c : HasCompactSupport dφ := hasCompactSupport_fderiv_apply hφc _
  have hcdη : ContDiff ℝ (↑(⊤ : ℕ∞)) dη :=
    ((contDiff_extPatchEtaNeg (n := n) k).fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply
      contDiff_const
  have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ := (contDiff_extPatchEtaNeg (n := n) k).mul hφ
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.intro hφc.isCompact (fun x hx => by
      have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hψ, h0, mul_zero])
  have hψtsub : tsupport ψ ⊆ extPatchMinus (n := n) r :=
    Set.subset_inter
      ((ext_tsupport_mul_subset_right (A := extPatchEtaNeg (n := n) k) (ψ := φ)).trans hφs)
      ((ext_tsupport_mul_subset_left (A := φ) (ψ := extPatchEtaNeg (n := n) k)).trans
        (tsupport_extPatchEtaNeg_subset (n := n) k))
  have hwd' := hwd ψ hψcd hψc hψtsub
  have hderiv : ∀ x : EuclideanSpace ℝ (Fin n),
      (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
        = extPatchEtaNeg (n := n) k x * dφ x + φ x * dη x :=
    fun x => fderiv_extPatchEtaNeg_mul hφ k x i
  have hsupp_a : tsupport (fun x => extPatchEtaNeg (n := n) k x * dφ x)
      ⊆ extPatchMinus (n := n) r :=
    Set.subset_inter
      ((ext_tsupport_mul_subset_right (A := extPatchEtaNeg (n := n) k) (ψ := dφ)).trans
        ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hφs))
      ((ext_tsupport_mul_subset_left (A := dφ) (ψ := extPatchEtaNeg (n := n) k)).trans
        (tsupport_extPatchEtaNeg_subset (n := n) k))
  have hcpt_a : HasCompactSupport (fun x => extPatchEtaNeg (n := n) k x * dφ x) :=
    HasCompactSupport.intro hcdφ_c.isCompact (fun x hx => by
      have h0 : dφ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [h0, mul_zero])
  have hcont_a : Continuous (fun x => extPatchEtaNeg (n := n) k x * dφ x) :=
    (contDiff_extPatchEtaNeg (n := n) k).continuous.mul hcdφ.continuous
  have hIa : Integrable (fun x => f x * extPatchEtaNeg (n := n) k x * dφ x) := by
    have h := ext_integrable_mul_of_memLp' (p := p) hp1
      (measurableSet_extPatchMinus (n := n) r) hf hcont_a hcpt_a hsupp_a
    simpa only [mul_assoc] using h
  have hdη_supp : tsupport dη ⊆ {x : EuclideanSpace ℝ (Fin n)
      | x (lastCoord (n := n)) ≤ -(extCutoffScale k)⁻¹} := by
    have hsupp0 : Function.support dη ⊆ {x : EuclideanSpace ℝ (Fin n)
        | x (lastCoord (n := n)) ≤ -(extCutoffScale k)⁻¹} := by
      intro x hx
      simp only [Function.mem_support, hdη] at hx
      beta_reduce at hx
      by_cases hin : i = lastCoord (n := n)
      · rw [fderiv_extPatchEtaNeg, if_pos hin] at hx
        have hne : deriv Real.smoothTransition
            (-(extCutoffScale k * x (lastCoord (n := n))) - 1) ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hx
          exact hx rfl
        have hmem : -(extCutoffScale k * x (lastCoord (n := n))) ∈ Set.Icc (1 : ℝ) 2 := by
          by_contra hc
          exact hne (ext_deriv_smoothTransition_eq_zero_of_notMem hc)
        have hc0 : 0 < extCutoffScale k := extCutoffScale_pos k
        have h1 : 1 ≤ -(extCutoffScale k * x (lastCoord (n := n))) := hmem.1
        have h2 : extCutoffScale k * x (lastCoord (n := n)) ≤ -1 := by linarith
        show x (lastCoord (n := n)) ≤ -(extCutoffScale k)⁻¹
        calc x (lastCoord (n := n))
            = (extCutoffScale k)⁻¹ * (extCutoffScale k * x (lastCoord (n := n))) := by
              field_simp
          _ ≤ (extCutoffScale k)⁻¹ * (-1) :=
              mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos.mpr hc0))
          _ = -(extCutoffScale k)⁻¹ := by ring
      · rw [fderiv_extPatchEtaNeg, if_neg hin] at hx
        exact absurd rfl hx
    refine (closure_mono hsupp0).trans ?_
    rw [(isClosed_le (by fun_prop) continuous_const).closure_eq]
  have hsupp_b : tsupport (fun x => φ x * dη x) ⊆ extPatchMinus (n := n) r := by
    have hle : {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) ≤ -(extCutoffScale k)⁻¹}
        ⊆ {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} := by
      intro x hx
      have h0 : (0 : ℝ) < (extCutoffScale k)⁻¹ := inv_pos.mpr (extCutoffScale_pos k)
      have hx' : x (lastCoord (n := n)) ≤ -(extCutoffScale k)⁻¹ := hx
      show x (lastCoord (n := n)) < 0
      linarith
    exact Set.subset_inter ((ext_tsupport_mul_subset_left (A := dη) (ψ := φ)).trans hφs)
      ((ext_tsupport_mul_subset_right (A := φ) (ψ := dη)).trans (hdη_supp.trans hle))
  have hcpt_b : HasCompactSupport (fun x => φ x * dη x) :=
    HasCompactSupport.intro hφc.isCompact (fun x hx => by
      have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [h0, zero_mul])
  have hcont_b : Continuous (fun x => φ x * dη x) := hφ.continuous.mul hcdη.continuous
  have hIb : Integrable (fun x => f x * φ x * dη x) := by
    have h := ext_integrable_mul_of_memLp' (p := p) hp1
      (measurableSet_extPatchMinus (n := n) r) hf hcont_b hcpt_b hsupp_b
    simpa only [mul_assoc] using h
  have hL : ∫ x, f x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
      = (∫ x, f x * extPatchEtaNeg (n := n) k x * dφ x)
        + ∫ x, f x * φ x * dη x := by
    rw [← integral_add hIa hIb]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only []
    rw [hderiv x]
    ring
  have hzero_a : ∀ x : EuclideanSpace ℝ (Fin n), x ∉ extPatchMinus (n := n) r →
      f x * extPatchEtaNeg (n := n) k x * dφ x = 0 := by
    intro x hx
    rcases not_and_or.mp (fun h => hx h) with h1 | h2
    · have h0 : dφ x = 0 := by
        rw [hdφ]
        simp only []
        rw [fderiv_of_notMem_tsupport ℝ (fun hm => h1 (hφs hm))]
        simp
      simp only [h0, mul_zero]
    · have h0 : extPatchEtaNeg (n := n) k x = 0 :=
        ext_extPatchEtaNeg_eq_zero (le_of_not_gt h2) k
      simp only [h0, mul_zero, zero_mul]
  have e_a : ∫ x in extPatchMinus (n := n) r, f x * extPatchEtaNeg (n := n) k x * dφ x
      = ∫ x, f x * extPatchEtaNeg (n := n) k x * dφ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero_a
  have hzero_b : ∀ x : EuclideanSpace ℝ (Fin n), x ∉ extPatchMinus (n := n) r →
      f x * φ x * dη x = 0 := by
    intro x hx
    rcases not_and_or.mp (fun h => hx h) with h1 | h2
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h1 (hφs hm))
      simp only [h0, zero_mul, mul_zero]
    · have h0 : dη x = 0 := by
        rw [hdη]
        simp only []
        rw [fderiv_extPatchEtaNeg]
        by_cases hin : i = lastCoord (n := n)
        · rw [if_pos hin]
          have hlt : -(extCutoffScale k * x (lastCoord (n := n))) - 1 < 0 := by
            have hge : 0 ≤ x (lastCoord (n := n)) := le_of_not_gt h2
            have hle : 0 ≤ extCutoffScale k * x (lastCoord (n := n)) :=
              mul_nonneg (le_of_lt (extCutoffScale_pos k)) hge
            linarith
          rw [ext_deriv_smoothTransition_eq_zero_of_neg hlt, mul_zero]
        · rw [if_neg hin]
      simp only [h0, mul_zero]
  have e_b : ∫ x in extPatchMinus (n := n) r, f x * φ x * dη x
      = ∫ x, f x * φ x * dη x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero_b
  have hzero_c : ∀ x : EuclideanSpace ℝ (Fin n), x ∉ extPatchMinus (n := n) r →
      g x * ψ x = 0 := by
    intro x hx
    rcases not_and_or.mp (fun h => hx h) with h1 | h2
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h1 (hφs hm))
      rw [hψ]
      simp only [h0, mul_zero]
    · have h0 : extPatchEtaNeg (n := n) k x = 0 :=
        ext_extPatchEtaNeg_eq_zero (le_of_not_gt h2) k
      rw [hψ]
      simp only [h0, zero_mul, mul_zero]
  have e_c : ∫ x in extPatchMinus (n := n) r, g x * ψ x
      = ∫ x, g x * ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero_c
  have e_c' : ∫ x in extPatchMinus (n := n) r, g x * ψ x
      = ∫ x in extPatchMinus (n := n) r, g x * extPatchEtaNeg (n := n) k x * φ x := by
    refine setIntegral_congr_fun (measurableSet_extPatchMinus (n := n) r) (fun x _ => ?_)
    rw [hψ]
    ring
  rw [hL, ← e_a, ← e_b, ← e_c, e_c'] at hwd'
  exact hwd'


set_option maxHeartbeats 1600000
/-- **`lemma:ch05-片状Wkp`，`k = 1`**（笔记 Step 1–6）。

`f` 在 `B` 上连续、在 `B⁺`、`B⁻` 上分别属于 `W^{1,p}`，则 `f ∈ W^{1,p}(B)`，
且 `B⁺`／`B⁻` 上的弱导数分别（a.e.）等于两个限制的弱导数。 -/
theorem extMemWkpOnLoc_patch_one {r : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 0 f (extPatchBall (n := n) r))
    (hplus : extMemWkpOnLoc p 1 (extPatchPlus (n := n) r) f)
    (hminus : extMemWkpOnLoc p 1 (extPatchMinus (n := n) r) f) :
    ∃ G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ is, is.length ≤ 1 →
        extHasWeakDerivMultiOn f is (G is) (extPatchBall (n := n) r)) ∧
      (∀ is, is.length ≤ 1 → MemLp (G is) p (volume.restrict (extPatchBall (n := n) r))) ∧
      (∀ i : Fin n, G [i] =ᵐ[volume.restrict (extPatchPlus (n := n) r)]
        (extWkpJetOf hplus).jet [i]) ∧
      (∀ i : Fin n, G [i] =ᵐ[volume.restrict (extPatchMinus (n := n) r)]
        (extWkpJetOf hminus).jet [i]) := by
  classical
  haveI hfinB : IsFiniteMeasure (volume.restrict (extPatchBall (n := n) r)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (r := r)).measure_lt_top⟩
  have hcontB : ContinuousOn f (extPatchBall (n := n) r) := hf.continuousOn
  have hfp : MemLp f p (volume.restrict (extPatchPlus (n := n) r)) := by
    have h := (extWkpJetOf hplus).memLp [] (by simp)
    rwa [show (extWkpJetOf hplus).jet [] = f from (extWkpJetOf hplus).nil] at h
  have hfm : MemLp f p (volume.restrict (extPatchMinus (n := n) r)) := by
    have h := (extWkpJetOf hminus).memLp [] (by simp)
    rwa [show (extWkpJetOf hminus).jet [] = f from (extWkpJetOf hminus).nil] at h
  have hfB : MemLp f p (volume.restrict (extPatchBall (n := n) r)) := by
    rw [ext_restrict_ball_eq]
    exact MemLp.add_measure hfp hfm
  -- 逐方向构造弱导数
  have key : ∀ i : Fin n, ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      extHasWeakDerivOn f g (extPatchBall (n := n) r) i ∧
      MemLp g p (volume.restrict (extPatchBall (n := n) r)) ∧
      (g =ᵐ[volume.restrict (extPatchPlus (n := n) r)] (extWkpJetOf hplus).jet [i]) ∧
      (g =ᵐ[volume.restrict (extPatchMinus (n := n) r)] (extWkpJetOf hminus).jet [i]) := by
    intro i
    have hwp : extHasWeakDerivOn f ((extWkpJetOf hplus).jet [i])
        (extPatchPlus (n := n) r) i := by
      have h := (extWkpJetOf hplus).step [] i (by simp)
      rwa [show (extWkpJetOf hplus).jet [] = f from (extWkpJetOf hplus).nil] at h
    have hwm : extHasWeakDerivOn f ((extWkpJetOf hminus).jet [i])
        (extPatchMinus (n := n) r) i := by
      have h := (extWkpJetOf hminus).step [] i (by simp)
      rwa [show (extWkpJetOf hminus).jet [] = f from (extWkpJetOf hminus).nil] at h
    have hgpm : MemLp ((extWkpJetOf hplus).jet [i]) p
        (volume.restrict (extPatchPlus (n := n) r)) :=
      (extWkpJetOf hplus).memLp [i] (by simp)
    have hgmm : MemLp ((extWkpJetOf hminus).jet [i]) p
        (volume.restrict (extPatchMinus (n := n) r)) :=
      (extWkpJetOf hminus).memLp [i] (by simp)
    set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
      if 0 < x (lastCoord (n := n)) then (extWkpJetOf hplus).jet [i] x
      else if x (lastCoord (n := n)) < 0 then (extWkpJetOf hminus).jet [i] x else 0 with hg
    have hgP : g =ᵐ[volume.restrict (extPatchPlus (n := n) r)]
        (extWkpJetOf hplus).jet [i] := by
      filter_upwards [ae_restrict_mem (measurableSet_extPatchPlus (n := n) r)] with x hx
      have h1 : 0 < x (lastCoord (n := n)) := hx.2
      simp only [hg, if_pos h1]
    have hgM : g =ᵐ[volume.restrict (extPatchMinus (n := n) r)]
        (extWkpJetOf hminus).jet [i] := by
      filter_upwards [ae_restrict_mem (measurableSet_extPatchMinus (n := n) r)] with x hx
      have h1 : x (lastCoord (n := n)) < 0 := hx.2
      simp only [hg, if_neg (not_lt.mpr (le_of_lt h1)), if_pos h1]
    have hgLp : MemLp g p (volume.restrict (extPatchBall (n := n) r)) := by
      have h1 : MemLp g p (volume.restrict (extPatchPlus (n := n) r)) := by
        have hEq : eLpNorm g p (volume.restrict (extPatchPlus (n := n) r))
            = eLpNorm ((extWkpJetOf hplus).jet [i]) p
              (volume.restrict (extPatchPlus (n := n) r)) := eLpNorm_congr_ae hgP
        show eLpNorm g p (volume.restrict (extPatchPlus (n := n) r)) < ∞
        rw [hEq]
        exact hgpm
      have h2 : MemLp g p (volume.restrict (extPatchMinus (n := n) r)) := by
        have hEq : eLpNorm g p (volume.restrict (extPatchMinus (n := n) r))
            = eLpNorm ((extWkpJetOf hminus).jet [i]) p
              (volume.restrict (extPatchMinus (n := n) r)) := eLpNorm_congr_ae hgM
        show eLpNorm g p (volume.restrict (extPatchMinus (n := n) r)) < ∞
        rw [hEq]
        exact hgmm
      rw [ext_restrict_ball_eq]
      exact MemLp.add_measure h1 h2
    refine ⟨g, ?_, hgLp, hgP, hgM⟩
    -- 弱导数：两侧恒等式相加后取 `k → ∞`
    intro φ hφ hφc hφsub
    set dφ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) with hdφ
    have hdφcont : Continuous dφ := by
      rw [hdφ]; exact continuous_fderiv_apply hφ _
    have hdφc : HasCompactSupport dφ := by
      rw [hdφ]; exact hasCompactSupport_fderiv_apply hφc _
    obtain ⟨Md, hMd0, hMd⟩ := ext_exists_abs_bound_of_continuous hdφcont hdφc
    obtain ⟨Mφ, hMφ0, hMφ⟩ := ext_exists_abs_bound_of_continuous hφ.continuous hφc
    -- 主项极限（`B⁺`、`B⁻`）
    have hT1 : Tendsto (fun k : ℕ => ∫ x in extPatchPlus (n := n) r,
        f x * extPatchEta (n := n) k x * dφ x) atTop
        (𝓝 (∫ x in extPatchPlus (n := n) r, f x * dφ x)) := by
      refine ext_tendsto_integral_mul_cutoff (p := p) hp1 hfp (fun k => ?_) (fun k x => ?_)
        (fun k x => ?_) ?_ hdφcont (M := Md) hMd
      · exact (contDiff_extPatchEta (n := n) k).continuous
      · exact Real.smoothTransition.nonneg _
      · exact Real.smoothTransition.le_one _
      · filter_upwards [ae_restrict_mem (measurableSet_extPatchPlus (n := n) r)] with x hx
        exact ext_tendsto_extPatchEta_one hx.2
    have hT2 : Tendsto (fun k : ℕ => ∫ x in extPatchMinus (n := n) r,
        f x * extPatchEtaNeg (n := n) k x * dφ x) atTop
        (𝓝 (∫ x in extPatchMinus (n := n) r, f x * dφ x)) := by
      refine ext_tendsto_integral_mul_cutoff (p := p) hp1 hfm (fun k => ?_) (fun k x => ?_)
        (fun k x => ?_) ?_ hdφcont (M := Md) hMd
      · exact (contDiff_extPatchEtaNeg (n := n) k).continuous
      · exact Real.smoothTransition.nonneg _
      · exact Real.smoothTransition.le_one _
      · filter_upwards [ae_restrict_mem (measurableSet_extPatchMinus (n := n) r)] with x hx
        exact ext_tendsto_extPatchEtaNeg_one hx.2
    -- 右端极限
    have hT4 : Tendsto (fun k : ℕ =>
        (∫ x in extPatchPlus (n := n) r, (extWkpJetOf hplus).jet [i] x *
          extPatchEta (n := n) k x * φ x)
        + (∫ x in extPatchMinus (n := n) r, (extWkpJetOf hminus).jet [i] x *
          extPatchEtaNeg (n := n) k x * φ x)) atTop
        (𝓝 ((∫ x in extPatchPlus (n := n) r, (extWkpJetOf hplus).jet [i] x * φ x)
          + ∫ x in extPatchMinus (n := n) r, (extWkpJetOf hminus).jet [i] x * φ x)) := by
      have hp1' : Tendsto (fun k : ℕ => ∫ x in extPatchPlus (n := n) r,
          (extWkpJetOf hplus).jet [i] x * extPatchEta (n := n) k x * φ x) atTop
          (𝓝 (∫ x in extPatchPlus (n := n) r,
            (extWkpJetOf hplus).jet [i] x * φ x)) := by
        refine ext_tendsto_integral_mul_cutoff (p := p) hp1 hgpm (fun k => ?_) (fun k x => ?_)
          (fun k x => ?_) ?_ hφ.continuous (M := Mφ) hMφ
        · exact (contDiff_extPatchEta (n := n) k).continuous
        · exact Real.smoothTransition.nonneg _
        · exact Real.smoothTransition.le_one _
        · filter_upwards [ae_restrict_mem (measurableSet_extPatchPlus (n := n) r)] with x hx
          exact ext_tendsto_extPatchEta_one hx.2
      have hm1' : Tendsto (fun k : ℕ => ∫ x in extPatchMinus (n := n) r,
          (extWkpJetOf hminus).jet [i] x * extPatchEtaNeg (n := n) k x * φ x) atTop
          (𝓝 (∫ x in extPatchMinus (n := n) r,
            (extWkpJetOf hminus).jet [i] x * φ x)) := by
        refine ext_tendsto_integral_mul_cutoff (p := p) hp1 hgmm (fun k => ?_) (fun k x => ?_)
          (fun k x => ?_) ?_ hφ.continuous (M := Mφ) hMφ
        · exact (contDiff_extPatchEtaNeg (n := n) k).continuous
        · exact Real.smoothTransition.nonneg _
        · exact Real.smoothTransition.le_one _
        · filter_upwards [ae_restrict_mem (measurableSet_extPatchMinus (n := n) r)] with x hx
          exact ext_tendsto_extPatchEtaNeg_one hx.2
      exact hp1'.add hm1'
    -- 边界项极限
    have hFc : Continuous (fun x => f x * φ x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport φ
      · exact (hcontB.continuousAt (Metric.isOpen_ball.mem_nhds (hφsub hx))).mul
          hφ.continuous.continuousAt
      · have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
        have hzero : (fun y => f y * φ y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hev] with y hy
          simp [hy]
        have hx0 : φ x = 0 := hev.self_of_nhds
        have hgoal : ContinuousAt (fun y => f y * φ y) x := by
          have h1 : Tendsto (fun y => f y * φ y) (𝓝 x) (𝓝 0) :=
            tendsto_const_nhds.congr' hzero.symm
          show Tendsto (fun y => f y * φ y) (𝓝 x) (𝓝 (f x * φ x))
          simpa only [hx0, mul_zero] using h1
        exact hgoal
    have hFb : HasCompactSupport (fun x => f x * φ x) :=
      HasCompactSupport.intro hφc.isCompact (fun x hx => by
        have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [h0])
    have hFs : tsupport (fun x => f x * φ x) ⊆ extPatchBall (n := n) r :=
      (ext_tsupport_mul_subset_right (A := f) (ψ := φ)).trans hφsub
    obtain ⟨MF, hMF0, hMF⟩ := ext_exists_abs_bound_of_continuous hFc hFb
    have hMF' : ∀ y, |f y * φ y| ≤ MF := fun y => by
      rw [← Real.norm_eq_abs]; exact hMF y
    have hT3 : Tendsto (fun k : ℕ =>
        (∫ x in extPatchPlus (n := n) r, f x * φ x *
          (fderiv ℝ (extPatchEta (n := n) k) x) (EuclideanSpace.single i 1))
        + (∫ x in extPatchMinus (n := n) r, f x * φ x *
          (fderiv ℝ (extPatchEtaNeg (n := n) k) x) (EuclideanSpace.single i 1))) atTop (𝓝 0) := by
      by_cases hin : i = lastCoord (n := n)
      · refine (ext_tendsto_boundary_pair (n := n) hFc hFb hMF').congr' ?_
        filter_upwards with k
        have e1 : ∫ x in extPatchPlus (n := n) r, f x * φ x *
            (fderiv ℝ (extPatchEta (n := n) k) x) (EuclideanSpace.single i 1)
            = ∫ x in extPatchPlus (n := n) r, f x * φ x *
              (extCutoffScale k * deriv Real.smoothTransition
                (extCutoffScale k * x (lastCoord (n := n)) - 1)) := by
          refine setIntegral_congr_fun (measurableSet_extPatchPlus (n := n) r) (fun x _ => ?_)
          rw [fderiv_extPatchEta, if_pos hin]
        have e2 : ∫ x in extPatchMinus (n := n) r, f x * φ x *
            (fderiv ℝ (extPatchEtaNeg (n := n) k) x) (EuclideanSpace.single i 1)
            = ∫ x in extPatchMinus (n := n) r, f x * φ x *
              (-(extCutoffScale k) * deriv Real.smoothTransition
                (-(extCutoffScale k * x (lastCoord (n := n))) - 1)) := by
          refine setIntegral_congr_fun (measurableSet_extPatchMinus (n := n) r) (fun x _ => ?_)
          rw [fderiv_extPatchEtaNeg, if_pos hin]
        rw [e1, e2]
        exact (ext_patchBoundary_pair (n := n) (r := r) k hFc hFb hFs).symm
      · have hz : ∀ k : ℕ,
            (∫ x in extPatchPlus (n := n) r, f x * φ x *
              (fderiv ℝ (extPatchEta (n := n) k) x) (EuclideanSpace.single i 1))
            + (∫ x in extPatchMinus (n := n) r, f x * φ x *
              (fderiv ℝ (extPatchEtaNeg (n := n) k) x) (EuclideanSpace.single i 1)) = 0 := by
          intro k
          have e1 : ∫ x in extPatchPlus (n := n) r, f x * φ x *
              (fderiv ℝ (extPatchEta (n := n) k) x) (EuclideanSpace.single i 1) = 0 := by
            have h0 : ∀ x : EuclideanSpace ℝ (Fin n),
                f x * φ x * (fderiv ℝ (extPatchEta (n := n) k) x)
                  (EuclideanSpace.single i 1) = 0 := by
              intro x
              rw [fderiv_extPatchEta, if_neg hin, mul_zero]
            rw [show (∫ x in extPatchPlus (n := n) r, f x * φ x *
                (fderiv ℝ (extPatchEta (n := n) k) x) (EuclideanSpace.single i 1))
                = ∫ x in extPatchPlus (n := n) r, (0 : ℝ) from by
              refine setIntegral_congr_fun (measurableSet_extPatchPlus (n := n) r)
                (fun x _ => h0 x)]
            simp
          have e2 : ∫ x in extPatchMinus (n := n) r, f x * φ x *
              (fderiv ℝ (extPatchEtaNeg (n := n) k) x) (EuclideanSpace.single i 1) = 0 := by
            have h0 : ∀ x : EuclideanSpace ℝ (Fin n),
                f x * φ x * (fderiv ℝ (extPatchEtaNeg (n := n) k) x)
                  (EuclideanSpace.single i 1) = 0 := by
              intro x
              rw [fderiv_extPatchEtaNeg, if_neg hin, mul_zero]
            rw [show (∫ x in extPatchMinus (n := n) r, f x * φ x *
                (fderiv ℝ (extPatchEtaNeg (n := n) k) x) (EuclideanSpace.single i 1))
                = ∫ x in extPatchMinus (n := n) r, (0 : ℝ) from by
              refine setIntegral_congr_fun (measurableSet_extPatchMinus (n := n) r)
                (fun x _ => h0 x)]
            simp
          rw [e1, e2, add_zero]
        exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall (fun k => (hz k).symm))
    -- 每一步的恒等式
    have hstep : ∀ k : ℕ,
        (∫ x in extPatchPlus (n := n) r, f x * extPatchEta (n := n) k x * dφ x)
        + (∫ x in extPatchPlus (n := n) r, f x * φ x *
            (fderiv ℝ (extPatchEta (n := n) k) x) (EuclideanSpace.single i 1))
        + ((∫ x in extPatchMinus (n := n) r, f x * extPatchEtaNeg (n := n) k x * dφ x)
          + (∫ x in extPatchMinus (n := n) r, f x * φ x *
            (fderiv ℝ (extPatchEtaNeg (n := n) k) x) (EuclideanSpace.single i 1)))
        = -((∫ x in extPatchPlus (n := n) r, (extWkpJetOf hplus).jet [i] x *
              extPatchEta (n := n) k x * φ x)
          + (∫ x in extPatchMinus (n := n) r, (extWkpJetOf hminus).jet [i] x *
              extPatchEtaNeg (n := n) k x * φ x)) := by
      intro k
      have h1 := ext_patch_side_identity_plus (n := n) (r := r) hp1 hfp hwp hφ hφc hφsub k
      have h2 := ext_patch_side_identity_minus (n := n) (r := r) hp1 hfm hwm hφ hφc hφsub k
      rw [h1, h2]
      ring
    -- 取 `k → ∞`
    have hlimL : Tendsto (fun k : ℕ =>
        ((∫ x in extPatchPlus (n := n) r, f x * extPatchEta (n := n) k x * dφ x)
        + (∫ x in extPatchMinus (n := n) r, f x * extPatchEtaNeg (n := n) k x * dφ x))
        + ((∫ x in extPatchPlus (n := n) r, f x * φ x *
            (fderiv ℝ (extPatchEta (n := n) k) x) (EuclideanSpace.single i 1))
          + (∫ x in extPatchMinus (n := n) r, f x * φ x *
            (fderiv ℝ (extPatchEtaNeg (n := n) k) x) (EuclideanSpace.single i 1)))) atTop
        (𝓝 (((∫ x in extPatchPlus (n := n) r, f x * dφ x)
          + (∫ x in extPatchMinus (n := n) r, f x * dφ x)) + 0)) :=
      (hT1.add hT2).add hT3
    have hlimR : Tendsto (fun k : ℕ =>
        -((∫ x in extPatchPlus (n := n) r, (extWkpJetOf hplus).jet [i] x *
              extPatchEta (n := n) k x * φ x)
          + (∫ x in extPatchMinus (n := n) r, (extWkpJetOf hminus).jet [i] x *
              extPatchEtaNeg (n := n) k x * φ x))) atTop
        (𝓝 (-((∫ x in extPatchPlus (n := n) r, (extWkpJetOf hplus).jet [i] x * φ x)
          + ∫ x in extPatchMinus (n := n) r, (extWkpJetOf hminus).jet [i] x * φ x))) :=
      hT4.neg
    have hkey : (∫ x in extPatchPlus (n := n) r, f x * dφ x)
        + (∫ x in extPatchMinus (n := n) r, f x * dφ x)
        = -((∫ x in extPatchPlus (n := n) r, (extWkpJetOf hplus).jet [i] x * φ x)
          + ∫ x in extPatchMinus (n := n) r, (extWkpJetOf hminus).jet [i] x * φ x) := by
      have hlimL' : Tendsto (fun k : ℕ =>
          ((∫ x in extPatchPlus (n := n) r, f x * extPatchEta (n := n) k x * dφ x)
            + (∫ x in extPatchPlus (n := n) r, f x * φ x *
              (fderiv ℝ (extPatchEta (n := n) k) x) (EuclideanSpace.single i 1)))
          + ((∫ x in extPatchMinus (n := n) r, f x * extPatchEtaNeg (n := n) k x * dφ x)
            + (∫ x in extPatchMinus (n := n) r, f x * φ x *
              (fderiv ℝ (extPatchEtaNeg (n := n) k) x) (EuclideanSpace.single i 1)))) atTop
          (𝓝 (((∫ x in extPatchPlus (n := n) r, f x * dφ x)
            + (∫ x in extPatchMinus (n := n) r, f x * dφ x)) + 0)) :=
        hlimL.congr' (Filter.Eventually.of_forall (fun k => by ring))
      have h := tendsto_nhds_unique (hlimL'.congr' (Filter.Eventually.of_forall hstep)) hlimR
      simpa only [add_zero] using h
    -- 换回全空间积分
    have hL1 : ∫ x, f x * dφ x = (∫ x in extPatchPlus (n := n) r, f x * dφ x)
        + ∫ x in extPatchMinus (n := n) r, f x * dφ x := by
      have hzero : ∀ x : EuclideanSpace ℝ (Fin n), x ∉ extPatchBall (n := n) r →
          f x * dφ x = 0 := by
        intro x hx
        have hts : x ∉ tsupport φ := fun hm => hx (hφsub hm)
        have h0 : dφ x = 0 := by
          rw [hdφ]; simp only []
          rw [fderiv_of_notMem_tsupport ℝ hts]
          simp
        simp only [h0, mul_zero]
      have hB : ∫ x, f x * dφ x = ∫ x in extPatchBall (n := n) r, f x * dφ x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
      have hIB : Integrable (fun x => f x * dφ x)
          (volume.restrict (extPatchBall (n := n) r)) := by
        rw [ext_restrict_ball_eq]
        refine Integrable.add_measure ?_ ?_
        · have h := ext_memLp_mul_of_abs_le (p := 1)
            (μ := volume.restrict (extPatchPlus (n := n) r)) hMd0
            (hfp.mono_exponent hp1) hdφcont.aestronglyMeasurable
            (Filter.Eventually.of_forall (fun x => by
              simpa only [Real.norm_eq_abs] using hMd x))
          exact (memLp_one_iff_integrable.mp h).congr
            (Filter.Eventually.of_forall (fun x => mul_comm _ _))
        · have h := ext_memLp_mul_of_abs_le (p := 1)
            (μ := volume.restrict (extPatchMinus (n := n) r)) hMd0
            (hfm.mono_exponent hp1) hdφcont.aestronglyMeasurable
            (Filter.Eventually.of_forall (fun x => by
              simpa only [Real.norm_eq_abs] using hMd x))
          exact (memLp_one_iff_integrable.mp h).congr
            (Filter.Eventually.of_forall (fun x => mul_comm _ _))
      rw [hB, ext_integral_extPatch_decomp hIB]
    have hL2 : ∫ x, g x * φ x = (∫ x in extPatchPlus (n := n) r,
          (extWkpJetOf hplus).jet [i] x * φ x)
        + ∫ x in extPatchMinus (n := n) r, (extWkpJetOf hminus).jet [i] x * φ x := by
      have hzero : ∀ x : EuclideanSpace ℝ (Fin n), x ∉ extPatchBall (n := n) r →
          g x * φ x = 0 := by
        intro x hx
        have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hφsub hm))
        simp only [h0, mul_zero]
      have hB : ∫ x, g x * φ x = ∫ x in extPatchBall (n := n) r, g x * φ x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
      have hIB : Integrable (fun x => g x * φ x)
          (volume.restrict (extPatchBall (n := n) r)) := by
        rw [ext_restrict_ball_eq]
        refine Integrable.add_measure ?_ ?_
        · have hg1 : MemLp g 1 (volume.restrict (extPatchPlus (n := n) r)) :=
            (hgLp.mono_measure
              (Measure.restrict_mono (extPatchPlus_subset_ball (n := n) r) le_rfl)).mono_exponent hp1
          have h := ext_memLp_mul_of_abs_le (p := 1)
            (μ := volume.restrict (extPatchPlus (n := n) r)) hMφ0 hg1
            hφ.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall (fun x => by
              simpa only [Real.norm_eq_abs] using hMφ x))
          exact (memLp_one_iff_integrable.mp h).congr
            (Filter.Eventually.of_forall (fun x => mul_comm _ _))
        · have hg1 : MemLp g 1 (volume.restrict (extPatchMinus (n := n) r)) :=
            (hgLp.mono_measure
              (Measure.restrict_mono (extPatchMinus_subset_ball (n := n) r) le_rfl)).mono_exponent hp1
          have h := ext_memLp_mul_of_abs_le (p := 1)
            (μ := volume.restrict (extPatchMinus (n := n) r)) hMφ0 hg1
            hφ.continuous.aestronglyMeasurable
            (Filter.Eventually.of_forall (fun x => by
              simpa only [Real.norm_eq_abs] using hMφ x))
          exact (memLp_one_iff_integrable.mp h).congr
            (Filter.Eventually.of_forall (fun x => mul_comm _ _))
      rw [hB, ext_integral_extPatch_decomp hIB]
      congr 1
      · refine integral_congr_ae ?_
        filter_upwards [hgP] with x hx
        rw [hx]
      · refine integral_congr_ae ?_
        filter_upwards [hgM] with x hx
        rw [hx]
    rw [hL1, hL2, hkey]


  -- 组装射流
  choose g hgwd hgLp hgP hgM using key
  refine ⟨fun is => match is with
    | [] => f
    | [i] => g i
    | _ => 0, ?_, ?_, ?_, ?_⟩
  · intro is his
    match is with
    | [] => rfl
    | [i] => exact ⟨f, rfl, hgwd i⟩
    | a :: b :: l => simp at his
  · intro is his
    match is with
    | [] => exact hfB
    | [i] => exact hgLp i
    | a :: b :: l => simp at his
  · intro i
    filter_upwards [hgP i] with x hx
    exact hx
  · intro i
    filter_upwards [hgM i] with x hx
    exact hx

end LeanProject.PDE
