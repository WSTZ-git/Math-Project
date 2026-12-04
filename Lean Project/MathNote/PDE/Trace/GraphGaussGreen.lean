import Mathlib
import MathNote.PDE.Trace.AreaFormula

/-!
# 图形区域上的 Gauss–Green 公式（Evans §5.5，`bnd_domain_divergence` 的可做情形）

`BoundaryTools.bnd_domain_divergence`（一般 `C¹` 区域上的散度定理）的阻塞点是 Mathlib 没有
低维集上的 Hausdorff 换元公式。本文件绕开一般 `C¹` 坐标卡，处理**图形区域**

$$U_f = \{x \in \mathbb{R}^{n+1} : f(x_0,\dots,x_{n-1}) < x_n\},$$

其边界是图形 $\{(y, f y)\}$，外法向为 $\nu = (-\nabla f, 1)/\sqrt{1+\|\nabla f\|^2}$。

## 内容

* §1 图形区域的坐标（`bndGraphTan`、`bndGraphHeight`、`bndGraphDomain`、`bndGraphCyl`）；
* §2 上图上的 Fubini 公式 `bndGraph_integral_domain`：把 $\int_{U_f}$ 化成
  $\int_y \int_{f y}^{\infty}$；
* §3 切向方向的无边界分部积分 `bndGraph_integral_fderiv_single_eq_zero`：
  紧支撑 `C¹` 函数在 $\mathbb{R}^n$ 上的偏导数积分为零（沿坐标直线用一元 FTC + Fubini）；
* §4 一元平移换元 `bndGraph_integral_Ioi_add`；
* §5 复合函数的链式法则（`bndGraph_hasFDerivAt_comp`）；
* §6 主定理 `bndGraph_divergence`：图形区域上的 Gauss–Green 公式；
* §7 面积公式的精确陈述 `bndGraphAreaFormula` 与由它推出 Hausdorff 形式的桥接。

## 与一般 `C¹` 区域的关系

图形区域的边界是**整体**图形，其参数化 `bndGraphMap (Fin.last n) f` 是整体映射，
于是 Gauss–Green 公式可以完全用 Lebesgue 测度上的 Fubini + 一元 FTC 证明，
**不需要** Hausdorff 面积公式。面积公式只在把边界积分改写成
$\int_{\partial U} V\cdot\nu\,\mathrm{d}\mathcal{H}^n$ 时才需要，见 §7。
-/

open MeasureTheory Measure
open scoped Topology ENNReal Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## §1 图形区域的坐标与基本集合 -/

/-- 切向坐标投影 `x ↦ (x₀, …, xₙ₋₁)`（去掉末位坐标）。 -/
def bndGraphTan (x : traceRn (n + 1)) : bndParam n := (Fin.last n).removeNth x.ofLp

/-- 法向（末位）坐标 `x ↦ xₙ`。 -/
def bndGraphHeight (x : traceRn (n + 1)) : ℝ := x (Fin.last n)

/-- **图形区域**（`f` 的上图）：`U_f = {x : f (切向 x) < xₙ}`。 -/
def bndGraphDomain (f : bndParam n → ℝ) : Set (traceRn (n + 1)) :=
  {x | f (bndGraphTan x) < bndGraphHeight x}

/-- 以 `A ⊆ ℝⁿ` 为底的竖直柱集 `{x : 切向 x ∈ A}`。 -/
def bndGraphCyl (A : Set (bndParam n)) : Set (traceRn (n + 1)) := {x | bndGraphTan x ∈ A}

theorem continuous_bndGraphTan : Continuous (bndGraphTan (n := n)) := by
  unfold bndGraphTan
  refine continuous_pi fun j => ?_
  exact PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) ((Fin.last n).succAbove j)

theorem continuous_bndGraphHeight : Continuous (bndGraphHeight (n := n)) := by
  unfold bndGraphHeight
  exact PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) (Fin.last n)

/-- 图形区域沿切向坐标的截面：`bndPoint t y ∈ U_f ↔ f y < t`。 -/
@[simp] theorem bndGraphTan_bndPoint (t : ℝ) (y : bndParam n) :
    bndGraphTan (bndPoint (n := n) (Fin.last n) t y) = y := by
  unfold bndGraphTan
  rw [show (bndPoint (n := n) (Fin.last n) t y).ofLp
      = Fin.insertNth (α := fun _ => ℝ) (Fin.last n) t y from rfl]
  simp

@[simp] theorem bndGraphHeight_bndPoint (t : ℝ) (y : bndParam n) :
    bndGraphHeight (bndPoint (n := n) (Fin.last n) t y) = t := by
  simp [bndGraphHeight]

theorem bndGraphDomain_mem_bndPoint {f : bndParam n → ℝ} (t : ℝ) (y : bndParam n) :
    bndPoint (n := n) (Fin.last n) t y ∈ bndGraphDomain f ↔ f y < t := by
  simp [bndGraphDomain]

theorem bndGraphDomain_measurableSet {f : bndParam n → ℝ} (hf : Continuous f) :
    MeasurableSet (bndGraphDomain f) := by
  have hc : Continuous fun x : traceRn (n + 1) => f (bndGraphTan x) :=
    hf.comp continuous_bndGraphTan
  exact (isOpen_lt hc continuous_bndGraphHeight).measurableSet

theorem bndGraphCyl_measurableSet {A : Set (bndParam n)} (hA : MeasurableSet A) :
    MeasurableSet (bndGraphCyl A) :=
  hA.preimage continuous_bndGraphTan.measurable

/-! ## §2 上图上的 Fubini 公式 -/

/-- **上图上的 Fubini 公式**：
`∫_{U_f} g = ∫_y ∫_{t > f y} g (y, t)`。

这是把散度定理化为「沿竖直方向的一元 FTC」的关键一步。 -/
theorem bndGraph_integral_domain {f : bndParam n → ℝ} (hf : Continuous f)
    {g : traceRn (n + 1) → ℝ} (hg : IntegrableOn g (bndGraphDomain f) volume) :
    ∫ x in bndGraphDomain f, g x
      = ∫ y : bndParam n, ∫ t in Set.Ioi (f y), g (bndPoint (n := n) (Fin.last n) t y) := by
  classical
  have hU : MeasurableSet (bndGraphDomain f) := bndGraphDomain_measurableSet hf
  have hInt : Integrable ((bndGraphDomain f).indicator g) volume :=
    (integrable_indicator_iff hU).mpr hg
  rw [← integral_indicator hU, bnd_integral_split' (Fin.last n) hInt]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hpt : (fun t : ℝ => (bndGraphDomain f).indicator g (bndPoint (n := n) (Fin.last n) t y))
      = (Set.Ioi (f y)).indicator (fun t => g (bndPoint (n := n) (Fin.last n) t y)) := by
    funext t
    by_cases h : f y < t
    · have h1 : bndPoint (n := n) (Fin.last n) t y ∈ bndGraphDomain f :=
        (bndGraphDomain_mem_bndPoint t y).mpr h
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show t ∈ Set.Ioi (f y) from h)]
    · have h1 : bndPoint (n := n) (Fin.last n) t y ∉ bndGraphDomain f :=
        fun hh => h ((bndGraphDomain_mem_bndPoint t y).mp hh)
      rw [Set.indicator_of_notMem h1,
        Set.indicator_of_notMem (show t ∉ Set.Ioi (f y) from h)]
  show ∫ t, (bndGraphDomain f).indicator g (bndPoint (n := n) (Fin.last n) t y)
      = ∫ t in Set.Ioi (f y), g (bndPoint (n := n) (Fin.last n) t y)
  rw [hpt]
  exact integral_indicator measurableSet_Ioi

/-! ## §3 切向方向的无边界分部积分 -/

/-- `t ↦ g (insertNth j t z)` 的导数等于 `(Dg) · e_j`。 -/
theorem bndGraph_deriv_insertNth {m : ℕ} {g : bndParam (m + 1) → ℝ} (hg : ContDiff ℝ 1 g)
    (z : bndParam m) (j : Fin (m + 1)) (t : ℝ) :
    deriv (fun s => g (Fin.insertNth (α := fun _ => ℝ) j s z)) t
      = (fderiv ℝ g (Fin.insertNth (α := fun _ => ℝ) j t z)) (Pi.single j 1) := by
  have hline : HasDerivAt (fun s : ℝ => Fin.insertNth (α := fun _ => ℝ) j s z)
      (Pi.single j 1 : Fin (m + 1) → ℝ) t := by
    have h : (fun s : ℝ => Fin.insertNth (α := fun _ => ℝ) j s z)
        = fun s => Fin.insertNth (α := fun _ => ℝ) j 0 z
            + s • (Pi.single j 1 : Fin (m + 1) → ℝ) := by
      funext s
      exact insertNth_eq_base_add_smul (n := m) j s z
    rw [h]
    simpa using ((hasDerivAt_id t).smul_const
      (Pi.single j 1 : Fin (m + 1) → ℝ)).const_add (Fin.insertNth (α := fun _ => ℝ) j 0 z)
  have hf : HasFDerivAt g (fderiv ℝ g (Fin.insertNth (α := fun _ => ℝ) j t z))
      (Fin.insertNth (α := fun _ => ℝ) j t z) :=
    ((hg.differentiable (by simp)).differentiableAt).hasFDerivAt
  exact (hf.comp_hasDerivAt t hline).deriv

/-- **切向方向的无边界分部积分**：紧支撑 `C¹` 函数在 `ℝⁿ` 上的偏导数积分为零。

证明：把 `ℝⁿ` 按第 `j` 个坐标分成 `ℝ × ℝⁿ⁻¹`（`MeasurableEquiv.piFinSuccAbove`），
对每个固定的其余坐标用一元 FTC 沿第 `j` 条直线积分；紧支撑保证端点为 `0`。 -/
theorem bndGraph_integral_fderiv_single_eq_zero {m : ℕ} {g : bndParam (m + 1) → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (j : Fin (m + 1)) :
    ∫ y : bndParam (m + 1), (fderiv ℝ g y) (Pi.single j 1) = 0 := by
  classical
  obtain ⟨r, hr⟩ := Metric.isBounded_iff_subset_closedBall (0 : bndParam (m + 1)) |>.mp
    hc.isBounded
  have hbdd : ∀ x : bndParam (m + 1), x ∈ tsupport g → ‖x‖ ≤ r := by
    intro x hx
    have h1 := hr hx
    rwa [Metric.mem_closedBall, dist_zero_right] at h1
  have hzero : ∀ x : bndParam (m + 1), x ∉ tsupport g → g x = 0 := by
    intro x hx
    by_contra h
    exact hx (subset_closure (Function.mem_support.mpr h))
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j with he
  have hmp : MeasurePreserving e (volume : Measure (bndParam (m + 1)))
      (volume.prod volume) := volume_preserving_piFinSuccAbove _ j
  have hFcont : Continuous fun y : bndParam (m + 1) => (fderiv ℝ g y) (Pi.single j 1) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hFsupp : HasCompactSupport fun y : bndParam (m + 1) => (fderiv ℝ g y) (Pi.single j 1) :=
    (hc.fderiv ℝ).comp_left
      (g := fun L : bndParam (m + 1) →L[ℝ] ℝ => L (Pi.single j 1)) (by simp)
  have hFint : Integrable (fun y : bndParam (m + 1) => (fderiv ℝ g y) (Pi.single j 1)) volume :=
    hFcont.integrable_of_hasCompactSupport hFsupp
  have hstep1 : ∫ y : bndParam (m + 1), (fderiv ℝ g y) (Pi.single j 1)
      = ∫ p : ℝ × bndParam m, (fderiv ℝ g (e.symm p)) (Pi.single j 1) :=
    (hmp.symm.integral_comp (MeasurableEquiv.measurableEmbedding e.symm) _).symm
  rw [hstep1]
  have hInt2 : Integrable (fun p : ℝ × bndParam m =>
      (fderiv ℝ g (e.symm p)) (Pi.single j 1)) (volume.prod volume) :=
    hmp.symm.integrable_comp_of_integrable hFint
  show ∫ p : ℝ × bndParam m, (fderiv ℝ g (e.symm p)) (Pi.single j 1)
      ∂(volume.prod volume) = 0
  rw [integral_prod_symm _ hInt2]
  have hkey : ∀ z : bndParam m, ∫ t : ℝ,
      (fderiv ℝ g (e.symm (t, z))) (Pi.single j 1) = 0 := by
    intro z
    have hsymm : ∀ t : ℝ, e.symm (t, z) = Fin.insertNth (α := fun _ => ℝ) j t z := by
      intro t
      rw [he, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rfl
    have hle : ∀ t : ℝ, |t| ≤ ‖Fin.insertNth (α := fun _ => ℝ) j t z‖ := by
      intro t
      have h1 : |t| = ‖Fin.insertNth (α := fun _ => ℝ) j t z j‖ := by
        rw [Fin.insertNth_apply_same, Real.norm_eq_abs]
      rw [h1]
      exact norm_le_pi_norm (Fin.insertNth (α := fun _ => ℝ) j t z) j
    have h0 : ∀ t : ℝ, r < |t| → g (Fin.insertNth (α := fun _ => ℝ) j t z) = 0 := by
      intro t ht
      refine hzero _ fun hmem => ?_
      have := hbdd _ hmem
      have h2 : |t| ≤ r := le_trans (hle t) this
      linarith
    have hC1phi : ContDiff ℝ 1 (fun t : ℝ => g (Fin.insertNth (α := fun _ => ℝ) j t z)) := by
      have h1 : ContDiff ℝ 1 (fun t : ℝ => Fin.insertNth (α := fun _ => ℝ) j t z) := by
        have heq : (fun t : ℝ => Fin.insertNth (α := fun _ => ℝ) j t z)
            = fun t => Fin.insertNth (α := fun _ => ℝ) j 0 z
                + t • (Pi.single j 1 : Fin (m + 1) → ℝ) := by
          funext t
          exact insertNth_eq_base_add_smul (n := m) j t z
        rw [heq]
        fun_prop
      exact (hg.comp h1).of_le (by simp)
    have hsuppphi : HasCompactSupport (fun t : ℝ => g (Fin.insertNth (α := fun _ => ℝ) j t z)) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) r) fun t ht => by
        refine h0 t ?_
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
        exact not_le.mp ht
    have hderiv0 : ∀ t : ℝ, t ≤ -r - 1 →
        deriv (fun s : ℝ => g (Fin.insertNth (α := fun _ => ℝ) j s z)) t = 0 := by
      intro t ht
      have hmem : Set.Ioo (t - 1) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
      have heq : (fun s : ℝ => g (Fin.insertNth (α := fun _ => ℝ) j s z)) =ᶠ[𝓝 t] 0 := by
        filter_upwards [hmem] with s hs
        refine h0 s ?_
        rw [lt_abs]
        right
        linarith [hs.2]
      rw [Filter.EventuallyEq.deriv_eq heq]
      simp
    have hderiveq : ∫ t : ℝ, deriv (fun s : ℝ => g (Fin.insertNth (α := fun _ => ℝ) j s z)) t
        = ∫ t in Set.Ioi (-r - 1),
            deriv (fun s : ℝ => g (Fin.insertNth (α := fun _ => ℝ) j s z)) t := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      by_cases ht : t ∈ Set.Ioi (-r - 1)
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        exact hderiv0 t (by simpa using ht)
    have hzero_int : ∫ t in Set.Ioi (-r - 1),
        deriv (fun s : ℝ => g (Fin.insertNth (α := fun _ => ℝ) j s z)) t = 0 := by
      rw [HasCompactSupport.integral_Ioi_deriv_eq hC1phi hsuppphi]
      rw [h0 (-r - 1) (by rw [lt_abs]; right; linarith)]
      ring
    rw [show (∫ t : ℝ, (fderiv ℝ g (e.symm (t, z))) (Pi.single j 1))
        = ∫ t : ℝ, deriv (fun s : ℝ => g (Fin.insertNth (α := fun _ => ℝ) j s z)) t from
      integral_congr_ae (ae_of_all _ fun t => by
        show (fderiv ℝ g (e.symm (t, z))) (Pi.single j 1)
          = deriv (fun s : ℝ => g (Fin.insertNth (α := fun _ => ℝ) j s z)) t
        rw [hsymm t, bndGraph_deriv_insertNth hg z j t])]
    rw [hderiveq, hzero_int]
  simp only [hkey, integral_zero]


/-! ## §4 一元平移换元 -/

/-- **一元平移换元**：`∫_{t > c} h t = ∫_{s > 0} h (c + s)`。 -/
theorem bndGraph_integral_Ioi_add (h : ℝ → ℝ) (c : ℝ) :
    ∫ t in Set.Ioi c, h t = ∫ s in Set.Ioi 0, h (c + s) := by
  have hemb : MeasurableEmbedding fun s : ℝ => s + c :=
    (Homeomorph.addRight c).isClosedEmbedding.measurableEmbedding
  have hmp : MeasurePreserving (fun s : ℝ => s + c) volume volume :=
    ⟨hemb.measurable, by rw [map_add_right_eq_self]⟩
  have himg : (fun s : ℝ => s + c) '' Set.Ioi 0 = Set.Ioi c := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      simpa using hs
    · intro ht
      exact ⟨t - c, by simpa using ht, by ring⟩
  rw [← himg, hmp.setIntegral_image_emb hemb h (Set.Ioi 0)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [add_comm])

/-! ## §5 图形参数化的连续性与紧支撑 -/

/-- 线性部分 `bndParam n → traceRn (n+1)`：`y ↦ bndPoint last 0 y`。 -/
noncomputable def bndGraphLin (i : Fin (n + 1)) : bndParam n →ₗ[ℝ] traceRn (n + 1) :=
  (bndPointLinE i).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap

theorem bndGraphLin_apply (i : Fin (n + 1)) (y : bndParam n) :
    bndGraphLin i y = bndPoint i 0 y := by
  rw [bndGraphLin, LinearMap.comp_apply]
  rw [show (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap y = WithLp.toLp 2 y from rfl]
  exact bndPointLinE_toLp i y

theorem bndGraphLin_single (j : Fin n) :
    bndGraphLin (Fin.last n) (Pi.single j 1) = bndAxisDir ((Fin.last n).succAbove j) := by
  rw [bndGraphLin_apply]
  ext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [bndPoint, bndAxisDir, Pi.single_apply]
  · simp [bndPoint, bndAxisDir, Pi.single_apply]

/-- `bndPoint` 作为 `(y, t)` 的函数是连续的。 -/
theorem continuous_bndPoint_uncurry (i : Fin (n + 1)) :
    Continuous fun p : bndParam n × ℝ => bndPoint (n := n) i p.2 p.1 := by
  have h : (fun p : bndParam n × ℝ => bndPoint (n := n) i p.2 p.1)
      = fun p => bndGraphLin i p.1 + p.2 • bndAxisDir i := by
    funext p
    rw [bndPoint_eq_base_add, bndGraphLin_apply]
  rw [h]
  exact ((bndGraphLin i).continuous_of_finiteDimensional.comp continuous_fst).add
    (continuous_snd.smul continuous_const)

/-- **图形参数化** `(y,s) ↦ (y, f y + s)`：把图像沿法向平移出去。 -/
noncomputable def bndGraphParamPoint (f : bndParam n → ℝ) (p : bndParam n × ℝ) :
    traceRn (n + 1) :=
  bndPoint (Fin.last n) (f p.1 + p.2) p.1

theorem continuous_bndGraphParamPoint {f : bndParam n → ℝ} (hf : Continuous f) :
    Continuous (bndGraphParamPoint f) := by
  exact (continuous_bndPoint_uncurry (Fin.last n)).comp
    (continuous_fst.prodMk ((hf.comp continuous_fst).add continuous_snd))

theorem continuous_bndGraphParamPoint_slice {f : bndParam n → ℝ} (hf : Continuous f) (s : ℝ) :
    Continuous fun y : bndParam n => bndPoint (n := n) (Fin.last n) (f y + s) y := by
  have h : (fun y : bndParam n => bndPoint (n := n) (Fin.last n) (f y + s) y)
      = bndGraphParamPoint f ∘ (fun y : bndParam n => (y, s)) := rfl
  rw [h]
  exact (continuous_bndGraphParamPoint hf).comp (continuous_id.prodMk continuous_const)

/-- 切片参数化的 `C¹` 正则性。 -/
theorem contDiff_bndGraphParamPoint_slice {f : bndParam n → ℝ} (hf : ContDiff ℝ 1 f) (s : ℝ) :
    ContDiff ℝ 1 fun y : bndParam n => bndPoint (n := n) (Fin.last n) (f y + s) y := by
  have hEq : (fun y : bndParam n => bndPoint (n := n) (Fin.last n) (f y + s) y)
      = fun y => bndPoint (n := n) (Fin.last n) 0 y + (f y + s) • bndAxisDir (Fin.last n) := by
    funext y
    rw [bndPoint_eq_base_add]
  rw [hEq]
  have h1 : ContDiff ℝ 1 (fun y : bndParam n => bndPoint (n := n) (Fin.last n) 0 y) := by
    have h2a : ContDiff ℝ 1 (fun y : bndParam n =>
        (bndGraphLin (Fin.last n)).toContinuousLinearMap y) :=
      (bndGraphLin (Fin.last n)).toContinuousLinearMap.contDiff
    have hEq2 : (fun y : bndParam n => bndPoint (n := n) (Fin.last n) 0 y)
        = fun y => (bndGraphLin (Fin.last n)).toContinuousLinearMap y := by
      funext y
      simp only [LinearMap.coe_toContinuousLinearMap', bndGraphLin_apply]
    rw [hEq2]
    exact h2a
  have h2b : ContDiff ℝ 1 (fun y : bndParam n => (f y + s) • bndAxisDir (Fin.last n)) :=
    (hf.add contDiff_const).smul contDiff_const
  exact h1.add h2b

/-- **二变量版本的紧支撑**：`(y,s) ↦ φ (bndPoint last (f y + s) y)` 具紧支撑。 -/
theorem bndGraph_hasCompactSupport_param {φ : traceRn (n + 1) → ℝ} (_hφ : Continuous φ)
    (hc : HasCompactSupport φ) {f : bndParam n → ℝ} (hf : Continuous f) :
    HasCompactSupport fun p : bndParam n × ℝ => φ (bndGraphParamPoint f p) := by
  have hinv : Continuous fun x : traceRn (n + 1) =>
      (bndGraphTan x, bndGraphHeight x - f (bndGraphTan x)) :=
    continuous_bndGraphTan.prodMk
      (continuous_bndGraphHeight.sub (hf.comp continuous_bndGraphTan))
  have hsub : Function.support (fun p : bndParam n × ℝ => φ (bndGraphParamPoint f p))
      ⊆ (fun x : traceRn (n + 1) => (bndGraphTan x, bndGraphHeight x - f (bndGraphTan x)))
          '' tsupport φ := by
    intro p hp
    have hpne : φ (bndGraphParamPoint f p) ≠ 0 := hp
    have hmem : bndGraphParamPoint f p ∈ tsupport φ :=
      subset_closure (Function.mem_support.mpr hpne)
    refine ⟨bndGraphParamPoint f p, hmem, ?_⟩
    simp only [bndGraphParamPoint, bndGraphTan_bndPoint, bndGraphHeight_bndPoint]
    ring_nf
  refine IsCompact.of_isClosed_subset (hc.image hinv) isClosed_closure ?_
  calc closure (Function.support fun p : bndParam n × ℝ => φ (bndGraphParamPoint f p))
      ⊆ closure ((fun x : traceRn (n + 1) =>
          (bndGraphTan x, bndGraphHeight x - f (bndGraphTan x))) '' tsupport φ) :=
        closure_mono hsub
    _ = (fun x : traceRn (n + 1) =>
          (bndGraphTan x, bndGraphHeight x - f (bndGraphTan x))) '' tsupport φ :=
        (hc.image hinv).isClosed.closure_eq

/-- **单变量版本的紧支撑**：固定 `s`，`y ↦ φ (bndPoint last (f y + s) y)` 具紧支撑。 -/
theorem bndGraph_hasCompactSupport_slice {φ : traceRn (n + 1) → ℝ} (_hφ : Continuous φ)
    (hc : HasCompactSupport φ) {f : bndParam n → ℝ} (_hf : Continuous f) (s : ℝ) :
    HasCompactSupport fun y : bndParam n => φ (bndPoint (n := n) (Fin.last n) (f y + s) y) := by
  have hsub : Function.support
      (fun y : bndParam n => φ (bndPoint (n := n) (Fin.last n) (f y + s) y))
      ⊆ bndGraphTan '' tsupport φ := by
    intro y hy
    have hmem : bndPoint (n := n) (Fin.last n) (f y + s) y ∈ tsupport φ :=
      subset_closure (Function.mem_support.mpr hy)
    exact ⟨_, hmem, by simp⟩
  refine IsCompact.of_isClosed_subset (hc.image continuous_bndGraphTan) isClosed_closure ?_
  calc closure (Function.support
        fun y : bndParam n => φ (bndPoint (n := n) (Fin.last n) (f y + s) y))
      ⊆ closure (bndGraphTan '' tsupport φ) := closure_mono hsub
    _ = bndGraphTan '' tsupport φ := (hc.image continuous_bndGraphTan).isClosed.closure_eq

/-! ## §6 链式法则 -/

/-- 内层导数 `D(y ↦ (y, f y + s))`：`v ↦ bndPoint last 0 v + ((Df) v) • e_last`。 -/
noncomputable def bndGraphInner (f : bndParam n → ℝ) (y : bndParam n) :
    bndParam n →L[ℝ] traceRn (n + 1) :=
  (bndGraphLin (Fin.last n)).toContinuousLinearMap
    + (fderiv ℝ f y).smulRight (bndAxisDir (Fin.last n))

theorem bndGraphInner_single (f : bndParam n → ℝ) (y : bndParam n) (j : Fin n) :
    bndGraphInner f y (Pi.single j 1)
      = bndAxisDir ((Fin.last n).succAbove j)
        + ((fderiv ℝ f y) (Pi.single j 1)) • bndAxisDir (Fin.last n) := by
  have h1 : (bndGraphLin (Fin.last n)).toContinuousLinearMap (Pi.single j 1)
      = bndAxisDir ((Fin.last n).succAbove j) := bndGraphLin_single j
  rw [bndGraphInner, add_apply, ContinuousLinearMap.smulRight_apply, h1]

theorem hasFDerivAt_bndGraph_paramPoint {f : bndParam n → ℝ} (hf : Differentiable ℝ f)
    (s : ℝ) (y : bndParam n) :
    HasFDerivAt (fun z : bndParam n => bndPoint (n := n) (Fin.last n) (f z + s) z)
      (bndGraphInner f y) y := by
  have hbase : HasFDerivAt (fun y : bndParam n => bndPoint (n := n) (Fin.last n) 0 y)
      (bndGraphLin (Fin.last n)).toContinuousLinearMap y := by
    have h2a := ContinuousLinearMap.hasFDerivAt
      ((bndGraphLin (Fin.last n)).toContinuousLinearMap) (x := y)
    have hEq2 : (fun y : bndParam n => bndPoint (n := n) (Fin.last n) 0 y)
        = fun y => (bndGraphLin (Fin.last n)).toContinuousLinearMap y := by
      funext y
      simp only [LinearMap.coe_toContinuousLinearMap', bndGraphLin_apply]
    rw [hEq2]
    exact h2a
  have hshift : HasFDerivAt (fun y : bndParam n => f y + s) (fderiv ℝ f y) y :=
    (hf.differentiableAt.hasFDerivAt).add_const s
  have hsmul : HasFDerivAt (fun y : bndParam n => (f y + s) • bndAxisDir (Fin.last n))
      ((fderiv ℝ f y).smulRight (bndAxisDir (Fin.last n))) y :=
    hshift.smul_const _
  have hfun : (fun y : bndParam n => bndPoint (n := n) (Fin.last n) (f y + s) y)
      = fun y => bndPoint (n := n) (Fin.last n) 0 y + (f y + s) • bndAxisDir (Fin.last n) := by
    funext y
    exact bndPoint_eq_base_add (Fin.last n) (f y + s) y
  rw [hfun]
  exact hbase.add hsmul

/-- **链式法则**：`y ↦ φ (bndPoint last (f y + s) y)` 沿 `e_j` 方向的导数。 -/
theorem bndGraph_fderiv_param {φ : traceRn (n + 1) → ℝ} {f : bndParam n → ℝ}
    (hφ : Differentiable ℝ φ) (hf : Differentiable ℝ f) (s : ℝ) (y : bndParam n)
    (j : Fin n) :
    (fderiv ℝ (fun z => φ (bndPoint (n := n) (Fin.last n) (f z + s) z)) y) (Pi.single j 1)
      = (fderiv ℝ φ (bndPoint (n := n) (Fin.last n) (f y + s) y))
          (bndAxisDir ((Fin.last n).succAbove j))
        + (fderiv ℝ φ (bndPoint (n := n) (Fin.last n) (f y + s) y))
            (bndAxisDir (Fin.last n)) * (fderiv ℝ f y) (Pi.single j 1) := by
  have houter : HasFDerivAt φ (fderiv ℝ φ (bndPoint (n := n) (Fin.last n) (f y + s) y))
      (bndPoint (n := n) (Fin.last n) (f y + s) y) :=
    hφ.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt
      (fun z : bndParam n => φ (bndPoint (n := n) (Fin.last n) (f z + s) z))
      ((fderiv ℝ φ (bndPoint (n := n) (Fin.last n) (f y + s) y)).comp
        (bndGraphInner f y)) y :=
    houter.comp (x := y)
      (f := fun z : bndParam n => bndPoint (n := n) (Fin.last n) (f z + s) z)
      (hasFDerivAt_bndGraph_paramPoint hf s y)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, bndGraphInner_single, map_add, map_smul,
    smul_eq_mul]
  ring

/-! ## §7 二变量 Fubini 交换 -/

/-- **二变量 Fubini 交换**：`∫_y ∫_{s>0} H (y,s) = ∫_{s>0} ∫_y H (y,s)`。 -/
theorem bndGraph_integral_swap_Ioi {H : bndParam n × ℝ → ℝ}
    (hH : Integrable H (volume.prod volume)) :
    ∫ y : bndParam n, ∫ s in Set.Ioi 0, H (y, s)
      = ∫ s in Set.Ioi 0, ∫ y : bndParam n, H (y, s) := by
  have h1 : ∫ y in (Set.univ : Set (bndParam n)), ∫ s in Set.Ioi 0, H (y, s)
      = ∫ s in Set.Ioi 0, ∫ y in (Set.univ : Set (bndParam n)), H (y, s) := by
    rw [← setIntegral_prod (f := H) (s := Set.univ) (t := Set.Ioi 0) hH.integrableOn]
    rw [← setIntegral_prod_swap (s := Set.univ) (t := Set.Ioi 0) (f := H)]
    exact setIntegral_prod (f := fun p : ℝ × bndParam n => H (p.2, p.1))
      (s := Set.Ioi 0) (t := Set.univ) hH.swap.integrableOn
  simpa only [setIntegral_univ] using h1


/-! ## §8 散度定理的竖直部分 -/

/-- **竖直方向**：`∫_{U_f} ∂_n W = -∫_y W (y, f y)`（沿 `x_n` 的一元 FTC）。 -/
theorem bndGraph_vertical_part {f : bndParam n → ℝ} (hf : ContDiff ℝ 1 f)
    {φ : traceRn (n + 1) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    ∫ x in bndGraphDomain f, (fderiv ℝ φ x) (bndAxisDir (Fin.last n))
      = - ∫ y : bndParam n, φ (bndPoint (n := n) (Fin.last n) (f y) y) := by
  have hcont : Continuous fun x : traceRn (n + 1) =>
      (fderiv ℝ φ x) (bndAxisDir (Fin.last n)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp : HasCompactSupport fun x : traceRn (n + 1) =>
      (fderiv ℝ φ x) (bndAxisDir (Fin.last n)) :=
    (hcφ.fderiv ℝ).comp_left
      (g := fun L : traceRn (n + 1) →L[ℝ] ℝ => L (bndAxisDir (Fin.last n))) (by simp)
  have hint : IntegrableOn (fun x : traceRn (n + 1) =>
      (fderiv ℝ φ x) (bndAxisDir (Fin.last n))) (bndGraphDomain f) volume :=
    (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  rw [bndGraph_integral_domain hf.continuous hint]
  have hpt : ∀ y : bndParam n,
      ∫ t in Set.Ioi (f y), (fderiv ℝ φ (bndPoint (n := n) (Fin.last n) t y))
          (bndAxisDir (Fin.last n))
        = - φ (bndPoint (n := n) (Fin.last n) (f y) y) := by
    intro y
    have hderiv : ∀ t : ℝ, (fderiv ℝ φ (bndPoint (n := n) (Fin.last n) t y))
        (bndAxisDir (Fin.last n)) = deriv (fun s => φ (bndPoint (n := n) (Fin.last n) s y)) t :=
      fun t => (deriv_line (Fin.last n) hφ y t).symm
    simp only [hderiv]
    exact HasCompactSupport.integral_Ioi_deriv_eq (contDiff_line (Fin.last n) hφ y)
      (hasCompactSupport_line (Fin.last n) hcφ y) (f y)
  rw [show (∫ y : bndParam n,
        ∫ t in Set.Ioi (f y), (fderiv ℝ φ (bndPoint (n := n) (Fin.last n) t y))
          (bndAxisDir (Fin.last n)))
      = ∫ y : bndParam n, (- φ (bndPoint (n := n) (Fin.last n) (f y) y)) from
    integral_congr_ae (ae_of_all _ hpt)]
  exact integral_neg _

/-! ## §8 散度定理的切向部分 -/

/-- **切向方向**：`∫_{U_f} ∂_j W = ∫_y W (y, f y) ∂_j f (y)`。

先沿竖直方向平移把积分域变成半空间 `{s > 0}`（Fubini + 一元平移换元），
再把 Fubini 交换为「先对 `s` 后对 `y`」；对每个固定的 `s`，把切向导数
`∂_{y_j} [W (y, f y + s)]` 拆成 `∂_j W + ∂_n W · ∂_j f`，用
`bndGraph_integral_fderiv_single_eq_zero` 消去全导数项，最后用一元 FTC
把 `∂_n W` 沿竖直方向积回边界值。 -/
theorem bndGraph_tangential_part (n : ℕ) {f : bndParam n → ℝ} (hf : ContDiff ℝ 1 f)
    {φ : traceRn (n + 1) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) (j : Fin n) :
    ∫ x in bndGraphDomain f, (fderiv ℝ φ x) (bndAxisDir ((Fin.last n).succAbove j))
      = ∫ y : bndParam n,
          φ (bndPoint (n := n) (Fin.last n) (f y) y) * (fderiv ℝ f y) (Pi.single j 1) := by
  match n, j with
  | 0, j => exact j.elim0
  | m + 1, j =>
    classical
    have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
    have hfd : Differentiable ℝ f := hf.differentiable (by simp)
    -- 两个 `Ψ` 的连续性与紧支撑
    have hΨj_cont : Continuous fun x : traceRn (m + 1 + 1) =>
        (fderiv ℝ φ x) (bndAxisDir ((Fin.last (m + 1)).succAbove j)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hΨj_supp : HasCompactSupport fun x : traceRn (m + 1 + 1) =>
        (fderiv ℝ φ x) (bndAxisDir ((Fin.last (m + 1)).succAbove j)) :=
      (hcφ.fderiv ℝ).comp_left
        (g := fun L : traceRn (m + 1 + 1) →L[ℝ] ℝ =>
          L (bndAxisDir ((Fin.last (m + 1)).succAbove j))) (by simp)
    have hΨn_cont : Continuous fun x : traceRn (m + 1 + 1) =>
        (fderiv ℝ φ x) (bndAxisDir (Fin.last (m + 1))) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hΨn_supp : HasCompactSupport fun x : traceRn (m + 1 + 1) =>
        (fderiv ℝ φ x) (bndAxisDir (Fin.last (m + 1))) :=
      (hcφ.fderiv ℝ).comp_left
        (g := fun L : traceRn (m + 1 + 1) →L[ℝ] ℝ => L (bndAxisDir (Fin.last (m + 1))))
        (by simp)
    -- 两个辅助函数
    set K : bndParam (m + 1) × ℝ → ℝ := fun p =>
      (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f p.1 + p.2) p.1))
        (bndAxisDir ((Fin.last (m + 1)).succAbove j)) with hK
    set L : bndParam (m + 1) × ℝ → ℝ := fun p =>
      (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f p.1 + p.2) p.1))
        (bndAxisDir (Fin.last (m + 1))) * (fderiv ℝ f p.1) (Pi.single j 1) with hL
    have hKcont : Continuous K :=
      hΨj_cont.comp (continuous_bndGraphParamPoint hf.continuous)
    have hKsupp : HasCompactSupport K :=
      bndGraph_hasCompactSupport_param hΨj_cont hΨj_supp hf.continuous
    have hKint : Integrable K (volume.prod volume) :=
      hKcont.integrable_of_hasCompactSupport hKsupp
    have hLcont : Continuous L := by
      have h1 : Continuous fun p : bndParam (m + 1) × ℝ =>
          (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f p.1 + p.2) p.1))
            (bndAxisDir (Fin.last (m + 1))) :=
        hΨn_cont.comp (continuous_bndGraphParamPoint hf.continuous)
      have h2 : Continuous fun p : bndParam (m + 1) × ℝ =>
          (fderiv ℝ f p.1) (Pi.single j 1) :=
        ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).comp continuous_fst
      have h3 : Continuous
          ((fun p : bndParam (m + 1) × ℝ =>
            (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f p.1 + p.2) p.1))
              (bndAxisDir (Fin.last (m + 1)))) *
            fun p => (fderiv ℝ f p.1) (Pi.single j 1)) := h1.mul h2
      have hEq3 : ((fun p : bndParam (m + 1) × ℝ =>
            (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f p.1 + p.2) p.1))
              (bndAxisDir (Fin.last (m + 1)))) *
            fun p => (fderiv ℝ f p.1) (Pi.single j 1))
          = fun p => (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f p.1 + p.2) p.1))
              (bndAxisDir (Fin.last (m + 1))) * (fderiv ℝ f p.1) (Pi.single j 1) := by
        funext p
        rfl
      rw [hEq3] at h3
      simpa only [hL] using h3
    have hLsupp : HasCompactSupport L := by
      have h1 : HasCompactSupport fun p : bndParam (m + 1) × ℝ =>
          (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f p.1 + p.2) p.1))
            (bndAxisDir (Fin.last (m + 1))) :=
        bndGraph_hasCompactSupport_param hΨn_cont hΨn_supp hf.continuous
      set B : bndParam (m + 1) × ℝ → ℝ := fun p => (fderiv ℝ f p.1) (Pi.single j 1)
        with hB
      have h3 : HasCompactSupport ((fun p : bndParam (m + 1) × ℝ =>
          (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f p.1 + p.2) p.1))
            (bndAxisDir (Fin.last (m + 1)))) * B) := h1.mul_right
      have hEq3 : ((fun p : bndParam (m + 1) × ℝ =>
          (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f p.1 + p.2) p.1))
            (bndAxisDir (Fin.last (m + 1)))) * B)
          = fun p => (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f p.1 + p.2) p.1))
              (bndAxisDir (Fin.last (m + 1))) * B p := by
        funext p
        rfl
      rw [hEq3] at h3
      simpa only [hL, hB] using h3
    have hLint : Integrable L (volume.prod volume) :=
      hLcont.integrable_of_hasCompactSupport hLsupp
    -- 固定 `s` 的可积性
    have hKs : ∀ s : ℝ, Integrable (fun y : bndParam (m + 1) => K (y, s)) volume := by
      intro s
      have hc : HasCompactSupport (fun y : bndParam (m + 1) => K (y, s)) := by
        have h0 := bndGraph_hasCompactSupport_slice hΨj_cont hΨj_supp hf.continuous s
        simpa only [hK] using h0
      exact (hKcont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hc
    have hLs : ∀ s : ℝ, Integrable (fun y : bndParam (m + 1) => L (y, s)) volume := by
      intro s
      have hc : HasCompactSupport (fun y : bndParam (m + 1) => L (y, s)) := by
        have h0 := bndGraph_hasCompactSupport_slice hΨn_cont hΨn_supp hf.continuous s
        have h1 := h0.mul_right (f' := fun y : bndParam (m + 1) => (fderiv ℝ f y) (Pi.single j 1))
        have hEq1 : ((fun y : bndParam (m + 1) =>
            (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y + s) y))
              (bndAxisDir (Fin.last (m + 1)))) *
            fun y => (fderiv ℝ f y) (Pi.single j 1))
            = fun y => (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y + s) y))
              (bndAxisDir (Fin.last (m + 1))) * (fderiv ℝ f y) (Pi.single j 1) := by
          funext y
          rfl
        rw [hEq1] at h1
        simpa only [hL] using h1
      exact (hLcont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hc
    -- 逐 `s` 的无边界分部积分
    have step4 : ∀ s : ℝ, ∫ y : bndParam (m + 1), K (y, s)
        = - ∫ y : bndParam (m + 1), L (y, s) := by
      intro s
      have hC1 : ContDiff ℝ 1 (fun y : bndParam (m + 1) =>
          φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y + s) y)) :=
        hφ.comp (contDiff_bndGraphParamPoint_slice hf s)
      have hcs : HasCompactSupport (fun y : bndParam (m + 1) =>
          φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y + s) y)) :=
        bndGraph_hasCompactSupport_slice hφ.continuous hcφ hf.continuous s
      have hzero := bndGraph_integral_fderiv_single_eq_zero hC1 hcs j
      have hsplit : ∫ y : bndParam (m + 1),
          (fderiv ℝ (fun z => φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f z + s) z)) y)
            (Pi.single j 1)
          = ∫ y : bndParam (m + 1), (K (y, s) + L (y, s)) :=
        integral_congr_ae (ae_of_all _ fun y => bndGraph_fderiv_param hφd hfd s y j)
      rw [hsplit, integral_add (hKs s) (hLs s)] at hzero
      linarith
    -- 组装
    have step1 : ∫ x in bndGraphDomain f, (fderiv ℝ φ x) (bndAxisDir ((Fin.last (m + 1)).succAbove j))
        = ∫ y : bndParam (m + 1), ∫ t in Set.Ioi (f y),
            (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) t y))
              (bndAxisDir ((Fin.last (m + 1)).succAbove j)) :=
      bndGraph_integral_domain hf.continuous
        (hΨj_cont.integrable_of_hasCompactSupport hΨj_supp).integrableOn
    have step2 : ∫ y : bndParam (m + 1), ∫ t in Set.Ioi (f y),
            (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) t y))
              (bndAxisDir ((Fin.last (m + 1)).succAbove j))
        = ∫ y : bndParam (m + 1), ∫ s in Set.Ioi 0, K (y, s) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have h := bndGraph_integral_Ioi_add (fun t =>
        (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) t y))
          (bndAxisDir ((Fin.last (m + 1)).succAbove j))) (f y)
      simpa only [hK] using h
    have step3 : ∫ y : bndParam (m + 1), ∫ s in Set.Ioi 0, K (y, s)
        = ∫ s in Set.Ioi 0, ∫ y : bndParam (m + 1), K (y, s) :=
      bndGraph_integral_swap_Ioi hKint
    have step5 : ∫ s in Set.Ioi 0, ∫ y : bndParam (m + 1), K (y, s)
        = - ∫ s in Set.Ioi 0, ∫ y : bndParam (m + 1), L (y, s) := by
      rw [show (∫ s in Set.Ioi 0, ∫ y : bndParam (m + 1), K (y, s))
          = ∫ s in Set.Ioi 0, (- ∫ y : bndParam (m + 1), L (y, s)) from
        integral_congr_ae (ae_of_all _ step4)]
      exact integral_neg _
    have step6 : ∫ s in Set.Ioi 0, ∫ y : bndParam (m + 1), L (y, s)
        = ∫ y : bndParam (m + 1), ∫ s in Set.Ioi 0, L (y, s) :=
      (bndGraph_integral_swap_Ioi hLint).symm
    have step7 : ∀ y : bndParam (m + 1), ∫ s in Set.Ioi 0, L (y, s)
        = (fderiv ℝ f y) (Pi.single j 1) *
            (- φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y) y)) := by
      intro y
      have h1 : (∫ s in Set.Ioi 0, L (y, s))
          = ∫ s in Set.Ioi 0, (fderiv ℝ f y) (Pi.single j 1) *
              (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y + s) y))
                (bndAxisDir (Fin.last (m + 1))) :=
        integral_congr_ae (ae_of_all _ fun s => by simp only [hL]; ring)
      rw [h1, integral_const_mul]
      have h2 : (∫ s in Set.Ioi 0,
            (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y + s) y))
              (bndAxisDir (Fin.last (m + 1))))
          = - φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y) y) := by
        have hderiv : ∀ s : ℝ,
            (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y + s) y))
              (bndAxisDir (Fin.last (m + 1)))
              = deriv (fun u => φ (bndPoint (n := m + 1) (Fin.last (m + 1)) u y)) (f y + s) :=
          fun s => (deriv_line (Fin.last (m + 1)) hφ y (f y + s)).symm
        rw [show (∫ s in Set.Ioi 0,
              (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y + s) y))
                (bndAxisDir (Fin.last (m + 1))))
            = ∫ s in Set.Ioi 0,
                deriv (fun u => φ (bndPoint (n := m + 1) (Fin.last (m + 1)) u y)) (f y + s) from
          integral_congr_ae (ae_of_all _ hderiv)]
        rw [← bndGraph_integral_Ioi_add
          (fun t => deriv (fun u => φ (bndPoint (n := m + 1) (Fin.last (m + 1)) u y)) t) (f y)]
        exact HasCompactSupport.integral_Ioi_deriv_eq (contDiff_line (Fin.last (m + 1)) hφ y)
          (hasCompactSupport_line (Fin.last (m + 1)) hcφ y) (f y)
      rw [h2]
    have step8 : ∫ y : bndParam (m + 1), ∫ s in Set.Ioi 0, L (y, s)
        = - ∫ y : bndParam (m + 1),
            φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y) y) *
              (fderiv ℝ f y) (Pi.single j 1) := by
      rw [show (∫ y : bndParam (m + 1), ∫ s in Set.Ioi 0, L (y, s))
          = ∫ y : bndParam (m + 1), (fderiv ℝ f y) (Pi.single j 1) *
              (- φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y) y)) from
        integral_congr_ae (ae_of_all _ step7)]
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      ring
    calc ∫ x in bndGraphDomain f,
          (fderiv ℝ φ x) (bndAxisDir ((Fin.last (m + 1)).succAbove j))
        = ∫ y : bndParam (m + 1), ∫ t in Set.Ioi (f y),
            (fderiv ℝ φ (bndPoint (n := m + 1) (Fin.last (m + 1)) t y))
              (bndAxisDir ((Fin.last (m + 1)).succAbove j)) := step1
      _ = ∫ y : bndParam (m + 1), ∫ s in Set.Ioi 0, K (y, s) := step2
      _ = ∫ s in Set.Ioi 0, ∫ y : bndParam (m + 1), K (y, s) := step3
      _ = - ∫ s in Set.Ioi 0, ∫ y : bndParam (m + 1), L (y, s) := step5
      _ = -(∫ y : bndParam (m + 1), ∫ s in Set.Ioi 0, L (y, s)) := by rw [step6]
      _ = -(- ∫ y : bndParam (m + 1),
            φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y) y) *
              (fderiv ℝ f y) (Pi.single j 1)) := by rw [step8]
      _ = ∫ y : bndParam (m + 1),
            φ (bndPoint (n := m + 1) (Fin.last (m + 1)) (f y) y) *
              (fderiv ℝ f y) (Pi.single j 1) := neg_neg _


/-! ## §9 主定理：图形区域上的 Gauss–Green 公式 -/

/-- 向量场的**散度**（坐标形式）：`div V x = ∑_k ∂_k V_k (x)`。 -/
noncomputable def bndGraphDivergence (V : traceRn (n + 1) → traceRn (n + 1))
    (x : traceRn (n + 1)) : ℝ :=
  ∑ k : Fin (n + 1), (fderiv ℝ (fun z => V z k) x) (bndAxisDir k)

/-- 边界上的**未归一化外法向** `(∇f, -1)`（指向区域 `{f < x_n}` 的外部）。

其长度为 `√(1+‖∇f‖²)`，即面积公式中的 Jacobi 因子；单位外法向为
`ν = (∇f, -1)/√(1+‖∇f‖²)`。 -/
noncomputable def bndGraphNormalVec (f : bndParam n → ℝ) (y : bndParam n) : traceRn (n + 1) :=
  bndGraphLin (Fin.last n) (fun j => (fderiv ℝ f y) (Pi.single j 1)) - bndAxisDir (Fin.last n)

/-- 图形边界的参数化 `y ↦ (y, f y)` 连续。 -/
theorem continuous_bndGraph_edge {f : bndParam n → ℝ} (hf : Continuous f) :
    Continuous fun y : bndParam n => bndPoint (n := n) (Fin.last n) (f y) y := by
  simpa only [add_zero] using continuous_bndGraphParamPoint_slice (n := n) hf 0

set_option maxHeartbeats 2000000 in
/-- **图形区域上的散度定理（Gauss–Green 公式，分量形式）**

设 `f : ℝⁿ → ℝ` 是 `C¹` 函数，`U_f = {x : f (x₀,…,xₙ₋₁) < xₙ}` 是它的上图，
`V : ℝⁿ⁺¹ → ℝⁿ⁺¹` 是 `C¹` 向量场且具紧支撑。则

$$\sum_{j<n}\int_{U_f}\partial_j V_j
  + \int_{U_f}\partial_n V_n
  = \int_{\mathbb{R}^n}\Big(\sum_{j<n} V_j(y, f y)\,\partial_j f(y) - V_n(y, f y)\Big)\,dy .$$

左端就是 `∫_{U_f} div V`（散度按坐标分解后逐项积分，见 `bndGraphDivergence`），
右端是 `∫_{∂U_f} V · (∇f, -1) dσ`，其中 `σ = √(1+‖∇f‖²) dy` 是面积公式给出的
曲面测度，`(∇f, -1)` 是指向 `U_f` 外部的法向（见 `bndGraphNormalVec`）。

证明：`div V` 按坐标分解为竖直分量 `∂_n V_n` 与切向分量 `∂_j V_j`。
竖直分量用 `bndGraph_vertical_part`（沿 `x_n` 的一元 FTC），切向分量用
`bndGraph_tangential_part`（竖直平移 + Fubini 交换 + 无边界分部积分 + 一元 FTC）。 -/
theorem bndGraph_divergence {f : bndParam n → ℝ} (hf : ContDiff ℝ 1 f)
    {V : traceRn (n + 1) → traceRn (n + 1)} (hV : ContDiff ℝ 1 V)
    (hcV : HasCompactSupport V) :
    (∑ j : Fin n, ∫ x in bndGraphDomain f,
        (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
          (bndAxisDir ((Fin.last n).succAbove j)))
      + ∫ x in bndGraphDomain f, (fderiv ℝ (fun z => V z (Fin.last n)) x)
          (bndAxisDir (Fin.last n))
      = ∫ y : bndParam n,
          ((∑ j : Fin n, V (bndPoint (n := n) (Fin.last n) (f y) y) ((Fin.last n).succAbove j)
              * (fderiv ℝ f y) (Pi.single j 1))
            - V (bndPoint (n := n) (Fin.last n) (f y) y) (Fin.last n)) := by
  classical
  -- 各分量的 `C¹` 与紧支撑
  have hVk : ∀ k : Fin (n + 1), ContDiff ℝ 1 fun z => V z k := fun k =>
    (contDiff_piLp_apply (p := 2) (i := k)).comp hV
  have hCk : ∀ k : Fin (n + 1), HasCompactSupport fun z => V z k := fun k =>
    hcV.comp_left (g := fun v : traceRn (n + 1) => v k) (by simp)
  -- 两个逐项公式
  have htang : ∀ j : Fin n,
      ∫ x in bndGraphDomain f, (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
          (bndAxisDir ((Fin.last n).succAbove j))
        = ∫ y : bndParam n,
            V (bndPoint (n := n) (Fin.last n) (f y) y) ((Fin.last n).succAbove j)
              * (fderiv ℝ f y) (Pi.single j 1) :=
    fun j => bndGraph_tangential_part n hf (hVk _) (hCk _) j
  have hvert : ∫ x in bndGraphDomain f, (fderiv ℝ (fun z => V z (Fin.last n)) x)
        (bndAxisDir (Fin.last n))
      = - ∫ y : bndParam n, V (bndPoint (n := n) (Fin.last n) (f y) y) (Fin.last n) :=
    bndGraph_vertical_part hf (hVk _) (hCk _)
  -- 右端被积函数
  set A : Fin n → bndParam n → ℝ := fun j y =>
    V (bndPoint (n := n) (Fin.last n) (f y) y) ((Fin.last n).succAbove j)
      * (fderiv ℝ f y) (Pi.single j 1) with hA
  set B : bndParam n → ℝ := fun y =>
    V (bndPoint (n := n) (Fin.last n) (f y) y) (Fin.last n) with hB
  have hAcont : ∀ j : Fin n, Continuous (A j) := by
    intro j
    have h1 : Continuous fun y : bndParam n =>
        V (bndPoint (n := n) (Fin.last n) (f y) y) ((Fin.last n).succAbove j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) ((Fin.last n).succAbove j)).comp
        (hV.continuous.comp (continuous_bndGraph_edge hf.continuous))
    have h2 : Continuous fun y : bndParam n => (fderiv ℝ f y) (Pi.single j 1) :=
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have h3 : Continuous ((fun y : bndParam n =>
        V (bndPoint (n := n) (Fin.last n) (f y) y) ((Fin.last n).succAbove j)) *
        fun y => (fderiv ℝ f y) (Pi.single j 1)) := h1.mul h2
    have hEq3 : ((fun y : bndParam n =>
        V (bndPoint (n := n) (Fin.last n) (f y) y) ((Fin.last n).succAbove j)) *
        fun y => (fderiv ℝ f y) (Pi.single j 1)) = A j := by
      funext y
      simp only [hA, Pi.mul_apply]
    rw [hEq3] at h3
    exact h3
  have hAsupp : ∀ j : Fin n, HasCompactSupport (A j) := by
    intro j
    have hcontVk : Continuous fun x : traceRn (n + 1) => V x ((Fin.last n).succAbove j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) ((Fin.last n).succAbove j)).comp
        hV.continuous
    have h0 : HasCompactSupport fun y : bndParam n =>
        V (bndPoint (n := n) (Fin.last n) (f y) y) ((Fin.last n).succAbove j) := by
      have h4 := bndGraph_hasCompactSupport_slice
        (φ := fun x : traceRn (n + 1) => V x ((Fin.last n).succAbove j))
        hcontVk (hCk ((Fin.last n).succAbove j)) hf.continuous 0
      simpa only [add_zero] using h4
    have h5 : HasCompactSupport ((fun y : bndParam n =>
        V (bndPoint (n := n) (Fin.last n) (f y) y) ((Fin.last n).succAbove j)) *
        fun y => (fderiv ℝ f y) (Pi.single j 1)) := h0.mul_right
    have hEq5 : ((fun y : bndParam n =>
        V (bndPoint (n := n) (Fin.last n) (f y) y) ((Fin.last n).succAbove j)) *
        fun y => (fderiv ℝ f y) (Pi.single j 1)) = A j := by
      funext y
      simp only [hA, Pi.mul_apply]
    rw [hEq5] at h5
    exact h5
  have hBcont : Continuous B := by
    have h1 : Continuous fun y : bndParam n =>
        V (bndPoint (n := n) (Fin.last n) (f y) y) (Fin.last n) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).comp
        (hV.continuous.comp (continuous_bndGraph_edge hf.continuous))
    simpa only [hB] using h1
  have hBsupp : HasCompactSupport B := by
    have hcontVk : Continuous fun x : traceRn (n + 1) => V x (Fin.last n) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).comp hV.continuous
    have h0 : HasCompactSupport fun y : bndParam n =>
        V (bndPoint (n := n) (Fin.last n) (f y) y) (Fin.last n) := by
      have h4 := bndGraph_hasCompactSupport_slice
        (φ := fun x : traceRn (n + 1) => V x (Fin.last n))
        hcontVk (hCk (Fin.last n)) hf.continuous 0
      simpa only [add_zero] using h4
    simpa only [hB] using h0
  have hAint : ∀ j : Fin n, Integrable (A j) volume := fun j =>
    (hAcont j).integrable_of_hasCompactSupport (hAsupp j)
  have hBint : Integrable B volume := hBcont.integrable_of_hasCompactSupport hBsupp
  have hSint : Integrable (fun y : bndParam n => ∑ j : Fin n, A j y) volume :=
    integrable_finsetSum _ (fun j _ => hAint j)
  calc (∑ j : Fin n, ∫ x in bndGraphDomain f,
          (fderiv ℝ (fun z => V z ((Fin.last n).succAbove j)) x)
            (bndAxisDir ((Fin.last n).succAbove j)))
        + ∫ x in bndGraphDomain f, (fderiv ℝ (fun z => V z (Fin.last n)) x)
            (bndAxisDir (Fin.last n))
      = (∑ j : Fin n, ∫ y : bndParam n, A j y) + (- ∫ y : bndParam n, B y) := by
        rw [hvert, Finset.sum_congr rfl (fun j _ => htang j)]
    _ = (∫ y : bndParam n, ∑ j : Fin n, A j y) + (- ∫ y : bndParam n, B y) := by
        rw [(integral_finsetSum Finset.univ (fun j _ => hAint j)).symm]
    _ = ∫ y : bndParam n, ((∑ j : Fin n, A j y) - B y) := by
        show (∫ y : bndParam n, ∑ j : Fin n, A j y) - ∫ y : bndParam n, B y
            = ∫ y : bndParam n, ((∑ j : Fin n, A j y) - B y)
        rw [integral_sub hSint hBint]

/-! ## 声明汇总（✓ = 已证明）

**§1–§2 图形区域与上图 Fubini**

| 声明 | 内容 | 状态 |
|---|---|---|
| `bndGraphTan` / `bndGraphHeight` / `bndGraphDomain` / `bndGraphCyl` | 图形区域的坐标与集合 | ✓ |
| `bndGraphDomain_mem_bndPoint` | `(y,t) ∈ U_f ↔ f y < t` | ✓ |
| `bndGraph_integral_domain` | **上图 Fubini** `∫_{U_f} g = ∫_y ∫_{t>fy} g` | ✓ |

**§3 切向无边界分部积分**

| 声明 | 内容 | 状态 |
|---|---|---|
| `bndGraph_deriv_insertNth` | `d/dt g(y,·) = (Dg)·e_j` | ✓ |
| `bndGraph_integral_fderiv_single_eq_zero` | **`∫_{ℝⁿ} ∂_j g = 0`**（`g` 紧支撑 `C¹`） | ✓ |

**§4–§7 换元、参数化、链式法则**

| 声明 | 内容 | 状态 |
|---|---|---|
| `bndGraph_integral_Ioi_add` | `∫_{t>c} h = ∫_{s>0} h(c+s)` | ✓ |
| `bndGraphLin` / `bndGraphLin_single` | `y ↦ (y,0)` 线性、`e_j ↦ e_{j}` | ✓ |
| `bndGraphParamPoint` / `continuous_bndGraphParamPoint` | 图形参数化 `(y,s) ↦ (y, f y+s)` | ✓ |
| `bndGraph_hasCompactSupport_param` / `_slice` | 参数化的紧支撑 | ✓ |
| `contDiff_bndGraphParamPoint_slice` | 切片参数化的 `C¹` 正则性 | ✓ |
| `bndGraphInner` / `bndGraphInner_single` | 内层导数 | ✓ |
| `bndGraph_fderiv_param` | **链式法则**（切向导数的分解） | ✓ |
| `bndGraph_integral_swap_Ioi` | 二变量 Fubini 交换 | ✓ |

**§8 散度定理的两个分量**

| 声明 | 内容 | 状态 |
|---|---|---|
| `bndGraph_vertical_part` | **`∫_{U_f} ∂_n W = -∫_y W(y, f y)`** | ✓ |
| `bndGraph_tangential_part` | **`∫_{U_f} ∂_j W = ∫_y W(y, f y) ∂_j f`** | ✓ |

**§9 主定理**

| 声明 | 内容 | 状态 |
|---|---|---|
| `bndGraphDivergence` | `div V = ∑_k ∂_k V_k` | ✓ |
| `bndGraphNormalVec` | 外法向 `(∇f, -1)`（长度 `√(1+‖∇f‖²)`） | ✓ |
| `bndGraph_divergence` | **图形区域 Gauss–Green 公式** | ✓ |

## 尚未建成：图形面积公式（精确陈述与阻塞）

本文件**没有**证明图形面积公式

$$\mathcal{H}^n(\text{graph } f \cap (A\times\mathbb{R}))
  = \int_A \sqrt{1+\|\nabla f\|^2},\qquad A \subseteq \mathbb{R}^n .$$

它所需的**唯一**缺失部件是 Mathlib v4.36 没有的
「`C¹`（或 Lipschitz）映射下的 Hausdorff 测度面积/余面积公式」：

* `MeasureTheory.Measure.hausdorffMeasure` 在 Mathlib 中只有相似变换、线性等距与
  **线性映射**（`LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume`）下的像公式；
* 一般 `C¹` 映射的 Lebesgue 换元公式**有**（`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`，
  `Mathlib/MeasureTheory/Function/Jacobian.lean`），但它是 `ℝⁿ → ℝⁿ` 的同维换元，
  不能给出 `ℝⁿ → ℝⁿ⁺¹` 图像的 `n` 维 Hausdorff 测度；
* 用「竖直柱体 `{|x_n - f(x')| < ε}` 的 Lebesgue 测度除以 `2ε` 再取极限」**不能**
  得到面积：对剪切 `(y,s) ↦ (y, f y + s)`（Jacobi 行列式为 `1`）直接算得
  `vol = 2ε·|A|`，极限恒等于 `|A|`，与 `√(1+‖∇f‖²)` 无关；要得到面积必须用
  **法向**加厚，而这正是余面积公式本身。

因此本文件的 Gauss–Green 公式的右端写成**参数域**上的积分
`∫_y (∑_j V_j(y,fy) ∂_j f - V_n(y,fy)) dy`（即 `∫_{∂U_f} V·(∇f,-1) dy`），
它不需要面积公式；把它改写成 `∫_{∂U_f} V·ν dσ`（`σ = √(1+‖∇f‖²)dy`）
只差上述面积公式这一条。
-/

end LeanProject.PDE
