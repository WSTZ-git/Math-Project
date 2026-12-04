import MathNote.PDE.Tools.Mollifier
import MathNote.PDE.Tools.LpTools
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.WeakDeriv.WeakDerivOn
import MathNote.PDE.Holder.Holder

/-!
# 梯度几乎处处为零 ⟹ 局部常数

对应 LaTeX：`Chapter-05/section-02.tex`，`\label{proposition:ch05--examoi-11}`：

> 设 `U ⊆ ℝⁿ` 为非空连通开集，`1 ≤ p ≤ ∞`，`u ∈ W^{1,p}(U)` 且 `Du = 0` a.e. 于 `U`。
> 则存在常数 `c` 使 `u = c` a.e. 于 `U`。

## 表示选择

笔记中的 `W^{1,p}(U)` 与 `Du` 指**开集上的局部弱导数**，因此本文件的主定理
`ae_eq_const_of_extHasWeakDerivOn_eq_zero` 以 `WeakDerivOn.extHasWeakDerivOn`
（`∫_U u ∂ᵢφ = -∫_U gᵢ φ`，`φ` 的支撑含于 `U`）作为假设，
而不是全空间弱导数 `HasWeakDeriv`：后者要求 `u` 在 `U` 外也局部可积，
无法表达「在 `U` 上 `Du = 0`」。

## 证明路线（照抄笔记）

1. **球上的局部常数性**（`exists_ae_eq_const_on_ball`）：取球 `B = B(a,r)` 使
   `closure B ⊆ U`，再取 `R > r` 与切断 `θ`（`θ ≡ 1` 于 `B(a,R)`、`tsupport θ ⊆ U`）。
   `w = θ·u` 在全空间有弱导数 `∂ᵢw = θ·gᵢ + (∂ᵢθ)·u`，它在 `B(a,R)` 上 a.e. 为 `0`。
   于是对磨光 `w^ε = η_ε * w`，`∂ᵢ w^ε = η_ε * (∂ᵢw)` 在 `B` 附近为零，
   故 `w^ε` 在凸球 `B` 上为常数；再令 `ε → 0⁺` 用磨光的 a.e. 收敛
   （`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`）得
   `w`（从而 `u`）在 `B` 上 a.e. 常数。
2. **连通性传播**（`exists_local_ae_eq_const`）：令 `S` 为「局部常数值等于参考值 `c`」
   的点集。由第 1 步，`S` 在 `U` 中既开又闭且非空；`U` 预连通故 `S = U`。
3. **可数覆盖去零测集**（`volume_inter_eq_zero_of_forall_exists_open_null`）：
   每点都有「坏集零测」的开邻域，用第二可数性取可数子覆盖，可数个零测集之并仍零测。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 磨光的三块砖 -/

/-- 磨光核就是 `ContDiffBump.normed`（两者都等于 `η / ∫η`）。 -/
theorem molKernel_eq_normed (ε : ℝ) (hε : 0 < ε) :
    molKernel (n := n) ε hε = (molBump (n := n) ε hε).normed volume := by
  funext x
  rw [molKernel, ContDiffBump.normed_def, molNorm, div_eq_mul_inv, mul_comm]

/-- 磨光 `mollify` 就是与 `ContDiffBump.normed` 形式的磨光核的卷积。 -/
theorem mollify_eq_normed_convolution (ε : ℝ) (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    mollify (n := n) ε hε u
      = (molBump (n := n) ε hε).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
  rw [mollify_eq_convolution, molKernel_eq_normed]

/-- **磨光列在 `ε → 0⁺` 时 `a.e.` 点态收敛**（取序列 `ε_k = 1/(k+1)`）。

由 Mathlib 的 `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`
（`rOut ≤ 2 · rIn` 对 `molBump` 显然成立）与 `mollify_eq_normed_convolution` 得到。 -/
theorem ae_tendsto_mollify (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (hw : LocallyIntegrable w volume) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun k : ℕ => mollify (n := n) (1 / ((k : ℝ) + 1))
        (by positivity) w x) atTop (𝓝 (w x)) := by
  have hrOut : Tendsto (fun k : ℕ => (molBump (n := n) (1 / ((k : ℝ) + 1)) (by positivity)).rOut)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
      Tendsto.const_mul 2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [molBump_rOut] using h1
  have hratio : ∀ᶠ k : ℕ in atTop,
      (molBump (n := n) (1 / ((k : ℝ) + 1)) (by positivity)).rOut
        ≤ 2 * (molBump (n := n) (1 / ((k : ℝ) + 1)) (by positivity)).rIn := by
    filter_upwards with k
    rw [molBump_rOut, molBump_rIn]
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ := fun k : ℕ => molBump (n := n) (1 / ((k : ℝ) + 1)) (by positivity))
    (l := atTop) (K := 2) hrOut hratio hw
  filter_upwards [h] with x hx
  refine hx.congr' ?_
  filter_upwards with k
  exact congrFun (mollify_eq_normed_convolution _ _ w).symm x

/-- **`a.e.` 为零的函数在球的 `2ε` 邻域内的磨光为零**。

这是笔记 Step 1 中 `Dᵢu_ε = 0` 的关键：磨光只「看见」`B(x,2ε)` 内的值。 -/
theorem mollify_eq_zero_of_ae_eq_zero_on_ball {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    (hg : g =ᵐ[volume.restrict U] 0)
    {x : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball x (2 * ε) ⊆ U) :
    mollify (n := n) ε hε g x = 0 := by
  simp only [mollify]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(MeasureTheory.ae_restrict_iff' hU).mp hg] with y hy
  simp only [Pi.zero_apply] at hy
  by_cases h : y ∈ Metric.ball x (2 * ε)
  · rw [hy (hball h), mul_zero, Pi.zero_apply]
  · rw [Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at h
    rw [molKernel_eq_zero_of_le_dist ε hε h, zero_mul, Pi.zero_apply]

/-! ## 2. 可数覆盖引理：局部零测 ⟹ 全局零测 -/

/-- **若坏集 `N` 在 `U` 的每点都有一个「交为零测」的开邻域，则 `N ∩ U` 零测。**

证明：把「开邻域」看成 `x ↦ V x`，用第二可数空间的
`countable_cover_nhdsWithin` 取可数子覆盖 `t ⊆ U`，则
`N ∩ U ⊆ ⋃_{x∈t} (N ∩ V x)` 是可数个零测集之并。 -/
theorem volume_inter_eq_zero_of_forall_exists_open_null {N U : Set (EuclideanSpace ℝ (Fin n))}
    (h : ∀ x ∈ U, ∃ V : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen V ∧ x ∈ V ∧ volume (N ∩ V) = 0) :
    volume (N ∩ U) = 0 := by
  classical
  -- 每点选一个开邻域 `F x`（`x ∉ U` 时取 `univ`），使 `N ∩ F x` 零测
  have h' : ∀ x : EuclideanSpace ℝ (Fin n), ∃ V : Set (EuclideanSpace ℝ (Fin n)),
      x ∈ U → IsOpen V ∧ x ∈ V ∧ volume (N ∩ V) = 0 := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨V, h1, h2, h3⟩ := h x hx
      exact ⟨V, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨Set.univ, fun hx' => absurd hx' hx⟩
  choose F hF using h'
  -- 第二可数性：取可数子覆盖 `t ⊆ U`
  obtain ⟨t, htU, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := U) (f := F)
    (fun x hx => mem_nhdsWithin_of_mem_nhds ((hF x hx).1.mem_nhds (hF x hx).2.1))
  have hsub : N ∩ U ⊆ ⋃ x ∈ t, N ∩ F x := by
    rintro y ⟨hyN, hyU⟩
    obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.mp (hcov hyU)
    exact Set.mem_iUnion₂.mpr ⟨x, hxt, hyN, hxy⟩
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff htc]
  intro x hx
  exact (hF x (htU hx)).2.2

/-! ## 3. 球上的局部常数性（笔记 Step 1） -/

/-- 在闭球 `closedBall a ρ`（含于 `U`）外取切断 `θ`：`θ ≡ 1` 于 `closedBall a ρ`，
`tsupport θ ⊆ U`。用 `ContDiffBump`（`rIn = ρ`、`rOut = r`）直接给出。 -/
theorem exists_cutoff_closedBall {U : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n)} {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hball : Metric.closedBall a r ⊆ U) :
    ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) θ ∧
      (∀ x ∈ Metric.closedBall a ρ, θ x = 1) ∧ tsupport θ ⊆ U := by
  let B : ContDiffBump a := ContDiffBump.mk ρ r hρ hρr
  have hBrIn : B.rIn = ρ := rfl
  have hBrOut : B.rOut = r := rfl
  refine ⟨(B : EuclideanSpace ℝ (Fin n) → ℝ), B.contDiff (n := ⊤), ?_, ?_⟩
  · intro x hx
    exact B.one_of_mem_closedBall (by rwa [hBrIn])
  · rw [B.tsupport_eq, hBrOut]
    exact hball

/-- **球上的局部常数性**（笔记 Step 1）。

设 `u` 在开集 `U` 上局部可积，沿各坐标方向的局部弱导数 `gᵢ` 都在 `L^p(U)` 中且
`gᵢ = 0` a.e. 于 `U`；设 `closedBall a r ⊆ U`、`0 < r' < r`。
则 `u` 在 `ball a r'` 上几乎处处为常数。

证明照抄笔记：取 `ρ ∈ (r', r)` 与切断 `θ`（`θ ≡ 1` 于 `closedBall a ρ`、
`tsupport θ ⊆ U`），令 `w = θ·u`。则 `w` 在全空间有弱导数
`∂ᵢw = θ·gᵢ + (∂ᵢθ)·u`，它在 `ball a ρ` 上 a.e. 为零。于是对磨光 `w^ε`：
`∂ᵢ w^ε = η_ε * (∂ᵢw)` 在 `ball a r'` 附近为零，故 `w^ε` 在凸集 `ball a r'` 上为常数；
再用磨光的 a.e. 收敛（沿 `ε_k = 1/(k+1)`）把常数取极限，得 `w` 在 `ball a r'` 上
a.e. 常数。最后 `θ ≡ 1` 于 `ball a r'`，故 `u = w` 于 `ball a r'`。 -/
theorem exists_ae_eq_const_on_ball {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrableOn u U)
    (hD : ∀ i : Fin n, ∃ g, extHasWeakDerivOn u g U i ∧ MemLp g p (volume.restrict U) ∧
      g =ᵐ[volume.restrict U] (0 : EuclideanSpace ℝ (Fin n) → ℝ))
    {a : EuclideanSpace ℝ (Fin n)} {r : ℝ} (_hr : 0 < r) (hball : Metric.closedBall a r ⊆ U)
    {r' : ℝ} (hr' : 0 < r') (hrr' : r' < r) :
    ∃ c, u =ᵐ[volume.restrict (Metric.ball a r')] (fun _ => c) := by
  classical
  have hρr' : r' < (r' + r) / 2 := by linarith
  have hρr : (r' + r) / 2 < r := by linarith
  have hρpos : (0 : ℝ) < (r' + r) / 2 := by linarith
  -- 切断 `θ`
  obtain ⟨θ, hθcd, hθone, hθsupp⟩ := exists_cutoff_closedBall (U := U) (a := a) hρpos hρr hball
  -- `w = θ · u`
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => θ x * u x
  have hwLI : LocallyIntegrable w volume :=
    ext_locallyIntegrable_mul_of_locallyIntegrableOn hu hθcd hθsupp
  -- `w` 的各方向全局弱导数在 `ball a ρ` 上 a.e. 为零
  have hgw : ∀ i : Fin n, ∃ gw : EuclideanSpace ℝ (Fin n) → ℝ,
      HasWeakDeriv w gw i ∧ gw =ᵐ[volume.restrict (Metric.ball a ((r' + r) / 2))] 0 := by
    intro i
    obtain ⟨g, hwg, hgmem, hgzero⟩ := hD i
    have hgLI : LocallyIntegrableOn g U := ext_locallyIntegrableOn_of_memLp hgmem hp
    have hdθ : ∀ x ∈ Metric.ball a ((r' + r) / 2),
        (fderiv ℝ θ x) (EuclideanSpace.single i 1) = 0 := by
      intro x hx
      exact iterDeriv_eq_zero_of_eqOn_one Metric.isOpen_ball
        (fun y hy => hθone y (Metric.ball_subset_closedBall hy)) [i] hx (by simp)
    refine ⟨fun x => θ x * g x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x,
      hwg.hasWeakDeriv_mul (θ := θ) hUo hu hgLI hθcd hθsupp, ?_⟩
    have hg' : g =ᵐ[volume.restrict (Metric.ball a ((r' + r) / 2))] 0 :=
      hgzero.filter_mono (MeasureTheory.ae_mono
        (Measure.restrict_mono ((Metric.ball_subset_ball hρr.le).trans
          (Metric.ball_subset_closedBall.trans hball)) le_rfl))
    have hcongr : ∀ᵐ x ∂(volume.restrict (Metric.ball a ((r' + r) / 2))),
        (fun x => θ x * g x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x) x = g x := by
      rw [MeasureTheory.ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      exact Filter.Eventually.of_forall fun x hx => by
        simp only [hdθ x hx, zero_mul, add_zero,
          hθone x (Metric.ball_subset_closedBall hx), one_mul]
    exact Filter.EventuallyEq.trans hcongr hg'
  choose gw hgwweak hgwzero using hgw
  -- 每个 `k`，磨光在 `ball a r'` 上为常数
  have hpair : ∀ k : ℕ, 2 * (1 / ((k : ℝ) + 1)) < r - (r' + r) / 2 →
      ∀ x ∈ Metric.ball a r', ∀ y ∈ Metric.ball a r',
        mollify (1 / ((k : ℝ) + 1)) (by positivity) w x
          = mollify (1 / ((k : ℝ) + 1)) (by positivity) w y := by
    intro k hk x hx y hy
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hfd : ∀ z ∈ Metric.ball a r',
        fderiv ℝ (mollify (1 / ((k : ℝ) + 1)) hε w) z = 0 := by
      intro z hz
      have hsum : fderiv ℝ (mollify (1 / ((k : ℝ) + 1)) hε w) z
          = ∑ i : Fin n, (fderiv ℝ (mollify (1 / ((k : ℝ) + 1)) hε w) z)
              (EuclideanSpace.single i 1) • dualBasis n i := clm_eq_sum_innerSL _
      rw [hsum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hzr' : dist z a < r' := by rwa [Metric.mem_ball] at hz
      have hclosed : Metric.closedBall z (2 * (1 / ((k : ℝ) + 1)))
          ⊆ Metric.ball a ((r' + r) / 2) := by
        intro t ht
        rw [Metric.mem_closedBall] at ht
        rw [Metric.mem_ball]
        have h1 : dist t a ≤ dist t z + dist z a := dist_triangle _ _ _
        have h2 : 2 * (1 / ((k : ℝ) + 1)) + r' ≤ (r' + r) / 2 := by linarith
        linarith
      have hzero : mollify (1 / ((k : ℝ) + 1)) hε (gw i) z = 0 :=
        mollify_eq_zero_of_ae_eq_zero_on_ball (Metric.isOpen_ball.measurableSet)
          (hgwzero i) hε (Metric.ball_subset_closedBall.trans hclosed)
      have hstep := congrFun (approx_iterDeriv_mollify_single (hgwweak i)
        (1 / ((k : ℝ) + 1)) hε) z
      have hcoef : (fderiv ℝ (mollify (1 / ((k : ℝ) + 1)) hε w) z)
          (EuclideanSpace.single i 1) = 0 := by
        simpa only [iterDeriv_cons, iterDeriv_nil] using hstep.trans hzero
      rw [hcoef, zero_smul]
    have hdiff : DifferentiableOn ℝ (mollify (1 / ((k : ℝ) + 1)) hε w)
        (Metric.ball a r') :=
      ((mollify_contDiff hwLI _ hε).differentiable (by simp)).differentiableOn
    exact (convex_ball a r').is_const_of_fderivWithin_eq_zero hdiff
      (fun z hz => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]; exact hfd z hz) hx hy
  -- 磨光的 a.e. 收敛，取极限点 `x₀`
  have hconv : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Tendsto (fun k : ℕ => mollify (1 / ((k : ℝ) + 1)) (by positivity) w x) atTop (𝓝 (w x)) :=
    ae_tendsto_mollify w hwLI
  have hx₀ : ∃ x₀ ∈ Metric.ball a r',
      Tendsto (fun k : ℕ => mollify (1 / ((k : ℝ) + 1)) (by positivity) w x₀) atTop
        (𝓝 (w x₀)) := by
    by_contra hcon
    push Not at hcon
    have hsub : Metric.ball a r' ⊆
        {x | ¬ Tendsto (fun k : ℕ => mollify (1 / ((k : ℝ) + 1)) (by positivity) w x)
          atTop (𝓝 (w x))} := hcon
    have h0 : volume (Metric.ball a r') = 0 :=
      measure_mono_null hsub (MeasureTheory.ae_iff.mp hconv)
    exact absurd h0 (ne_of_gt (Metric.isOpen_ball.measure_pos volume
      ⟨a, Metric.mem_ball_self hr'⟩))
  obtain ⟨x₀, hx₀ball, hx₀lim⟩ := hx₀
  -- 在收敛点处取极限即得常数
  have hsmall : ∀ᶠ k : ℕ in atTop, 2 * (1 / ((k : ℝ) + 1)) < r - (r' + r) / 2 := by
    have ht : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using Tendsto.const_mul 2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ht.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < r - (r' + r) / 2))
  have hconst : ∀ᵐ x ∂(volume.restrict (Metric.ball a r')), w x = w x₀ := by
    rw [MeasureTheory.ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [hconv] with x hxlim hxball
    have hEq : (fun k : ℕ => mollify (1 / ((k : ℝ) + 1)) (by positivity) w x)
        =ᶠ[atTop] (fun k : ℕ => mollify (1 / ((k : ℝ) + 1)) (by positivity) w x₀) := by
      filter_upwards [hsmall] with k hk
      exact hpair k hk x hxball x₀ hx₀ball
    exact tendsto_nhds_unique hxlim (Tendsto.congr' hEq.symm hx₀lim)
  -- `u = w` 于 `ball a r'`
  refine ⟨w x₀, ?_⟩
  have huweq : ∀ᵐ x ∂(volume.restrict (Metric.ball a r')), u x = w x := by
    rw [MeasureTheory.ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    exact Filter.Eventually.of_forall fun x hx => by
      have hθx : θ x = 1 := hθone x (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball hρr'.le hx))
      simp only [w, hθx, one_mul]
  exact Filter.EventuallyEq.trans huweq hconst

/-! ## 4. 重叠引理：两个相交开集上的 a.e. 常数值相等 -/

/-- 若 `u` 在相交的非空开集 `B₁`、`B₂` 上分别 a.e. 等于常数 `c₁`、`c₂`，则 `c₁ = c₂`。

证明：`B₁ ∩ B₂` 是非空开集，故测度为正；在其上 `c₁ = u = c₂` a.e.，
而两个常数 a.e. 相等迫使它们相等（否则 `B₁ ∩ B₂` 将是零测集）。 -/
theorem const_eq_of_ae_eq_const_on_inter {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {B₁ B₂ : Set (EuclideanSpace ℝ (Fin n))} {c₁ c₂ : ℝ}
    (hB₁ : IsOpen B₁) (hB₂ : IsOpen B₂) (hne : (B₁ ∩ B₂).Nonempty)
    (h₁ : u =ᵐ[volume.restrict B₁] (fun _ => c₁))
    (h₂ : u =ᵐ[volume.restrict B₂] (fun _ => c₂)) : c₁ = c₂ := by
  have h₁' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ B₁ → u x = c₁ :=
    (MeasureTheory.ae_restrict_iff' hB₁.measurableSet).mp h₁
  have h₂' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ B₂ → u x = c₂ :=
    (MeasureTheory.ae_restrict_iff' hB₂.measurableSet).mp h₂
  have hboth : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x ∈ B₁ → x ∈ B₂ → c₁ = c₂ := by
    filter_upwards [h₁', h₂'] with x hx₁ hx₂ hxB₁ hxB₂
    rw [← hx₁ hxB₁, ← hx₂ hxB₂]
  by_contra hcon
  have hsub : B₁ ∩ B₂ ⊆ {x | ¬ (x ∈ B₁ → x ∈ B₂ → c₁ = c₂)} := by
    rintro x ⟨hx₁, hx₂⟩ hx
    exact hcon (hx hx₁ hx₂)
  have hpos : 0 < volume (B₁ ∩ B₂) := (hB₁.inter hB₂).measure_pos volume hne
  have h0 : volume (B₁ ∩ B₂) = 0 := measure_mono_null hsub (MeasureTheory.ae_iff.mp hboth)
  exact absurd h0 (ne_of_gt hpos)

/-! ## 5. 连通性传播（笔记 Step 2） -/

/-- **局部常数的连通性传播**：若 `u` 在每个「闭包含于 `U` 的球」的任意内球上 a.e. 常数，
则存在单个常数 `c`，使 `U` 的每一点都有一个含于 `U` 的开邻域，`u` 在其上 a.e. 等于 `c`。

证明（照抄笔记）：取参考球得参考值 `c`，令 `S` 为「存在含于 `U` 的开邻域，`u` 在其上
a.e. 等于 `c`」的点集。`S` 在 `U` 中既开又闭且非空，`U` 预连通故 `S = U`。 -/
theorem exists_local_ae_eq_const {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hUne : U.Nonempty)
    (hball : ∀ (a : EuclideanSpace ℝ (Fin n)) (r r' : ℝ), 0 < r' → r' < r →
      Metric.closedBall a r ⊆ U → ∃ c, u =ᵐ[volume.restrict (Metric.ball a r')] (fun _ => c)) :
    ∃ c, ∀ x ∈ U, ∃ B : Set (EuclideanSpace ℝ (Fin n)), IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧
      u =ᵐ[volume.restrict B] (fun _ => c) := by
  classical
  -- 参考球与参考常数
  obtain ⟨x₀, hx₀U⟩ := hUne
  obtain ⟨ε₀, hε₀, hε₀sub⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀U
  have hcb : Metric.closedBall x₀ (ε₀ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε₀)).trans hε₀sub
  obtain ⟨c, hc⟩ := hball x₀ (ε₀ / 2) (ε₀ / 4) (by linarith) (by linarith) hcb
  -- 点集 `S`
  set S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∃ B : Set (EuclideanSpace ℝ (Fin n)), IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧
      u =ᵐ[volume.restrict B] (fun _ => c)} with hSdef
  have hSU : S ⊆ U := by
    rintro x ⟨B, _, hxB, hBU, _⟩
    exact hBU hxB
  have hSref : Metric.ball x₀ (ε₀ / 4) ⊆ S := by
    intro y hy
    exact ⟨Metric.ball x₀ (ε₀ / 4), Metric.isOpen_ball, hy,
      ((Metric.ball_subset_ball (by linarith)).trans Metric.ball_subset_closedBall).trans hcb, hc⟩
  have hSne : S.Nonempty :=
    ⟨x₀, hSref (Metric.mem_ball_self (by linarith))⟩
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨B, hBo, hxB, hBU, hBc⟩
    exact Filter.mem_of_superset (hBo.mem_nhds hxB) fun y hy => ⟨B, hBo, hy, hBU, hBc⟩
  -- `S` 在 `U` 中闭
  have hSclosed : closure S ∩ U ⊆ S := by
    rintro x ⟨hxcl, hxU⟩
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hUo x hxU
    have hεball : Metric.closedBall x (ε / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεsub
    obtain ⟨c', hc'⟩ := hball x (ε / 2) (ε / 4) (by linarith) (by linarith) hεball
    obtain ⟨y, hyball, hyS⟩ := mem_closure_iff.mp hxcl (Metric.ball x (ε / 8))
      Metric.isOpen_ball (Metric.mem_ball_self (by linarith))
    have hy' : y ∈ Metric.ball x (ε / 4) := Metric.ball_subset_ball (by linarith) hyball
    obtain ⟨B, hBo, hyB, hBU, hBc⟩ := hyS
    have hne : (Metric.ball x (ε / 4) ∩ B).Nonempty := ⟨y, hy', hyB⟩
    have hc'c : c' = c :=
      const_eq_of_ae_eq_const_on_inter Metric.isOpen_ball hBo hne hc' hBc
    refine ⟨Metric.ball x (ε / 4), Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
      (Metric.ball_subset_ball (by linarith)).trans hεsub, by simpa only [hc'c] using hc'⟩
  -- 预连通性：`S = U`
  have hSeq : U ∩ closure S = S := by
    refine Set.Subset.antisymm (fun x hx => hSclosed ⟨hx.2, hx.1⟩)
      (fun x hx => ⟨hSU hx, subset_closure hx⟩)
  have hUS : U ⊆ S := by
    by_contra hcon
    obtain ⟨x, hxU, hxS⟩ : ∃ x ∈ U, x ∉ S := by
      by_contra h'
      push Not at h'
      exact hcon fun x hx => h' x hx
    have hBopen : IsOpen (U \ S) := by
      have hdiff : U \ S = U ∩ (closure S)ᶜ := by
        rw [Set.sdiff_eq]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff]
        constructor
        · rintro ⟨hxU, hxS⟩
          exact ⟨hxU, fun hxcl => hxS (hSclosed ⟨hxcl, hxU⟩)⟩
        · rintro ⟨hxU, hxcl⟩
          exact ⟨hxU, fun hxS => hxcl (subset_closure hxS)⟩
      rw [hdiff]
      exact hUo.inter isClosed_closure.isOpen_compl
    obtain ⟨z, -, hzS, -, hzSc⟩ := hUc S (U \ S) hSopen hBopen
      (fun y hy => by
        by_cases h : y ∈ S
        · exact Or.inl h
        · exact Or.inr ⟨hy, h⟩)
      ⟨x₀, hx₀U, hSref (Metric.mem_ball_self (by linarith))⟩
      ⟨x, hxU, hxU, hxS⟩
    exact hzSc hzS
  exact ⟨c, fun x hxU => hUS hxU⟩

/-! ## 6. 主定理：`Du = 0` a.e. ⟹ `u` a.e. 常数 -/

/-- **命题**（Evans §5.2，`\label{proposition:ch05--examoi-11}`）：

设 `U ⊆ ℝⁿ` 是非空连通开集，`1 ≤ p ≤ ∞`，`u ∈ W^{1,p}(U)`（以
`MemLp u p (volume.restrict U)` 与开集上的局部弱导数 `gᵢ` 表示，`gᵢ ∈ L^p(U)`），
且 `Du = 0` a.e. 于 `U`（即每个 `gᵢ` 在 `U` 上 a.e. 为零）。
则存在常数 `c` 使 `u = c` a.e. 于 `U`。

证明：由 `exists_ae_eq_const_on_ball` 得每个内球上 a.e. 常数；
由 `exists_local_ae_eq_const` 用连通性把局部常数统一为 `c`；
最后由 `volume_inter_eq_zero_of_forall_exists_open_null` 把可数个零测集之并去掉。 -/
theorem ae_eq_const_of_memW1p_gradient_eq_zero {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hUne : U.Nonempty) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p (volume.restrict U))
    (hD : ∀ i : Fin n, ∃ g, extHasWeakDerivOn u g U i ∧ MemLp g p (volume.restrict U) ∧
      g =ᵐ[volume.restrict U] (0 : EuclideanSpace ℝ (Fin n) → ℝ)) :
    ∃ c, u =ᵐ[volume.restrict U] (fun _ => c) := by
  have huLI : LocallyIntegrableOn u U := ext_locallyIntegrableOn_of_memLp hu hp
  obtain ⟨c, hc⟩ := exists_local_ae_eq_const hUo hUc hUne
    (fun a r r' hr' hrr' hball =>
      exists_ae_eq_const_on_ball hp hUo huLI hD (lt_trans hr' hrr') hball hr' hrr')
  refine ⟨c, ?_⟩
  -- 坏集 `{u ≠ c} ∩ U` 零测
  have hnull : volume ({x | u x ≠ c} ∩ U) = 0 := by
    refine volume_inter_eq_zero_of_forall_exists_open_null fun x hxU => ?_
    obtain ⟨B, hBo, hxB, hBU, hBc⟩ := hc x hxU
    have hBc' : volume.restrict B {x | u x ≠ c} = 0 := hBc
    rw [MeasureTheory.Measure.restrict_apply' hBo.measurableSet] at hBc'
    exact ⟨B, hBo, hxB, hBc'⟩
  show ∀ᵐ x ∂(volume.restrict U), u x = c
  rw [MeasureTheory.ae_restrict_iff' hUo.measurableSet]
  have hset : {x : EuclideanSpace ℝ (Fin n) | ¬ (x ∈ U → u x = c)} = {x | u x ≠ c} ∩ U := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  exact MeasureTheory.ae_iff.mpr (by rw [hset]; exact hnull)

end LeanProject.PDE
