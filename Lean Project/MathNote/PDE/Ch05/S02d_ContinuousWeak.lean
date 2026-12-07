import MathNote.PDE.Ch05.S02_WeakDeriv
import MathNote.PDE.WeakDeriv.ContinuousWeakDeriv
import MathNote.PDE.WeakDeriv.WeakDerivOn
import MathNote.PDE.Tools.LineIntegral

/-!
# §2 环境 8：连续弱导数就是经典导数

对应 LaTeX：`contents/Chapter-05/section-04.tex`（命题已从 `section-02.tex` 移入该节），
`\label{proposition:ch05-连续弱导数}`：

> 设 `U ⊆ ℝⁿ` 是开集，`v ∈ C(U)`。若 `v` 关于 `x_i` 的弱导数 `D_i v` 存在，
> 并且在 `U` 上连续，则 `v` 在经典意义下关于 `x_i` 可微，且
> `∂_i v(x) = D_i v(x)` 对一切 `x ∈ U` 成立。
> 特别地，若对每个 `i`，`D_i v` 都存在且连续，则 `v ∈ C¹(U)`。

## 修正后笔记的证明路线（本文件逐步对应）

笔记现在的证明分两步（`section-04.tex` 第 3093–3142 行）：

1. **第一步：磨光函数的线段公式.**
   取标准磨光核 `η_ε`，`v_ε := η_ε * v`。由光滑函数的局部逼近定理（取 `k = 1`、`p = 1`）
   得 `v_ε ∈ C^∞`、`D_i(v_ε) = η_ε * D_i v`；由 `v`、`D_i v` 在紧集上连续（Cantor 定理）
   得 `v_ε → v`、`D_i v_ε → D_i v` 在 `L^∞` 中。对**光滑的** `v_ε` 用微积分基本定理得
   `v_ε(x+he_i) - v_ε(x) = ∫_0^h ∂_i v_ε(x+te_i) dt`，再令 `ε → 0`，得
   `v(x+he_i) - v(x) = ∫_0^h D_i v(x+te_i) dt`。
2. **第二步：由线段公式得经典可微性.** 差商写成 `D_i v(x)` 的平均，
   由 `D_i v` 的连续性取极限。

第 2 步在 Lean 中是 `hasDerivAt_sliceAt_of_hasWeakDerivLoc`（除以 `h` 取极限），
与笔记逐字对应。

第 1 步在 Lean 中是 `ext_lineIntegral_sub_eq_integral_of_hasWeakDerivLoc`，本文件的证明
**按笔记的「磨光 + FTC」路线**组织：

* `mollify_tendstoUniformlyOn_compact`：连续函数在紧集上被磨光一致逼近
  （笔记用 Cantor 定理得到的 `L^∞` 收敛；这里直接由 `ContDiffBump.dist_normed_convolution_le`
  与紧集上的一致连续性得到）；
* `approx_iterDeriv_mollify_single`：`D_i(v_ε) = η_ε * D_i v`（笔记引用的光滑函数局部逼近定理）；
* `mollify_contDiff`：`v_ε ∈ C^∞`；
* `lineIntegral_integral_eq_sub_of_hasDerivAt`：对光滑 `v_ε` 用微积分基本定理；
* 最后令 `ε = 1/(k+1) → 0`，用一致收敛过渡到 `v` 与 `D_i v`。

**截断的作用**：Lean 的 `HasWeakDerivLoc` 只是 `U` 上的局部弱导数，而 `mollify` 定义在
全空间，故先取 `χ ∈ C_c^∞(U)`、`χ ≡ 1` 于线段邻域，把 `v` 换成 `w = χv`
（`extHasWeakDerivOn.hasWeakDeriv_mul`）。在线段上 `χ ≡ 1`、`∂χ ≡ 0`，故 `w = v`、
`D_i w = D_i v`；这正是笔记「在 `B(x,r/2)` 上 `v_ε = η_ε * v`」的 Lean 编码
（局部逼近定理只在小球上给出 `D_i(v_ε) = η_ε * D_i v`）。

## `C¹` 部分

第 4 步之后，笔记只写「所有一阶经典偏导数都存在且连续，故 `v ∈ C¹(U)`」。
Lean 的 `C¹(U)` 取 `ContDiffOn ℝ 1 v U`（Fréchet 可微且导数连续）。
本文件先由各方向的 `HasDerivAt` 拼出逐点的 `HasFDerivAt`
（`hasFDerivAt_of_hasWeakDerivLoc`：仍是「先截断、再对 `χv` 用全局定理」），
再把逐点 `HasFDerivAt` 拼成 `ContDiffOn ℝ 1 v U`（`contDiffOn_one_of_hasWeakDerivLoc`）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 0. 辅助：连续函数乘光滑紧支撑因子仍连续 -/

/-- 若 `w` 在开集 `U` 上连续、`θ ∈ C^∞` 且 `tsupport θ ⊆ U`，则 `θ·w` 在全空间连续。

在 `tsupport θ` 外 `θ` 最终为 `0`；在 `tsupport θ` 内 `θ` 连续、`w` 在该点连续
（因为 `tsupport θ ⊆ U` 且 `U` 开）。 -/
theorem ext_continuous_mul_of_continuousOn {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContinuousOn w U)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθs : tsupport θ ⊆ U) :
    Continuous (fun y => θ y * w y) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ tsupport θ
  · exact hθ.continuous.continuousAt.mul (hw.continuousAt (hU.mem_nhds (hθs hy)))
  · have hev : θ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
    have hzero : (fun z => θ z * w z) =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [hev] with z hz
      have hz0 : θ z = 0 := by simpa using hz
      rw [hz0, zero_mul]
    exact continuousAt_const.congr hzero.symm

/-! ## 0'. 磨光工具：与 `ContDiffBump.normed` 的卷积、紧集上的一致收敛 -/

/-- 磨光就是与 `ContDiffBump.normed` 的卷积（把 `molKernel` 写成 `(molBump).normed`）。 -/
theorem ext_mollify_eq_normed_convolution (ε : ℝ) (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    mollify (n := n) ε hε u
      = (molBump (n := n) ε hε).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
  have hker : molKernel (n := n) ε hε = (molBump (n := n) ε hε).normed volume := by
    funext x
    rfl
  rw [mollify_eq_convolution, hker]

/-- **磨光在紧集上一致收敛到连续函数**（笔记「Cantor 一致连续性 ⟹ `L^∞` 收敛」一步）。

设 `u` 连续、`K` 紧、`ε_k → 0`（`ε_k > 0`）。则 `u^{ε_k} → u` 在 `K` 上一致。
证明：`K` 有界，取闭球 `B(0,R+1)` 包含 `K` 及其 `1`-邻域；`u` 在闭球上一致连续
（Heine–Cantor）。对 `x ∈ K`，`u^{ε_k}(x)` 是 `u` 在 `B(x,2ε_k)` 上的加权平均
（`ContDiffBump.dist_normed_convolution_le`），故与 `u x` 的差不超过 `δ`。 -/
theorem mollify_tendstoUniformlyOn_compact
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {ι : Type*} {l : Filter ι} {εs : ι → ℝ} (hεs : ∀ k, 0 < εs k)
    (h0 : Tendsto εs l (𝓝 0)) :
    TendstoUniformlyOn (fun k => mollify (n := n) (εs k) (hεs k) u) u l K := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  obtain ⟨R, hR1, hRK⟩ := hK.isBounded.subset_closedBall_lt 1 (0 : EuclideanSpace ℝ (Fin n))
  have hKbig : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)) :=
    isCompact_closedBall _ _
  have hunif : UniformContinuousOn u
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)) :=
    hKbig.uniformContinuousOn_of_continuous hu.continuousOn
  obtain ⟨η, hη, hηprop⟩ := Metric.uniformContinuousOn_iff.mp hunif (δ / 2) (by positivity)
  have hev : ∀ᶠ k in l, εs k < min η 1 / 2 :=
    h0.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hev] with k hk
  intro x hx
  have hxR : ‖x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hRK hx
  have hxK : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1) := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    linarith
  have hclose : ∀ y, dist y x < 2 * εs k → dist (u y) (u x) < δ / 2 := by
    intro y hy
    have hyK : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1) := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
      have h1 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
        calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      have h2 : 2 * εs k < 1 := lt_of_lt_of_le (by linarith) (min_le_right η 1)
      rw [dist_eq_norm] at hy
      linarith
    have hdist : dist x y < η := by
      have h2 : 2 * εs k < η := lt_of_lt_of_le (by linarith) (min_le_left η 1)
      rw [dist_comm]
      linarith
    simpa [dist_comm] using hηprop x hxK y hyK hdist
  have hconv : mollify (n := n) (εs k) (hεs k) u x
      = ((molBump (n := n) (εs k) (hεs k)).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x := by
    rw [ext_mollify_eq_normed_convolution]
  rw [hconv]
  have hmain := ContDiffBump.dist_normed_convolution_le
    (μ := volume) (φ := molBump (n := n) (εs k) (hεs k)) (g := u) (x₀ := x) (ε := δ / 2)
    hu.aestronglyMeasurable
    (fun y hy => by
      rw [Metric.mem_ball, molBump_rOut] at hy
      exact le_of_lt (hclose y hy))
  calc dist (u x) (((molBump (n := n) (εs k) (hεs k)).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x)
      = dist (((molBump (n := n) (εs k) (hεs k)).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x) (u x) := dist_comm _ _
    _ ≤ δ / 2 := hmain
    _ < δ := by linarith

/-- **区间积分的极限**：若 `F k → G` 在 `uIcc a b` 上一致，则
`∫_a^b F k → ∫_a^b G`。 -/
theorem intervalIntegral_tendsto_of_tendstoUniformlyOn
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {a b : ℝ}
    (hF : TendstoUniformlyOn F G atTop (Set.uIcc a b))
    (hint : ∀ k, IntervalIntegrable (F k) volume a b)
    (hintG : IntervalIntegrable G volume a b) :
    Tendsto (fun k => ∫ t in a..b, F k t) atTop (𝓝 (∫ t in a..b, G t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * (|b - a| + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hF) δ hδ)
  refine ⟨K, fun k hk => ?_⟩
  have hpoint : ∀ t ∈ Set.uIoc a b, ‖F k t - G t‖ ≤ δ := by
    intro t ht
    have ht' : t ∈ Set.uIcc a b := Set.uIoc_subset_uIcc ht
    have h := hK k hk t ht'
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact le_of_lt (by simpa [Real.dist_eq, abs_sub_comm] using h)
  have hsub : (∫ t in a..b, F k t) - (∫ t in a..b, G t)
      = ∫ t in a..b, (F k t - G t) := by
    rw [intervalIntegral.integral_sub (hint k) hintG]
  rw [hsub]
  have hbound : ‖∫ t in a..b, (F k t - G t)‖ ≤ δ * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  have hlt : ‖∫ t in a..b, (F k t - G t)‖ < ε := by
    calc ‖∫ t in a..b, (F k t - G t)‖ ≤ δ * |b - a| := hbound
      _ ≤ δ * (|b - a| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (b - a)]) hδ.le
      _ = ε / 2 := by
          rw [hδdef]
          field_simp
      _ < ε := by linarith
  simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hlt

/-! ## 1. 笔记第一步（`section-04.tex:3095-3126`）：磨光 + FTC ⟹ 线段公式 -/

/-- **线段公式**（笔记第一步，`section-04.tex:3095-3126`）：弱导数加连续性给出线段公式。

设 `U` 开、`v` 在 `U` 上连续、`g` 是 `v` 关于第 `i` 个方向的**弱**导数且在 `U` 上连续。
若线段 `t ↦ sliceAt i x t`（`t ∈ [a,b]`）整段落在 `U` 内，则

`v(x + (b - x_i)e_i) - v(x + (a - x_i)e_i) = ∫_a^b g(x + (t - x_i)e_i) dt`。

这正是笔记第一步证明的恒等式：微积分基本定理**不能**直接用于 `v`（它要求 `v` 沿该方向的
经典可微性，而这正是待证结论的一部分）；笔记改为先磨光 `v`（光滑，合法），对磨光函数用
微积分基本定理，再令 `ε → 0`。Lean 的证明严格按这条路线，见文件头与本节代码。

用 `sliceAt i x (sliceAt i y s) = sliceAt i y s` 可把「过 `x` 的线段」写成
「过 `sliceAt i x a` 的线段」，故本引理与笔记中 `v(x+he_i) - v(x)` 的写法一致。 -/
theorem ext_lineIntegral_sub_eq_integral_of_hasWeakDerivLoc
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {v g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hv : ContinuousOn v U) (hg : ContinuousOn g U) (h : HasWeakDerivLoc v g [i] U) :
    ∀ (x : EuclideanSpace ℝ (Fin n)), x ∈ U → ∀ a b : ℝ,
      (∀ t ∈ Set.uIcc a b, sliceAt i x t ∈ U) →
      v (sliceAt i x b) - v (sliceAt i x a) = ∫ t in a..b, g (sliceAt i x t) := by
  classical
  intro x _ a b hseg
  -- 线段是紧集，落在 `U` 内；取 `χ ≡ 1` 于线段的开邻域 `V`
  have hK : IsCompact (sliceAt i x '' Set.uIcc a b) :=
    isCompact_uIcc.image (continuous_sliceAt i x)
  have hKU : sliceAt i x '' Set.uIcc a b ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hseg t ht
  obtain ⟨V, hVo, hKV, -, χ, hχcd, hχc, hχs, -, -, hχV⟩ :=
    exists_smoothPartitionOfUnity_compact hU hK hKU
  -- 局部弱导数的两个局部可积性
  obtain ⟨hLIv, hLIg, hwk⟩ := hasWeakDerivLoc_one_iff.mp h
  -- 把局部弱导数升级为 `χv` 的全局弱导数
  have hmul : HasWeakDeriv (fun y => χ y * v y)
      (fun y => χ y * g y + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * v y) i :=
    extHasWeakDerivOn.hasWeakDeriv_mul hU hLIv hLIg hwk hχcd hχs
  -- `χv` 与新的全局弱导数都连续
  have hcont1 : Continuous (fun y => χ y * v y) :=
    ext_continuous_mul_of_continuousOn hU hv hχcd hχs
  have hdχ : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) :=
    ext_contDiff_fderiv_apply hχcd _
  have hdχs : tsupport (fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hχs
  have hcont2 : Continuous
      (fun y => χ y * g y + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * v y) :=
    (ext_continuous_mul_of_continuousOn hU hg hχcd hχs).add
      (ext_continuous_mul_of_continuousOn hU hv hdχ hdχs)
  -- 记 `w = χv`、`G = χg + ∂χ v`（在线段上分别等于 `v`、`g`）
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun y => χ y * v y with hwdef
  set G : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => χ y * g y + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * v y with hGdef
  have hmul' : HasWeakDeriv w G i := hmul
  have hwcont : Continuous w := hcont1
  have hGcont : Continuous G := hcont2
  -- 磨光参数序列 `ε_k = 1/(k+1) → 0`
  set ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hεdef
  have hεpos : ∀ k, 0 < ε k := fun k => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa [hεdef, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  -- ── 笔记第一步：`v_ε ∈ C^∞` 且 `D_i(v_ε) = η_ε * D_i v`
  have hD : ∀ k, iterDeriv (mollify (n := n) (ε k) (hεpos k) w) [i]
      = mollify (n := n) (ε k) (hεpos k) G := fun k =>
    approx_iterDeriv_mollify_single hmul' (ε k) (hεpos k)
  -- ── 笔记第一步：Cantor 一致连续性 ⟹ `L^∞` 收敛
  have hunif_w : TendstoUniformlyOn
      (fun k => mollify (n := n) (ε k) (hεpos k) w) w atTop
      (sliceAt i x '' Set.uIcc a b) :=
    mollify_tendstoUniformlyOn_compact hwcont hK hεpos hε0
  have hunif_G : TendstoUniformlyOn
      (fun k => mollify (n := n) (ε k) (hεpos k) G) G atTop
      (sliceAt i x '' Set.uIcc a b) :=
    mollify_tendstoUniformlyOn_compact hGcont hK hεpos hε0
  -- ── 笔记第一步：对光滑的 `w_ε` 用微积分基本定理
  have hFTC : ∀ k, mollify (n := n) (ε k) (hεpos k) w (sliceAt i x b)
      - mollify (n := n) (ε k) (hεpos k) w (sliceAt i x a)
      = ∫ t in a..b, mollify (n := n) (ε k) (hεpos k) G (sliceAt i x t) := by
    intro k
    have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (mollify (n := n) (ε k) (hεpos k) w) :=
      mollify_contDiff hmul'.1 (ε k) (hεpos k)
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ => mollify (n := n) (ε k) (hεpos k) w (sliceAt i x s))
          (mollify (n := n) (ε k) (hεpos k) G (sliceAt i x t)) t := by
      intro t _
      have hfd : HasFDerivAt (mollify (n := n) (ε k) (hεpos k) w)
          (fderiv ℝ (mollify (n := n) (ε k) (hεpos k) w) (sliceAt i x t))
          (sliceAt i x t) :=
        ((hcd.differentiable (by simp)).differentiableAt).hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt t (hasDerivAt_sliceAt i x t)
      have hval : (fderiv ℝ (mollify (n := n) (ε k) (hεpos k) w) (sliceAt i x t))
            (EuclideanSpace.single i 1)
          = mollify (n := n) (ε k) (hεpos k) G (sliceAt i x t) := by
        have := congrFun (hD k) (sliceAt i x t)
        simpa [iterDeriv_cons, iterDeriv_nil] using this
      simpa only [Function.comp_def, hval] using hcomp
    have hint : IntervalIntegrable
        (fun t : ℝ => mollify (n := n) (ε k) (hεpos k) G (sliceAt i x t)) volume a b :=
      (((mollify_contDiff hGcont.locallyIntegrable (ε k) (hεpos k)).continuous.comp
        (continuous_sliceAt i x))).intervalIntegrable a b
    have h := lineIntegral_integral_eq_sub_of_hasDerivAt hderiv hint
    simpa using h.symm
  -- ── 笔记第一步：令 `ε → 0`（左端逐点、右端用一致收敛 + 区间积分极限）
  have hleft_b : Tendsto
      (fun k => mollify (n := n) (ε k) (hεpos k) w (sliceAt i x b))
      atTop (𝓝 (w (sliceAt i x b))) :=
    hunif_w.tendsto_at ⟨b, Set.right_mem_uIcc, rfl⟩
  have hleft_a : Tendsto
      (fun k => mollify (n := n) (ε k) (hεpos k) w (sliceAt i x a))
      atTop (𝓝 (w (sliceAt i x a))) :=
    hunif_w.tendsto_at ⟨a, Set.left_mem_uIcc, rfl⟩
  have hlimL : Tendsto
      (fun k => mollify (n := n) (ε k) (hεpos k) w (sliceAt i x b)
        - mollify (n := n) (ε k) (hεpos k) w (sliceAt i x a))
      atTop (𝓝 (w (sliceAt i x b) - w (sliceAt i x a))) :=
    hleft_b.sub hleft_a
  have hunif_G_seg : TendstoUniformlyOn
      (fun k t => mollify (n := n) (ε k) (hεpos k) G (sliceAt i x t))
      (fun t => G (sliceAt i x t)) atTop (Set.uIcc a b) := by
    have h := hunif_G.comp (sliceAt i x)
    simpa only [Function.comp_def,
      Set.preimage_image_eq (Set.uIcc a b) (sliceAt_injective i x)] using h
  have hintG : IntervalIntegrable (fun t => G (sliceAt i x t)) volume a b :=
    (hGcont.comp (continuous_sliceAt i x)).intervalIntegrable a b
  have hlimR : Tendsto
      (fun k => ∫ t in a..b, mollify (n := n) (ε k) (hεpos k) G (sliceAt i x t))
      atTop (𝓝 (∫ t in a..b, G (sliceAt i x t))) :=
    intervalIntegral_tendsto_of_tendstoUniformlyOn hunif_G_seg
      (fun k => (((mollify_contDiff hGcont.locallyIntegrable (ε k) (hεpos k)).continuous.comp
        (continuous_sliceAt i x))).intervalIntegrable a b) hintG
  -- 把 `hFTC` 与两端极限接起来
  have hEqFun : (fun k => mollify (n := n) (ε k) (hεpos k) w (sliceAt i x b)
      - mollify (n := n) (ε k) (hεpos k) w (sliceAt i x a))
      = fun k => ∫ t in a..b, mollify (n := n) (ε k) (hεpos k) G (sliceAt i x t) :=
    funext hFTC
  have hlimR' : Tendsto
      (fun k => mollify (n := n) (ε k) (hεpos k) w (sliceAt i x b)
        - mollify (n := n) (ε k) (hεpos k) w (sliceAt i x a))
      atTop (𝓝 (∫ t in a..b, G (sliceAt i x t))) := by
    rw [hEqFun]
    exact hlimR
  have hkey : w (sliceAt i x b) - w (sliceAt i x a)
      = ∫ t in a..b, G (sliceAt i x t) :=
    tendsto_nhds_unique hlimL hlimR'
  -- 在线段上 `χ ≡ 1`、`∂χ ≡ 0`，故 `w = v`、`G = g`
  have hwseg : ∀ t ∈ Set.uIcc a b, w (sliceAt i x t) = v (sliceAt i x t) := by
    intro t ht
    have hχ : χ (sliceAt i x t) = 1 := hχV _ (hKV ⟨t, ht, rfl⟩)
    rw [hwdef]
    simp [hχ]
  have hGseg : ∀ t ∈ Set.uIcc a b, G (sliceAt i x t) = g (sliceAt i x t) := by
    intro t ht
    have hmem : sliceAt i x t ∈ V := hKV ⟨t, ht, rfl⟩
    have hχ : χ (sliceAt i x t) = 1 := hχV _ hmem
    have hdχ0 : (fderiv ℝ χ (sliceAt i x t)) (EuclideanSpace.single i 1) = 0 := by
      have hev : χ =ᶠ[𝓝 (sliceAt i x t)] (fun _ => (1 : ℝ)) := by
        filter_upwards [hVo.mem_nhds hmem] with y hy
        exact hχV y hy
      rw [Filter.EventuallyEq.fderiv_eq hev]
      simp
    rw [hGdef]
    simp [hχ, hdχ0]
  rw [hwseg b (Set.right_mem_uIcc), hwseg a (Set.left_mem_uIcc)] at hkey
  have hcongr : (∫ t in a..b, G (sliceAt i x t)) = ∫ t in a..b, g (sliceAt i x t) :=
    intervalIntegral.integral_congr (fun t ht => hGseg t ht)
  rw [hcongr] at hkey
  exact hkey

/-! ## 2. 笔记第 438–465 行：差商 → 弱导数 -/

/-- **连续弱导数就是经典方向导数**（`section-04.tex:3079-3091`，
`\label{proposition:ch05-连续弱导数}`，逐点形式）：

设 `U` 开、`v` 在 `U` 上连续、`g` 是 `v` 关于第 `i` 个方向的弱导数且在 `U` 上连续。
则对一切 `x ∈ U`，切片 `t ↦ v (sliceAt i x t)` 在 `t = x i` 处可微，且
`∂_i v(x) = D_i v(x) = g(x)`。

证明按笔记第二步（`section-04.tex:3128-3139`）：由第一步的线段公式，
差商等于 `(1/h) ∫_{x_i}^{x_i+h} g(...)`，由 `g` 连续它趋于 `g(x)`。 -/
theorem hasDerivAt_sliceAt_of_hasWeakDerivLoc
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {v g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hv : ContinuousOn v U) (hg : ContinuousOn g U)
    (h : HasWeakDerivLoc v g [i] U) :
    ∀ x ∈ U, HasDerivAt (fun t : ℝ => v (sliceAt i x t)) (g x) (x i) := by
  classical
  intro x hx
  -- ── 笔记取 `r > 0` 使 `B(x,r) ⊆ U`（`section-04.tex:3093`）
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  -- ── 笔记第一步：线段公式（`section-04.tex:3121-3126`）
  have hseg : ∀ b : ℝ, |b - x i| < ε →
      v (sliceAt i x b) - v (sliceAt i x (x i)) = ∫ t in (x i)..b, g (sliceAt i x t) := by
    intro b hb
    refine ext_lineIntegral_sub_eq_integral_of_hasWeakDerivLoc hU hv hg h x hx (x i) b ?_
    intro t ht
    apply hball
    rw [Metric.mem_ball, dist_sliceAt]
    have hle : |t - x i| ≤ |b - x i| := abs_sub_le_abs_sub_of_mem_uIcc ht
    linarith
  -- ── 笔记第二步：`(1/h)∫_0^h D_i v(x+te_i) dt → D_i v(x)`（`section-04.tex:3130-3135`）
  have hgx : ContinuousAt g x := hg.continuousAt (hU.mem_nhds hx)
  have hgx' : ContinuousAt g (sliceAt i x (x i)) := by
    rw [sliceAt_self]; exact hgx
  have hGcontAt : ContinuousAt (fun t : ℝ => g (sliceAt i x t)) (x i) :=
    hgx'.comp (continuous_sliceAt i x).continuousAt
  have hcontOnBall : ContinuousOn (fun t : ℝ => g (sliceAt i x t)) (Metric.ball (x i) ε) := by
    intro t ht
    have htU : sliceAt i x t ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_sliceAt]
      exact ht
    exact ((hg.continuousAt (hU.mem_nhds htU)).comp
      (continuous_sliceAt i x).continuousAt).continuousWithinAt
  have hmeas : StronglyMeasurableAtFilter (fun t : ℝ => g (sliceAt i x t)) (𝓝 (x i)) volume :=
    ContinuousOn.stronglyMeasurableAtFilter Metric.isOpen_ball hcontOnBall (x i)
      (Metric.mem_ball_self hε)
  have hInt : HasDerivAt (fun b : ℝ => ∫ t in (x i)..b, g (sliceAt i x t)) (g x) (x i) := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (f := fun t : ℝ => g (sliceAt i x t)) (a := x i) (b := x i)
      IntervalIntegrable.refl hmeas hGcontAt
    simpa [sliceAt_self] using h
  have hsum : HasDerivAt
      (fun b : ℝ => v (sliceAt i x (x i)) + ∫ t in (x i)..b, g (sliceAt i x t))
      (g x) (x i) :=
    hInt.const_add _
  -- ── 笔记第二步：差商 = 常数 + 变上限积分（`section-04.tex:3130-3134`）
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (x i) hε] with b hb
  have hb' : |b - x i| < ε := by
    rw [Metric.mem_ball, Real.dist_eq] at hb
    exact hb
  have h := hseg b hb'
  show v (sliceAt i x b) = v (sliceAt i x (x i)) + ∫ t in (x i)..b, g (sliceAt i x t)
  linarith

/-! ## 3. 环境 8 的「特别地 `v ∈ C¹(U)`」：逐点 `HasFDerivAt` -/

/-- **逐点 Fréchet 可微**：若 `v` 在 `U` 上连续、每个方向的弱导数 `g i` 存在且连续，
则对一切 `x ∈ U`，
`fderiv v x = ∑ i, g i x • dualBasis n i`（即梯度就是弱梯度）。

做法：在 `x` 附近取截断 `χ ≡ 1`，把局部弱导数升级为 `χv` 的全部全局弱导数，
对 `χv` 用全局定理 `hasFDerivAt_of_hasWeakDeriv_continuous`（阶梯路径 + ε-δ），
再在 `χ ≡ 1` 的邻域上把 `χv` 换回 `v`。 -/
theorem hasFDerivAt_of_hasWeakDerivLoc
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v U) (hg : ∀ i, ContinuousOn (g i) U)
    (h : ∀ i, HasWeakDerivLoc v (g i) [i] U) :
    ∀ x ∈ U, HasFDerivAt v (∑ i : Fin n, g i x • dualBasis n i) x := by
  classical
  intro x hx
  -- ── 截断：`χ ≡ 1` 于 `closedBall x (ε/2)`，`tsupport χ ⊆ U`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hρ : 0 < ε / 2 := by linarith
  have hKsub : Metric.closedBall x (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hK : IsCompact (Metric.closedBall x (ε / 2)) := isCompact_closedBall x _
  obtain ⟨V, hVo, hKV, -, χ, hχcd, hχc, hχs, -, -, hχV⟩ :=
    exists_smoothPartitionOfUnity_compact hU hK hKsub
  -- ── `χv` 的全部全局弱导数
  have hmul : ∀ i, HasWeakDeriv (fun y => χ y * v y)
      (fun y => χ y * g i y + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * v y) i := by
    intro i
    obtain ⟨hLIv, hLIg, hwk⟩ := hasWeakDerivLoc_one_iff.mp (h i)
    exact extHasWeakDerivOn.hasWeakDeriv_mul hU hLIv hLIg hwk hχcd hχs
  -- ── 相关函数全局连续
  have hcont1 : Continuous (fun y => χ y * v y) :=
    ext_continuous_mul_of_continuousOn hU hv hχcd hχs
  have hcont2 : ∀ i, Continuous
      (fun y => χ y * g i y + (fderiv ℝ χ y) (EuclideanSpace.single i 1) * v y) := by
    intro i
    have hdχ : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) :=
      ext_contDiff_fderiv_apply hχcd _
    have hdχs : tsupport (fun y => (fderiv ℝ χ y) (EuclideanSpace.single i 1)) ⊆ U :=
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hχs
    exact (ext_continuous_mul_of_continuousOn hU (hg i) hχcd hχs).add
      (ext_continuous_mul_of_continuousOn hU hv hdχ hdχs)
  -- ── 对 `χv` 用全局定理
  have hglob := hasFDerivAt_of_hasWeakDeriv_continuous hmul hcont1 hcont2 x
  -- ── 在 `x` 处化简导数：`χ x = 1`、`∂χ x = 0`
  have hxV : x ∈ V := hKV (Metric.mem_closedBall_self (le_of_lt hρ))
  have hχx : χ x = 1 := hχV x hxV
  have hdχx : ∀ i, (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0 := by
    intro i
    have hev : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [hVo.mem_nhds hxV] with y hy
      exact hχV y hy
    rw [Filter.EventuallyEq.fderiv_eq hev]
    simp
  have hL : (∑ i : Fin n, (χ x * g i x
        + (fderiv ℝ χ x) (EuclideanSpace.single i 1) * v x) • dualBasis n i)
      = ∑ i : Fin n, g i x • dualBasis n i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hχx, hdχx i, one_mul, zero_mul, add_zero]
  rw [hL] at hglob
  -- ── 在 `χ ≡ 1` 的邻域上把 `χv` 换回 `v`
  refine hglob.congr_of_eventuallyEq ?_
  filter_upwards [hVo.mem_nhds hxV] with y hy
  show v y = χ y * v y
  rw [hχV y hy, one_mul]

/-! ## 4. 环境 8 的「特别地」：`v ∈ C¹(U)` -/

/-- **`v ∈ C¹(U)`**（`section-02.tex:466-469`）：若 `v` 在 `U` 上连续、且对每个
`i = 1, …, n`，`v` 关于 `x_i` 的弱导数 `g i` 存在且在 `U` 上连续，则
`ContDiffOn ℝ 1 v U`（即 `v` 在 `U` 上连续可微，且其导数为
`∑ i, g i x • dualBasis n i`）。

拼装：`f' := fun x => ∑ i, g i x • dualBasis n i` 在 `U` 上连续；
逐点 `HasFDerivAt v (f' x) x` 由 `hasFDerivAt_of_hasWeakDerivLoc` 给出；
对开集 `U` 用 `contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn`（`n = 0`）。 -/
theorem contDiffOn_one_of_hasWeakDerivLoc
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContinuousOn v U) (hg : ∀ i, ContinuousOn (g i) U)
    (h : ∀ i, HasWeakDerivLoc v (g i) [i] U) :
    ContDiffOn ℝ 1 v U := by
  classical
  have hfd := hasFDerivAt_of_hasWeakDerivLoc hU hv hg h
  -- `f' = ∑ i, g i • dualBasis i` 在 `U` 上连续
  have hcont : ContinuousOn
      (fun x => ∑ i : Fin n, g i x • dualBasis n i) U := by
    have hterm : ∀ i : Fin n, ContinuousOn
        (fun x => g i x • dualBasis n i) U := fun i =>
      (hg i).smul continuousOn_const
    have : ∀ s : Finset (Fin n), ContinuousOn
        (fun x => ∑ i ∈ s, g i x • dualBasis n i) U := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a s ha ih =>
          have heq : (fun x => ∑ i ∈ insert a s, g i x • dualBasis n i)
              = fun x => g a x • dualBasis n a + ∑ i ∈ s, g i x • dualBasis n i := by
            funext x
            rw [Finset.sum_insert ha]
          rw [heq]
          exact (hterm a).add ih
    simpa using this Finset.univ
  change ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) v U
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := (0 : WithTop ℕ∞))
    hU.uniqueDiffOn]
  refine ⟨by simp, fun x => ∑ i : Fin n, g i x • dualBasis n i, ?_,
    fun x hx => (hfd x hx).hasFDerivWithinAt⟩
  rwa [contDiffOn_zero]

end LeanProject.PDE
