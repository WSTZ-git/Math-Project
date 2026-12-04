import MathNote.PDE.Trace.TraceLayer3

/-!
# `ℒ^{n-1} → ℋ^{n-1}` 的下界（`traceOperatorCore_kernel` 的 `⇐` 方向，第 2 项）

本文件为 `TraceKernel.traceOperatorCore_kernel` 的 `⇐` 方向提供**第 2 项**：
把坐标卡图像上的**参数 Lebesgue 积分**抬成**曲面测度** `σ = ℋ^{n-1}⌊∂U` 上的积分。
这是 `trace_lintegral_frontier_chart_le_uniform` 的**反方向**——后者给出 `σ ≤ C·ℒ`，
本文件给出 `ℒ ≤ C·σ`，两者合起来说明同一张卡内 `σ` 与图像参数测度互相绝对连续。

## 内容

* `traceProjCoord`：去掉第 `i` 个坐标的投影 `π : ℝ^{m+1} → ℝ^m`，及其
  `1`-Lipschitz 性（`traceProjCoord_lipschitzWith`）与 `π ∘ γ = id`
  （`traceProjCoord_graphParam`）；
* `trace_map_graphParam_le_hausdorff`：**测度层面的下界**，`γ_* ℒ^m ≤ c · ℋ^m`；
* `trace_lintegral_graphParam_le_hausdorff`：**积分层面的下界**，对一切可测 `h ≥ 0`，
  `∫_T h ∘ γ dℒ^m ≤ c ∫_S h dℋ^m`（`T = γ ⁻¹' S`）；
* `trace_lintegral_isometry_image`：等距变换下 `ℋ^d` 的积分不变；
* `trace_lintegral_chart_ge_surface`：**第 2 项的结论**，`traceSurfaceMeasure` 形式；
* `trace_lintegral_antitone_tendsto_zero`：**第 3 项所需的测度论引理**
  （递减到零测集的集列上 `∫⁻` 趋于零）。

## 为什么需要常数 `traceHausdorffFactor`

`Trace.lean` 中的 `trace_hausdorffMeasure_eq_factor_inv_mul` 给出
`ℋ^m s = c⁻¹ · ℒ^m s`（`c = traceHausdorffFactor m`，`AddHaar` 标量因子），
故 `ℒ^m = c · ℋ^m`。本文件的全部常数都由此产生。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal NNReal Pointwise

namespace LeanProject.PDE

variable {m : ℕ}

/-! ## 一、去掉一个坐标的投影 `π` -/

/-- 去掉第 `i` 个坐标的投影 `π : ℝ^{m+1} → ℝ^m`，即 `π z = (z_j)_{j ≠ i}`。 -/
noncomputable def traceProjCoord (i : Fin (m + 1)) (z : traceRn (m + 1)) : traceRn m :=
  WithLp.toLp 2 (i.removeNth z.ofLp)

/-- `π` 的坐标公式。 -/
theorem traceProjCoord_apply (i : Fin (m + 1)) (z : traceRn (m + 1)) (j : Fin m) :
    traceProjCoord (m := m) i z j = z (i.succAbove j) := rfl

/-- **`π ∘ γ = id`**：图形参数化的像在投影下回复原参数。 -/
theorem traceProjCoord_graphParam (i : Fin (m + 1)) (f : traceRn (m + 1) → ℝ)
    (y : traceRn m) : traceProjCoord (m := m) i (traceGraphParam (m := m) i f y) = y := by
  refine PiLp.ext fun j => ?_
  rw [traceProjCoord_apply, traceGraphParam_apply, bndPoint_apply_succAbove]

/-- `π` 与减法的交换性。 -/
theorem traceProjCoord_sub (i : Fin (m + 1)) (a b : traceRn (m + 1)) :
    traceProjCoord (m := m) i a - traceProjCoord (m := m) i b
      = traceProjCoord (m := m) i (a - b) := by
  refine PiLp.ext fun j => ?_
  simp only [traceProjCoord_apply, PiLp.sub_apply]

/-- **投影是 `1`-Lipschitz 的**。这是第 2 项的核心几何事实：去掉一个坐标不增大距离，
故 `ℋ^m (π '' A) ≤ ℋ^m A`。 -/
theorem traceProjCoord_lipschitzWith (i : Fin (m + 1)) :
    LipschitzWith 1 (traceProjCoord (m := m) i) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_eq_norm, NNReal.coe_one, one_mul, dist_eq_norm, traceProjCoord_sub]
  exact trace_norm_removeNth_le i (a - b)

/-! ## 二、图像测度的下界 -/

/-- **图像测度的下界（测度层面）**：图形参数化 `γ` 推前的 `m` 维 Lebesgue 测度被
`ℋ^m` 控制（常数 `traceHausdorffFactor m`）。

证明：对可测 `B`，`γ ⁻¹' B = π '' (B ∩ range γ)`（用 `π ∘ γ = id`），故
`γ_* ℒ^m (B) = ℒ^m (π '' (B ∩ range γ)) = c · ℋ^m (π '' (B ∩ range γ))`
`≤ c · ℋ^m (B ∩ range γ) ≤ c · ℋ^m B`（`π` 是 `1`-Lipschitz 的）。 -/
theorem trace_map_graphParam_le_hausdorff {i : Fin (m + 1)} {f : traceRn (m + 1) → ℝ}
    (hf : Continuous f) :
    Measure.map (traceGraphParam (m := m) i f) volume
      ≤ traceHausdorffFactor m • Measure.hausdorffMeasure (m : ℝ) := by
  classical
  set gamma := traceGraphParam (m := m) i f with hgammadef
  have hgmeas : Measurable gamma := (continuous_traceGraphParam hf).measurable
  rw [Measure.le_iff]
  intro B hB
  rw [Measure.map_apply hgmeas hB]
  rw [smul_apply, smul_eq_mul]
  -- `γ ⁻¹' B = π '' (B ∩ range γ)`
  have hpre : gamma ⁻¹' B = traceProjCoord (m := m) i '' (B ∩ Set.range gamma) := by
    ext t
    constructor
    · intro ht
      exact ⟨gamma t, ⟨ht, Set.mem_range_self t⟩, traceProjCoord_graphParam i f t⟩
    · rintro ⟨z, ⟨hzB, t', rfl⟩, hzt⟩
      have h2 : traceProjCoord (m := m) i (gamma t') = t' := traceProjCoord_graphParam i f t'
      show gamma t ∈ B
      rw [← hzt, h2]
      exact hzB
  rw [hpre]
  -- `ℒ^m = c · ℋ^m`
  have hfactor : volume (traceProjCoord (m := m) i '' (B ∩ Set.range gamma))
      = traceHausdorffFactor m *
        Measure.hausdorffMeasure (m : ℝ)
          (traceProjCoord (m := m) i '' (B ∩ Set.range gamma)) := by
    have h := trace_hausdorffMeasure_eq_factor_inv_mul m
      (traceProjCoord (m := m) i '' (B ∩ Set.range gamma))
    have hc0 : traceHausdorffFactor m ≠ 0 := traceHausdorffFactor_ne_zero m
    have hct : traceHausdorffFactor m ≠ ⊤ := traceHausdorffFactor_ne_top m
    rw [h, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
  rw [hfactor]
  -- 投影的 `1`-Lipschitz 性
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  refine (LipschitzWith.hausdorffMeasure_image_le
    (traceProjCoord_lipschitzWith i) (by positivity : (0 : ℝ) ≤ (m : ℝ)) _).trans ?_
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul]
  exact measure_mono (Set.inter_subset_left)

/-- **图像测度的下界（积分层面）**：对任意可测 `h : ℝ^{m+1} → ℝ≥0∞` 与可测集 `S`，
图像参数空间上的积分被 `ℋ^m⌊S` 上的积分控制。 -/
theorem trace_lintegral_graphParam_le_hausdorff {i : Fin (m + 1)} {f : traceRn (m + 1) → ℝ}
    (hf : Continuous f)
    {h : traceRn (m + 1) → ℝ≥0∞} (hh : Measurable h)
    {S : Set (traceRn (m + 1))} (hS : MeasurableSet S) :
    ∫⁻ t in (traceGraphParam (m := m) i f) ⁻¹' S, h (traceGraphParam (m := m) i f t) ∂volume
      ≤ traceHausdorffFactor m * ∫⁻ y in S, h y ∂Measure.hausdorffMeasure (m : ℝ) := by
  classical
  set gamma := traceGraphParam (m := m) i f with hgammadef
  have hgmeas : Measurable gamma := (continuous_traceGraphParam hf).measurable
  have hSmeas : Measurable (S.indicator h) := hh.indicator hS
  -- 左端改写成 `S.indicator h` 沿 `γ` 的积分
  have hleft : ∫⁻ t in gamma ⁻¹' S, h (gamma t) ∂volume
      = ∫⁻ t, (S.indicator h) (gamma t) ∂volume := by
    rw [← lintegral_indicator (hS.preimage hgmeas) (fun t => h (gamma t))]
    refine lintegral_congr fun t => ?_
    rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage]
  rw [hleft, ← lintegral_map hSmeas hgmeas]
  calc ∫⁻ y, (S.indicator h) y ∂Measure.map gamma volume
      ≤ ∫⁻ y, (S.indicator h) y
          ∂(traceHausdorffFactor m • Measure.hausdorffMeasure (m : ℝ)) :=
        lintegral_mono' (trace_map_graphParam_le_hausdorff hf) le_rfl
    _ = traceHausdorffFactor m *
          ∫⁻ y, (S.indicator h) y ∂Measure.hausdorffMeasure (m : ℝ) := by
        rw [lintegral_smul_measure]
        rfl
    _ = traceHausdorffFactor m *
          ∫⁻ y in S, h y ∂Measure.hausdorffMeasure (m : ℝ) := by
        rw [lintegral_indicator hS h]

/-! ## 三、等距变换下 `ℋ^d` 的积分不变 -/

/-- **等距变换下 `ℋ^d` 的积分不变**（限在可测集上）：
对线性等距 `e`、可测集 `S`、可测 `h ≥ 0`，
`∫_{e '' S} h dℋ^d = ∫_S h ∘ e dℋ^d`。 -/
theorem trace_lintegral_isometry_image {d : ℝ} {k : ℕ}
    (e : traceRn k ≃ₗᵢ[ℝ] traceRn k) {S : Set (traceRn k)} (hS : MeasurableSet S)
    {h : traceRn k → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y in S, h (e y) ∂Measure.hausdorffMeasure d
      = ∫⁻ z in e '' S, h z ∂Measure.hausdorffMeasure d := by
  classical
  have hemeas : Measurable e := e.continuous.measurable
  have hmap : Measure.map e (Measure.hausdorffMeasure d : Measure (traceRn k))
      = Measure.hausdorffMeasure d := by
    ext B hB
    rw [Measure.map_apply hemeas hB]
    have hpre : e ⁻¹' B = e.symm '' B := by
      ext y
      constructor
      · intro hy
        exact ⟨e y, hy, e.symm_apply_apply y⟩
      · rintro ⟨z, hz, rfl⟩
        simpa using hz
    rw [hpre]
    exact e.symm.toIsometryEquiv.hausdorffMeasure_image d B
  have hpt : (fun y => (S.indicator (fun y => h (e y))) y)
      = fun y => ((e '' S).indicator h) (e y) := by
    funext y
    by_cases hy : y ∈ S
    · have hy' : e y ∈ e '' S := ⟨y, hy, rfl⟩
      simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : e y ∉ e '' S := by
        rintro ⟨z, hz, hzy⟩
        exact hy (by rw [← e.injective hzy]; exact hz)
      simp only [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  have hpre' : e.symm ⁻¹' S = e '' S := by
    ext z
    constructor
    · intro hz
      exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  have hS' : MeasurableSet (e '' S) :=
    hpre' ▸ hS.preimage e.symm.continuous.measurable
  rw [← lintegral_indicator hS (fun y => h (e y))]
  rw [hpt]
  rw [← lintegral_map (f := fun z => ((e '' S).indicator h) z) (hh.indicator hS') hemeas]
  rw [hmap]
  exact lintegral_indicator hS' h

/-! ## 四、第 2 项的结论：`traceSurfaceMeasure` 形式 -/

/-- **第 2 项的结论**：坐标卡图像上的参数积分被曲面测度 `σ = ℋ^m⌊∂U` 上的积分控制。

设 `e` 是线性等距、`f` 是 `C¹` 函数，且 `e` 把 `∂U ∩ ball x r` 拉平成 `f` 的图像在
`ball (e x) r` 内的部分（即 `hb`，`traceChartCover.image_frontier` 提供的形式），则对
任意可测 `h : ℝ^{m+1} → ℝ≥0∞`，

`∫_{t ∈ γ⁻¹'(graph ∩ ball)} h (e.symm (γ t)) dℒ^m ≤ c · ∫_{∂U ∩ ball x r} h dσ`。

这正是截断误差估计中**边界项**所需的估计：`δ_m ∫_{∂U}|a_m|^p dσ` 会被
`δ_m^{1-p}‖tr a_m‖^p_{L^p(σ)}` 控制（见 `TraceLayer2.trace_traceSmoothLp_tendsto_zero`）。 -/
theorem trace_lintegral_chart_ge_surface {U : Set (traceRn (m + 1))} {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {r : ℝ} {f : traceRn (m + 1) → ℝ}
    {x : traceRn (m + 1)} (hf : ContDiff ℝ 1 f)
    (hb : e '' (frontier U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r)
    {h : traceRn (m + 1) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ t in (traceGraphParam (m := m) i f) ⁻¹'
          ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r),
        h (e.symm (traceGraphParam (m := m) i f t)) ∂volume
      ≤ traceHausdorffFactor m *
          ∫⁻ z in frontier U ∩ Metric.ball x r, h z ∂(traceSurfaceMeasure U) := by
  classical
  set S : Set (traceRn (m + 1)) := {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r
    with hSdef
  have hSclosed : IsClosed {y : traceRn (m + 1) | y i = f y} :=
    isClosed_eq (by fun_prop) hf.continuous
  have hSmeas : MeasurableSet S := hSclosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hh' : Measurable fun y : traceRn (m + 1) => h (e.symm y) :=
    hh.comp e.symm.continuous.measurable
  -- 第一步：图像参数积分 → 图像上的 `ℋ^m` 积分
  have hstep1 := trace_lintegral_graphParam_le_hausdorff (m := m) (i := i) (f := f)
    hf.continuous hh' hSmeas
  -- 第二步：等距换元 `e.symm`
  have hstep2 := trace_lintegral_isometry_image (d := (m : ℝ))
    (e := e.symm) (S := S) hSmeas (h := h) hh
  -- 第三步：`ℋ^m⌊S` 的像就是 `σ`
  have himg : e.symm '' S = frontier U ∩ Metric.ball x r := by
    rw [← hb]
    rw [Set.image_image]
    have hid : (fun y : traceRn (m + 1) => e.symm (e y)) = id := by
      funext y
      simp
    rw [hid, Set.image_id]
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hsurf : ∫⁻ z in frontier U ∩ Metric.ball x r, h z ∂(traceSurfaceMeasure U)
      = ∫⁻ z in frontier U ∩ Metric.ball x r, h z ∂Measure.hausdorffMeasure (m : ℝ) := by
    rw [traceSurfaceMeasure, hcast,
      Measure.restrict_restrict_of_subset (Set.inter_subset_left)]
  rw [hsurf, ← himg, ← hstep2]
  exact hstep1

/-! ## 五、第 3 项所需的测度论引理：递减集列上的积分趋于零

组装阶段需要 `∫_{U ∩ {d < δ_m}} |∇a_m|^p → 0`（`δ_m → 0`）。这是「非负可积函数在
递减到零测集的集列上的积分趋于零」这一标准事实。由 lintegral 的**绝对连续性**
（`exists_pos_setLIntegral_lt_of_measure_lt`）与集合测度的**上连续性**
（`tendsto_measure_iInter_atTop`）拼接而成。 -/

/-- **递减到零测集的集列上的 `∫⁻` 趋于零**。

设 `f : α → ℝ≥0∞` 有有限积分（**不要求**可测：`∫⁻` 是外积分意义下的），
`A : ℕ → Set α` 可测、递减，某个 `A m` 有有限测度，且 `μ (⋂ m, A m) = 0`，
则 `∫⁻_{x ∈ A m} f x ∂μ → 0`。

应用：`A m = U ∩ {d < δ_m}`（`δ_m → 0`、`U` 开故 `⋂ = U ∩ {d = 0} = ∅`）、
`f = |∇a_m|^p` 的公共控制（或对每个 `m` 单独应用）。 -/
theorem trace_lintegral_antitone_tendsto_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hfin : ∫⁻ x, f x ∂μ ≠ ⊤)
    {A : ℕ → Set α} (hA : ∀ m, NullMeasurableSet (A m) μ) (hanti : Antitone A)
    (hmu : ∃ m, μ (A m) ≠ ⊤) (hzero : μ (⋂ m, A m) = 0) :
    Tendsto (fun m => ∫⁻ x in A m, f x ∂μ) atTop (nhds 0) := by
  classical
  refine (tendsto_order (f := fun m => ∫⁻ x in A m, f x ∂μ) (a := (0 : ℝ≥0∞))).2
    ⟨?_, ?_⟩
  · intro b hb
    exact absurd hb (not_lt.mpr bot_le)
  · intro b hb
    obtain ⟨δ, hδ0, hδ⟩ :=
      exists_pos_setLIntegral_lt_of_measure_lt (μ := μ) hfin (ε := b) (ne_of_gt hb)
    have hmu' : Tendsto (fun m => μ (A m)) atTop (nhds 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ) (s := A) hA hanti hmu
      rw [hzero] at h
      exact h
    have hev : ∀ᶠ m in atTop, μ (A m) < δ := hmu' (Iio_mem_nhds hδ0)
    filter_upwards [hev] with m hm
    exact hδ (A m) hm

/-- 参数空间的**剪切** `(t, s) ↦ (t, F t + s)`。 -/
noncomputable def traceShear (F : traceRn m → ℝ) (q : traceRn m × ℝ) : traceRn m × ℝ :=
  (q.1, F q.1 + q.2)

/-- 剪切的逆 `(t, s) ↦ (t, s - F t)`。 -/
noncomputable def traceShearInv (F : traceRn m → ℝ) (q : traceRn m × ℝ) : traceRn m × ℝ :=
  (q.1, q.2 - F q.1)

theorem traceShearInv_traceShear (F : traceRn m → ℝ) (q : traceRn m × ℝ) :
    traceShearInv F (traceShear F q) = q := by
  simp [traceShearInv, traceShear]

theorem traceShear_traceShearInv (F : traceRn m → ℝ) (q : traceRn m × ℝ) :
    traceShear F (traceShearInv F q) = q := by
  simp [traceShearInv, traceShear]

theorem measurable_traceShear {F : traceRn m → ℝ} (hF : Measurable F) :
    Measurable (traceShear F) :=
  measurable_fst.prodMk ((hF.comp measurable_fst).add measurable_snd)

theorem measurable_traceShearInv {F : traceRn m → ℝ} (hF : Measurable F) :
    Measurable (traceShearInv F) :=
  measurable_fst.prodMk (measurable_snd.sub (hF.comp measurable_fst))

/-- **剪切保测**：`(t, s) ↦ (t, F t + s)` 保持 `volume.prod volume`。

证明：Tonelli 把乘积测度化为迭代积分，再对每个 `t` 用 Lebesgue 测度的平移不变性
`measure_preimage_add`（沿 `s` 方向平移 `F t`）。 -/
theorem measurePreserving_traceShear {F : traceRn m → ℝ} (hF : Measurable F) :
    MeasurePreserving (traceShear F) (volume.prod volume) volume := by
  refine ⟨measurable_traceShear hF, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_traceShear hF) hA]
  rw [show (volume : Measure (traceRn m × ℝ)) = volume.prod volume from rfl]
  rw [Measure.prod_apply (hA.preimage (measurable_traceShear hF)), Measure.prod_apply hA]
  refine lintegral_congr fun t => ?_
  have hset : Prod.mk t ⁻¹' (traceShear F ⁻¹' A)
      = (fun s : ℝ => F t + s) ⁻¹' (Prod.mk t ⁻¹' A) := rfl
  rw [hset]
  exact measure_preimage_add volume (F t) (Prod.mk t ⁻¹' A)

/-- **图坐标卡参数化** `Φ = traceChartParam i e ∘ shear`：
`(t, s) ↦ e.symm (bndPoint i (F t + s) t)`。这是「以图像 `yᵢ = F t` 为基准的板层」的
参数化；`s = 0` 时落在图像 `e.symm ∘ traceGraphParam i f` 上（`F t = f (bndPoint i 0 t)` 时）。 -/
noncomputable def traceGraphChartParam (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (F : traceRn m → ℝ)
    (q : traceRn m × ℝ) : traceRn (m + 1) :=
  traceChartParam i e (traceShear F q)

@[simp] theorem traceGraphChartParam_apply (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (F : traceRn m → ℝ)
    (t : traceRn m) (s : ℝ) :
    traceGraphChartParam i e F (t, s) = e.symm (bndPoint (n := m) i (F t + s) t.ofLp) := rfl

/-- 图坐标卡参数化的逆。 -/
noncomputable def traceGraphChartParamInv (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (F : traceRn m → ℝ)
    (z : traceRn (m + 1)) : traceRn m × ℝ :=
  traceShearInv F (traceChartParamInv i e z)

theorem traceGraphChartParamInv_traceGraphChartParam (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (F : traceRn m → ℝ)
    (q : traceRn m × ℝ) :
    traceGraphChartParamInv i e F (traceGraphChartParam i e F q) = q := by
  rw [traceGraphChartParamInv, traceGraphChartParam, traceChartParamInv_traceChartParam,
    traceShearInv_traceShear]

theorem traceGraphChartParam_traceGraphChartParamInv (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (F : traceRn m → ℝ)
    (z : traceRn (m + 1)) :
    traceGraphChartParam i e F (traceGraphChartParamInv i e F z) = z := by
  rw [traceGraphChartParam, traceGraphChartParamInv, traceShear_traceShearInv,
    traceChartParam_traceChartParamInv]

theorem measurable_traceGraphChartParam (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) {F : traceRn m → ℝ} (hF : Measurable F) :
    Measurable (traceGraphChartParam i e F) :=
  (measurable_traceChartParam i e).comp (measurable_traceShear hF)

theorem measurable_traceGraphChartParamInv (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) {F : traceRn m → ℝ} (hF : Measurable F) :
    Measurable (traceGraphChartParamInv i e F) :=
  (measurable_traceShearInv hF).comp (measurable_traceChartParamInv i e)

/-- **剪切后的坐标卡参数化保测**。 -/
theorem measurePreserving_traceGraphChartParam (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) {F : traceRn m → ℝ} (hF : Measurable F) :
    MeasurePreserving (traceGraphChartParam i e F) (volume.prod volume) volume :=
  (measurePreserving_traceChartParam i e).comp (measurePreserving_traceShear hF)

/-- **`s = 0` 落在图像上**：取 `F t = f (bndPoint i 0 t)`，则
`Φ (t, 0) = e.symm (traceGraphParam i f t)`，即曲线 `t ↦ Φ(t,0)` 就是拉平后的边界图像。 -/
theorem traceGraphChartParam_zero (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (f : traceRn (m + 1) → ℝ)
    (t : traceRn m) :
    traceGraphChartParam i e (fun t => f (bndPoint (n := m) i 0 t.ofLp)) (t, 0)
      = e.symm (traceGraphParam (m := m) i f t) := by
  rw [traceGraphChartParam_apply, add_zero, ← traceGraphParam_apply]

/-- **图上的板层估计（带边界值项）**：`trace_layer_param_le_trace` 用于剪切后的坐标卡
参数化 `Φ = traceGraphChartParam i e F`。

这是第 1 项的**参数化核心**：左端是「图像上方厚度 `δ` 的板层」上的 `L^p` 质量，
右端是边界值项 `δ ∫_T |g ∘ Φ(·,0)|^p` 与法向导数项 `δ^p ∫_板层 |W|^p`。
边界值项由 `trace_lintegral_chart_ge_surface` 控制，法向导数项由
`Φ '' (T × (0,δ)) ⊆ U ∩ ball x r` 放大到 `U` 上。 -/
theorem trace_layer_graphChart_le_trace {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {F : traceRn m → ℝ} (hF : Measurable F)
    {g : traceRn (m + 1) → ℝ} (hg : Measurable g)
    {W : traceRn (m + 1) → ℝ} (hW : Measurable W)
    {T : Set (traceRn m)} (hT : MeasurableSet T)
    (hac : ∀ᵐ t ∂(volume.restrict T),
      AbsolutelyContinuousOnInterval (fun s => g (traceGraphChartParam i e F (t, s))) 0 δ)
    (hderiv : ∀ᵐ t ∂(volume.restrict T),
      (fun s => deriv (fun s => g (traceGraphChartParam i e F (t, s))) s)
        =ᵐ[volume.restrict (Set.Ioo 0 δ)]
          (fun s => W (traceGraphChartParam i e F (t, s))))
    (hLq : ∀ᵐ t ∂(volume.restrict T), IntegrableOn
      (fun s => |deriv (fun s => g (traceGraphChartParam i e F (t, s))) s| ^ p.toReal)
      (Set.Ioo 0 δ) volume) :
    ∫⁻ z in traceGraphChartParam i e F '' (T ×ˢ Set.Ioo 0 δ),
        ENNReal.ofReal |g z| ^ p.toReal
      ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
        ((ENNReal.ofReal δ *
            ∫⁻ t in T, ENNReal.ofReal |g (traceGraphChartParam i e F (t, 0))| ^ p.toReal)
          + ENNReal.ofReal (δ ^ p.toReal) *
            ∫⁻ z in traceGraphChartParam i e F '' (T ×ˢ Set.Ioo 0 δ),
              ENNReal.ofReal |W z| ^ p.toReal) :=
  trace_layer_param_le_trace (m := m) (p := p) hp hptop hδ
    (measurePreserving_traceGraphChartParam i e hF)
    (traceGraphChartParamInv_traceGraphChartParam i e F)
    (traceGraphChartParam_traceGraphChartParamInv i e F)
    (measurable_traceGraphChartParamInv i e hF)
    hg hW hT hac hderiv hLq

/-- **图板层落在 `U ∩ ball x r` 内**（第 1 项的两条几何包含之一）。

设 `e` 把 `U ∩ ball x r` 拉平成造形 `{f < yᵢ}`（`hU`）、`f` 沿第 `i` 个坐标不变
（`hfinv`）。若 `T` 的参数点落在图像 `e.symm '' ∂U` 的半径 `r/2` 部分内
（即 `γ t ∈ {yᵢ = f y} ∩ ball (e x) (r/2)`），则剪切坐标卡参数化
`Φ(t,s) = e.symm (bndPoint i (F t + s) t)`（`F t = f (bndPoint i 0 t)`）在
`T × (0,δ)`（`δ ≤ r/2`）上的像落在 `U ∩ ball x r` 内。

证明：`y = bndPoint i (F t + s) t` 满足 `f y = F t < F t + s = y i`（造形条件），
且 `dist (y, e x) ≤ s + dist (γ t, e x) < δ + r/2 ≤ r`。 -/
theorem traceGraphChartParam_image_subset {U : Set (traceRn (m + 1))} {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {r : ℝ} {f : traceRn (m + 1) → ℝ}
    {x : traceRn (m + 1)}
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • bndAxisDir i) = f y)
    (hU : e '' (U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | f y < y i} ∩ Metric.ball (e x) r)
    {T : Set (traceRn m)} {δ : ℝ} (hδr : δ ≤ r / 2)
    (hT : T ⊆ (traceGraphParam (m := m) i f) ⁻¹'
      ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) (r / 2))) :
    traceGraphChartParam i e (fun t => f (bndPoint (n := m) i 0 t.ofLp))
        '' (T ×ˢ Set.Ioo 0 δ) ⊆ U ∩ Metric.ball x r := by
  classical
  rintro z ⟨q, ⟨hqT, hqs⟩, hzq⟩
  rw [← hzq]
  obtain ⟨t, s⟩ := q
  simp only [Set.mem_Ioo] at hqs
  obtain ⟨hs0, hsδ⟩ := hqs
  set F : traceRn m → ℝ := fun t => f (bndPoint (n := m) i 0 t.ofLp) with hFdef
  have htT : traceGraphParam (m := m) i f t ∈ Metric.ball (e x) (r / 2) := by
    have h := hT hqT
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
    exact h.2
  -- `γ t = bndPoint i (F t) t`
  have hgam : traceGraphParam (m := m) i f t = bndPoint (n := m) i (F t) t.ofLp := by
    rw [hFdef, traceGraphParam_apply]
  set y : traceRn (m + 1) := bndPoint (n := m) i (F t + s) t.ofLp with hydef
  have hz : traceGraphChartParam i e F (t, s) = e.symm y := by
    rw [traceGraphChartParam_apply, hydef]
  rw [hz]
  have hyshape : f y < y i := by
    have h1 : y = bndPoint (n := m) i 0 t.ofLp + (F t + s) • bndAxisDir i := by
      rw [hydef, bndPoint_eq_base_add]
    have h2 : f y = f (bndPoint (n := m) i 0 t.ofLp) := by
      rw [h1, hfinv]
    have h3 : y i = F t + s := by
      rw [hydef, bndPoint_apply_same]
    rw [h2, h3]
    have h4 : F t = f (bndPoint (n := m) i 0 t.ofLp) := rfl
    linarith
  have hyball : y ∈ Metric.ball (e x) r := by
    have h1 : y = traceGraphParam (m := m) i f t + s • bndAxisDir i := by
      rw [hydef, hgam, bndPoint_eq_add (n := m) i (F t) (F t + s) t.ofLp]
      congr 2
      ring
    have hnorm : ‖bndAxisDir (n := m) i‖ = 1 := by simp [bndAxisDir]
    have h3 : dist (traceGraphParam (m := m) i f t + s • bndAxisDir i)
        (traceGraphParam (m := m) i f t) = s := by
      rw [dist_eq_norm]
      have hsub : traceGraphParam (m := m) i f t + s • bndAxisDir i - traceGraphParam (m := m) i f t
          = s • bndAxisDir i := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hnorm, mul_one]
    have h2 : dist (traceGraphParam (m := m) i f t + s • bndAxisDir i) (e x)
        ≤ dist (traceGraphParam (m := m) i f t + s • bndAxisDir i)
            (traceGraphParam (m := m) i f t)
          + dist (traceGraphParam (m := m) i f t) (e x) := dist_triangle _ _ _
    rw [h1, Metric.mem_ball]
    rw [h3] at h2
    have h4 : dist (traceGraphParam (m := m) i f t) (e x) < r / 2 := htT
    linarith
  have hmem : y ∈ e '' (U ∩ Metric.ball x r) := by
    rw [hU]
    exact ⟨hyshape, hyball⟩
  obtain ⟨w, hw, hwe⟩ := hmem
  rw [← hwe, LinearIsometryEquiv.symm_apply_apply]
  exact hw

end LeanProject.PDE
