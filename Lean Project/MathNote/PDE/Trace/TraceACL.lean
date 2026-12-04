import MathNote.PDE.Tools.NormalACL

/-!
# 沿坐标卡法向的 ACL 与板层估计（`Trace.lean` 中 `traceOperatorCore_kernel` 的 `⇐` 方向专用）

## 用途

`Trace.lean` 中 `traceOperatorCore_kernel` 的 `⇐` 方向要求
`tr u = 0 ⟹ u ∈ W^{k,p}_0(U)`，其分析核心是**边界层估计**：沿拉平坐标
`traceChartParam i e` 的法向，把 `u` 用其法向弱导数控制（常数 `δ^p`）。
`TraceLayer.lean` 已把这一步化为一元板层估计 `trace_layer_chart_le`，但它的假设
（沿法向切片的绝对连续性、导数等于法向弱导数）要求函数在**坐标卡法向**上 ACL，
而 `NormalACL.lean` 只给出沿**标准坐标方向** `eᵢ` 的 ACL。

本文件补上这座桥，分两块：

## 一、沿任意方向的弱导数与坐标卡法向的 ACL

* `traceHasWeakDerivDir`：`G` 是 `u` 沿方向 `w` 的弱导数（定义与 `HasWeakDeriv` 平行，
  只是把 `eᵢ` 换成任意 `w`）；
* `traceHasWeakDerivDir_of_coord`：**坐标弱导数的线性组合**。若 `u` 沿每个坐标方向
  `eᵢ` 都有弱导数 `gᵢ`，则沿任意方向 `w` 有弱导数 `∑ i, w i * gᵢ`；
* `trace_locallyIntegrable_comp_isometry`：局部可积性在等距换元下不变；
* `trace_hasWeakDeriv_comp_isometryEquiv`：**等距换元下的弱导数**。若 `G` 是 `u` 沿
  `e.symm eᵢ` 的弱导数，则 `G ∘ e.symm` 是 `u ∘ e.symm` 沿 `eᵢ` 的弱导数；
* `trace_sliceAt_eq_chartParam`：`sliceAt` 与 `traceChartParam` 的对接
  `e.symm (sliceAt i x s) = traceChartParam i e (transCoord i x, s)`；
* `trace_ae_slice_acl_chart`（**第 1 步**）：把 `NormalACL.nacl_ae_slice_acl` 的
  「`a.e. x` 沿标准方向 ACL」搬到「`a.e. t` 沿坐标卡法向 ACL」，即对几乎每个切向参数
  `t`，`s ↦ u (traceChartParam i e (t, s))` 有绝对连续代表元 `F`，
  `F' =ᵐ G ∘ traceChartParam i e (t, ·)`。

## 二、板层不等式从 AC 代表元传回原函数

* `trace_layer_chart_le_of_ac`（**第 2 步**）：`TraceLayer.trace_layer_chart_le` 的
  「代表元」版本：把假设从「`g ∘ traceChartParam i e (t, ·)` 本身绝对连续」放宽为
  「存在绝对连续代表元 `F`」，结论仍对 `g` 本身成立。理由：`F =ᵐ g ∘ Φ(t, ·)` 使两者
  沿切片的 `L^p` 积分相同，故板层质量相同。

## 与 `⇐` 方向的剩余距离

本文件给出第 1、2 步。缺口只剩「法向零点 `F 0 = 0`」：它来自迹为零，需要先把抽象假设
`T.toFun u is =ᵐ 0` 与规范迹 `traceClass` 对齐（即 (1)(2) 唯一决定 `T`）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {m : ℕ}

/-! ## 一、沿任意方向的弱导数 -/

/-- **`EuclideanSpace` 中的坐标展开**：`v = ∑ i, v i • eᵢ`。 -/
theorem trace_sum_single (v : traceRn n) :
    (∑ i : Fin n, v i • EuclideanSpace.single i 1 : traceRn n) = v := by
  simpa using OrthonormalBasis.sum_repr (EuclideanSpace.basisFun (Fin n) ℝ) v

/-- **线性泛函沿坐标方向的展开**：
`(Df x) w = ∑ i, w i * (Df x) eᵢ`。 -/
theorem trace_fderiv_apply_eq_sum (f : traceRn n → ℝ) (x w : traceRn n) :
    (fderiv ℝ f x) w = ∑ i : Fin n, w i * (fderiv ℝ f x) (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← trace_sum_single w]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- **局部可积性在等距换元下不变**：`g` 局部可积 ⟹ `g ∘ e.symm` 局部可积。 -/
theorem trace_locallyIntegrable_comp_isometry (e : traceRn n ≃ₗᵢ[ℝ] traceRn n)
    {g : traceRn n → ℝ} (hg : LocallyIntegrable g volume) :
    LocallyIntegrable (fun x => g (e.symm x)) volume := by
  rw [locallyIntegrable_iff] at hg ⊢
  intro K hK
  have hK' : IsCompact (e.symm '' K) := hK.image e.symm.continuous
  have h1 : IntegrableOn g (e.symm '' K) volume := hg _ hK'
  have hmap : Measure.map (⇑e.symm) (volume : Measure (traceRn n)) = volume :=
    e.symm.measurePreserving.map_eq
  have hS : MeasurableSet (e.symm '' K) := hK'.measurableSet
  have hrestrict : volume.restrict (e.symm '' K)
      = Measure.map (⇑e.symm) (volume.restrict K) := by
    have h := Measure.restrict_map (μ := (volume : Measure (traceRn n)))
      (f := ⇑e.symm) e.symm.continuous.measurable hS
    rw [hmap, Set.preimage_image_eq K e.symm.injective] at h
    exact h
  have hmp : MeasurePreserving (⇑e.symm) (volume.restrict K)
      (volume.restrict (e.symm '' K)) :=
    ⟨e.symm.continuous.measurable, hrestrict.symm⟩
  exact (MeasurePreserving.integrable_comp_emb hmp
    (Homeomorph.measurableEmbedding e.symm.toHomeomorph)).mpr h1

/-- **沿方向 `w` 的弱导数**：与 `HasWeakDeriv` 平行，把方向 `eᵢ` 换成任意向量 `w`。

`traceHasWeakDerivDir u G w` 表示 `∫ u · (Dφ · w) = -∫ G · φ` 对一切紧支撑光滑
`φ` 成立，且 `u, G` 局部可积。 -/
def traceHasWeakDerivDir (u G : traceRn n → ℝ) (w : traceRn n) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable G volume ∧
    ∀ φ : traceRn n → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      ∫ x, u x * (fderiv ℝ φ x) w = -∫ x, G x * φ x

/-- **坐标弱导数的线性组合**：若 `u` 沿每个坐标方向 `eᵢ` 有弱导数 `gᵢ`，
则沿任意方向 `w` 有弱导数 `∑ i, w i * gᵢ`。

证明：`(Dφ x) w = ∑ i, w i * (Dφ x) eᵢ`（`trace_fderiv_apply_eq_sum`），
再由积分的有限线性把坐标弱恒等式逐项相乘求和。 -/
theorem traceHasWeakDerivDir_of_coord {u : traceRn n → ℝ} {g : Fin n → traceRn n → ℝ}
    (hu : LocallyIntegrable u volume)
    (h : ∀ i : Fin n, HasWeakDeriv u (g i) i) (w : traceRn n) :
    traceHasWeakDerivDir u (fun x => ∑ i : Fin n, w i * g i x) w := by
  classical
  refine ⟨hu, ?_, ?_⟩
  · exact locallyIntegrable_finsetSum Finset.univ
      (fun i _ => (h i).2.1.smul (w i))
  · intro φ hφ hc
    have hInt_i : ∀ i : Fin n,
        Integrable fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
      intro i
      exact hu.integrable_smul_right_of_hasCompactSupport
        (continuous_fderiv_apply hφ _) (hasCompactSupport_fderiv_apply hc _)
    have hInt_g : ∀ i : Fin n, Integrable fun x => g i x * φ x := by
      intro i
      exact (h i).2.1.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
    have hstep1 : ∫ x, u x * (fderiv ℝ φ x) w
        = ∑ i : Fin n, w i * ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
      have hfun : (fun x => u x * (fderiv ℝ φ x) w)
          = fun x => ∑ i : Fin n,
              w i * (u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
        funext x
        rw [trace_fderiv_apply_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hfun, integral_finsetSum]
      · exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]
      · intro i _
        exact (hInt_i i).const_mul _
    have hstep2 : ∑ i : Fin n, w i * ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        = -∑ i : Fin n, w i * ∫ x, g i x * φ x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [HasWeakDeriv.integral_eq_neg (h i) hφ hc]
      ring
    have hstep3 : ∫ x, (∑ i : Fin n, w i * g i x) * φ x
        = ∑ i : Fin n, w i * ∫ x, g i x * φ x := by
      have hfun : (fun x => (∑ i : Fin n, w i * g i x) * φ x)
          = fun x => ∑ i : Fin n, w i * (g i x * φ x) := by
        funext x
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hfun, integral_finsetSum]
      · exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]
      · intro i _
        exact (hInt_g i).const_mul _
    rw [hstep1, hstep2, hstep3]

set_option maxHeartbeats 2000000 in
/-- **等距换元下的弱导数**：若 G 是 u 沿方向 e.symm eᵢ 的弱导数，
则 G ∘ e.symm 是 u ∘ e.symm 沿标准方向 eᵢ 的弱导数。

证明：对试验函数 φ，令 ψ := φ ∘ e（仍紧支撑光滑）。换元 y = e x 给出
∫ (u∘e.symm)(x) (Dφ x) eᵢ dx = ∫ u y (Dψ y) (e.symm eᵢ) dy（用
deriv (φ∘e) y = (fderiv φ (e y)) ∘ e 与 e.symm 保测度），再用 G 的弱恒等式
把右端变成 -∫ G y ψ y dy = -∫ (G∘e.symm)(x) φ x dx。 -/
theorem trace_hasWeakDeriv_comp_isometryEquiv (e : traceRn n ≃ₗᵢ[ℝ] traceRn n)
    {i : Fin n} {u G : traceRn n → ℝ}
    (hG : traceHasWeakDerivDir u G (e.symm (EuclideanSpace.single i 1))) :
    HasWeakDeriv (fun x => u (e.symm x)) (fun x => G (e.symm x)) i := by
  classical
  have hME : MeasurableEmbedding (⇑e.symm) :=
    Homeomorph.measurableEmbedding e.symm.toHomeomorph
  have hMP : MeasurePreserving (⇑e.symm) (volume : Measure (traceRn n)) volume :=
    LinearIsometryEquiv.measurePreserving e.symm
  have hMEe : MeasurableEmbedding (⇑e) :=
    Homeomorph.measurableEmbedding e.toHomeomorph
  have hMPe : MeasurePreserving (⇑e) (volume : Measure (traceRn n)) volume :=
    LinearIsometryEquiv.measurePreserving e
  refine ⟨trace_locallyIntegrable_comp_isometry e hG.1,
    trace_locallyIntegrable_comp_isometry e hG.2.1, ?_⟩
  intro φ hφ hc
  -- 链式法则的逐点形式
  have hfd : ∀ y : traceRn n,
      (fderiv ℝ (fun y : traceRn n => φ (e y)) y) (e.symm (EuclideanSpace.single i 1))
        = (fderiv ℝ φ (e y)) (EuclideanSpace.single i 1) := by
    intro y
    have hdφ : DifferentiableAt ℝ φ (e y) := (hφ.differentiable (by simp)).differentiableAt
    have hFD : HasFDerivAt (fun y : traceRn n => φ (e y))
        ((fderiv ℝ φ (e y)).comp (e : traceRn n →L[ℝ] traceRn n)) y :=
      hdφ.hasFDerivAt.comp y (ContinuousLinearMap.hasFDerivAt (e : traceRn n →L[ℝ] traceRn n))
    rw [hFD.fderiv]
    show (fderiv ℝ φ (e y)) ((e : traceRn n →L[ℝ] traceRn n)
      (e.symm (EuclideanSpace.single i 1))) = (fderiv ℝ φ (e y)) (EuclideanSpace.single i 1)
    simp
  -- 第一步换元
  have hpt1 : ∀ x : traceRn n,
      u (e.symm x) * (fderiv ℝ (fun y : traceRn n => φ (e y)) (e.symm x))
          (e.symm (EuclideanSpace.single i 1))
        = u (e.symm x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    intro x
    rw [hfd (e.symm x), LinearIsometryEquiv.apply_symm_apply]
  have hint1 := MeasurePreserving.integral_comp hMP hME
    (fun y => u y * (fderiv ℝ (fun y : traceRn n => φ (e y)) y)
      (e.symm (EuclideanSpace.single i 1)))
  have hsub1 : ∫ x, u (e.symm x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ y, u y * (fderiv ℝ (fun y : traceRn n => φ (e y)) y)
          (e.symm (EuclideanSpace.single i 1)) := by
    rw [← hint1]
    exact integral_congr_ae (Eventually.of_forall fun x => (hpt1 x).symm)
  -- 用 G 的弱恒等式
  have hmid : ∫ y, u y * (fderiv ℝ (fun y : traceRn n => φ (e y)) y)
        (e.symm (EuclideanSpace.single i 1)) = -∫ y, G y * φ (e y) :=
    hG.2.2 (fun y : traceRn n => φ (e y)) (hφ.comp e.contDiff)
      (hc.comp_homeomorph e.toHomeomorph)
  -- 第二步换元
  have hpt2 : ∀ y : traceRn n,
      G (e.symm (e y)) * φ (e y) = G y * φ (e y) := by
    intro y
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hint2 := MeasurePreserving.integral_comp hMPe hMEe
    (fun x => G (e.symm x) * φ x)
  have hsub2 : ∫ y, G y * φ (e y) = ∫ x, G (e.symm x) * φ x := by
    rw [← hint2]
    exact integral_congr_ae (Eventually.of_forall fun y => (hpt2 y).symm)
  rw [hsub1, hmid, hsub2]

/-! ## 第 1 步：把「.e. x」搬到「.e. t」（坐标卡法向的 ACL） -/

/-- **.e. 沿保测映射的原像**：若  保测度、P 在 ν 下几乎处处成立，
则 P ∘ f 在 μ 下几乎处处成立。

证明：坏集是原像，用 Measure.le_map_apply 与 map f μ = ν。 -/
theorem trace_ae_pullback {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {P : β → Prop} (h : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (f x) := by
  rw [MeasureTheory.ae_iff] at h ⊢
  have hle : μ {x | ¬ P (f x)} ≤ 0 := by
    calc μ {x | ¬ P (f x)} = μ (f ⁻¹' {y | ¬ P y}) := rfl
      _ ≤ Measure.map f μ {y | ¬ P y} := Measure.le_map_apply hf.aemeasurable _
      _ = ν {y | ¬ P y} := by rw [hf.map_eq]
      _ = 0 := h
  exact le_antisymm hle bot_le

/-- **sliceAt 与 	raceChartParam 的对接**：
e.symm (sliceAt i x s) = traceChartParam i e (WithLp.toLp 2 (transCoord i x), s)。

即：	raceChartParam i e 恰是把坐标卡 e 拉回后沿标准方向 eᵢ 的直线参数化。 -/
theorem trace_sliceAt_eq_chartParam (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (x : traceRn (m + 1)) (s : ℝ) :
    e.symm (sliceAt i x s) = traceChartParam i e (WithLp.toLp 2 (transCoord i x), s) := by
  rw [sliceAt_eq_bndPoint (m := m), traceChartParam_apply, WithLp.ofLp_toLp]

set_option maxHeartbeats 4000000 in
/-- **第 1 步：坐标卡法向的 ACL**。

设 u ∈ W^{1,p}(U)（U ⊆ ℝ^{m+1}），i : Fin (m+1)，e 是 ℝ^{m+1} 的线性等距
（坐标卡）。则存在 u 沿方向 e.symm eᵢ 的弱导数 G，使得对几乎每个切向参数
	，切片 s ↦ u (traceChartParam i e (t, s)) 有绝对连续代表元 F：

* F 在每个 [a,b] 上绝对连续；
* F =ᵐ u ∘ traceChartParam i e (t, ·)；
* F' =ᵐ G ∘ traceChartParam i e (t, ·)（逐点 HasDerivAt）；
* 线段公式 F b - F a = ∫_a^b G (traceChartParam i e (t, s)) ds。

证明：把 NormalACL.nacl_ae_slice_acl 用于等距换元后的函数 u ∘ e.symm
（其沿标准方向 eᵢ 的弱导数为 G ∘ e.symm，见
	race_hasWeakDeriv_comp_isometryEquiv），得到「.e. x 沿标准方向的 ACL」；
再用 NormalACL.nacl_ae_of_ae_transCoord 把 .e. x 搬到 .e. transCoord i x，
然后用 	race_ae_pullback 沿 WithLp.ofLp 从 ndParam m 搬到 	raceRn m，
最后用 	race_sliceAt_eq_chartParam 把 sliceAt 换成 	raceChartParam。 -/
theorem trace_ae_slice_acl_chart {p : ℝ≥0∞} {U : Set (traceRn (m + 1))}
    {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u) (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) :
    ∃ G : traceRn (m + 1) → ℝ,
      traceHasWeakDerivDir u G (e.symm (EuclideanSpace.single i 1)) ∧
      ∀ᵐ t ∂(volume : Measure (traceRn m)), ∃ F : ℝ → ℝ,
        (∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b) ∧
        F =ᵐ[volume] (fun s => u (traceChartParam i e (t, s))) ∧
        (∀ᵐ s ∂(volume : Measure ℝ),
          HasDerivAt F (G (traceChartParam i e (t, s))) s) ∧
        (∀ a b : ℝ, F b - F a = ∫ s in a..b, G (traceChartParam i e (t, s))) := by
  classical
  have hcoord : ∀ j : Fin (m + 1), ∃ g, HasWeakDeriv u g j := by
    intro j
    obtain ⟨g, hg, -⟩ := nacl_exists_hasWeakDeriv_of_memWkpOn hu j
    exact ⟨g, hg⟩
  choose g hg using hcoord
  have huLI : LocallyIntegrable u volume := (hg 0).1
  set G : traceRn (m + 1) → ℝ :=
    fun x => ∑ j : Fin (m + 1), (e.symm (EuclideanSpace.single i 1)) j * g j x with hGdef
  have hG : traceHasWeakDerivDir u G (e.symm (EuclideanSpace.single i 1)) :=
    traceHasWeakDerivDir_of_coord huLI hg _
  refine ⟨G, hG, ?_⟩
  have hw : HasWeakDeriv (fun x => u (e.symm x)) (fun x => G (e.symm x)) i :=
    trace_hasWeakDeriv_comp_isometryEquiv e hG
  have hacl := nacl_ae_slice_acl hw
  let P : traceRn m → Prop := fun t => ∃ F : ℝ → ℝ,
        (∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b) ∧
        F =ᵐ[volume] (fun s => u (traceChartParam i e (t, s))) ∧
        (∀ᵐ s ∂(volume : Measure ℝ),
          HasDerivAt F (G (traceChartParam i e (t, s))) s) ∧
        (∀ a b : ℝ, F b - F a = ∫ s in a..b, G (traceChartParam i e (t, s)))
  have hx : ∀ᵐ x ∂(volume : Measure (traceRn (m + 1))),
      P (WithLp.toLp 2 (transCoord i x)) := by
    filter_upwards [hacl] with x hex
    obtain ⟨F, hFac, hFeq, hFder, hFint⟩ := hex
    refine ⟨F, hFac, ?_, ?_, ?_⟩
    · refine hFeq.trans (Filter.Eventually.of_forall fun s => ?_)
      show u (e.symm (sliceAt i x s)) = u (traceChartParam i e (WithLp.toLp 2 (transCoord i x), s))
      rw [trace_sliceAt_eq_chartParam]
    · filter_upwards [hFder] with s hs
      rw [trace_sliceAt_eq_chartParam] at hs
      exact hs
    · intro a b
      rw [hFint a b]
      exact intervalIntegral.integral_congr_ae
        (Filter.Eventually.of_forall fun s _ => by rw [trace_sliceAt_eq_chartParam])
  have hQ : ∀ᵐ t ∂(volume : Measure (bndParam m)), P (WithLp.toLp 2 t) :=
    nacl_ae_of_ae_transCoord (m := m) (i := i) hx
  have hpb : ∀ᵐ t ∂(volume : Measure (traceRn m)), P (WithLp.toLp 2 t.ofLp) :=
    trace_ae_pullback (PiLp.volume_preserving_ofLp (Fin m)) hQ
  filter_upwards [hpb] with t ht
  rw [WithLp.toLp_ofLp] at ht
  exact ht

/-! ## 第 2 步：板层不等式从 AC 代表元传回原函数 -/

set_option maxHeartbeats 4000000 in
/-- **第 2 步：板层估计（代表元版本）**。

TraceLayer.trace_layer_chart_le 要求 g ∘ traceChartParam i e (t, ·) **本身**绝对连续。
本定理把这条假设放宽为「存在绝对连续代表元 F」：对 .e. t ∈ T，有

* F 在 [0, δ] 上绝对连续且 F 0 = 0；
* F =ᵐ g ∘ traceChartParam i e (t, ·)（在 (0, δ) 上）；
* F' =ᵐ W ∘ traceChartParam i e (t, ·)；
* |F'|^{p} 在 (0, δ) 上可积。

结论与 	race_layer_chart_le 相同（对 g 本身）：
∫_{Φ '' (T × (0,δ))} |g|^p ≤ δ^p ∫_{Φ '' (T × (0,δ))} |W|^p。

理由：F =ᵐ g ∘ Φ(t, ·) 使两者沿切片的 L^p（lintegral）质量相同，
故把 TraceLayer.trace_layer_one_dim 用于 F 即得。 -/
theorem trace_layer_chart_le_of_ac {m : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {i : Fin (m + 1)} {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)}
    {δ : ℝ} (hδ : 0 < δ)
    {g W : traceRn (m + 1) → ℝ} (hg : Measurable g) (hW : Measurable W)
    {T : Set (traceRn m)} (hT : MeasurableSet T)
    (hrep : ∀ᵐ t ∂(volume.restrict T), ∃ F : ℝ → ℝ,
      AbsolutelyContinuousOnInterval F 0 δ ∧ F 0 = 0 ∧
      F =ᵐ[volume.restrict (Set.Ioo 0 δ)] (fun s => g (traceChartParam i e (t, s))) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioo 0 δ)),
        HasDerivAt F (W (traceChartParam i e (t, s))) s) ∧
      IntegrableOn (fun s => |deriv F s| ^ p.toReal) (Set.Ioo 0 δ) volume) :
    ∫⁻ z in traceChartParam i e '' (T ×ˢ Set.Ioo 0 δ), ENNReal.ofReal |g z| ^ p.toReal
      ≤ ENNReal.ofReal (δ ^ p.toReal) *
        ∫⁻ z in traceChartParam i e '' (T ×ˢ Set.Ioo 0 δ),
          ENNReal.ofReal |W z| ^ p.toReal := by
  classical
  set S : Set ℝ := Set.Ioo 0 δ with hS
  set R : Set (traceRn m × ℝ) := T ×ˢ S with hR
  have hRmeas : MeasurableSet R := hT.prod measurableSet_Ioo
  have hΦ : Measurable (traceChartParam (m := m) i e) := measurable_traceChartParam i e
  -- 逐 	 的一元板层估计（对代表元 F）
  have hslice : ∀ᵐ t ∂(volume.restrict T),
      ∫⁻ s in S, ENNReal.ofReal |g (traceChartParam i e (t, s))| ^ p.toReal
        ≤ ENNReal.ofReal (δ ^ p.toReal) *
          ∫⁻ s in S, ENNReal.ofReal |W (traceChartParam i e (t, s))| ^ p.toReal := by
    filter_upwards [hrep] with t ht
    obtain ⟨F, hFac, hF0, hFeq, hFder, hLq⟩ := ht
    have hleft : ∫⁻ s in S, ENNReal.ofReal |g (traceChartParam i e (t, s))| ^ p.toReal
        = ∫⁻ s in S, ENNReal.ofReal |F s| ^ p.toReal := by
      refine lintegral_congr_ae ?_
      filter_upwards [hFeq] with s hs
      rw [← hs]
    have hright : ∫⁻ s in S, ENNReal.ofReal |W (traceChartParam i e (t, s))| ^ p.toReal
        = ∫⁻ s in S, ENNReal.ofReal |deriv F s| ^ p.toReal := by
      refine lintegral_congr_ae ?_
      filter_upwards [hFder] with s hs
      rw [← hs.deriv]
    rw [hleft, hright]
    have hFac' : AbsolutelyContinuousOnInterval F 0 (0 + δ) := by
      simpa using hFac
    have hLq' : IntegrableOn (fun s => |deriv F s| ^ p.toReal) (Set.Ioo 0 (0 + δ)) volume := by
      simpa using hLq
    have hmain := trace_layer_one_dim (p := p) (G := F) (a := (0 : ℝ)) (δ := δ)
      hp hptop hδ hFac' hF0 hLq'
    simpa using hmain
  -- 可测性
  have hH : Measurable fun z : traceRn (m + 1) => ENNReal.ofReal |g z| ^ p.toReal :=
    ENNReal.continuous_rpow_const.measurable.comp (Measurable.ennreal_ofReal hg.abs)
  have hH' : Measurable fun z : traceRn (m + 1) => ENNReal.ofReal |W z| ^ p.toReal :=
    ENNReal.continuous_rpow_const.measurable.comp (Measurable.ennreal_ofReal hW.abs)
  -- Tonelli
  have hsplit1 : ∫⁻ q in R, ENNReal.ofReal |g (traceChartParam i e q)| ^ p.toReal
      = ∫⁻ t in T, ∫⁻ s in S, ENNReal.ofReal |g (traceChartParam i e (t, s))| ^ p.toReal := by
    rw [hR]
    exact setLIntegral_prod (μ := volume) (ν := volume) (s := T) (t := S) _
      ((hH.comp hΦ).aemeasurable)
  have hsplit2 : ∫⁻ q in R, ENNReal.ofReal |W (traceChartParam i e q)| ^ p.toReal
      = ∫⁻ t in T, ∫⁻ s in S, ENNReal.ofReal |W (traceChartParam i e (t, s))| ^ p.toReal := by
    rw [hR]
    exact setLIntegral_prod (μ := volume) (ν := volume) (s := T) (t := S) _
      ((hH'.comp hΦ).aemeasurable)
  -- 保测换元
  have himg1 := trace_lintegral_image_of_measurePreserving (Φ := traceChartParam i e)
    (measurePreserving_traceChartParam (m := m) i e)
    (traceChartParamInv_traceChartParam (m := m) i e)
    (traceChartParam_traceChartParamInv (m := m) i e)
    (measurable_traceChartParamInv (m := m) i e) hH hRmeas
  have himg2 := trace_lintegral_image_of_measurePreserving (Φ := traceChartParam i e)
    (measurePreserving_traceChartParam (m := m) i e)
    (traceChartParamInv_traceChartParam (m := m) i e)
    (traceChartParam_traceChartParamInv (m := m) i e)
    (measurable_traceChartParamInv (m := m) i e) hH' hRmeas
  calc ∫⁻ z in traceChartParam i e '' R, ENNReal.ofReal |g z| ^ p.toReal
      = ∫⁻ q in R, ENNReal.ofReal |g (traceChartParam i e q)| ^ p.toReal := himg1.symm
    _ = ∫⁻ t in T, ∫⁻ s in S,
          ENNReal.ofReal |g (traceChartParam i e (t, s))| ^ p.toReal := hsplit1
    _ ≤ ∫⁻ t in T, ENNReal.ofReal (δ ^ p.toReal) *
          ∫⁻ s in S, ENNReal.ofReal |W (traceChartParam i e (t, s))| ^ p.toReal :=
        lintegral_mono_ae hslice
    _ = ENNReal.ofReal (δ ^ p.toReal) *
          ∫⁻ t in T, ∫⁻ s in S,
            ENNReal.ofReal |W (traceChartParam i e (t, s))| ^ p.toReal :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (δ ^ p.toReal) *
          ∫⁻ q in R, ENNReal.ofReal |W (traceChartParam i e q)| ^ p.toReal := by
        rw [hsplit2]
    _ = ENNReal.ofReal (δ ^ p.toReal) *
          ∫⁻ z in traceChartParam i e '' R, ENNReal.ofReal |W z| ^ p.toReal := by
        rw [show (∫⁻ q in R, ENNReal.ofReal |W (traceChartParam i e q)| ^ p.toReal)
          = ∫⁻ z in traceChartParam i e '' R, ENNReal.ofReal |W z| ^ p.toReal from himg2]

/-! ## 三、`W^{k,p}_0(Ω)` 对 `W^{k,p}` 极限封闭（`⇐` 方向机械组装的第 4 项）

`⇐` 方向的最后一步（截断 `ζ_δ u` + 取极限）需要：`vₘ ∈ W^{k,p}_0(U)` 且 `vₘ → u` 于
`W^{k,p}(U)` 时 `u ∈ W^{k,p}_0(U)`。这里 `MemWkp0On` 是「存在试验函数列逼近」的显式形式
（`SobolevBasic.lean`），故该封闭性是一条**对角线**构造，不需要任何几何输入。
本节的 `memWkp0On_of_tendsto` 交付这一条（对 `k`、`U` 无额外假设，只需 `1 ≤ p`）。 -/

set_option maxHeartbeats 2000000 in
/-- **`W^{k,p}_0(Ω)` 对 `W^{k,p}` 极限封闭**。

设 `1 ≤ p`，`u ∈ W^{k,p}(U)`，`vₘ ∈ W^{k,p}_0(U)`，且 `vₘ → u` 于 `W^{k,p}(U)`：这里「收敛」
按各阶弱导数的 `L^p` 收敛陈述，`u` 的 `D^α u` 由显式代表 `g α` 实现、`vₘ` 的 `D^α vₘ`
由显式代表 `G α m` 实现，且 `G α m → g α` 于 `L^p(U)`（`|α| ≤ k`）。则 `u ∈ W^{k,p}_0(U)`。

证明是 `MemWkp0On` 定义中的**对角线**构造：对每个 `m`，`vₘ` 有一列试验函数
`φ_{m,j} ∈ C_c^∞(U)` 使 `D^α φ_{m,j} → D^α vₘ` 于 `L^p(U)`（`|α| ≤ k`）。由于只有有限多个
`|α| ≤ k`（`listsUpTo k`），可取 `j_m` 使 `‖D^α φ_{m,j_m} - D^α vₘ‖ < 1/(m+1)` 对全部
`|α| ≤ k` 同时成立；再用弱导数的 `a.e.` 唯一性（`HasWeakDerivMulti.ae_eq`）把
`D^α vₘ` 换成显式代表 `G α m`，三角不等式给出
`‖D^α φ_{m,j_m} - g α‖ ≤ 1/(m+1) + ‖G α m - g α‖ → 0`。 -/
theorem memWkp0On_of_tendsto {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {U : Set (traceRn n)} {u : traceRn n → ℝ} (hu : MemWkpOn p k U u)
    {v : ℕ → traceRn n → ℝ} (hv : ∀ m, MemWkp0On p k U (v m))
    {g : MultiIndex n → traceRn n → ℝ} {G : MultiIndex n → ℕ → traceRn n → ℝ}
    (hg : ∀ (α : MultiIndex n), α.length ≤ k → HasWeakDerivMulti u α (g α))
    (hG : ∀ (α : MultiIndex n), α.length ≤ k → ∀ m, HasWeakDerivMulti (v m) α (G α m))
    (htend : ∀ (α : MultiIndex n) (hα : α.length ≤ k),
      Tendsto (fun m => eLpNorm (fun x => G α m x - g α x) p (volume.restrict U))
        atTop (nhds 0)) :
    MemWkp0On p k U u := by
  classical
  -- 每个 `v m` 的试验函数逼近列
  choose φ hφ using fun m => (hv m).2
  have hφtest : ∀ (m j : ℕ), TestFunction U (φ m j) := fun m j => (hφ m).1 j
  -- 取定 `v m` 的各阶弱导数代表（不依赖长度证明）
  set gv : ℕ → MultiIndex n → traceRn n → ℝ := fun m α =>
    if hα : α.length ≤ k then Classical.choose ((hφ m).2 α hα) else 0 with hgvdef
  have hgvspec : ∀ (m : ℕ) (α : MultiIndex n) (hα : α.length ≤ k),
      HasWeakDerivMulti (v m) α (gv m α) ∧
        Tendsto (fun j => eLpNorm (fun x => iterDeriv (φ m j) α x - gv m α x) p
          (volume.restrict U)) atTop (nhds 0) := by
    intro m α hα
    have hval : gv m α = Classical.choose ((hφ m).2 α hα) := by
      rw [hgvdef]
      exact dif_pos hα
    rw [hval]
    exact Classical.choose_spec ((hφ m).2 α hα)
  -- 每个 `m`：存在 `j`，使全部 `|α| ≤ k` 的误差都 `< 1/(m+1)`
  have hsel : ∀ m, ∃ j, ∀ α ∈ listsUpTo (n := n) k,
      eLpNorm (fun x => iterDeriv (φ m j) α x - G α m x) p (volume.restrict U)
        < ((m : ℝ≥0∞) + 1)⁻¹ := by
    intro m
    have hεpos : (0 : ℝ≥0∞) < ((m : ℝ≥0∞) + 1)⁻¹ := by
      rw [ENNReal.inv_pos]
      exact ENNReal.coe_ne_top
    have hev : ∀ α ∈ listsUpTo (n := n) k, ∀ᶠ j in atTop,
        eLpNorm (fun x => iterDeriv (φ m j) α x - G α m x) p (volume.restrict U)
          < ((m : ℝ≥0∞) + 1)⁻¹ := by
      intro α hαk
      have hα : α.length ≤ k := mem_listsUpTo.mp hαk
      have hae : gv m α =ᵐ[volume] G α m :=
        HasWeakDerivMulti.ae_eq (hgvspec m α hα).1 (hG α hα m)
      have hEq : (fun j => eLpNorm (fun x => iterDeriv (φ m j) α x - gv m α x) p
            (volume.restrict U))
          = fun j => eLpNorm (fun x => iterDeriv (φ m j) α x - G α m x) p
              (volume.restrict U) := by
        funext j
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hae] with x hx
        simp only [hx]
      have hconv := (hgvspec m α hα).2
      rw [hEq] at hconv
      exact hconv.eventually (Iio_mem_nhds hεpos)
    exact Filter.Eventually.exists ((eventually_all_finset (listsUpTo (n := n) k)).mpr hev)
  choose j hj using hsel
  have hmemα : ∀ (α : MultiIndex n), α.length ≤ k → α ∈ listsUpTo (n := n) k :=
    fun α hα => mem_listsUpTo.mpr hα
  refine ⟨hu, fun m => φ m (j m), fun m => hφtest m (j m), ?_⟩
  intro α hα
  refine ⟨g α, hg α hα, ?_⟩
  have hmajor : ∀ m : ℕ, eLpNorm (fun x => iterDeriv (φ m (j m)) α x - g α x) p
      (volume.restrict U)
      ≤ ((m : ℝ≥0∞) + 1)⁻¹
        + eLpNorm (fun x => G α m x - g α x) p (volume.restrict U) := by
    intro m
    have hsplit : (fun x => iterDeriv (φ m (j m)) α x - g α x)
        =ᵐ[volume.restrict U]
        (fun x => (iterDeriv (φ m (j m)) α x - G α m x) + (G α m x - g α x)) :=
      Eventually.of_forall fun x => by ring
    rw [eLpNorm_congr_ae hsplit]
    have hlt : eLpNorm (fun x => iterDeriv (φ m (j m)) α x - G α m x) p
        (volume.restrict U) < ((m : ℝ≥0∞) + 1)⁻¹ := hj m α (hmemα α hα)
    exact (eLpNorm_add_le hp1).trans (add_le_add (le_of_lt hlt) le_rfl)
  have hlim : Tendsto (fun m : ℕ => ((m : ℝ≥0∞) + 1)⁻¹
      + eLpNorm (fun x => G α m x - g α x) p (volume.restrict U))
      atTop (nhds 0) := by
    have hε : Tendsto (fun m : ℕ => ((m : ℝ≥0∞) + 1)⁻¹) atTop (nhds 0) := by
      have hshift : Tendsto (fun m : ℕ => m + 1) atTop atTop := tendsto_add_atTop_nat 1
      have hcomp := ENNReal.tendsto_inv_nat_nhds_zero.comp hshift
      refine (Filter.tendsto_congr ?_).mp hcomp
      intro m
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
    have hsum := hε.add (htend α hα)
    simpa using hsum
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds 0) := tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hlim
    (Eventually.of_forall fun m => bot_le)
    (Eventually.of_forall hmajor)

end LeanProject.PDE
