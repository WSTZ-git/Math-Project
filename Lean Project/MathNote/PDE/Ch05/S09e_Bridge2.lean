import MathNote.PDE.Ch05.S09d_Bridges

/-!
# 第 5 章 §9 定理 4 的 A2 残部（差商–弱导数桥与 E 的可测性）

对应 LaTeX：contents/Chapter-05/section-09.tex，	heorem:ch05-更好空间映射（L327–379）。

本文件补完 S09d_Bridges.lean 末尾所列的三个缺口：

1. **差商收敛 ⟹ 弱导数**（hasWeakDerivTime_of_tendsto_timeDiffQuot）：
   对检验函数作平移分部积分。检验函数只在开区间 (0,T) 内有支集，其在端点附近可以非零，
   故除以 h 后出现的两个边界项必须用 |φ(s)| ≤ ‖φ'‖∞·|s| 与中值估计消去。
2. **弱导数 ⟹ 差商收敛**（	endsto_timeDiffQuot_of_hasWeakDerivTime）：
   由抽象微积分 u(t+h)-u(t)=∫_t^{t+h}v，差商是  的平均值；Jensen 归结为
   ∫₀^T‖v(t+s)-v(t)‖dt → 0。
3. **E 的可测性**（extOp_aestronglyMeasurable 等）：E 是单位分解、卡、截断与反射的
   逐点公式，把 AEStronglyMeasurable 函数送成 AEStronglyMeasurable 函数；由此可在
   L² 等价类上定义 E，并得到线性算子 extOpCLM。

三块合起来给出 ū' = E(u')（weakDerivTime_extOp）。
-/

set_option maxHeartbeats 4000000

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

namespace ch05s09

variable {n : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## 1. 差商收敛 ⟹ 弱导数 -/

/-- 平移保持 Ioo 积分。 -/
theorem integral_Ioo_add_right (f : ℝ → X) (a b h : ℝ) :
    ∫ t in Set.Ioo a b, f (t + h) = ∫ t in Set.Ioo (a + h) (b + h), f t := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  have h2 : (fun t => (Set.Ioo a b).indicator (fun s => f (s + h)) t)
      = fun t => (Set.Ioo (a + h) (b + h)).indicator f (t + h) := by
    funext t
    by_cases ht : t ∈ Set.Ioo a b
    · have hth : t + h ∈ Set.Ioo (a + h) (b + h) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem hth]
    · have hth : t + h ∉ Set.Ioo (a + h) (b + h) := by
        intro hmem
        exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hth]
  rw [h2, integral_add_right_eq_self]

/-- Ioo 积分对相邻区间可加（积分在主区间上可积时）。 -/
theorem integral_Ioo_split (f : ℝ → X) {a c b : ℝ} (hac : a < c) (hcb : c ≤ b)
    (hf : IntegrableOn f (Set.Ioo a b) volume) :
    ∫ x in Set.Ioo a b, f x
      = (∫ x in Set.Ioo a c, f x) + (∫ x in Set.Ioo c b, f x) := by
  have hsub1 : Set.Ioo a c ⊆ Set.Ioo a b := fun x hx => ⟨hx.1, hx.2.trans_le hcb⟩
  have hsub2 : Set.Ico c b ⊆ Set.Ioo a b := fun x hx => ⟨hac.trans_le hx.1, hx.2⟩
  have h1 : IntegrableOn f (Set.Ioo a c) volume := hf.mono_set hsub1
  have h2 : IntegrableOn f (Set.Ico c b) volume := hf.mono_set hsub2
  have hdisj : Disjoint (Set.Ioo a c) (Set.Ico c b) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx'.1 (not_le.mpr hx.2)
  have hIco : (∫ x in Set.Ico c b, f x) = (∫ x in Set.Ioo c b, f x) :=
    (setIntegral_congr_set (μ := volume) (f := f)
      (Ioo_ae_eq_Ico (a := c) (b := b))).symm
  rw [← Set.Ioo_union_Ico_eq_Ioo hac hcb]
  rw [setIntegral_union hdisj measurableSet_Ico h1 h2]
  rw [hIco]

/-- 时间差商与检验函数乘法的分部积分恒等式（h > 0 很小）。

∫₀^T φ·D_h u = h⁻¹ • (∫_h^{T-h}(φ(·-h)-φ)u - ∫_0^h φu + ∫_{T-h}^T(φ(·-h)-φ)u)。 -/
theorem integral_smul_timeDiffQuot_eq {T : ℝ} {u : ℝ → X}
    (hu : Integrable u volume) (huzero : ∀ t, T ≤ t → u t = 0)
    {φ : ℝ → ℝ} (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ)
    {h : ℝ} (hh0 : 0 < h) (hhT : 2 * h < T) :
    ∫ t in Set.Ioo 0 T, φ t • timeDiffQuot h u t
      = h⁻¹ • ((∫ s in Set.Ioo h (T - h), (φ (s - h) - φ s) • u s)
          - (∫ s in Set.Ioo 0 h, φ s • u s)
          + (∫ s in Set.Ioo (T - h) T, (φ (s - h) - φ s) • u s)) := by
  obtain ⟨Cφ, hCφ0, hCφ⟩ := otherSpaces.osp_exists_bound_of_hasCompactSupport hφc hφcd.continuous
  have hφmeas : AEStronglyMeasurable φ volume := hφcd.continuous.aestronglyMeasurable
  have hφbdd : ∀ᵐ t ∂volume, ‖φ t‖ ≤ Cφ := Filter.Eventually.of_forall hCφ
  have hu_shift : Integrable (fun t => u (t + h)) volume := by
    simpa [sub_neg_eq_add] using hu.comp_sub_right (-h)
  have huφ : Integrable (fun t => φ t • u t) volume := hu.bdd_smul Cφ hφmeas hφbdd
  have huφshift : Integrable (fun t => φ t • u (t + h)) volume :=
    hu_shift.bdd_smul Cφ hφmeas hφbdd
  have hφsh_meas : AEStronglyMeasurable (fun s => φ (s - h)) volume :=
    (hφcd.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hφsh_bdd : ∀ᵐ s ∂volume, ‖φ (s - h)‖ ≤ Cφ :=
    Filter.Eventually.of_forall fun s => hCφ (s - h)
  have huφsh : Integrable (fun s => φ (s - h) • u s) volume := hu.bdd_smul Cφ hφsh_meas hφsh_bdd
  -- Step 1：差商写成 h⁻¹ • (u(·+h)-u)
  have hstep1 : ∫ t in Set.Ioo 0 T, φ t • timeDiffQuot h u t
      = h⁻¹ • ∫ t in Set.Ioo 0 T, φ t • (u (t + h) - u t) := by
    rw [← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp only [timeDiffQuot]
    rw [smul_comm (φ t) h⁻¹]
  -- Step 2：拆成两个积分之差
  have hstep2 : ∫ t in Set.Ioo 0 T, φ t • (u (t + h) - u t)
      = (∫ t in Set.Ioo 0 T, φ t • u (t + h)) - (∫ t in Set.Ioo 0 T, φ t • u t) := by
    rw [← integral_sub (huφshift.restrict) (huφ.restrict)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [smul_sub]
  -- Step 3：平移
  have hstep3 : ∫ t in Set.Ioo 0 T, φ t • u (t + h)
      = ∫ s in Set.Ioo h (T + h), φ (s - h) • u s := by
    have h0 := integral_Ioo_add_right (fun s => φ (s - h) • u s) 0 T h
    simpa using h0
  -- Step 4：在 T 处切开
  have hsplitT : ∫ s in Set.Ioo h (T + h), φ (s - h) • u s
      = (∫ s in Set.Ioo h T, φ (s - h) • u s)
        + (∫ s in Set.Ioo T (T + h), φ (s - h) • u s) := by
    apply integral_Ioo_split _ (by linarith) (by linarith)
    exact huφsh.integrableOn
  have hzeroT : ∫ s in Set.Ioo T (T + h), φ (s - h) • u s = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    rw [huzero s (le_of_lt hs.1), smul_zero]
  -- Step 5：在 T - h 处切开
  have hsplitM : ∫ s in Set.Ioo h T, φ (s - h) • u s
      = (∫ s in Set.Ioo h (T - h), φ (s - h) • u s)
        + (∫ s in Set.Ioo (T - h) T, φ (s - h) • u s) := by
    apply integral_Ioo_split _ (by linarith) (by linarith)
    exact huφsh.integrableOn
  -- Step 6：∫₀^T φu 切成三段
  have hsplit0 : ∫ s in Set.Ioo 0 T, φ s • u s
      = (∫ s in Set.Ioo 0 h, φ s • u s) + (∫ s in Set.Ioo h (T - h), φ s • u s)
        + (∫ s in Set.Ioo (T - h) T, φ s • u s) := by
    have h1 : ∫ s in Set.Ioo 0 T, φ s • u s
        = (∫ s in Set.Ioo 0 (T - h), φ s • u s)
          + (∫ s in Set.Ioo (T - h) T, φ s • u s) := by
      apply integral_Ioo_split _ (by linarith) (by linarith)
      exact huφ.integrableOn
    have h2 : ∫ s in Set.Ioo 0 (T - h), φ s • u s
        = (∫ s in Set.Ioo 0 h, φ s • u s) + (∫ s in Set.Ioo h (T - h), φ s • u s) := by
      apply integral_Ioo_split _ hh0 (by linarith)
      exact huφ.integrableOn
    rw [h1, h2]
  -- Step 7：把三段的差写成差
  have hA : ∫ s in Set.Ioo h (T - h), (φ (s - h) - φ s) • u s
      = (∫ s in Set.Ioo h (T - h), φ (s - h) • u s)
        - (∫ s in Set.Ioo h (T - h), φ s • u s) := by
    rw [← integral_sub (huφsh.restrict) (huφ.restrict)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [sub_smul]
  have hC : ∫ s in Set.Ioo (T - h) T, (φ (s - h) - φ s) • u s
      = (∫ s in Set.Ioo (T - h) T, φ (s - h) • u s)
        - (∫ s in Set.Ioo (T - h) T, φ s • u s) := by
    rw [← integral_sub (huφsh.restrict) (huφ.restrict)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [sub_smul]
  rw [hstep1, hstep2, hstep3, hsplitT, hzeroT, hsplitM, hsplit0, hA, hC]
  simp only [add_zero, smul_sub, smul_add]
  abel

/-- 差商检验函数用的被积函数。 -/
noncomputable def diffQuotTestFun (φ : ℝ → ℝ) (u : ℝ → X) (T h s : ℝ) : X :=
  if s ∈ Set.Ioo h (T - h) then ((φ (s - h) - φ s) / h) • u s else 0

/-- **差商主项收敛**：∫₀^T ((φ(·-h)-φ)/h)•u → -∫₀^T φ'•u。 -/
theorem tendsto_integral_diffQuotTestFun {T : ℝ} {u : ℝ → X} (hu : Integrable u volume)
    {φ : ℝ → ℝ} (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun h => ∫ s in Set.Ioo 0 T, diffQuotTestFun φ u T h s) (𝓝[>] 0)
      (𝓝 (-(∫ s in Set.Ioo 0 T, deriv φ s • u s))) := by
  obtain ⟨C, hC0, hC⟩ := otherSpaces.osp_exists_bound_of_hasCompactSupport hφc.deriv
    (hφcd.continuous_deriv (by simp))
  obtain ⟨Cφ, hCφ0, hCφ⟩ := otherSpaces.osp_exists_bound_of_hasCompactSupport hφc hφcd.continuous
  have hφdiff : Differentiable ℝ φ := hφcd.differentiable (by simp)
  have hLip : ∀ x y : ℝ, ‖φ y - φ x‖ ≤ C * ‖y - x‖ := by
    intro x y
    exact Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun z _ => hφdiff z) (fun z _ => hC z) convex_univ (Set.mem_univ x) (Set.mem_univ y)
  -- 被积函数的可测性
  have hFmeas : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (diffQuotTestFun φ u T h) (volume.restrict (Set.Ioo 0 T)) := by
    filter_upwards with h
    have hscalar : AEStronglyMeasurable (fun s : ℝ => (φ (s - h) - φ s) / h) volume :=
      (((hφcd.continuous.comp (continuous_id.sub continuous_const)).sub hφcd.continuous).div_const h).aestronglyMeasurable
    have hprod : AEStronglyMeasurable (fun s : ℝ => ((φ (s - h) - φ s) / h) • u s) volume :=
      hscalar.smul hu.aestronglyMeasurable
    have hprod' : AEStronglyMeasurable
        ((Set.Ioo h (T - h)).indicator (fun s => ((φ (s - h) - φ s) / h) • u s)) volume :=
      hprod.indicator (measurableSet_Ioo (a := h) (b := T - h))
    have hmono : volume.restrict (Set.Ioo 0 T) ≤ volume := Measure.restrict_le_self
    have hfun : diffQuotTestFun φ u T h = (Set.Ioo h (T - h)).indicator
        (fun s => ((φ (s - h) - φ s) / h) • u s) := by
      funext s
      by_cases hs : s ∈ Set.Ioo h (T - h)
      · rw [diffQuotTestFun, if_pos hs, Set.indicator_of_mem hs]
      · rw [diffQuotTestFun, if_neg hs, Set.indicator_of_notMem hs]
    rw [hfun]
    exact hprod'.mono_measure hmono
  -- 控制函数
  have hbound : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), ‖diffQuotTestFun φ u T h s‖ ≤ C * ‖u s‖ := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards with s
    by_cases hs : s ∈ Set.Ioo h (T - h)
    · rw [diffQuotTestFun, if_pos hs, norm_smul, Real.norm_eq_abs]
      have h1 : ‖φ (s - h) - φ s‖ ≤ C * h := by
        have h0 := hLip s (s - h)
        simpa [Real.norm_eq_abs, show s - h - s = -h by ring,
          abs_of_pos (show (0:ℝ) < h from hh)] using h0
      have h2 : |(φ (s - h) - φ s) / h| ≤ C := by
        rw [abs_div, abs_of_pos (show (0:ℝ) < h from hh)]
        rw [div_le_iff₀ (show (0:ℝ) < h from hh)]
        simpa [mul_comm] using h1
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    · rw [diffQuotTestFun, if_neg hs, norm_zero]
      exact mul_nonneg hC0 (norm_nonneg _)
  have hboundint : Integrable (fun s : ℝ => C * ‖u s‖) volume := hu.norm.const_mul C
  -- 逐点收敛
  have hlim : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)),
      Tendsto (fun h => diffQuotTestFun φ u T h s) (𝓝[>] 0) (𝓝 ((-deriv φ s) • u s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hslope : Tendsto (fun h : ℝ => (φ (s - h) - φ s) / h) (𝓝[>] 0) (𝓝 (-deriv φ s)) := by
      have hderiv_at : HasDerivAt (fun h : ℝ => φ (s - h)) (-deriv φ s) 0 := by
        have h1 : HasDerivAt (fun h : ℝ => s - h) (-1) 0 := by
          simpa using (hasDerivAt_id (x := (0 : ℝ))).const_sub s
        have hφ_at : HasDerivAt φ (deriv φ s) (s - 0) := by
          rw [sub_zero]
          exact (hφdiff s).hasDerivAt
        have h2 := HasDerivAt.comp (0 : ℝ) (h := fun h : ℝ => s - h) hφ_at h1
        simpa [Function.comp_def] using h2
      have h3 := hderiv_at.tendsto_slope_zero_right
      simpa [div_eq_inv_mul] using h3
    have hslope' : Tendsto (fun h : ℝ => ((φ (s - h) - φ s) / h) • u s) (𝓝[>] 0)
        (𝓝 ((-deriv φ s) • u s)) := hslope.smul_const (u s)
    refine hslope'.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hs.1),
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hs.2))] with h hh0 hhs hhTs
    rw [diffQuotTestFun, if_pos (show s ∈ Set.Ioo h (T - h) from
      ⟨show h < s from hhs, by linarith [show h < T - s from hhTs]⟩)]
  -- 控制收敛
  have hmain := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioo 0 T)) (l := 𝓝[>] (0 : ℝ))
    (F := fun h s => diffQuotTestFun φ u T h s) (f := fun s => (-deriv φ s) • u s)
    (fun s => C * ‖u s‖) hFmeas hbound hboundint.restrict hlim
  have hneg : (∫ s in Set.Ioo 0 T, (-deriv φ s) • u s)
      = -(∫ s in Set.Ioo 0 T, deriv φ s • u s) := by
    simp_rw [neg_smul]
    exact integral_neg _
  rwa [hneg] at hmain

/-- 左端点边界项：h⁻¹ • ∫₀^h φ•u → 0（用 |φ(s)| ≤ ‖φ'‖∞·s）。 -/
theorem tendsto_inv_smul_integral_Ioo_zero {u : ℝ → X} (hu : Integrable u volume)
    {φ : ℝ → ℝ} (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ)
    (hφ0 : φ 0 = 0) :
    Tendsto (fun h : ℝ => h⁻¹ • (∫ s in Set.Ioo 0 h, φ s • u s)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := otherSpaces.osp_exists_bound_of_hasCompactSupport hφc.deriv
    (hφcd.continuous_deriv (by simp))
  obtain ⟨Cφ, hCφ0, hCφ⟩ := otherSpaces.osp_exists_bound_of_hasCompactSupport hφc hφcd.continuous
  have hφdiff : Differentiable ℝ φ := hφcd.differentiable (by simp)
  have hLip : ∀ x y : ℝ, ‖φ y - φ x‖ ≤ C * ‖y - x‖ := by
    intro x y
    exact Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun z _ => hφdiff z) (fun z _ => hC z) convex_univ (Set.mem_univ x) (Set.mem_univ y)
  -- ∫_{Ioo 0 h} ‖u‖ → 0
  have hmeas0 : Tendsto (fun h : ℝ => volume (Set.Ioo 0 h)) (𝓝[>] 0) (𝓝 0) := by
    have hEq : (fun h : ℝ => volume (Set.Ioo 0 h)) = fun h => ENNReal.ofReal h := by
      funext h; rw [Real.volume_Ioo, sub_zero]
    rw [hEq]
    have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal hid
  have hIntU : Tendsto (fun h : ℝ => ∫ s in Set.Ioo 0 h, ‖u s‖) (𝓝[>] 0) (𝓝 0) :=
    hu.norm.tendsto_setIntegral_nhds_zero hmeas0
  have hB : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ‖h⁻¹ • (∫ s in Set.Ioo 0 h, φ s • u s)‖ ≤ C * (∫ s in Set.Ioo 0 h, ‖u s‖) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hhpos : (0 : ℝ) < h := hh
    have hvol : volume.real (Set.Ioo 0 h) = h := by
      rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (le_of_lt hhpos)]
    have hInt1 : IntegrableOn (fun s => ‖φ s • u s‖) (Set.Ioo 0 h) volume := by
      have hφsm : Integrable (fun s => φ s • u s) volume := hu.bdd_smul Cφ
        (hφcd.continuous.aestronglyMeasurable) (Filter.Eventually.of_forall hCφ)
      exact hφsm.norm.integrableOn
    have hInt2 : IntegrableOn (fun s => (C * h) * ‖u s‖) (Set.Ioo 0 h) volume :=
      hu.norm.const_mul (C * h) |>.integrableOn
    have hbound : ‖∫ s in Set.Ioo 0 h, φ s • u s‖ ≤ (C * h) * ∫ s in Set.Ioo 0 h, ‖u s‖ := by
      calc ‖∫ s in Set.Ioo 0 h, φ s • u s‖
          ≤ ∫ s in Set.Ioo 0 h, ‖φ s • u s‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioo 0 h, (C * h) * ‖u s‖ := by
            apply setIntegral_mono_on hInt1 hInt2 measurableSet_Ioo
            intro s hs
            rw [norm_smul, Real.norm_eq_abs]
            have hb : |φ s| ≤ C * s := by
              have h0 := hLip 0 s
              rw [hφ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
                abs_of_pos hs.1] at h0
              simpa using h0
            calc |φ s| * ‖u s‖ ≤ (C * s) * ‖u s‖ :=
                  mul_le_mul_of_nonneg_right hb (norm_nonneg _)
              _ ≤ (C * h) * ‖u s‖ := by
                  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                  exact mul_le_mul_of_nonneg_left (le_of_lt hs.2) hC0
        _ = (C * h) * ∫ s in Set.Ioo 0 h, ‖u s‖ := by rw [integral_const_mul]
    calc ‖h⁻¹ • (∫ s in Set.Ioo 0 h, φ s • u s)‖
        = h⁻¹ * ‖∫ s in Set.Ioo 0 h, φ s • u s‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hhpos)]
      _ ≤ h⁻¹ * ((C * h) * ∫ s in Set.Ioo 0 h, ‖u s‖) := by gcongr
      _ = C * (∫ s in Set.Ioo 0 h, ‖u s‖) := by
          field_simp [hhpos.ne']
  have hlim : Tendsto (fun h : ℝ => C * (∫ s in Set.Ioo 0 h, ‖u s‖)) (𝓝[>] 0) (𝓝 0) := by
    have := hIntU.const_mul C
    simpa using this
  have hnorm : Tendsto (fun h : ℝ => ‖h⁻¹ • (∫ s in Set.Ioo 0 h, φ s • u s)‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun h => norm_nonneg _) hB
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- 右端点边界项：h⁻¹ • ∫_{T-h}^T (φ(·-h)-φ)•u → 0。 -/
theorem tendsto_inv_smul_integral_Ioo_T_sub {T : ℝ} {u : ℝ → X} (hu : Integrable u volume)
    {φ : ℝ → ℝ} (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun h : ℝ =>
        h⁻¹ • (∫ s in Set.Ioo (T - h) T, (φ (s - h) - φ s) • u s)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := otherSpaces.osp_exists_bound_of_hasCompactSupport hφc.deriv
    (hφcd.continuous_deriv (by simp))
  obtain ⟨Cφ, hCφ0, hCφ⟩ := otherSpaces.osp_exists_bound_of_hasCompactSupport hφc hφcd.continuous
  have hφdiff : Differentiable ℝ φ := hφcd.differentiable (by simp)
  have hLip : ∀ x y : ℝ, ‖φ y - φ x‖ ≤ C * ‖y - x‖ := by
    intro x y
    exact Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun z _ => hφdiff z) (fun z _ => hC z) convex_univ (Set.mem_univ x) (Set.mem_univ y)
  have hmeasT : Tendsto (fun h : ℝ => volume (Set.Ioo (T - h) T)) (𝓝[>] 0) (𝓝 0) := by
    have hEq : (fun h : ℝ => volume (Set.Ioo (T - h) T)) = fun h => ENNReal.ofReal h := by
      funext h; rw [Real.volume_Ioo]; ring_nf
    rw [hEq]
    have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      (continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal hid
  have hIntU : Tendsto (fun h : ℝ => ∫ s in Set.Ioo (T - h) T, ‖u s‖) (𝓝[>] 0) (𝓝 0) :=
    hu.norm.tendsto_setIntegral_nhds_zero hmeasT
  have hB : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      ‖h⁻¹ • (∫ s in Set.Ioo (T - h) T, (φ (s - h) - φ s) • u s)‖
        ≤ C * (∫ s in Set.Ioo (T - h) T, ‖u s‖) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hhpos : (0 : ℝ) < h := hh
    have hvol : volume.real (Set.Ioo (T - h) T) = h := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    have hInt1 : IntegrableOn (fun s => ‖(φ (s - h) - φ s) • u s‖) (Set.Ioo (T - h) T) volume := by
      have hbdd : ∀ s : ℝ, ‖φ (s - h) - φ s‖ ≤ C * h := by
        intro s
        have h0 := hLip s (s - h)
        simpa [Real.norm_eq_abs, show s - h - s = -h by ring, abs_of_pos hhpos] using h0
      have hsm : Integrable (fun s => (φ (s - h) - φ s) • u s) volume :=
        hu.bdd_smul (C * h)
          ((hφcd.continuous.comp (continuous_id.sub continuous_const)).sub hφcd.continuous).aestronglyMeasurable
          (Filter.Eventually.of_forall hbdd)
      exact hsm.norm.integrableOn
    have hInt2 : IntegrableOn (fun s => (C * h) * ‖u s‖) (Set.Ioo (T - h) T) volume :=
      hu.norm.const_mul (C * h) |>.integrableOn
    have hbound : ‖∫ s in Set.Ioo (T - h) T, (φ (s - h) - φ s) • u s‖
        ≤ (C * h) * ∫ s in Set.Ioo (T - h) T, ‖u s‖ := by
      calc ‖∫ s in Set.Ioo (T - h) T, (φ (s - h) - φ s) • u s‖
          ≤ ∫ s in Set.Ioo (T - h) T, ‖(φ (s - h) - φ s) • u s‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioo (T - h) T, (C * h) * ‖u s‖ := by
            apply setIntegral_mono_on hInt1 hInt2 measurableSet_Ioo
            intro s hs
            rw [norm_smul, Real.norm_eq_abs]
            have hb : |φ (s - h) - φ s| ≤ C * h := by
              have h0 := hLip s (s - h)
              simpa [Real.norm_eq_abs, show s - h - s = -h by ring,
                abs_of_pos hhpos] using h0
            exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
        _ = (C * h) * ∫ s in Set.Ioo (T - h) T, ‖u s‖ := by rw [integral_const_mul]
    calc ‖h⁻¹ • (∫ s in Set.Ioo (T - h) T, (φ (s - h) - φ s) • u s)‖
        = h⁻¹ * ‖∫ s in Set.Ioo (T - h) T, (φ (s - h) - φ s) • u s‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hhpos)]
      _ ≤ h⁻¹ * ((C * h) * ∫ s in Set.Ioo (T - h) T, ‖u s‖) := by gcongr
      _ = C * (∫ s in Set.Ioo (T - h) T, ‖u s‖) := by
          field_simp [hhpos.ne']
  have hlim : Tendsto (fun h : ℝ => C * (∫ s in Set.Ioo (T - h) T, ‖u s‖)) (𝓝[>] 0) (𝓝 0) := by
    have := hIntU.const_mul C
    simpa using this
  have hnorm : Tendsto (fun h : ℝ =>
      ‖h⁻¹ • (∫ s in Set.Ioo (T - h) T, (φ (s - h) - φ s) • u s)‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun h => norm_nonneg _) hB
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- **差商收敛 ⟹ 弱导数**。

设 u ∈ L¹(ℝ;X) 在 [T,∞) 上为零、g ∈ L¹(0,T;X)，且 u 的时间差商在
L¹(0,T;X) 中收敛到 g；则 g 是 u 在 (0,T) 上的时间弱导数。 -/
theorem hasWeakDerivTime_of_tendsto_timeDiffQuot {T : ℝ} (hT : 0 < T)
    {u g : ℝ → X} (hu : Integrable u volume) (huzero : ∀ t, T ≤ t → u t = 0)
    (hg : Integrable g (volume.restrict (Set.Ioo 0 T)))
    (hconv : Tendsto (fun h : ℝ => eLpNorm (fun t => timeDiffQuot h u t - g t) 1
      (volume.restrict (Set.Ioo 0 T))) (𝓝[>] 0) (𝓝 0)) :
    WeakDerivTime T u g := by
  intro φ hφcd hφc hφsupp
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  have hφ0 : φ 0 = 0 := by
    by_contra h
    exact (show (0 : ℝ) ∉ Set.Ioo 0 T from by simp) (hφsupp (Function.mem_support.mpr h))
  obtain ⟨Cφ, hCφ0, hCφ⟩ := otherSpaces.osp_exists_bound_of_hasCompactSupport hφc hφcd.continuous
  have hφmeas : AEStronglyMeasurable φ μ :=
    hφcd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hφbdd : ∀ᵐ t ∂μ, ‖φ t‖ ≤ Cφ := Filter.Eventually.of_forall hCφ
  have hu_meas : AEStronglyMeasurable u volume := hu.aestronglyMeasurable
  -- 差商可测
  have hDmeas : ∀ h : ℝ, AEStronglyMeasurable (fun t => timeDiffQuot h u t) μ := by
    intro h
    have hshift : AEStronglyMeasurable (fun t : ℝ => u (t + h)) volume :=
      hu_meas.comp_quasiMeasurePreserving
        (measurePreserving_add_right volume h).quasiMeasurePreserving
    have hu' : AEStronglyMeasurable u μ := hu_meas.mono_measure Measure.restrict_le_self
    have hshift' : AEStronglyMeasurable (fun t : ℝ => u (t + h)) μ :=
      hshift.mono_measure Measure.restrict_le_self
    have hEqfun : (h⁻¹ • ((fun t : ℝ => u (t + h)) - u))
        = fun t => h⁻¹ • (u (t + h) - u t) := by
      funext t
      rw [Pi.smul_apply, Pi.sub_apply]
    simp only [timeDiffQuot]
    rw [← hEqfun]
    exact (hshift'.sub hu').const_smul h⁻¹
  -- 差商可积
  have hconv_lt : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      eLpNorm (fun t => timeDiffQuot h u t - g t) 1 μ < 1 :=
    (tendsto_order.1 hconv).2 1 zero_lt_one
  have hDint : ∀ᶠ h in 𝓝[>] (0 : ℝ), Integrable (fun t => timeDiffQuot h u t) μ := by
    filter_upwards [hconv_lt] with h hlt
    have hmem : MemLp (fun t => timeDiffQuot h u t - g t) 1 μ :=
      lt_trans hlt (by simp : (1 : ℝ≥0∞) < ⊤)
    have hdiff : Integrable (fun t => timeDiffQuot h u t - g t) μ :=
      memLp_one_iff_integrable.mp hmem
    have hsum : Integrable (fun t => (timeDiffQuot h u t - g t) + g t) μ := hdiff.add hg
    simpa [sub_add_cancel] using hsum
  -- φ • D_h u 的 L¹ 收敛
  have hconvφ : Tendsto (fun h => eLpNorm (fun t => φ t • timeDiffQuot h u t - φ t • g t) 1 μ)
      (𝓝[>] 0) (𝓝 0) := by
    have hlim0 : Tendsto (fun h =>
        ENNReal.ofReal Cφ * eLpNorm (fun t => timeDiffQuot h u t - g t) 1 μ)
        (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun x : ℝ≥0∞ => ENNReal.ofReal Cφ * x :=
        ENNReal.continuous_const_mul (by simp)
      have := hcont.tendsto (0 : ℝ≥0∞) |>.comp hconv
      simpa [Function.comp_def] using this
    have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        eLpNorm (fun t => φ t • timeDiffQuot h u t - φ t • g t) 1 μ
          ≤ ENNReal.ofReal Cφ * eLpNorm (fun t => timeDiffQuot h u t - g t) 1 μ := by
      filter_upwards with h
      have hEq : (fun t => φ t • timeDiffQuot h u t - φ t • g t)
          = fun t => φ t • (timeDiffQuot h u t - g t) := by
        funext t; rw [smul_sub]
      rw [hEq]
      have hmeas : AEStronglyMeasurable (fun t => φ t • (timeDiffQuot h u t - g t)) μ :=
        hφmeas.smul ((hDmeas h).sub hg.aestronglyMeasurable)
      calc eLpNorm (fun t => φ t • (timeDiffQuot h u t - g t)) 1 μ
          ≤ eLpNorm (fun t => Cφ • (timeDiffQuot h u t - g t)) 1 μ := by
            apply eLpNorm_mono hmeas
            intro t
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hCφ0]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hCφ t) (norm_nonneg _)
        _ = ENNReal.ofReal Cφ * eLpNorm (fun t => timeDiffQuot h u t - g t) 1 μ := by
            have hfun : (fun t => Cφ • (timeDiffQuot h u t - g t))
                = Cφ • (fun t => timeDiffQuot h u t - g t) := rfl
            rw [hfun, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hCφ0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Filter.Eventually.of_forall fun h => zero_le) hbound
  -- ∫ φ D_h u → ∫ φ g
  have hintφ : ∀ᶠ h in 𝓝[>] (0 : ℝ), Integrable (fun t => φ t • timeDiffQuot h u t) μ := by
    filter_upwards [hDint] with h hD
    exact hD.bdd_smul Cφ hφmeas hφbdd
  have hLHS : Tendsto (fun h => ∫ t in Set.Ioo 0 T, φ t • timeDiffQuot h u t)
      (𝓝[>] 0) (𝓝 (∫ t in Set.Ioo 0 T, φ t • g t)) := by
    have hmain := tendsto_setIntegral_of_L1' (μ := volume.restrict (Set.Ioo 0 T))
      (l := 𝓝[>] (0 : ℝ)) (f := fun t => φ t • g t)
      (F := fun h t => φ t • timeDiffQuot h u t) hintφ hconvφ Set.univ
    simpa using hmain
  -- 右端写成三项
  have hident : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∫ t in Set.Ioo 0 T, φ t • timeDiffQuot h u t
        = (∫ s in Set.Ioo 0 T, diffQuotTestFun φ u T h s)
          - h⁻¹ • (∫ s in Set.Ioo 0 h, φ s • u s)
          + h⁻¹ • (∫ s in Set.Ioo (T - h) T, (φ (s - h) - φ s) • u s) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < T / 2 by linarith))] with h hh0 hhT2
    have hhpos : (0 : ℝ) < h := hh0
    have hhT : 2 * h < T := by linarith [hhpos, show h < T / 2 from hhT2]
    rw [integral_smul_timeDiffQuot_eq hu huzero hφcd hφc hhpos hhT]
    have hsub : Set.Ioo h (T - h) ⊆ Set.Ioo 0 T := fun s hs =>
      ⟨by linarith [show h < s from hs.1], by linarith [show s < T - h from hs.2]⟩
    have hAeq : (∫ s in Set.Ioo 0 T, diffQuotTestFun φ u T h s)
        = h⁻¹ • (∫ s in Set.Ioo h (T - h), (φ (s - h) - φ s) • u s) := by
      have hzero : ∀ s ∈ Set.Ioo 0 T \ Set.Ioo h (T - h), diffQuotTestFun φ u T h s = 0 := by
        intro s hs
        rw [diffQuotTestFun, if_neg]
        intro hmem
        exact hs.2 hmem
      calc (∫ s in Set.Ioo 0 T, diffQuotTestFun φ u T h s)
          = ∫ s in Set.Ioo h (T - h), diffQuotTestFun φ u T h s :=
            setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub hzero
        _ = ∫ s in Set.Ioo h (T - h), ((φ (s - h) - φ s) / h) • u s := by
            apply setIntegral_congr_fun measurableSet_Ioo
            intro s hs
            rw [diffQuotTestFun, if_pos hs]
        _ = h⁻¹ • (∫ s in Set.Ioo h (T - h), (φ (s - h) - φ s) • u s) := by
            rw [← integral_smul]
            apply setIntegral_congr_fun measurableSet_Ioo
            intro s hs
            dsimp only
            rw [div_eq_mul_inv, smul_smul, mul_comm]
    rw [hAeq]
    congr 1
    module
  -- 三项的极限
  have hA := tendsto_integral_diffQuotTestFun (T := T) hu hφcd hφc
  have hB := tendsto_inv_smul_integral_Ioo_zero hu hφcd hφc hφ0
  have hC := tendsto_inv_smul_integral_Ioo_T_sub (T := T) hu hφcd hφc
  have hRHS : Tendsto (fun h =>
        (∫ s in Set.Ioo 0 T, diffQuotTestFun φ u T h s)
          - h⁻¹ • (∫ s in Set.Ioo 0 h, φ s • u s)
          + h⁻¹ • (∫ s in Set.Ioo (T - h) T, (φ (s - h) - φ s) • u s))
      (𝓝[>] 0) (𝓝 (-(∫ s in Set.Ioo 0 T, deriv φ s • u s))) := by
    have h1 : Tendsto (fun h =>
          (∫ s in Set.Ioo 0 T, diffQuotTestFun φ u T h s)
            - h⁻¹ • (∫ s in Set.Ioo 0 h, φ s • u s))
        (𝓝[>] 0) (𝓝 (-(∫ s in Set.Ioo 0 T, deriv φ s • u s) - 0)) :=
      hA.sub hB
    have h2 := h1.add hC
    simpa using h2
  have hsame : Tendsto (fun h => ∫ t in Set.Ioo 0 T, φ t • timeDiffQuot h u t)
      (𝓝[>] 0) (𝓝 (-(∫ s in Set.Ioo 0 T, deriv φ s • u s))) :=
    hRHS.congr' (hident.mono fun h hh => hh.symm)
  have hEq : (∫ t in Set.Ioo 0 T, φ t • g t) = -(∫ t in Set.Ioo 0 T, deriv φ t • u t) :=
    tendsto_nhds_unique hLHS hsame
  rw [hEq]
  simp only [neg_neg]
  rfl

/-! ## 2. `E` 的空间可测性与 `L²` 算子 -/

section Measurability

variable [NeZero n]

/-- 剪切（法向缩放）保持 `AEStronglyMeasurable`：下半空间上的 `w ∘ extShear a` 可测。 -/
theorem ext_aestronglyMeasurable_comp_extShear {a : ℝ} (ha : 0 < a)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : AEStronglyMeasurable w
      (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))})) :
    AEStronglyMeasurable (fun x => w (extShear a x))
      (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0}) := by
  have ha0 : a ≠ 0 := ha.ne'
  set A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := extShearEquiv ha0 with hAdef
  have hAfun : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = extShear a := rfl
  have hAemb : MeasurableEmbedding (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hAmeas : Measurable (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := hAemb.measurable
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    (LinearEquiv.isUnit_det' A).ne_zero
  have hmap : Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) volume
      = ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hH : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hpre : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}
      = {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} := by
    ext x
    have hx : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = extShear a x := rfl
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hx, extShear_self_coord]
    constructor
    · intro h
      by_contra hc
      have hc' : 0 ≤ x (lastCoord (n := n)) := le_of_not_gt hc
      have h2 : -a * x (lastCoord (n := n)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hc'
      linarith
    · intro h
      exact mul_pos_of_neg_of_neg (by linarith) h
  have hkey : Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
      = ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)))⁻¹| •
          volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} := by
    rw [← hpre, ← Measure.restrict_map hAmeas hH, hmap, Measure.restrict_smul]
  rw [← hAfun]
  change AEStronglyMeasurable (w ∘ ⇑A)
    (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
  rw [← hAemb.aestronglyMeasurable_map_iff]
  change AEStronglyMeasurable w (Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0}))
  rw [hkey]
  exact hw.smul_measure (ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n)))⁻¹|)

/-- 反射保持 `AEStronglyMeasurable`：上半空间上的可测函数，其高阶反射在全空间可测。 -/
theorem ext_aestronglyMeasurable_reflectHalfSpace {m : ℕ} {c : Fin (m + 1) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : AEStronglyMeasurable w
      (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))})) :
    AEStronglyMeasurable (reflectHalfSpace m c w) volume := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | 0 ≤ x (lastCoord (n := n))} with hH
  have hHmeas : MeasurableSet H := by
    rw [hH]; exact measurableSet_le measurable_const (by fun_prop)
  have hHc : Hᶜ = {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} := by
    rw [hH]; ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hsplit : volume = volume.restrict H + volume.restrict Hᶜ :=
    (Measure.restrict_add_restrict_compl hHmeas).symm
  have hplus : AEStronglyMeasurable w
      (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}) :=
    hw.mono_measure (Measure.restrict_mono
      (fun x hx => (show (0:ℝ) ≤ x (lastCoord (n := n)) from le_of_lt hx)) le_rfl)
  have hHpart : AEStronglyMeasurable (reflectHalfSpace m c w) (volume.restrict H) := by
    refine hw.congr ?_
    filter_upwards [ae_restrict_mem hHmeas] with x hx
    rw [reflectHalfSpace, if_pos (show (0:ℝ) ≤ x (lastCoord (n := n)) from hx)]
  have hHcpart : AEStronglyMeasurable (reflectHalfSpace m c w) (volume.restrict Hᶜ) := by
    rw [hHc]
    have hsum : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
        ∑ j : Fin (m + 1), c j * w (extShear (((j : ℝ) + 1)⁻¹) x))
        (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0}) := by
      have hsum0 := Finset.aestronglyMeasurable_sum
        (μ := volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
        (s := Finset.univ)
        (f := fun j (x : EuclideanSpace ℝ (Fin n)) =>
          c j * w (extShear (((j : ℝ) + 1)⁻¹) x)) (fun j _ => ?_)
      · have hfun : (∑ i : Fin (m + 1), (fun x : EuclideanSpace ℝ (Fin n) =>
            c i * w (extShear (((i : ℝ) + 1)⁻¹) x)))
            = fun x => ∑ j : Fin (m + 1), c j * w (extShear (((j : ℝ) + 1)⁻¹) x) := by
          funext x
          rw [Finset.sum_apply]
        rwa [hfun] at hsum0
      · have hpos : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
        exact (ext_aestronglyMeasurable_comp_extShear hpos hplus).const_mul (c j)
    refine hsum.congr ?_
    have hnegMeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} :=
      measurableSet_lt (by fun_prop) measurable_const
    filter_upwards [ae_restrict_mem hnegMeas] with x hx
    rw [reflectHalfSpace, if_neg (not_le.mpr hx)]
    simp only [extShear_apply]
  rw [hsplit, aestronglyMeasurable_add_measure_iff]
  exact ⟨hHpart, hHcpart⟩

/-- **边界片的半空间部分可测**。 -/
theorem extOp_halfFun_aestronglyMeasurable {m : ℕ} (D : ExtOpData (n := n) m)
    (i : Fin D.N) (l : Fin D.L) (hji : D.j i = some l)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict D.U)) :
    AEStronglyMeasurable (D.halfFun i l u) volume := by
  classical
  have h1cd : ContDiffOn ℝ 1 (⇑(D.Ψ l)) (D.Ψ l).source :=
    (D.Ψcd l).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  have h1scd : ContDiffOn ℝ 1 (⇑(D.Ψ l).symm) (D.Ψ l).target :=
    (D.Ψscd l).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  have hdet' := ext_hasFDerivAt_symm_of_contDiffOn (D.Ψ l).symm h1cd
  have hqmpS : QuasiMeasurePreserving (⇑(D.Ψ l).symm)
      (volume.restrict (D.Ψ l).target) (volume.restrict (D.Ψ l).source) :=
    ext_quasiMeasurePreserving_chart (D.Ψ l).symm hdet'
  have huU : AEStronglyMeasurable (D.U.indicator u) volume :=
    (aestronglyMeasurable_indicator_iff D.Uopen.measurableSet).mpr hu
  have huUs : AEStronglyMeasurable (D.U.indicator u) (volume.restrict (D.Ψ l).source) :=
    huU.mono_measure Measure.restrict_le_self
  have hcomp : AEStronglyMeasurable (fun y => D.U.indicator u ((D.Ψ l).symm y))
      (volume.restrict (D.Ψ l).target) :=
    huUs.comp_quasiMeasurePreserving hqmpS
  have hχ : AEStronglyMeasurable (D.χ i) (volume.restrict (D.Ψ l).target) :=
    (D.χcd i).continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hprod : AEStronglyMeasurable
      (fun y => D.χ i y * D.U.indicator u ((D.Ψ l).symm y)) (volume.restrict (D.Ψ l).target) :=
    hχ.mul hcomp
  have hH : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))} :=
    measurableSet_lt measurable_const (by fun_prop)
  have htarget : AEStronglyMeasurable (D.halfFun i l u) (volume.restrict (D.Ψ l).target) := by
    have hhalf_eq : D.halfFun i l u =
        {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))}.indicator
          (fun y => D.χ i y * D.U.indicator u ((D.Ψ l).symm y)) := by
      funext y
      by_cases hy : 0 < y (lastCoord (n := n))
      · simp [ExtOpData.halfFun, Set.indicator, hy]
      · simp [ExtOpData.halfFun, Set.indicator, hy]
    rw [hhalf_eq]
    exact hprod.indicator hH
  have hsupp : Function.support (D.halfFun i l u) ⊆ (D.Ψ l).target := by
    intro y hy
    by_contra hyt
    have hχ0 : D.χ i y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hc => hyt (D.χs i l hji hc))
    have hval : D.halfFun i l u y =
        (if 0 < y (lastCoord (n := n)) then
          D.χ i y * D.U.indicator u ((D.Ψ l).symm y) else 0) := rfl
    have hyne : D.halfFun i l u y ≠ 0 := hy
    rw [hval] at hyne
    by_cases hy0 : 0 < y (lastCoord (n := n))
    · rw [if_pos hy0, hχ0, zero_mul] at hyne
      exact hyne rfl
    · rw [if_neg hy0] at hyne
      exact hyne rfl
  have hind : (D.Ψ l).target.indicator (D.halfFun i l u) = D.halfFun i l u := by
    funext y
    by_cases hy : y ∈ (D.Ψ l).target
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      by_contra h
      exact hy (hsupp (Function.mem_support.mpr (Ne.symm h)))
  have hglobal : AEStronglyMeasurable ((D.Ψ l).target.indicator (D.halfFun i l u)) volume :=
    (aestronglyMeasurable_indicator_iff (D.Ψ l).open_target.measurableSet).mpr htarget
  rwa [hind] at hglobal

/-- 内部片可测。 -/
theorem extOp_piece_aestronglyMeasurable_none {m : ℕ} (D : ExtOpData (n := n) m)
    (i : Fin D.N) (hji : D.j i = none) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict D.U)) :
    AEStronglyMeasurable (D.piece i u) volume := by
  have hθ : AEStronglyMeasurable (D.θ i) volume := (D.θcd i).continuous.aestronglyMeasurable
  have huU : AEStronglyMeasurable (D.U.indicator u) volume :=
    (aestronglyMeasurable_indicator_iff D.Uopen.measurableSet).mpr hu
  have hprod : AEStronglyMeasurable (fun x => D.θ i x * D.U.indicator u x) volume := hθ.mul huU
  refine hprod.congr ?_
  filter_upwards with x
  by_cases hx : x ∈ D.U
  · rw [Set.indicator_of_mem hx]
    simp only [ExtOpData.piece, hji]
  · have hsub : tsupport (D.θ i) ⊆ D.U := by simpa [hji] using D.θs i
    have h0 : D.θ i x = 0 := image_eq_zero_of_notMem_tsupport (fun hc => hx (hsub hc))
    rw [Set.indicator_of_notMem hx, mul_zero]
    simp only [ExtOpData.piece, hji, h0, zero_mul]

/-- 边界片可测。 -/
theorem extOp_piece_aestronglyMeasurable_some {m : ℕ} (D : ExtOpData (n := n) m)
    (i : Fin D.N) (l : Fin D.L) (hji : D.j i = some l)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict D.U)) :
    AEStronglyMeasurable (D.piece i u) volume := by
  classical
  have h1cd : ContDiffOn ℝ 1 (⇑(D.Ψ l)) (D.Ψ l).source :=
    (D.Ψcd l).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  have h1scd : ContDiffOn ℝ 1 (⇑(D.Ψ l).symm) (D.Ψ l).target :=
    (D.Ψscd l).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  obtain ⟨ε₁, hε₁0, hε₁⟩ :=
    (D.θc i).isCompact.exists_cthickening_subset_open (D.Ψ l).open_source
      (by
        have hsub : tsupport (D.θ i) ⊆ D.V l := by simpa [hji] using D.θs i
        exact hsub.trans (D.Vsub l))
  set W₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε₁ (tsupport (D.θ i)) with hW₁
  have hW₁o : IsOpen W₁ := Metric.isOpen_thickening
  have hW₁c : IsCompact (closure W₁) :=
    (D.θc i).isCompact.cthickening (r := ε₁) |>.of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening ε₁ _)
  have hW₁sub : closure W₁ ⊆ (D.Ψ l).source :=
    (Metric.closure_thickening_subset_cthickening ε₁ _).trans hε₁
  -- 反射项可测
  have hhalf : AEStronglyMeasurable (D.halfFun i l u)
      (volume.restrict {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y (lastCoord (n := n))}) :=
    (extOp_halfFun_aestronglyMeasurable D i l hji hu).mono_measure Measure.restrict_le_self
  have hRmeas : AEStronglyMeasurable (reflectHalfSpace m D.c (D.halfFun i l u)) volume :=
    ext_aestronglyMeasurable_reflectHalfSpace hhalf
  have hRmeasT : AEStronglyMeasurable (reflectHalfSpace m D.c (D.halfFun i l u))
      (volume.restrict (D.Ψ l).target) := hRmeas.mono_measure Measure.restrict_le_self
  obtain ⟨C₁, hC₁0, hcomp⟩ := ext_eLpNorm_comp_restr_le (Φ := D.Ψ l) h1scd hW₁o hW₁c hW₁sub
    (p := 2) (by norm_num) (by norm_num)
  have hPush : AEStronglyMeasurable
      (fun x => reflectHalfSpace m D.c (D.halfFun i l u) ((D.Ψ l) x))
      (volume.restrict W₁) := (hcomp _ hRmeasT).1
  have hpieceEq : D.piece i u =
      fun x => D.θ i x * reflectHalfSpace m D.c (D.halfFun i l u) ((D.Ψ l) x) := by
    funext x
    simp only [ExtOpData.piece, hji]
  have hsupp : Function.support (fun x =>
      D.θ i x * reflectHalfSpace m D.c (D.halfFun i l u) ((D.Ψ l) x)) ⊆ W₁ := by
    intro x hx
    have hx' : D.θ i x * reflectHalfSpace m D.c (D.halfFun i l u) ((D.Ψ l) x) ≠ 0 := hx
    have hxθ : x ∈ Function.support (D.θ i) := by
      intro h0
      exact hx' (by rw [h0, zero_mul])
    exact Metric.self_subset_thickening hε₁0 _ (subset_tsupport (D.θ i) hxθ)
  have hmeasW : AEStronglyMeasurable
      (fun x => D.θ i x * reflectHalfSpace m D.c (D.halfFun i l u) ((D.Ψ l) x))
      (volume.restrict W₁) :=
    ((D.θcd i).continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul hPush
  have hind : W₁.indicator (fun x =>
      D.θ i x * reflectHalfSpace m D.c (D.halfFun i l u) ((D.Ψ l) x))
      = fun x => D.θ i x * reflectHalfSpace m D.c (D.halfFun i l u) ((D.Ψ l) x) := by
    funext x
    by_cases hx : x ∈ W₁
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      by_contra h
      exact hx (hsupp (Function.mem_support.mpr (Ne.symm h)))
  have hglobal : AEStronglyMeasurable
      (W₁.indicator (fun x => D.θ i x * reflectHalfSpace m D.c (D.halfFun i l u) ((D.Ψ l) x)))
      volume :=
    (aestronglyMeasurable_indicator_iff hW₁o.measurableSet).mpr hmeasW
  rw [hpieceEq]
  rwa [hind] at hglobal

/-- 单片可测。 -/
theorem extOp_piece_aestronglyMeasurable {m : ℕ} (D : ExtOpData (n := n) m)
    (i : Fin D.N) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict D.U)) :
    AEStronglyMeasurable (D.piece i u) volume := by
  cases hji : D.j i with
  | none => exact extOp_piece_aestronglyMeasurable_none D i hji hu
  | some l => exact extOp_piece_aestronglyMeasurable_some D i l hji hu

/-- **`E` 把可测函数送成可测函数**。 -/
theorem extOp_aestronglyMeasurable {m : ℕ} (D : ExtOpData (n := n) m)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict D.U)) :
    AEStronglyMeasurable (D.op u) volume := by
  have hsum := Finset.aestronglyMeasurable_sum (s := Finset.univ)
    (f := fun i (x : EuclideanSpace ℝ (Fin n)) => D.piece i u x)
    (fun i _ => extOp_piece_aestronglyMeasurable D i hu)
  have hfun : (∑ i : Fin D.N, (fun x : EuclideanSpace ℝ (Fin n) => D.piece i u x))
      = fun x => ∑ i : Fin D.N, D.piece i u x := by
    funext x
    rw [Finset.sum_apply]
  rw [hfun] at hsum
  change AEStronglyMeasurable (fun x => ∑ i : Fin D.N, D.piece i u x) volume
  exact hsum

/-- `E` 把 `L²(U)` 元素送成 `L²(ℝⁿ)` 元素（可测性 + 有界性）。 -/
theorem extOp_memLp {m : ℕ} (D : ExtOpData (n := n) m)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 (volume.restrict D.U)) :
    MemLp (D.op u) 2 volume := by
  obtain ⟨C, hC0, hC⟩ := extOp_eLpNorm_le (p := 2) D (by norm_num) (by norm_num)
  have hle := hC u hu
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu)

/-- **`E` 在 `L²` 等价类上良定义**：`u = v` 于 `U` 上几乎处处时 `E u = E v` 于全空间几乎处处。 -/
theorem extOp_ae_eq_of_ae_eq {m : ℕ} (D : ExtOpData (n := n) m)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict D.U))
    (hv_meas : AEStronglyMeasurable v (volume.restrict D.U))
    (hu : MemLp u 2 (volume.restrict D.U)) (hv : MemLp v 2 (volume.restrict D.U))
    (h : u =ᵐ[volume.restrict D.U] v) :
    D.op u =ᵐ[volume] D.op v := by
  obtain ⟨C, hC0, hC⟩ := extOp_eLpNorm_le (p := 2) D (by norm_num) (by norm_num)
  have hw_meas : AEStronglyMeasurable (u - v) (volume.restrict D.U) := hu_meas.sub hv_meas
  have hw_mem : MemLp (u - v) 2 (volume.restrict D.U) := hu.sub hv
  have hweq : u - v =ᵐ[volume.restrict D.U] 0 := by
    filter_upwards [h] with x hx
    simp [Pi.sub_apply, hx]
  have hw_zero : eLpNorm (u - v) 2 (volume.restrict D.U) = 0 := by
    rw [eLpNorm_eq_zero_iff (by norm_num)]
    exact hweq
  have hbound : eLpNorm (D.op (u - v)) 2 volume = 0 := by
    have hle := hC (u - v) hw_mem
    rw [hw_zero, mul_zero] at hle
    exact le_antisymm hle zero_le
  have hdiff : D.op u - D.op v = D.op (u - v) := by
    exact (extOp_sub D u v).symm
  have hzero : D.op u - D.op v =ᵐ[volume] 0 := by
    rw [eLpNorm_eq_zero_iff (by norm_num)] at hbound
    rw [hdiff]
    exact hbound
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

end Measurability

