import MathNote.PDE.Inequalities.Hardy

/-!
# `H = W`：`W^{1,p}(ℝⁿ)` 中的 `C_c^∞` 逼近（Evans §5.5 定理 3 的全空间情形）

Evans §5.5 定理 3（Meyers–Serrin）说 `C^∞(U) ∩ W^{k,p}(U)` 在 `W^{k,p}(U)` 中稠密；
其 `W^{1,p}_0` 版本

`u ∈ W^{1,p}(ℝⁿ) ⟹ u ∈ W^{1,p}_0(ℝⁿ)`

（即 `MemWkpOn p 1 univ u → MemWkp0On p 1 univ u`，本文件记作 `H = W`）是习题 12
（Hardy 不等式）与若干其它结论共用的缺失环节。

## 证明路线

1. **截断**：`hwChi k x = θ(x/(k+1))`（`θ` 是 `rIn = 1`、`rOut = 2` 的光滑 bump），
   故 `hwChi k = 1` 于 `closedBall 0 (k+1)`、支在 `closedBall 0 (2(k+1))`。
2. **截断后仍在 `W^{1,p}`**：对 `v_k = χ_k · u` 用弱 Leibniz 法则
   （`Approximation.hasWeakDerivMulti_leib`，取 `V [] = u`、`V [i] = g_i`、`k = 1`），
   其 Leibniz 和的 `L^p` 归属由 `Approximation.ms_memLp_leib` 给出。
3. **截断后有紧支撑 ⟹ 属于 `W^{1,p}_0`**：`Hardy.hardySharp_memWkp0On_of_hasCompactSupport`。
4. **`v_k → u` 于 `W^{1,p}`**：`v_k - u = (χ_k - 1)u` 与 `∂_i v_k - g_i` 都落在
   `hwShell k = {‖x‖ ≥ k+1}` 上，且系数一致有界；而 `L^p` 函数在球外的尾部 `eLpNorm`
   趋于零（`hw_tendsto_eLpNorm_indicator_compl_ball`，由
   `lintegral_tendsto_of_tendsto_of_antitone` 加 `ENNReal` 幂函数连续性得到）。
5. **`MemWkp0On` 对 `W^{1,p}` 极限封闭**（对角线论证，`hw_memWkp0On_of_tendsto`）。

## 主要结论

* `hw_memWkp0On_of_memWkpOn_of_hasCompactSupport`：紧支撑版本（直接由
  `hardySharp_memWkp0On_of_hasCompactSupport` 得到）。
* `hw_memWkp0On_of_memWkpOn_univ`：**不需要紧支撑**的版本，即 `H = W`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 截断函数 `χ_k` 与球外区域 `S_k` -/

/-- 全空间截断 `χ_k(x) = θ(x/(k+1))`，其中 `θ` 是 `rIn = 1`、`rOut = 2` 的光滑 bump：
`χ_k = 1` 于 `closedBall 0 (k+1)`，`χ_k = 0` 于 `closedBall 0 (2(k+1))` 之外。 -/
noncomputable def hwChi (n : ℕ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hardySharpBump n ((hardySharpC k)⁻¹ • x)

/-- 球外区域 `S_k = {x | ‖x‖ ≥ k+1} = (ball 0 (k+1))ᶜ`。 -/
noncomputable def hwShell (n : ℕ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1))ᶜ

theorem hwShell_antitone : Antitone (hwShell n) := by
  intro a b hab
  refine Set.compl_subset_compl.mpr (Metric.ball_subset_ball ?_)
  have h : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  linarith

theorem hwShell_measurable (k : ℕ) : MeasurableSet (hwShell n k) :=
  Metric.isOpen_ball.measurableSet.compl

/-- 球内点的足够大的 `k` 上不属于 `S_k`。 -/
theorem hwShell_eventually_notMem (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᶠ k : ℕ in atTop, x ∉ hwShell n k := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖)
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  simp only [hwShell, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
  have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

theorem hwChi_contDiff (k : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (hwChi n k) := by
  show ContDiff ℝ (↑(⊤ : ℕ∞))
    (fun x : EuclideanSpace ℝ (Fin n) => hardySharpBump n ((hardySharpC k)⁻¹ • x))
  have h : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x : EuclideanSpace ℝ (Fin n) => (hardySharpC k)⁻¹ • x) :=
    ContinuousLinearMap.contDiff
      ((hardySharpC k)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
  exact (hardySharpBump_contDiff n).comp h

theorem hwChi_hasCompactSupport (k : ℕ) : HasCompactSupport (hwChi n k) :=
  (hardySharpBump_hasCompactSupport n).comp_smul (c := (hardySharpC k)⁻¹)
    (inv_ne_zero (hardySharpC_ne_zero k))

theorem hwChi_nonneg (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ hwChi n k x :=
  hardySharpBump_nonneg n _

theorem hwChi_le_one (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : hwChi n k x ≤ 1 :=
  hardySharpBump_le_one n _

/-- 在 `closedBall 0 (k+1)` 上 `χ_k ≡ 1`。 -/
theorem hwChi_eq_one {k : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ hardySharpC k) :
    hwChi n k x = 1 := by
  apply hardySharpBump_eq_one n
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hardySharpC_pos k))]
  calc (hardySharpC k)⁻¹ * ‖x‖
      ≤ (hardySharpC k)⁻¹ * hardySharpC k :=
        mul_le_mul_of_nonneg_left hx (le_of_lt (inv_pos.mpr (hardySharpC_pos k)))
    _ = 1 := inv_mul_cancel₀ (hardySharpC_ne_zero k)

/-- 在 `closedBall 0 (2(k+1))` 之外 `χ_k ≡ 0`。 -/
theorem hwChi_eq_zero {k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : 2 * hardySharpC k ≤ ‖x‖) : hwChi n k x = 0 := by
  apply hardySharpBump_eq_zero n
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hardySharpC_pos k))]
  have h : 2 ≤ (hardySharpC k)⁻¹ * ‖x‖ := by
    calc (2 : ℝ) = (hardySharpC k)⁻¹ * (2 * hardySharpC k) := by field_simp
      _ ≤ (hardySharpC k)⁻¹ * ‖x‖ :=
          mul_le_mul_of_nonneg_left hx (le_of_lt (inv_pos.mpr (hardySharpC_pos k)))
  exact h

/-- 在球 `ball 0 (k+1)` 的每一点附近 `χ_k` 恒等于 `1`。 -/
theorem hwChi_eventuallyEq_one {k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < hardySharpC k) : hwChi n k =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (hardySharpC k) ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds (by simpa [dist_eq_norm] using hx)
  filter_upwards [hball] with y hy
  exact hwChi_eq_one (le_of_lt (by simpa [dist_eq_norm] using hy))

/-- 在球 `ball 0 (k+1)` 内 `fderiv χ_k = 0`。 -/
theorem hwChi_fderiv_eq_zero {k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < hardySharpC k) : fderiv ℝ (hwChi n k) x = 0 := by
  rw [EventuallyEq.fderiv_eq (hwChi_eventuallyEq_one hx)]
  simp

/-- 在球 `ball 0 (k+1)` 内 `∂_i χ_k = 0`。 -/
theorem hwChi_fderiv_apply_eq_zero {k : ℕ} {i : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < hardySharpC k) :
    (fderiv ℝ (hwChi n k) x) (EuclideanSpace.single i 1) = 0 := by
  rw [hwChi_fderiv_eq_zero hx]
  simp

/-- 链式法则：`∂_i χ_k(x) = (k+1)⁻¹ · (∂_i θ)(x/(k+1))`。 -/
theorem hwChi_fderiv_apply (k : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (hwChi n k) x) (EuclideanSpace.single i 1)
      = (hardySharpC k)⁻¹ *
        ((fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
          ((hardySharpC k)⁻¹ • x)) (EuclideanSpace.single i 1)) := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (hardySharpC k)⁻¹ • y)
      ((hardySharpC k)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    ContinuousLinearMap.hasFDerivAt
      ((hardySharpC k)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
  have hb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
        ((hardySharpC k)⁻¹ • x)) ((hardySharpC k)⁻¹ • x) :=
    ((hardySharpBump_contDiff n).differentiable (by simp) ((hardySharpC k)⁻¹ • x)).hasFDerivAt
  have hcomp := hb.comp x hlin
  have hEq : fderiv ℝ (hwChi n k) x
      = (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
          ((hardySharpC k)⁻¹ • x)).comp
        ((hardySharpC k)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) :=
    hcomp.fderiv
  rw [hEq]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

/-- `∂_i χ_k` 对 `k` 一致有界。 -/
theorem hwChi_fderiv_apply_bound (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      |(fderiv ℝ (hwChi n k) x) (EuclideanSpace.single i 1)| ≤ C := by
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous
    (hasCompactSupport_fderiv_apply (hardySharpBump_hasCompactSupport n)
      (EuclideanSpace.single i 1))
    (continuous_fderiv_apply (hardySharpBump_contDiff n) (EuclideanSpace.single i 1))
  refine ⟨C, le_trans (norm_nonneg _) (hC 0), fun k x => ?_⟩
  rw [hwChi_fderiv_apply k i x, abs_mul,
    abs_of_pos (inv_pos.mpr (hardySharpC_pos k))]
  have hCx : |((fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
      ((hardySharpC k)⁻¹ • x)) (EuclideanSpace.single i 1))| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact hC _
  have hle : (hardySharpC k)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_one (hardySharpC_pos k)]
    exact hardySharpC_ge_one k
  calc (hardySharpC k)⁻¹ *
        |((fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => hardySharpBump n y)
          ((hardySharpC k)⁻¹ • x)) (EuclideanSpace.single i 1))|
      ≤ 1 * C := mul_le_mul hle hCx (abs_nonneg _) zero_le_one
    _ = C := one_mul C

/-! ## `L^p` 函数在球外的尾部 -/

/-- `1/(k+1) → 0`（`ENNReal` 版本，用于对角线论证中的误差控制）。 -/
theorem hw_tendsto_ofReal_inv_succ :
    Tendsto (fun k : ℕ => ENNReal.ofReal (((k : ℝ) + 1)⁻¹)) atTop (nhds 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with htop | htop
  · exact ⟨0, fun m _ => by rw [htop]; exact ENNReal.ofReal_lt_top.le⟩
  · have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    obtain ⟨N, hN⟩ := exists_nat_gt (ε.toReal)⁻¹
    refine ⟨N, fun m hm => ?_⟩
    have hm' : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : ((m : ℝ) + 1)⁻¹ ≤ ε.toReal := by
      have hlt : ((m : ℝ) + 1)⁻¹ < ε.toReal := by
        rw [inv_lt_comm₀ (by positivity) hεpos]
        linarith
      exact hlt.le
    calc ENNReal.ofReal (((m : ℝ) + 1)⁻¹) ≤ ENNReal.ofReal ε.toReal :=
          ENNReal.ofReal_le_ofReal h1
      _ = ε := ENNReal.ofReal_toReal htop

/-- **`L^p` 函数在球外的尾部趋于零**：对 `f ∈ L^p(ℝⁿ)`（`p ≠ 0, ⊤`），
`‖f · 1_{S_k}‖_{L^p} → 0`，其中 `S_k = {‖x‖ ≥ k+1}`（`hwShell k`）。 -/
theorem hw_tendsto_eLpNorm_indicator_compl_ball {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun k : ℕ => eLpNorm ((hwShell n k).indicator f) p volume) atTop (nhds 0) := by
  classical
  set r : ℝ := p.toReal with hrdef
  have hrpos : 0 < r := ENNReal.toReal_pos hp0 hptop
  set g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ r with hgdef
  have hg_ae : AEMeasurable g volume := by
    have h1 : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal ‖f x‖) volume :=
      hf.aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal
    have h2 : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ‖f x‖ₑ) volume := by
      simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using h1
    have h3 : Measurable (fun t : ℝ≥0∞ => t ^ r) := ENNReal.continuous_rpow_const.measurable
    exact h3.comp_aemeasurable h2
  have hanti : ∀ᵐ x ∂volume, Antitone fun k => (hwShell n k).indicator g x := by
    refine Eventually.of_forall fun x => ?_
    intro a b hab
    change (hwShell n b).indicator g x ≤ (hwShell n a).indicator g x
    by_cases hx : x ∈ hwShell n b
    · have hx' : x ∈ hwShell n a := hwShell_antitone hab hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun k => (hwShell n k).indicator g x) atTop (nhds 0) := by
    refine Eventually.of_forall fun x => ?_
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hwShell_eventually_notMem x] with k hk
    exact (Set.indicator_of_notMem hk g).symm
  have h0fin : ∫⁻ x, (hwShell n 0).indicator g x ∂volume ≠ ⊤ := by
    have hle : ∫⁻ x, (hwShell n 0).indicator g x ∂volume ≤ ∫⁻ x, g x ∂volume :=
      lintegral_mono fun x => by
        by_cases hx : x ∈ hwShell n 0
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          exact bot_le
    refine ne_top_of_le_ne_top ?_ hle
    rw [hgdef, hrdef]
    exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hptop hf.eLpNorm_lt_top).ne
  have hmct : Tendsto (fun k => ∫⁻ x, (hwShell n k).indicator g x ∂volume) atTop (nhds 0) := by
    have h := lintegral_tendsto_of_tendsto_of_antitone (μ := volume)
      (f := fun k x => (hwShell n k).indicator g x) (F := fun _ => 0)
      (fun k => hg_ae.indicator (hwShell_measurable k)) hanti h0fin hlim
    simpa using h
  have hE : ∀ k, eLpNorm ((hwShell n k).indicator f) p volume
      = (∫⁻ x, (hwShell n k).indicator g x ∂volume) ^ (1 / r) := by
    intro k
    have hmeas : AEStronglyMeasurable ((hwShell n k).indicator f) volume :=
      hf.aestronglyMeasurable.indicator (hwShell_measurable k)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas, hrdef]
    congr 1
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ hwShell n k
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp only [Pi.zero_apply, hgdef, Real.eNorm_eq_ofReal_abs, abs_zero,
        ENNReal.ofReal_zero]
      exact ENNReal.zero_rpow_of_pos hrpos
  have hrpow : (0 : ℝ≥0∞) ^ (1 / r) = 0 := ENNReal.zero_rpow_of_pos (by positivity)
  have hcont : Tendsto (fun k => (∫⁻ x, (hwShell n k).indicator g x ∂volume) ^ (1 / r))
      atTop (nhds 0) := by
    have hpow : Tendsto (fun t : ℝ≥0∞ => t ^ (1 / r)) (nhds 0) (nhds 0) := by
      have h0 : (0 : ℝ≥0∞) ^ (1 / r) = 0 := ENNReal.zero_rpow_of_pos (by positivity)
      simpa only [h0] using (ENNReal.continuous_rpow_const (y := 1 / r)).tendsto 0
    exact hpow.comp hmct
  simpa only [hE] using hcont


/-! ## 弱 Leibniz 和在一阶单项上的显式公式 -/

/-- `leib` 在一阶单项上的显式公式：`D^{[i]}(w·u) = ∂_i w · u + w · ∂_i u`。 -/
theorem hw_leib_singleton (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n) :
    leib w V [i] = fun x =>
      (fderiv ℝ w x) (EuclideanSpace.single i 1) * V [] x + w x * V [i] x := by
  funext x
  have huniq : ∀ σ : Mask ([] : MultiIndex n), σ = Fin.elim0 := by
    intro σ; funext j; exact absurd j.2 (by simp)
  have hsingle : (Finset.univ : Finset (Mask ([] : MultiIndex n))) = {Fin.elim0} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨Finset.mem_univ _, fun b _ => huniq b⟩
  rw [leib_cons, hsingle]
  simp [Finset.sum_singleton, subIdx_nil, iterDeriv_cons]

/-- **有界函数乘 `L^p` 函数仍在 `L^p` 中**。 -/
theorem hw_memLp_mul_of_bounded {p : ℝ≥0∞}
    {χ f : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hχ : AEStronglyMeasurable χ volume) (hb : ∀ x, ‖χ x‖ ≤ C)
    (hf : MemLp f p volume) :
    MemLp (fun x => χ x * f x) p volume := by
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hb 0)
  refine MemLp.of_le (hf.const_mul C) (hχ.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

/-! ## `MemWkp0On` 对 `W^{1,p}` 极限封闭（对角线论证） -/

set_option maxHeartbeats 2000000 in
/-- **截断误差**：`(χ_k - 1)·u → 0` 于 `L^p`（`u ∈ L^p`）。

逐点有 `‖(χ_k - 1)u‖ ≤ ‖1_{S_k} u‖`（`χ_k ∈ [0,1]`，且 `χ_k = 1` 于 `S_k` 的补集），
故只需 `L^p` 函数在球外的尾部趋于零（`hw_tendsto_eLpNorm_indicator_compl_ball`）。 -/
theorem hw_tendsto_eLpNorm_trunc_sub {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u p volume) :
    Tendsto (fun k : ℕ => eLpNorm (fun x => (hwChi n k x - 1) * u x) p volume)
      atTop (nhds 0) := by
  have hbound : ∀ k, eLpNorm (fun x => (hwChi n k x - 1) * u x) p volume
      ≤ eLpNorm ((hwShell n k).indicator u) p volume := by
    intro k
    refine eLpNorm_mono_ae ?_ ?_
    · exact ((hwChi_contDiff k).continuous.aestronglyMeasurable.sub
        aestronglyMeasurable_const).mul hu.aestronglyMeasurable
    · filter_upwards with x
      by_cases hx : x ∈ hwShell n k
      · rw [Set.indicator_of_mem hx]
        have h1 : ‖hwChi n k x - 1‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hwChi_nonneg k x], by linarith [hwChi_le_one k x]⟩
        calc ‖(hwChi n k x - 1) * u x‖ = ‖hwChi n k x - 1‖ * ‖u x‖ := norm_mul _ _
          _ ≤ 1 * ‖u x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖u x‖ := one_mul _
      · rw [Set.indicator_of_notMem hx]
        have hx' : ‖x‖ < hardySharpC k := by simpa [hwShell, not_le] using hx
        rw [hwChi_eq_one (le_of_lt (by simpa using hx'))]
        simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun k => bot_le) hbound
  exact hw_tendsto_eLpNorm_indicator_compl_ball hp0 hptop hu

set_option maxHeartbeats 2000000 in
/-- **截断的导数误差**：`∂_iχ_k · u + (χ_k - 1)·g → 0` 于 `L^p`。

两项分别处理：`∂_iχ_k` 一致有界（`hwChi_fderiv_apply_bound`）且支在球外
（`hwChi_fderiv_apply_eq_zero`），`(χ_k - 1)` 有界且支在球外；
两块的 `L^p` 范数都被 `1_{S_k}u`、`1_{S_k}g` 的尾部控制。 -/
theorem hw_tendsto_eLpNorm_trunc_deriv {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (i : Fin n) {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p volume) (hg : MemLp g p volume) :
    Tendsto (fun k : ℕ => eLpNorm (fun x =>
      (fderiv ℝ (hwChi n k) x) (EuclideanSpace.single i 1) * u x
        + (hwChi n k x - 1) * g x) p volume) atTop (nhds 0) := by
  obtain ⟨C, hC0, hC⟩ := hwChi_fderiv_apply_bound (n := n) i
  have hb1 : ∀ k, eLpNorm (fun x =>
      (fderiv ℝ (hwChi n k) x) (EuclideanSpace.single i 1) * u x) p volume
      ≤ ENNReal.ofReal C * eLpNorm ((hwShell n k).indicator u) p volume := by
    intro k
    have hAE : AEStronglyMeasurable (fun x =>
        (fderiv ℝ (hwChi n k) x) (EuclideanSpace.single i 1) * u x) volume :=
      (continuous_fderiv_apply (hwChi_contDiff k)
        (EuclideanSpace.single i 1)).aestronglyMeasurable.mul hu.aestronglyMeasurable
    have hpt : ∀ᵐ x ∂volume, ‖(fderiv ℝ (hwChi n k) x) (EuclideanSpace.single i 1) * u x‖
        ≤ ‖(C • (hwShell n k).indicator u) x‖ := by
      filter_upwards with x
      by_cases hx : x ∈ hwShell n k
      · rw [Pi.smul_apply, Set.indicator_of_mem hx]
        simp only [smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hC0]
        exact mul_le_mul_of_nonneg_right (hC k x) (abs_nonneg (u x))
      · rw [Pi.smul_apply, Set.indicator_of_notMem hx]
        have hx' : ‖x‖ < hardySharpC k := by simpa [hwShell, not_le] using hx
        rw [hwChi_fderiv_apply_eq_zero hx']
        simp
    calc eLpNorm (fun x => (fderiv ℝ (hwChi n k) x) (EuclideanSpace.single i 1) * u x)
          p volume
        ≤ eLpNorm (C • (hwShell n k).indicator u) p volume := eLpNorm_mono_ae hAE hpt
      _ = ENNReal.ofReal C * eLpNorm ((hwShell n k).indicator u) p volume := by
          rw [eLpNorm_const_smul]
          congr 1
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC0]
  have hb2 : ∀ k, eLpNorm (fun x => (hwChi n k x - 1) * g x) p volume
      ≤ eLpNorm ((hwShell n k).indicator g) p volume := by
    intro k
    refine eLpNorm_mono_ae ?_ ?_
    · exact ((hwChi_contDiff k).continuous.aestronglyMeasurable.sub
        aestronglyMeasurable_const).mul hg.aestronglyMeasurable
    · filter_upwards with x
      by_cases hx : x ∈ hwShell n k
      · rw [Set.indicator_of_mem hx]
        have h1 : ‖hwChi n k x - 1‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hwChi_nonneg k x], by linarith [hwChi_le_one k x]⟩
        calc ‖(hwChi n k x - 1) * g x‖ = ‖hwChi n k x - 1‖ * ‖g x‖ := norm_mul _ _
          _ ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖g x‖ := one_mul _
      · rw [Set.indicator_of_notMem hx]
        have hx' : ‖x‖ < hardySharpC k := by simpa [hwShell, not_le] using hx
        rw [hwChi_eq_one (le_of_lt (by simpa using hx'))]
        simp
  have hle : ∀ k, eLpNorm (fun x =>
      (fderiv ℝ (hwChi n k) x) (EuclideanSpace.single i 1) * u x
        + (hwChi n k x - 1) * g x) p volume
      ≤ ENNReal.ofReal C * eLpNorm ((hwShell n k).indicator u) p volume
        + eLpNorm ((hwShell n k).indicator g) p volume := by
    intro k
    calc eLpNorm (fun x => (fderiv ℝ (hwChi n k) x) (EuclideanSpace.single i 1) * u x
            + (hwChi n k x - 1) * g x) p volume
        ≤ eLpNorm (fun x => (fderiv ℝ (hwChi n k) x) (EuclideanSpace.single i 1) * u x)
            p volume
          + eLpNorm (fun x => (hwChi n k x - 1) * g x) p volume := eLpNorm_add_le hp1
      _ ≤ _ := add_le_add (hb1 k) (hb2 k)
  have hbd : Tendsto (fun k => ENNReal.ofReal C * eLpNorm ((hwShell n k).indicator u) p volume
      + eLpNorm ((hwShell n k).indicator g) p volume) atTop (nhds 0) := by
    have h2 := hw_tendsto_eLpNorm_indicator_compl_ball (n := n) hp0 hptop hg
    have h1' : Tendsto (fun k => ENNReal.ofReal C *
        eLpNorm ((hwShell n k).indicator u) p volume) atTop (nhds 0) := by
      have hmul : Tendsto (fun x : ℝ≥0∞ => ENNReal.ofReal C * x) (nhds 0) (nhds 0) := by
        simpa using (ENNReal.continuous_const_mul (a := ENNReal.ofReal C)
          ENNReal.ofReal_ne_top).tendsto (0 : ℝ≥0∞)
      exact hmul.comp (hw_tendsto_eLpNorm_indicator_compl_ball (n := n) hp0 hptop hu)
    simpa using h1'.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd (fun k => bot_le) hle

set_option maxHeartbeats 4000000 in
/-- **`MemWkp0On p 1 univ` 对 `W^{1,p}` 极限封闭**。

设 `v k ∈ W^{1,p}_0(ℝⁿ)`、`v k → u` 于 `L^p`、`G k i → g i` 于 `L^p`
（`G k i`、`g i` 分别是 `v k`、`u` 的弱导数），且 `u ∈ W^{1,p}`，则 `u ∈ W^{1,p}_0`。

证明：对每个 `k` 取 `v k` 的试验函数逼近序列中的第 `N k` 项 `ψ k = W k (N k)`，
取 `N k` 使误差和 `S k (N k) < 1/(k+1)`；则 `ψ k` 是试验函数且
`‖ψ k - u‖ ≤ 1/(k+1) + ‖v k - u‖ → 0`，一阶导数同理。 -/
theorem hw_memWkp0On_of_tendsto {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 Set.univ u)
    {v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {G : ℕ → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ k, MemWkp0On p 1 Set.univ (v k))
    (hG : ∀ k i, HasWeakDeriv (v k) (G k i) i)
    (hg : ∀ i, HasWeakDeriv u (g i) i)
    (h0 : Tendsto (fun k => eLpNorm (fun x => v k x - u x) p volume) atTop (nhds 0))
    (h1 : ∀ i, Tendsto (fun k => eLpNorm (fun x => G k i x - g i x) p volume)
      atTop (nhds 0)) :
    MemWkp0On p 1 Set.univ u := by
  classical
  -- 有限和的 `Tendsto`（本库无现成引理，直接对 `Finset` 归纳）
  have hfinset_tendsto : ∀ {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞),
      (∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) →
      Tendsto (fun m => ∑ i ∈ s, f i m) atTop (nhds 0) := by
    intro ι s
    induction s using Finset.induction_on with
    | empty =>
        intro f _
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (nhds 0))
    | insert a s ha ih =>
        intro f hf
        have ha' : Tendsto (f a) atTop (nhds 0) := hf a (Finset.mem_insert_self a s)
        have hs' : Tendsto (fun m => ∑ i ∈ s, f i m) atTop (nhds 0) :=
          ih f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        have heq : (fun m => ∑ i ∈ insert a s, f i m)
            = fun m => f a m + ∑ i ∈ s, f i m := by
          funext m; rw [Finset.sum_insert ha]
        rw [heq]
        simpa using ha'.add hs'
  -- 每个 `v k` 的试验函数逼近序列
  set W : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k => Classical.choose (hv k).2 with hWdef
  have hW_test : ∀ k m, TestFunction Set.univ (W k m) :=
    fun k => (Classical.choose_spec (hv k).2).1
  have hW_conv : ∀ (k : ℕ) (α : MultiIndex n), α.length ≤ 1 → ∃ gg,
      HasWeakDerivMulti (v k) α gg ∧
        Tendsto (fun m => eLpNorm (fun x => iterDeriv (W k m) α x - gg x) p volume)
          atTop (nhds 0) := by
    intro k α hα
    have h := (Classical.choose_spec (hv k).2).2 α hα
    simpa using h
  -- 一阶导数的逼近目标
  set gg : ℕ → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k i => Classical.choose (hW_conv k [i] (by simp)) with hggdef
  have hgg_spec : ∀ k i, HasWeakDerivMulti (v k) [i] (gg k i) :=
    fun k i => (Classical.choose_spec (hW_conv k [i] (by simp))).1
  have hgg_conv : ∀ k i, Tendsto
      (fun m => eLpNorm (fun x => iterDeriv (W k m) [i] x - gg k i x) p volume)
      atTop (nhds 0) :=
    fun k i => (Classical.choose_spec (hW_conv k [i] (by simp))).2
  -- 误差和
  set S : ℕ → ℕ → ℝ≥0∞ := fun k m =>
    eLpNorm (fun x => W k m x - v k x) p volume +
      ∑ i : Fin n, eLpNorm (fun x => iterDeriv (W k m) [i] x - gg k i x) p volume
    with hSdef
  have hS_tendsto : ∀ k, Tendsto (S k) atTop (nhds 0) := by
    intro k
    have hnil : Tendsto (fun m => eLpNorm (fun x => W k m x - v k x) p volume)
        atTop (nhds 0) := by
      obtain ⟨h', hh', hconv⟩ := hW_conv k [] (by simp)
      have hh'eq : h' = v k := hh'
      simpa [hh'eq] using hconv
    have hsum : Tendsto
        (fun m => ∑ i : Fin n, eLpNorm (fun x => iterDeriv (W k m) [i] x - gg k i x) p volume)
        atTop (nhds 0) :=
      hfinset_tendsto Finset.univ
        (fun i m => eLpNorm (fun x => iterDeriv (W k m) [i] x - gg k i x) p volume)
        (fun i _ => hgg_conv k i)
    have heq : S k = fun m => eLpNorm (fun x => W k m x - v k x) p volume +
        ∑ i : Fin n, eLpNorm (fun x => iterDeriv (W k m) [i] x - gg k i x) p volume := by
      funext m; rw [hSdef]
    rw [heq]
    simpa using hnil.add hsum
  -- 选取 `m_k`
  have hex : ∀ k : ℕ, ∃ m, S k m < ENNReal.ofReal (((k : ℝ) + 1)⁻¹) := by
    intro k
    have hbpos : 0 < ENNReal.ofReal (((k : ℝ) + 1)⁻¹) := by
      rw [ENNReal.ofReal_pos]; positivity
    have hev := (tendsto_order.1 (hS_tendsto k)).2 _ hbpos
    exact hev.exists
  set N : ℕ → ℕ := fun k => Classical.choose (hex k) with hNdef
  have hN_spec : ∀ k, S k (N k) < ENNReal.ofReal (((k : ℝ) + 1)⁻¹) :=
    fun k => Classical.choose_spec (hex k)
  -- 零阶收敛
  have hlim0 : Tendsto (fun k => eLpNorm (fun x => W k (N k) x - u x) p volume)
      atTop (nhds 0) := by
    have hb : ∀ k, eLpNorm (fun x => W k (N k) x - u x) p volume
        ≤ ENNReal.ofReal (((k : ℝ) + 1)⁻¹) + eLpNorm (fun x => v k x - u x) p volume := by
      intro k
      have hsplit : (fun x => W k (N k) x - u x)
          = (fun x => W k (N k) x - v k x) + (fun x => v k x - u x) := by
        funext x; simp only [Pi.add_apply]; ring
      have hSle : eLpNorm (fun x => W k (N k) x - v k x) p volume ≤ S k (N k) := by
        show eLpNorm (fun x => W k (N k) x - v k x) p volume
          ≤ eLpNorm (fun x => W k (N k) x - v k x) p volume
            + ∑ i : Fin n, eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - gg k i x) p volume
        calc eLpNorm (fun x => W k (N k) x - v k x) p volume
            = eLpNorm (fun x => W k (N k) x - v k x) p volume + 0 := (add_zero _).symm
          _ ≤ eLpNorm (fun x => W k (N k) x - v k x) p volume
              + ∑ i : Fin n, eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - gg k i x) p volume :=
              by simp
      calc eLpNorm (fun x => W k (N k) x - u x) p volume
          = eLpNorm ((fun x => W k (N k) x - v k x) + (fun x => v k x - u x)) p volume := by
            rw [hsplit]
        _ ≤ eLpNorm (fun x => W k (N k) x - v k x) p volume
              + eLpNorm (fun x => v k x - u x) p volume := eLpNorm_add_le hp1
        _ ≤ ENNReal.ofReal (((k : ℝ) + 1)⁻¹) + eLpNorm (fun x => v k x - u x) p volume :=
            add_le_add (le_trans hSle (hN_spec k).le) le_rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k => bot_le) hb
    simpa using hw_tendsto_ofReal_inv_succ.add h0
  -- 一阶收敛
  have hlim1 : ∀ i : Fin n, Tendsto
      (fun k => eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - g i x) p volume)
      atTop (nhds 0) := by
    intro i
    have hgg_eq : ∀ k, gg k i =ᵐ[volume] G k i := by
      intro k
      obtain ⟨h', hh', hgd⟩ := hgg_spec k i
      have hgd' : HasWeakDeriv (v k) (gg k i) i := by
        rwa [show h' = v k from hh'] at hgd
      exact HasWeakDeriv.ae_eq hgd' (hG k i)
    have hmid : ∀ k, eLpNorm (fun x => gg k i x - G k i x) p volume = 0 := by
      intro k
      refine (eLpNorm_eq_zero_iff (ne_of_gt (lt_of_lt_of_le zero_lt_one hp1))).mpr ?_
      filter_upwards [hgg_eq k] with x hx
      simp only [Pi.sub_apply, Pi.zero_apply]
      rw [hx, sub_self]
    have hb : ∀ k, eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - g i x) p volume
        ≤ ENNReal.ofReal (((k : ℝ) + 1)⁻¹) + eLpNorm (fun x => G k i x - g i x) p volume := by
      intro k
      have hsplit : (fun x => iterDeriv (W k (N k)) [i] x - g i x)
          = ((fun x => iterDeriv (W k (N k)) [i] x - gg k i x)
              + (fun x => gg k i x - G k i x)) + (fun x => G k i x - g i x) := by
        funext x; simp only [Pi.add_apply]; ring
      have hSle : eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - gg k i x) p volume
          ≤ S k (N k) := by
        show eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - gg k i x) p volume
          ≤ eLpNorm (fun x => W k (N k) x - v k x) p volume
            + ∑ i : Fin n, eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - gg k i x) p volume
        calc eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - gg k i x) p volume
            = eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - gg k i x) p volume + 0 :=
              (add_zero _).symm
          _ ≤ eLpNorm (fun x => W k (N k) x - v k x) p volume
              + ∑ i : Fin n, eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - gg k i x) p volume := by
              rw [add_zero]
              have hS : eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - gg k i x) p volume
                  ≤ ∑ j : Fin n,
                    eLpNorm (fun x => iterDeriv (W k (N k)) [j] x - gg k j x) p volume :=
                Finset.single_le_sum (f := fun j : Fin n =>
                  eLpNorm (fun x => iterDeriv (W k (N k)) [j] x - gg k j x) p volume)
                  (fun j _ => zero_le) (Finset.mem_univ i)
              refine le_trans hS ?_
              simpa using add_le_add_left bot_le
                (∑ j : Fin n, eLpNorm (fun x => iterDeriv (W k (N k)) [j] x - gg k j x) p volume)
      calc eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - g i x) p volume
          = eLpNorm (((fun x => iterDeriv (W k (N k)) [i] x - gg k i x)
              + (fun x => gg k i x - G k i x)) + (fun x => G k i x - g i x)) p volume := by
            rw [hsplit]
        _ ≤ eLpNorm ((fun x => iterDeriv (W k (N k)) [i] x - gg k i x)
              + (fun x => gg k i x - G k i x)) p volume
              + eLpNorm (fun x => G k i x - g i x) p volume := eLpNorm_add_le hp1
        _ ≤ (eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - gg k i x) p volume
              + eLpNorm (fun x => gg k i x - G k i x) p volume)
              + eLpNorm (fun x => G k i x - g i x) p volume :=
            add_le_add (eLpNorm_add_le hp1) le_rfl
        _ = eLpNorm (fun x => iterDeriv (W k (N k)) [i] x - gg k i x) p volume
              + eLpNorm (fun x => G k i x - g i x) p volume := by
            rw [hmid k, add_zero]
        _ ≤ ENNReal.ofReal (((k : ℝ) + 1)⁻¹) + eLpNorm (fun x => G k i x - g i x) p volume :=
            add_le_add (le_trans hSle (hN_spec k).le) le_rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k => bot_le) hb
    simpa using hw_tendsto_ofReal_inv_succ.add (h1 i)
  -- 组装
  refine ⟨hu, fun k => W k (N k), fun k => hW_test k (N k), ?_⟩
  intro α hα
  rcases α with _ | ⟨i, is⟩
  · refine ⟨u, rfl, ?_⟩
    simpa using hlim0
  · have his : is = [] := by
      simp only [List.length_cons] at hα
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst his
    refine ⟨g i, hasWeakDerivMulti_singleton (hg i), ?_⟩
    simpa using hlim1 i

/-! ## 主定理：`H = W` -/

/-- **紧支撑的 `W^{1,p}(ℝⁿ)` 函数属于 `W^{1,p}_0(ℝⁿ)`**（`1 ≤ p < ∞`）。 -/
theorem hw_memWkp0On_of_memWkpOn_of_hasCompactSupport {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 Set.univ u)
    (hc : HasCompactSupport u) : MemWkp0On p 1 Set.univ u :=
  hardySharp_memWkp0On_of_hasCompactSupport hp1 hp isOpen_univ hc (Set.subset_univ _) hu

set_option maxHeartbeats 4000000 in
/-- **`H = W`**：`W^{1,p}(ℝⁿ) = W^{1,p}_0(ℝⁿ)`（`1 ≤ p < ∞`），即
`MemWkpOn p 1 univ u → MemWkp0On p 1 univ u`。

证明：截断 `v_k = χ_k u`，每个 `v_k ∈ W^{1,p}_0`（紧支撑 + `W^{1,p}`），
且 `v_k → u` 于 `W^{1,p}`（球外尾部估计），再由 `MemWkp0On` 的极限封闭性得证。 -/
theorem hw_memWkp0On_of_memWkpOn_univ {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 Set.univ u) :
    MemWkp0On p 1 Set.univ u := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  -- 零阶：`u ∈ L^p`
  obtain ⟨g₀, hg₀, hg₀mem⟩ := hu [] (by simp)
  have hu_mem : MemLp u p volume := by
    rw [← hg₀]
    simpa using hg₀mem
  -- 一阶弱导数
  have hderiv_exists : ∀ i : Fin n, ∃ g, HasWeakDeriv u g i ∧ MemLp g p volume := by
    intro i
    obtain ⟨g, hg, hgm⟩ := hu [i] (by simp)
    obtain ⟨h, hh, hhgd⟩ := hg
    refine ⟨g, ?_, by simpa using hgm⟩
    rwa [show h = u from hh] at hhgd
  set gD : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i => Classical.choose (hderiv_exists i)
    with hgD
  have hgD_deriv : ∀ i, HasWeakDeriv u (gD i) i :=
    fun i => (Classical.choose_spec (hderiv_exists i)).1
  have hgD_mem : ∀ i, MemLp (gD i) p volume :=
    fun i => (Classical.choose_spec (hderiv_exists i)).2
  -- 弱导数族 `V`：`V [] = u`，`V (i :: _) = gD i`
  set V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun t =>
    match t with
    | [] => u
    | i :: _ => gD i with hVdef
  have hVnil : V [] = u := rfl
  have hVcons : ∀ (i : Fin n) (t : MultiIndex n), V (i :: t) = gD i := fun i t => rfl
  have hVmem : ∀ t, MemLp (V t) p volume := by
    intro t
    cases t with
    | nil => exact hu_mem
    | cons i t => exact hgD_mem i
  have hVloc : ∀ t, LocallyIntegrable (V t) volume := fun t => (hVmem t).locallyIntegrable hp1
  have hVchain : ∀ (t : MultiIndex n) (i : Fin n), (i :: t).length ≤ 1 →
      HasWeakDeriv (V t) (V (i :: t)) i := by
    intro t i ht
    cases t with
    | nil => simpa [hVnil, hVcons] using hgD_deriv i
    | cons j t' =>
        simp only [List.length_cons] at ht
        omega
  -- 截断后的函数
  have hv_wkp : ∀ k, MemWkpOn p 1 Set.univ (fun x => hwChi n k x * u x) := by
    intro k is his
    have hVmem' : ∀ t, MemLp (V t) p (volume.restrict Set.univ) :=
      fun t => by simpa using hVmem t
    refine ⟨leib (hwChi n k) V is, ?_, ?_⟩
    · exact hasWeakDerivMulti_leib (hwChi_contDiff k) (hwChi_hasCompactSupport k) hVloc
        (fun t i hti => hVchain t i hti) hVnil is his
    · have hml := ms_memLp_leib (Ω := Set.univ) isOpen_univ hp0
        (hwChi_contDiff k) (hwChi_hasCompactSupport k) (Set.subset_univ _) hVmem' is
      simpa using hml
  have hv_comp : ∀ k, HasCompactSupport (fun x => hwChi n k x * u x) :=
    fun k => (hwChi_hasCompactSupport k).mul_right
  have hv_mem0 : ∀ k, MemWkp0On p 1 Set.univ (fun x => hwChi n k x * u x) :=
    fun k => hardySharp_memWkp0On_of_hasCompactSupport hp1 hp isOpen_univ (hv_comp k)
      (Set.subset_univ _) (hv_wkp k)
  -- 弱导数的显式选取
  have hG : ∀ (k : ℕ) (i : Fin n),
      HasWeakDeriv (fun x => hwChi n k x * u x) (leib (hwChi n k) V [i]) i := by
    intro k i
    have h := hasWeakDerivMulti_leib (hwChi_contDiff k) (hwChi_hasCompactSupport k) hVloc
      (fun t j htj => hVchain t j htj) hVnil [i] (by simp)
    obtain ⟨h', hh', hgd⟩ := h
    rwa [show h' = (fun x => hwChi n k x * u x) from hh'] at hgd
  -- 零阶收敛
  have hconv0 : Tendsto
      (fun k => eLpNorm (fun x => hwChi n k x * u x - u x) p volume) atTop (nhds 0) := by
    have heq : (fun k => eLpNorm (fun x => hwChi n k x * u x - u x) p volume)
        = fun k => eLpNorm (fun x => (hwChi n k x - 1) * u x) p volume := by
      funext k
      congr 1
      funext x
      ring
    rw [heq]
    exact hw_tendsto_eLpNorm_trunc_sub hp0 hp hu_mem
  -- 一阶收敛
  have hconv1 : ∀ i : Fin n, Tendsto
      (fun k => eLpNorm (fun x => leib (hwChi n k) V [i] x - gD i x) p volume)
      atTop (nhds 0) := by
    intro i
    have heq : (fun k => eLpNorm (fun x => leib (hwChi n k) V [i] x - gD i x) p volume)
        = fun k => eLpNorm (fun x =>
            (fderiv ℝ (hwChi n k) x) (EuclideanSpace.single i 1) * u x
              + (hwChi n k x - 1) * gD i x) p volume := by
      funext k
      congr 1
      funext x
      rw [hw_leib_singleton]
      ring
    rw [heq]
    exact hw_tendsto_eLpNorm_trunc_deriv hp1 hp0 hp i hu_mem (hgD_mem i)
  exact hw_memWkp0On_of_tendsto hp1 hu hv_mem0 hG hgD_deriv hconv0 hconv1

end LeanProject.PDE
