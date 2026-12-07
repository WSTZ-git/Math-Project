import MathNote.PDE.Ch05.S03c_GlobalApprox
import MathNote.PDE.Tools.ScalarChain

/-!
# §5.3 `proposition:一阶弱导数链式法则`（行 919--1054）

按笔记的证明逐句翻译。载体为 `extMemWkpOnLoc`（笔记的 `W^{1,p}(U)`）。

## 与笔记步骤的对应

* Step 1（行 931--953）：`|F(s)-F(t)| ≤ M|s-t|`、`|F(t)| ≤ |F(0)|+M|t|`；
  `v = F(u) ∈ L^p`、`g_i = F'(u)u_{x_i} ∈ L^p`。
* Step 2（行 955--1019）：`L^p(U) ⊆ L^1(U)` ⟹ `u ∈ W^{1,1}(U)`；
  整体逼近定理（`theorem_ch05_approx_global`）给出 `u_k → u` 于 `W^{1,1}(U)`，
  取子列 a.e. 收敛；`v_k = F(u_k)` 的链式法则与两段 `L¹` 估计。
* Step 3（行 1021--1049）：在 `∫ v_k ∂_iφ = -∫ ∂_i v_k φ` 中取极限。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 1600000

/-- 笔记 Step 1（行 933--936）：`|F(s)-F(t)| ≤ M|s-t|`。 -/
theorem chain_lipschitz {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ}
    (hM : ∀ t, |deriv F t| ≤ M) : ∀ s t : ℝ, |F s - F t| ≤ M * |s - t| := by
  intro s t
  have hdiff : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ F x :=
    fun x _ => (hF.differentiable (by simp)).differentiableAt
  have hbound : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv F x‖ ≤ M := fun x _ => by
    rw [Real.norm_eq_abs]; exact hM x
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) hdiff hbound
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ s) (Set.mem_univ t)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h2 : |t - s| = |s - t| := abs_sub_comm t s
  rw [h2] at h
  simpa [abs_sub_comm] using h

/-- `t ↦ F t` 的线性增长界（行 937--940）。 -/
theorem chain_abs_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ}
    (hM : ∀ t, |deriv F t| ≤ M) (t : ℝ) : |F t| ≤ |F 0| + M * |t| := by
  have h := chain_lipschitz hF hM t 0
  have h' : |F t - F 0| ≤ M * |t| := by simpa using h
  calc |F t| = |(F t - F 0) + F 0| := by ring_nf
    _ ≤ |F t - F 0| + |F 0| := abs_add_le _ _
    _ ≤ M * |t| + |F 0| := by linarith
    _ = |F 0| + M * |t| := by ring

/-- 限制测度上 `‖f‖` 的实积分是 `L¹` 半范数的 `toReal`。 -/
theorem chain_integral_norm_eq_toReal_eLpNorm {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U)) :
    ∫ x, ‖f x‖ ∂(volume.restrict U) = (eLpNorm f 1 (volume.restrict U)).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf]
  refine (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => norm_nonneg (f x)) hf.norm).trans ?_
  congr 1
  apply lintegral_congr
  intro x
  rw [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs]

/-- `toReal` 在 `0` 处连续。 -/
theorem chain_tendsto_toReal_zero {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (fun k => (u k).toReal) atTop (nhds 0) := by
  have hc : ContinuousAt ENNReal.toReal (0 : ℝ≥0∞) := ENNReal.continuousAt_toReal (by simp)
  simpa [Function.comp_def] using hc.tendsto.comp hu

/-- 函数在 `U` 外为零时，全空间积分等于限制测度上的积分。 -/
theorem chain_integral_eq_restrict {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hzero : ∀ x ∉ U, f x = 0) :
    ∫ x, f x = ∫ x, f x ∂(volume.restrict U) := by
  have h1 : (fun x => f x) = U.indicator f := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact hzero x hx
  conv_lhs => rw [h1]
  rw [integral_indicator hU]

/-- 支撑在 `U` 内的函数：全空间 `AESM` 与限制测度上的 `AESM` 等价。 -/
theorem chain_aesm_iff_restrict {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hzero : ∀ x ∉ U, f x = 0) :
    AEStronglyMeasurable f volume ↔ AEStronglyMeasurable f (volume.restrict U) := by
  have h1 : f = U.indicator f := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact hzero x hx
  conv_lhs => rw [h1]
  rw [aestronglyMeasurable_indicator_iff hU]

/-- 支撑在 `U` 内的函数：全空间可积与限制测度上可积等价。 -/
theorem chain_integrable_iff_restrict {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hzero : ∀ x ∉ U, f x = 0) :
    Integrable f volume ↔ Integrable f (volume.restrict U) := by
  have h1 : f = U.indicator f := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact hzero x hx
  conv_lhs => rw [h1]
  rw [integrable_indicator_iff hU]
  rfl

/-- 局部可积函数乘有界连续紧支撑函数可积。 -/
theorem chain_integrable_mul {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hLI : LocallyIntegrableOn f U volume)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ U) :
    Integrable (fun x => f x * ψ x) := by
  have hK : IsCompact (tsupport ψ) := hc.isCompact
  have h1 : IntegrableOn f (tsupport ψ) volume := hLI.integrableOn_compact_subset hsub hK
  have h2 : IntegrableOn (fun x => f x * ψ x) (tsupport ψ) volume :=
    h1.mul_continuousOn hψ.continuousOn hK
  exact h2.integrable_of_forall_notMem_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- **`L¹` 收敛乘一致有界函数**（笔记 Step 3 的估计工具）。 -/
theorem chain_tendsto_integral_mul_of_eLpNorm {U : Set (EuclideanSpace ℝ (Fin n))}
    {f g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ k x, ‖g k x‖ ≤ C)
    (hf : Tendsto (fun k => eLpNorm (f k) 1 (volume.restrict U)) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x, f k x * g k x ∂(volume.restrict U)) atTop (nhds 0) := by
  have hev : ∀ᶠ k in atTop, MemLp (f k) 1 (volume.restrict U) := by
    have h1 : ∀ᶠ k in atTop, eLpNorm (f k) 1 (volume.restrict U) < 1 :=
      hf.eventually (eventually_lt_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))
    filter_upwards [h1] with k hk
    rw [memLp_iff]
    exact lt_trans hk ENNReal.one_lt_top
  have hbound : ∀ᶠ k in atTop,
      ‖∫ x, f k x * g k x ∂(volume.restrict U)‖
        ≤ C * (eLpNorm (f k) 1 (volume.restrict U)).toReal := by
    filter_upwards [hev] with k hk
    have hinteq : ∫ x, ‖f k x‖ ∂(volume.restrict U)
        = (eLpNorm (f k) 1 (volume.restrict U)).toReal :=
      chain_integral_norm_eq_toReal_eLpNorm hk.aestronglyMeasurable
    have hint : Integrable (fun x => C * ‖f k x‖) (volume.restrict U) := by
      have h1 : Integrable (fun x => ‖f k x‖) (volume.restrict U) :=
        (memLp_one_iff_integrable.mp hk).norm
      simpa [mul_comm] using h1.const_mul C
    calc ‖∫ x, f k x * g k x ∂(volume.restrict U)‖
        ≤ ∫ x, ‖f k x * g k x‖ ∂(volume.restrict U) := norm_integral_le_integral_norm _
      _ ≤ ∫ x, C * ‖f k x‖ ∂(volume.restrict U) := by
          refine integral_mono_of_nonneg ?_ hint ?_
          · filter_upwards with x; positivity
          · filter_upwards with x
            rw [norm_mul]
            calc ‖f k x‖ * ‖g k x‖ ≤ ‖f k x‖ * C :=
                  mul_le_mul_of_nonneg_left (hg k x) (norm_nonneg _)
              _ = C * ‖f k x‖ := by ring
      _ = C * ∫ x, ‖f k x‖ ∂(volume.restrict U) := by
          rw [integral_const_mul]
      _ = C * (eLpNorm (f k) 1 (volume.restrict U)).toReal := by rw [hinteq]
  refine squeeze_zero_norm' hbound ?_
  have h2 : Tendsto (fun k => C * (eLpNorm (f k) 1 (volume.restrict U)).toReal)
      atTop (nhds 0) := by
    simpa using (chain_tendsto_toReal_zero hf).const_mul C
  exact h2

/-- **控制收敛型积分极限**：`h_k → 0` a.e. 且 `|h_k φ|` 被可积函数控制。 -/
theorem chain_tendsto_integral_of_tendsto_ae {U : Set (EuclideanSpace ℝ (Fin n))}
    {h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmeas : ∀ k, AEStronglyMeasurable (fun x => h k x * φ x) (volume.restrict U))
    (hae : ∀ᵐ x ∂(volume.restrict U), Tendsto (fun k => h k x) atTop (nhds 0))
    (hbound : ∀ k, ∀ᵐ x ∂(volume.restrict U), ‖h k x * φ x‖ ≤ w x)
    (hw : Integrable w (volume.restrict U)) :
    Tendsto (fun k => ∫ x, h k x * φ x ∂(volume.restrict U)) atTop (nhds 0) := by
  have hmain := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict U) (l := Filter.atTop)
    (F := fun k x => h k x * φ x) (f := fun _ => (0 : ℝ)) w
    (Eventually.of_forall hmeas) (Eventually.of_forall hbound) hw ?_
  · simpa using hmain
  · filter_upwards [hae] with x hx
    simpa using hx.mul_const (φ x)

/-- `F ∘ u_k → F ∘ u` 于 `L¹`（由 Lipschitz 界）。 -/
theorem chain_tendsto_eLpNorm_comp {U : Set (EuclideanSpace ℝ (Fin n))}
    {F : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hLip : ∀ s t : ℝ, |F s - F t| ≤ M * |s - t|)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmeas : ∀ k, AEStronglyMeasurable (fun x => F (u k x) - F (v x))
      (volume.restrict U))
    (h : Tendsto (fun k => eLpNorm (fun x => u k x - v x) 1 (volume.restrict U))
      atTop (nhds 0)) :
    Tendsto (fun k => eLpNorm (fun x => F (u k x) - F (v x)) 1 (volume.restrict U))
      atTop (nhds 0) := by
  have hbound : ∀ k, eLpNorm (fun x => F (u k x) - F (v x)) 1 (volume.restrict U)
      ≤ ENNReal.ofReal M * eLpNorm (fun x => u k x - v x) 1 (volume.restrict U) := by
    intro k
    have h1 : eLpNorm (fun x => F (u k x) - F (v x)) 1 (volume.restrict U)
        ≤ eLpNorm (fun x => M * (u k x - v x)) 1 (volume.restrict U) :=
      eLpNorm_mono (hmeas k) fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
        exact hLip (u k x) (v x)
    have h2 : eLpNorm (fun x => M * (u k x - v x)) 1 (volume.restrict U)
        ≤ ENNReal.ofReal M * eLpNorm (fun x => u k x - v x) 1 (volume.restrict U) := by
      have h := eLpNorm_const_smul_le (p := (1 : ℝ≥0∞)) (μ := volume.restrict U)
        (f := fun x => u k x - v x) (c := M)
      have heq : (M • (fun x => u k x - v x)) = fun x => M * (u k x - v x) := by
        funext x; rw [Pi.smul_apply, smul_eq_mul]
      rw [heq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM0] at h
      exact h
    exact h1.trans h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun k => zero_le) (Eventually.of_forall hbound)
  have h2 : Tendsto (fun k => ENNReal.ofReal M
      * eLpNorm (fun x => u k x - v x) 1 (volume.restrict U)) atTop (nhds 0) := by
    have hcont : Continuous fun x : ℝ≥0∞ => ENNReal.ofReal M * x :=
      ENNReal.continuous_const_mul ENNReal.ofReal_ne_top
    simpa [Function.comp_def] using (hcont.tendsto 0).comp h
  exact h2

/-- 光滑函数的复合导数公式：`D_i(F∘v) = F'(v)·D_i v`（在 `U` 上）。 -/
theorem chain_iterDeriv_comp {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiffOn ℝ (↑(⊤ : ℕ∞)) v U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (i : Fin n) :
    iterDeriv (fun y => F (v y)) [i] x = deriv F (v x) * iterDeriv v [i] x := by
  rw [iterDeriv_cons, iterDeriv_nil]
  have h2 : iterDeriv v [i] x = (fderiv ℝ v x) (EuclideanSpace.single i 1) := by
    rw [iterDeriv_cons, iterDeriv_nil]
  rw [h2]
  have hvdo : DifferentiableOn ℝ v U :=
    hv.differentiableOn (by simp : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have hud : DifferentiableAt ℝ v x := hvdo.differentiableAt (hUo.mem_nhds hx)
  have hFd : DifferentiableAt ℝ F (v x) := (hF.differentiable (by simp)).differentiableAt
  have h3 : (fun y => F (v y)) = F ∘ v := rfl
  rw [h3]
  dsimp only
  rw [fderiv_comp x hFd hud]
  change (fderiv ℝ F (v x)) ((fderiv ℝ v x) (EuclideanSpace.single i 1))
    = deriv F (v x) * (fderiv ℝ v x) (EuclideanSpace.single i 1)
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- **`C¹` 函数在开集上的经典偏导数是它的局部弱导数**（单步）。

`S03c` 的 `ext_hasWeakDerivOn_iterDeriv` 要求 `C^∞`；这里给出链式法则所需的 `C¹` 版本，
用 `Tools/ScalarChain.hasWeakDeriv_of_contDiff_one`（全局 `C¹`）加截断实现。 -/
theorem chain_ext_hasWeakDerivOn_iterDeriv_one {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (i : Fin n) :
    extHasWeakDerivOn f (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) U i := by
  classical
  intro φ hφ hc hsub
  obtain ⟨V, hVo, hKV, hclV, χ, hχcd, hχc, hχts, hχ0, hχ1, hχeq⟩ :=
    exists_smoothPartitionOfUnity_compact hUo hc.isCompact hsub
  have hVU : V ⊆ U := subset_closure.trans hclV
  have hχf : ContDiff ℝ 1 (fun x => χ x * f x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hxU : x ∈ U := hχts hx
      have h1 : ContDiffAt ℝ 1 χ x := (hχcd.of_le (by simp)).contDiffAt
      have h2 : ContDiffAt ℝ 1 f x := hf.contDiffAt (hUo.mem_nhds hxU)
      exact h1.mul h2
    · have hzero : (fun y => χ y * f y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
        have hy0 : χ y = 0 := by
          by_contra h
          exact hy (subset_closure (Function.mem_support.mpr h))
        simp [hy0]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hderiv := hasWeakDeriv_of_contDiff_one hχf i
  have hpt1 : (fun x => f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      =ᵐ[volume] fun x => (χ x * f x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only
    by_cases hx : (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0
    · simp [hx]
    · have hxK : x ∈ tsupport (fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) :=
        subset_tsupport _ (Function.mem_support.mpr hx)
      have hxK' : x ∈ tsupport φ :=
        tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1) hxK
      rw [hχeq x (hKV hxK'), one_mul]
  have hpt2 : (fun x => (fderiv ℝ (fun y => χ y * f y) x) (EuclideanSpace.single i 1) * φ x)
      =ᵐ[volume] fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1) * φ x := by
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only
    by_cases hx : φ x = 0
    · simp [hx]
    · have hxK : x ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hx)
      have hxV : x ∈ V := hKV hxK
      have hloc : (fun y => χ y * f y) =ᶠ[𝓝 x] f := by
        filter_upwards [hVo.mem_nhds hxV] with y hy
        rw [hχeq y hy, one_mul]
      rw [hloc.fderiv_eq]
  calc ∫ x, f x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, (χ x * f x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) :=
        integral_congr_ae hpt1
    _ = -∫ x, (fderiv ℝ (fun y => χ y * f y) x) (EuclideanSpace.single i 1) * φ x :=
        hderiv.integral_eq_neg hφ hc
    _ = -∫ x, (fderiv ℝ f x) (EuclideanSpace.single i 1) * φ x := by
        rw [integral_congr_ae hpt2]


/-- **一阶弱导数链式法则**（`proposition:一阶弱导数链式法则`，行 919--1054）。 -/
theorem proposition_ch05_weak_chain_rule
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ} (hM : ∀ t, |deriv F t| ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p 1 U u) :
    extMemWkpOnLoc p 1 U (fun x => F (u x)) ∧
      ∀ i : Fin n, extHasWeakDerivOn (fun x => F (u x))
        (fun x => deriv F (u x) * (extWkpJetOf hu).jet [i] x) U i := by
  classical
  have hUfin : volume U < ∞ := hUb.measure_lt_top
  haveI hfin : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt hUfin)
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  set J := extWkpJetOf hu with hJdef
  have hLip := chain_lipschitz hF hM
  -- ── Step 1（行 933--953）：可积性
  have huMem : MemLp u p (volume.restrict U) := by
    have h := J.memLp [] (by simp)
    rwa [J.nil] at h
  have hvMem : MemLp (fun x => F (u x)) p (volume.restrict U) := by
    have hmeas : AEStronglyMeasurable (fun x => F (u x)) (volume.restrict U) :=
      hF.continuous.comp_aestronglyMeasurable huMem.aestronglyMeasurable
    have h1 : MemLp (fun x => F (u x) - F 0) p (volume.restrict U) := by
      refine MemLp.of_le_mul (c := M) (g := u) huMem
        (hmeas.sub aestronglyMeasurable_const) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs]
      simpa using hLip (u x) 0
    have h2 : MemLp (fun x => F (u x) - F 0 + F 0) p (volume.restrict U) :=
      h1.add (memLp_const (F 0))
    simpa [sub_add_cancel] using h2
  have hderiv_cont : Continuous (deriv F) := hF.continuous_deriv (by simp)
  have hGmem : ∀ i : Fin n,
      MemLp (fun x => deriv F (u x) * J.jet [i] x) p (volume.restrict U) := by
    intro i
    have hJmem : MemLp (J.jet [i]) p (volume.restrict U) := J.memLp [i] (by simp)
    have hmeas : AEStronglyMeasurable (fun x => deriv F (u x) * J.jet [i] x)
        (volume.restrict U) :=
      (hderiv_cont.comp_aestronglyMeasurable huMem.aestronglyMeasurable).mul
        hJmem.aestronglyMeasurable
    refine MemLp.of_le_mul (c := M) (g := J.jet [i]) hJmem hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM (u x)) (abs_nonneg _)
  -- ── Step 2（行 955--1019）：`W^{1,1}` 逼近与子列
  have hu1 : extMemWkpOnLoc 1 1 U u := by
    intro α hα
    obtain ⟨g, hg, hmem⟩ := hu α hα
    exact ⟨g, hg, hmem.mono_exponent hp1⟩
  obtain ⟨um, hum_cd, hum_mem, hum_conv⟩ :=
    theorem_ch05_approx_global (k := 1) (p := 1) hUo hUb (le_refl 1) (by norm_num) hu1
  set J1 := extWkpJetOf hu1 with hJ1def
  have hconv0 : Tendsto (fun m => eLpNorm (fun x => um m x - u x) 1 (volume.restrict U))
      atTop (nhds 0) := by
    have h := hum_conv [] (by simp)
    simpa only [iterDeriv_nil, J1.nil] using h
  have hTIM : TendstoInMeasure (volume.restrict U) um atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by norm_num) hconv0
  obtain ⟨ns, hns_mono, hns_ae⟩ := hTIM.exists_seq_tendsto_ae
  set uk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k => um (ns k) with hukdef
  have huk_cd : ∀ k, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (uk k) U := fun k => hum_cd (ns k)
  have huk_ae : ∀ᵐ x ∂(volume.restrict U), Tendsto (fun k => uk k x) atTop (nhds (u x)) := hns_ae
  have huk_conv : Tendsto (fun k => eLpNorm (fun x => uk k x - u x) 1 (volume.restrict U))
      atTop (nhds 0) := hconv0.comp hns_mono.tendsto_atTop
  have hduk_conv : ∀ i : Fin n, Tendsto
      (fun k => eLpNorm (fun x => iterDeriv (uk k) [i] x - J1.jet [i] x) 1
        (volume.restrict U)) atTop (nhds 0) := by
    intro i
    exact (hum_conv [i] (by simp)).comp hns_mono.tendsto_atTop
  have hJetEq : ∀ (α : MultiIndex n), α.length ≤ 1 →
      J1.jet α =ᵐ[volume.restrict U] J.jet α := by
    intro α hα
    have h1 : extHasWeakDerivMultiOn u α (J1.jet α) U := J1.toMultiOn α hα
    have h2 : extHasWeakDerivMultiOn u α (J.jet α) U := J.toMultiOn α hα
    exact extHasWeakDerivMultiOn.ae_eq_restrict hUo h1 h2
      (J1.locallyIntegrableOn (le_refl 1) hα)
      (ext_locallyIntegrableOn_of_memLp_restrict hp1 (J.memLp α hα))
  have hJ1mem : ∀ i : Fin n, MemLp (J.jet [i]) 1 (volume.restrict U) := fun i =>
    (J.memLp [i] (by simp)).mono_exponent hp1
  have heLp1 : ∀ i : Fin n, Tendsto
      (fun k => eLpNorm (fun x => iterDeriv (uk k) [i] x - J.jet [i] x) 1
        (volume.restrict U)) atTop (nhds 0) := by
    intro i
    refine (hduk_conv i).congr' (Eventually.of_forall fun k => ?_)
    refine eLpNorm_congr_ae ?_
    filter_upwards [hJetEq [i] (by simp)] with x hx
    rw [hx]
  have hcomp : Tendsto (fun k => eLpNorm (fun x => F (uk k x) - F (u x)) 1
      (volume.restrict U)) atTop (nhds 0) := by
    refine chain_tendsto_eLpNorm_comp hM0 hLip ?_ huk_conv
    intro k
    have h1 : AEStronglyMeasurable (fun x => F (uk k x)) (volume.restrict U) :=
      hF.continuous.comp_aestronglyMeasurable
        ((huk_cd k).continuousOn.aestronglyMeasurable hUo.measurableSet)
    exact h1.sub (hvMem.aestronglyMeasurable)
  -- ── Step 3（行 1021--1049）：在每个试验函数上取极限
  have hweak : ∀ i : Fin n, extHasWeakDerivOn (fun x => F (u x))
      (fun x => deriv F (u x) * J.jet [i] x) U i := by
    intro i
    intro φ hφ hc hsub
    set ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) with hψdef
    have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ := ext_contDiff_fderiv_apply hφ _
    have hψc : HasCompactSupport ψ := hasCompactSupport_fderiv_apply hc _
    have hψs : tsupport ψ ⊆ U :=
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hsub
    have hψzero : ∀ x ∉ U, ψ x = 0 := fun x hx => by
      have h1 : (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
        rw [approx_fderiv_eq_zero_of_notMem_tsupport (fun h => hx (hsub h)),
          ContinuousLinearMap.zero_apply]
      exact h1
    obtain ⟨Cφ, hCφ⟩ := hc.exists_bound_of_continuous hφ.continuous
    have hCφ0 : 0 ≤ Cφ := le_trans (norm_nonneg _) (hCφ 0)
    obtain ⟨Cψ, hCψ⟩ := hψc.exists_bound_of_continuous hψcd.continuous
    have hCψ0 : 0 ≤ Cψ := le_trans (norm_nonneg _) (hCψ 0)
    have hJLI : LocallyIntegrableOn (fun x => J.jet [i] x) U volume :=
      ext_locallyIntegrableOn_of_memLp_restrict hp1 (J.memLp [i] (by simp))
    have hGiLI : LocallyIntegrableOn (fun x => deriv F (u x) * J.jet [i] x) U volume :=
      ext_locallyIntegrableOn_of_memLp_restrict hp1 (hGmem i)
    -- 三个误差积分（限制测度上）
    have hP1r : Tendsto (fun k => ∫ x, (F (uk k x) - F (u x)) * ψ x
        ∂(volume.restrict U)) atTop (nhds 0) :=
      chain_tendsto_integral_mul_of_eLpNorm (U := U)
        (f := fun k x => F (uk k x) - F (u x)) (g := fun _ x => ψ x)
        hCψ0 (fun _ x => hCψ x) hcomp
    have hP3r : Tendsto (fun k => ∫ x, (iterDeriv (uk k) [i] x - J.jet [i] x)
        * (deriv F (uk k x) * φ x) ∂(volume.restrict U)) atTop (nhds 0) := by
      refine chain_tendsto_integral_mul_of_eLpNorm (U := U)
        (f := fun k x => iterDeriv (uk k) [i] x - J.jet [i] x)
        (g := fun k x => deriv F (uk k x) * φ x) (C := M * Cφ)
        (mul_nonneg hM0 hCφ0) (fun k x => ?_) (heLp1 i)
      rw [norm_mul, Real.norm_eq_abs]
      have hφb : |φ x| ≤ Cφ := by rw [← Real.norm_eq_abs]; exact hCφ x
      exact mul_le_mul (hM (uk k x)) hφb (abs_nonneg _) hM0
    have hP2r : Tendsto (fun k => ∫ x, ((deriv F (uk k x) - deriv F (u x))
        * J.jet [i] x) * φ x ∂(volume.restrict U)) atTop (nhds 0) := by
      have hw : Integrable (fun x => (2 * M * Cφ) * ‖J.jet [i] x‖) (volume.restrict U) := by
        have h1 : Integrable (fun x => ‖J.jet [i] x‖) (volume.restrict U) :=
          (memLp_one_iff_integrable.mp ((J.memLp [i] (by simp)).mono_exponent hp1)).norm
        simpa [mul_comm] using h1.const_mul (2 * M * Cφ)
      refine chain_tendsto_integral_of_tendsto_ae (U := U)
        (h := fun k x => (deriv F (uk k x) - deriv F (u x)) * J.jet [i] x)
        (φ := φ) (w := fun x => (2 * M * Cφ) * ‖J.jet [i] x‖) ?_ ?_ ?_ hw
      · intro k
        have huk_aesm : AEStronglyMeasurable (fun x => deriv F (uk k x))
            (volume.restrict U) :=
          hderiv_cont.comp_aestronglyMeasurable
            ((huk_cd k).continuousOn.aestronglyMeasurable hUo.measurableSet)
        exact (((huk_aesm.sub
          (hderiv_cont.comp_aestronglyMeasurable huMem.aestronglyMeasurable)).mul
            ((J.memLp [i] (by simp)).mono_exponent hp1).aestronglyMeasurable).mul
            hφ.continuous.aestronglyMeasurable)
      · filter_upwards [huk_ae] with x hx
        have h1 : Tendsto (fun k => deriv F (uk k x)) atTop (nhds (deriv F (u x))) :=
          (hderiv_cont.tendsto (u x)).comp hx
        have h2 : Tendsto (fun k => deriv F (uk k x) - deriv F (u x)) atTop (nhds 0) := by
          have h3 := h1.sub (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => deriv F (u x)) atTop (nhds (deriv F (u x))))
          simpa using h3
        have h4 : Tendsto (fun k => (deriv F (uk k x) - deriv F (u x)) * J.jet [i] x)
            atTop (nhds 0) := by
          simpa using h2.mul_const (J.jet [i] x)
        exact h4
      · intro k
        filter_upwards with x
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : |deriv F (uk k x) - deriv F (u x)| ≤ 2 * M := by
          have ha := hM (uk k x); have hb := hM (u x)
          have h2 : |deriv F (uk k x) - deriv F (u x)|
              ≤ |deriv F (uk k x)| + |deriv F (u x)| := by
            rw [sub_eq_add_neg]
            calc |deriv F (uk k x) + -deriv F (u x)|
                ≤ |deriv F (uk k x)| + |-(deriv F (u x))| := abs_add_le _ _
              _ = |deriv F (uk k x)| + |deriv F (u x)| := by rw [abs_neg]
          linarith
        have h2 : |φ x| ≤ Cφ := by rw [← Real.norm_eq_abs]; exact hCφ x
        calc |deriv F (uk k x) - deriv F (u x)| * |J.jet [i] x| * |φ x|
            ≤ (2 * M) * |J.jet [i] x| * Cφ := by
              refine mul_le_mul (mul_le_mul h1 (le_refl _) (abs_nonneg _) (mul_nonneg two_pos.le hM0)) h2
                (abs_nonneg _) (mul_nonneg (mul_nonneg two_pos.le hM0) (abs_nonneg _))
          _ = (2 * M * Cφ) * |J.jet [i] x| := by ring
    -- 换回全空间积分
    have hP1 : Tendsto (fun k => ∫ x, (F (uk k x) - F (u x)) * ψ x) atTop (nhds 0) := by
      refine hP1r.congr' (Eventually.of_forall fun k => ?_)
      exact (chain_integral_eq_restrict hUo.measurableSet
        (fun x hx => by simp [hψzero x hx])).symm
    have hP3 : Tendsto (fun k => ∫ x, (iterDeriv (uk k) [i] x - J.jet [i] x)
        * (deriv F (uk k x) * φ x)) atTop (nhds 0) := by
      refine hP3r.congr' (Eventually.of_forall fun k => ?_)
      exact (chain_integral_eq_restrict hUo.measurableSet
        (fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h))])).symm
    have hP2 : Tendsto (fun k => ∫ x, ((deriv F (uk k x) - deriv F (u x))
        * J.jet [i] x) * φ x) atTop (nhds 0) := by
      refine hP2r.congr' (Eventually.of_forall fun k => ?_)
      exact (chain_integral_eq_restrict hUo.measurableSet
        (fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h))])).symm
    -- 分部积分
    have hbp : ∀ k, ∫ x, F (uk k x) * ψ x
        = -∫ x, (fderiv ℝ (fun y => F (uk k y)) x) (EuclideanSpace.single i 1) * φ x := by
      intro k
      have hvk : ContDiffOn ℝ 1 (fun y => F (uk k y)) U :=
        hF.comp_contDiffOn ((huk_cd k).of_le (by simp))
      exact chain_ext_hasWeakDerivOn_iterDeriv_one hUo hvk i φ hφ hc hsub
    -- 导数显式化
    have hDk : ∀ k, ∫ x, (fderiv ℝ (fun y => F (uk k y)) x) (EuclideanSpace.single i 1) * φ x
        = ∫ x, (deriv F (uk k x) * iterDeriv (uk k) [i] x) * φ x := by
      intro k
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ U
      · have h := chain_iterDeriv_comp hUo hF (huk_cd k) hx i
        dsimp only
        rw [show (fderiv ℝ (fun y => F (uk k y)) x) (EuclideanSpace.single i 1)
            = iterDeriv (fun y => F (uk k y)) [i] x from rfl, h]
      · have hx0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h))
        simp [hx0]
    -- 连续性 / 紧支撑
    have hcont_uk : ∀ k, ContinuousOn (fun x => iterDeriv (uk k) [i] x) U := fun k =>
      (ext_contDiffOn_iterDeriv hUo (huk_cd k) [i]).continuousOn
    have hψk_cont : ∀ k, Continuous (fun x => deriv F (uk k x) * φ x) := by
      intro k
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport φ
      · have hxU : x ∈ U := hsub hx
        have hukc : ContinuousAt (uk k) x :=
          ((huk_cd k).continuousOn).continuousAt (hUo.mem_nhds hxU)
        exact (hderiv_cont.continuousAt.comp hukc).mul hφ.continuous.continuousAt
      · have hopen : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hx
        have hz : (fun y => deriv F (uk k y) * φ y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hopen] with y hy
          simp [image_eq_zero_of_notMem_tsupport (f := φ) (x := y) (by simpa using hy)]
        exact continuousAt_const.congr_of_eventuallyEq hz
    have hψk_c : ∀ k, HasCompactSupport (fun x => deriv F (uk k x) * φ x) :=
      fun k => hc.mul_left
    have hψk_s : ∀ k, tsupport (fun x => deriv F (uk k x) * φ x) ⊆ U :=
      fun k => tsupport_mul_subset_right.trans hsub
    -- 三块可积
    have hi1 : Integrable (fun x => (deriv F (u x) * J.jet [i] x) * φ x) :=
      chain_integrable_mul hGiLI hφ.continuous hc hsub
    have hi2 : ∀ k, Integrable (fun x => (iterDeriv (uk k) [i] x - J.jet [i] x)
        * (deriv F (uk k x) * φ x)) := by
      intro k
      have hdu : Integrable (fun x => iterDeriv (uk k) [i] x * (deriv F (uk k x) * φ x)) :=
        chain_integrable_mul ((hcont_uk k).locallyIntegrableOn hUo.measurableSet)
          (hψk_cont k) (hψk_c k) (hψk_s k)
      have hJ : Integrable (fun x => J.jet [i] x * (deriv F (uk k x) * φ x)) :=
        chain_integrable_mul hJLI (hψk_cont k) (hψk_c k) (hψk_s k)
      have h := hdu.sub hJ
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      ring
    have hi3 : ∀ k, Integrable (fun x => ((deriv F (uk k x) - deriv F (u x))
        * J.jet [i] x) * φ x) := by
      intro k
      have hzero : ∀ x ∉ U, ((deriv F (uk k x) - deriv F (u x)) * J.jet [i] x) * φ x = 0 := by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsub h))]; ring
      refine (chain_integrable_iff_restrict hUo.measurableSet hzero).mpr ?_
      have hw : Integrable (fun x => (2 * M * Cφ) * ‖J.jet [i] x‖) (volume.restrict U) := by
        have h1 : Integrable (fun x => ‖J.jet [i] x‖) (volume.restrict U) :=
          (memLp_one_iff_integrable.mp ((J.memLp [i] (by simp)).mono_exponent hp1)).norm
        simpa [mul_comm] using h1.const_mul (2 * M * Cφ)
      refine Integrable.mono' hw ?_ ?_
      · have huk_aesm : AEStronglyMeasurable (fun x => deriv F (uk k x))
            (volume.restrict U) :=
          hderiv_cont.comp_aestronglyMeasurable
            ((huk_cd k).continuousOn.aestronglyMeasurable hUo.measurableSet)
        exact (((huk_aesm.sub
          (hderiv_cont.comp_aestronglyMeasurable huMem.aestronglyMeasurable)).mul
            ((J.memLp [i] (by simp)).mono_exponent hp1).aestronglyMeasurable).mul
            hφ.continuous.aestronglyMeasurable)
      · filter_upwards with x
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : |deriv F (uk k x) - deriv F (u x)| ≤ 2 * M := by
          have ha := hM (uk k x); have hb := hM (u x)
          have h2 : |deriv F (uk k x) - deriv F (u x)|
              ≤ |deriv F (uk k x)| + |deriv F (u x)| := by
            rw [sub_eq_add_neg]
            calc |deriv F (uk k x) + -deriv F (u x)|
                ≤ |deriv F (uk k x)| + |-(deriv F (u x))| := abs_add_le _ _
              _ = |deriv F (uk k x)| + |deriv F (u x)| := by rw [abs_neg]
          linarith
        have h2 : |φ x| ≤ Cφ := by rw [← Real.norm_eq_abs]; exact hCφ x
        calc |deriv F (uk k x) - deriv F (u x)| * |J.jet [i] x| * |φ x|
            ≤ (2 * M) * |J.jet [i] x| * Cφ := by
              refine mul_le_mul (mul_le_mul h1 (le_refl _) (abs_nonneg _) (mul_nonneg two_pos.le hM0)) h2
                (abs_nonneg _) (mul_nonneg (mul_nonneg two_pos.le hM0) (abs_nonneg _))
          _ = (2 * M * Cφ) * |J.jet [i] x| := by ring
    -- 分解
    have hsplit : ∀ k, (∫ x, (deriv F (uk k x) * iterDeriv (uk k) [i] x) * φ x)
        = (∫ x, (deriv F (u x) * J.jet [i] x) * φ x)
          + (∫ x, (iterDeriv (uk k) [i] x - J.jet [i] x) * (deriv F (uk k x) * φ x))
          + (∫ x, ((deriv F (uk k x) - deriv F (u x)) * J.jet [i] x) * φ x) := by
      intro k
      set FA : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x => (deriv F (u x) * J.jet [i] x) * φ x with hFA
      set FB : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x => (iterDeriv (uk k) [i] x - J.jet [i] x) * (deriv F (uk k x) * φ x) with hFB
      set FC : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x => ((deriv F (uk k x) - deriv F (u x)) * J.jet [i] x) * φ x with hFC
      have hIA : Integrable FA := hi1
      have hIB : Integrable FB := hi2 k
      have hIC : Integrable FC := hi3 k
      have hpt : (fun x => (deriv F (uk k x) * iterDeriv (uk k) [i] x) * φ x)
          = fun x => FA x + FB x + FC x := by
        funext x; simp only [hFA, hFB, hFC]; ring
      have e2 : (∫ x, FA x + FB x + FC x) = (∫ x, FA x + FB x) + (∫ x, FC x) :=
        integral_add (hIA.add hIB) hIC
      have e3 : (∫ x, FA x + FB x) = (∫ x, FA x) + (∫ x, FB x) := integral_add hIA hIB
      rw [hpt, e2, e3]
    -- 极限
    have hiFu : Integrable (fun x => F (u x) * ψ x) :=
      chain_integrable_mul (ext_locallyIntegrableOn_of_memLp_restrict hp1 hvMem)
        hψcd.continuous hψc hψs
    have hiFuk : ∀ k, Integrable (fun x => F (uk k x) * ψ x) := by
      intro k
      refine chain_integrable_mul ?_ hψcd.continuous hψc hψs
      exact (hF.continuous.comp_continuousOn ((huk_cd k).continuousOn)).locallyIntegrableOn
        hUo.measurableSet
    have hA : Tendsto (fun k => ∫ x, F (uk k x) * ψ x) atTop
        (nhds (∫ x, F (u x) * ψ x)) := by
      have hsub' : ∀ k, (∫ x, F (uk k x) * ψ x) - (∫ x, F (u x) * ψ x)
          = ∫ x, (F (uk k x) - F (u x)) * ψ x := by
        intro k
        have h := integral_sub (hiFuk k) hiFu
        simpa [sub_mul] using h.symm
      have h2 : Tendsto (fun k => (∫ x, F (uk k x) * ψ x) - (∫ x, F (u x) * ψ x))
          atTop (nhds 0) := by
        refine hP1.congr' (Eventually.of_forall fun k => ?_)
        exact (hsub' k).symm
      have h3 : Tendsto (fun k => (∫ x, F (u x) * ψ x)
          + ((∫ x, F (uk k x) * ψ x) - (∫ x, F (u x) * ψ x))) atTop
          (nhds ((∫ x, F (u x) * ψ x) + 0)) := tendsto_const_nhds.add h2
      have h3' : Tendsto (fun k => (∫ x, F (u x) * ψ x)
          + ((∫ x, F (uk k x) * ψ x) - (∫ x, F (u x) * ψ x))) atTop
          (nhds (∫ x, F (u x) * ψ x)) := by
        simpa using h3
      exact h3'.congr' (Eventually.of_forall fun k => by ring)
    have hB : Tendsto (fun k => ∫ x, (deriv F (uk k x) * iterDeriv (uk k) [i] x) * φ x)
        atTop (nhds (∫ x, (deriv F (u x) * J.jet [i] x) * φ x)) := by
      have h4 : Tendsto (fun k => ((∫ x, (deriv F (u x) * J.jet [i] x) * φ x)
          + (∫ x, (iterDeriv (uk k) [i] x - J.jet [i] x) * (deriv F (uk k x) * φ x)))
          + (∫ x, ((deriv F (uk k x) - deriv F (u x)) * J.jet [i] x) * φ x))
          atTop (nhds (((∫ x, (deriv F (u x) * J.jet [i] x) * φ x) + 0) + 0)) :=
        (tendsto_const_nhds.add hP3).add hP2
      have h4' : Tendsto (fun k => ((∫ x, (deriv F (u x) * J.jet [i] x) * φ x)
          + (∫ x, (iterDeriv (uk k) [i] x - J.jet [i] x) * (deriv F (uk k x) * φ x)))
          + (∫ x, ((deriv F (uk k x) - deriv F (u x)) * J.jet [i] x) * φ x))
          atTop (nhds (∫ x, (deriv F (u x) * J.jet [i] x) * φ x)) := by
        simpa using h4
      exact h4'.congr' (Eventually.of_forall fun k => (hsplit k).symm)
    -- `A_k = -B_k`
    have hAB : ∫ x, F (u x) * ψ x = -∫ x, (deriv F (u x) * J.jet [i] x) * φ x := by
      have hneg : Tendsto (fun k => -(∫ x, (deriv F (uk k x) * iterDeriv (uk k) [i] x)
          * φ x)) atTop (nhds (-(∫ x, (deriv F (u x) * J.jet [i] x) * φ x))) := hB.neg
      have hsame : Tendsto (fun k => -(∫ x, (deriv F (uk k x) * iterDeriv (uk k) [i] x)
          * φ x)) atTop (nhds (∫ x, F (u x) * ψ x)) := by
        refine hA.congr' (Eventually.of_forall fun k => ?_)
        rw [hbp k, hDk k]
      exact tendsto_nhds_unique hsame hneg
    exact hAB
  -- ── 组装
  refine ⟨?_, hweak⟩
  intro is his
  match is with
  | [] => exact ⟨fun x => F (u x), rfl, hvMem⟩
  | [i] => exact ⟨fun x => deriv F (u x) * J.jet [i] x,
      ⟨fun x => F (u x), rfl, hweak i⟩, hGmem i⟩
  | _ :: _ :: _ => exact absurd his (by simp)

end LeanProject.PDE
