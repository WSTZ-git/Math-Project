import MathNote.PDE.Trace.TraceLayer2

/-!
# `traceOperatorCore_kernel` 的 `⇐` 方向：边界层、截断与组装

本文件为 `TraceKernel.traceOperatorCore_kernel` 的 `⇐` 方向（`k = 1`、`1 ≤ p < ∞`）
提供全部分析与几何部件。

## 内容（对应任务的三步）

* **第 3 步（截断 `ζ_δ`）**：`traceBndDist`（到 `Uᶜ` 的距离）、其磨光 `traceBndDistSmooth`
  （光滑、与 `d` 一致逼近、`1`-Lipschitz）、以及光滑截断
  `traceCutoff U δ hδ = τ (d_ε/δ - 1)`（`τ = Real.smoothTransition`）。
* **第 1 步（有限拉平覆盖 + Lebesgue 数）**：`traceExistsFiniteChartCover`。
* **第 2 步（单卡几何）**：`trace_layer_single_chart`。
* **组装**：`trace_memWkp0On_of_traceClass_eq_zero`。

## 记号

`d = traceBndDist U`，`U` 开时 `{d > 0} = U`。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal NNReal Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、边界距离及其磨光（第 3 步的几何输入） -/

/-- 到 `Uᶜ` 的距离 `d(x) = infDist x Uᶜ`。对开集 `U`，`{x | d x > 0} = U`。

这是截断函数 `ζ_δ` 的唯一几何输入：`d` 是 `1`-Lipschitz 的，
故其磨光既光滑又与 `d` 一致逼近，从而 `τ(d_ε/δ - 1)` 得到梯度 `≲ 1/δ` 的光滑截断。 -/
noncomputable def traceBndDist (U : Set (traceRn n)) (x : traceRn n) : ℝ :=
  Metric.infDist x Uᶜ

theorem traceBndDist_nonneg (U : Set (traceRn n)) (x : traceRn n) : 0 ≤ traceBndDist U x :=
  Metric.infDist_nonneg

theorem traceBndDist_lipschitzWith (U : Set (traceRn n)) :
    LipschitzWith 1 (traceBndDist U) :=
  Metric.lipschitz_infDist_pt Uᶜ

theorem traceBndDist_continuous (U : Set (traceRn n)) : Continuous (traceBndDist U) :=
  (traceBndDist_lipschitzWith U).continuous

/-- `x ∉ U` 时 `d x = 0`。故 `d x > 0` 蕴含 `x ∈ U`。 -/
theorem traceBndDist_eq_zero_of_notMem {U : Set (traceRn n)} {x : traceRn n} (hx : x ∉ U) :
    traceBndDist U x = 0 :=
  Metric.infDist_zero_of_mem_closure (subset_closure hx)

/-- `d x > 0` 蕴含 `x ∈ U`。 -/
theorem traceBndDist_mem_of_pos {U : Set (traceRn n)} {x : traceRn n}
    (h : 0 < traceBndDist U x) : x ∈ U := by
  by_contra hx
  rw [traceBndDist_eq_zero_of_notMem hx] at h
  exact lt_irrefl 0 h

/-- `d` 的 Lipschitz 性质的单向形式：`d (x - z) ≤ d x + ‖z‖`。 -/
theorem traceBndDist_sub_le {U : Set (traceRn n)} (x z : traceRn n) :
    traceBndDist U (x - z) ≤ traceBndDist U x + ‖z‖ := by
  have hlip := (traceBndDist_lipschitzWith U).dist_le_mul (x - z) x
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at hlip
  have hnorm : (x - z) - x = -z := by abel
  rw [hnorm, norm_neg] at hlip
  linarith [(abs_sub_le_iff.mp hlip).1]

/-- `d x - ‖z‖ ≤ d (x - z)`。 -/
theorem traceBndDist_le_sub {U : Set (traceRn n)} (x z : traceRn n) :
    traceBndDist U x - ‖z‖ ≤ traceBndDist U (x - z) := by
  have hlip := (traceBndDist_lipschitzWith U).dist_le_mul (x - z) x
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at hlip
  have hnorm : (x - z) - x = -z := by abel
  rw [hnorm, norm_neg] at hlip
  linarith [(abs_sub_le_iff.mp hlip).2]

/-- `d (x - z) ≤ d (y - z) + ‖x - y‖`。 -/
theorem traceBndDist_sub_le_add {U : Set (traceRn n)} (x y z : traceRn n) :
    traceBndDist U (x - z) ≤ traceBndDist U (y - z) + ‖x - y‖ := by
  have hlip := (traceBndDist_lipschitzWith U).dist_le_mul (x - z) (y - z)
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at hlip
  have hnorm : (x - z) - (y - z) = x - y := by abel
  rw [hnorm] at hlip
  linarith [(abs_sub_le_iff.mp hlip).1]

/-! ## 二、抽象核的卷积（避免展开巨大的磨光核项） -/

/-- 磨光的积分形式：`u^ε(x) = ∫ z, η_ε z · u (x - z)`。 -/
theorem traceMollify_eq (ε : ℝ) (hε : 0 < ε) (u : traceRn n → ℝ) (x : traceRn n) :
    mollify ε hε u x = ∫ z, molKernel (n := n) ε hε z * u (x - z) := by
  simp only [mollify]
  have h := integral_sub_left_eq_self (fun t => molKernel (n := n) ε hε t * u (x - t)) volume x
  simpa only [sub_sub_cancel] using h

/-- 以 `K` 为核的卷积（磨光）：`(K * u)(x) = ∫ z, K z · u (x - z)`。 -/
noncomputable def traceConv (K u : traceRn n → ℝ) (x : traceRn n) : ℝ :=
  ∫ z, K z * u (x - z)

theorem traceConv_continuous_sub (U : Set (traceRn n)) (x : traceRn n) :
    Continuous fun z : traceRn n => traceBndDist U (x - z) :=
  (traceBndDist_continuous U).comp (continuous_const.sub continuous_id)

/-- 核乘连续函数可积（核连续、紧支撑）。 -/
theorem trace_conv_integrable {K : traceRn n → ℝ} (hKc : Continuous K)
    (hKcpt : HasCompactSupport K) {g : traceRn n → ℝ} (hg : Continuous g) :
    Integrable fun z : traceRn n => K z * g z :=
  (hKc.mul hg).integrable_of_hasCompactSupport (hKcpt.mul_right (f' := g))

/-- 核的总质量为 `1` 时，`∫ z, K z · c = c`。 -/
theorem traceConv_const {K : traceRn n → ℝ} (hK1 : ∫ z, K z = 1) (c : ℝ) :
    (∫ z, K z * c) = c := by
  rw [integral_mul_const, hK1, one_mul]

/-- 「函数加常数」的卷积积分分解。 -/
theorem trace_conv_add_const {K : traceRn n → ℝ} (hKc : Continuous K)
    (hKcpt : HasCompactSupport K) (hK1 : ∫ z, K z = 1)
    {g : traceRn n → ℝ} (hg : Continuous g) (c : ℝ) :
    (∫ z, K z * (g z + c)) = (∫ z, K z * g z) + c := by
  have hsplit : (fun z : traceRn n => K z * (g z + c))
      = fun z => K z * g z + K z * c := by
    funext z
    ring
  rw [hsplit, integral_add (trace_conv_integrable hKc hKcpt hg)
    (trace_conv_integrable hKc hKcpt continuous_const), traceConv_const hK1]

/-- **卷积的「上界」估计**：核支撑在 `2ε` 球内、`g` 有 Lipschitz 界 `L`，则
`(K * g) x ≤ g x + L·2ε`（常数项核上恰好抵消，无需可积性以外的假设）。 -/
theorem traceConv_le_add {K : traceRn n → ℝ} (hKc : Continuous K)
    (hKcpt : HasCompactSupport K) (hK1 : ∫ z, K z = 1) (hKnn : ∀ z, 0 ≤ K z)
    {ε : ℝ} (hKsupp : ∀ z : traceRn n, 2 * ε ≤ ‖z‖ → K z = 0)
    {g : traceRn n → ℝ} (hg : Continuous g) {L : ℝ} (hL : 0 ≤ L)
    (hgL : ∀ x z : traceRn n, g (x - z) ≤ g x + L * ‖z‖) (x : traceRn n) :
    traceConv K g x ≤ g x + L * (2 * ε) := by
  have hpt : ∀ z : traceRn n, K z * g (x - z) ≤ K z * (g x + L * (2 * ε)) := by
    intro z
    by_cases hz : ‖z‖ < 2 * ε
    · refine mul_le_mul_of_nonneg_left ?_ (hKnn z)
      have h := hgL x z
      nlinarith
    · simp [hKsupp z (le_of_not_gt hz)]
  have hstep : (∫ z, K z * g (x - z)) ≤ ∫ z, K z * (g x + L * (2 * ε)) :=
    integral_mono (trace_conv_integrable hKc hKcpt
      (hg.comp (continuous_const.sub continuous_id)))
      (trace_conv_integrable hKc hKcpt continuous_const) hpt
  calc traceConv K g x = ∫ z, K z * g (x - z) := rfl
    _ ≤ ∫ z, K z * (g x + L * (2 * ε)) := hstep
    _ = (∫ z, K z * g x) + L * (2 * ε) :=
        trace_conv_add_const hKc hKcpt hK1 (g := fun _ => g x) continuous_const _
    _ = g x + L * (2 * ε) := by rw [traceConv_const hK1]

/-- **卷积的「下界」估计**：`g x - L·2ε ≤ (K * g) x`。 -/
theorem le_traceConv_sub {K : traceRn n → ℝ} (hKc : Continuous K)
    (hKcpt : HasCompactSupport K) (hK1 : ∫ z, K z = 1) (hKnn : ∀ z, 0 ≤ K z)
    {ε : ℝ} (hKsupp : ∀ z : traceRn n, 2 * ε ≤ ‖z‖ → K z = 0)
    {g : traceRn n → ℝ} (hg : Continuous g) {L : ℝ} (hL : 0 ≤ L)
    (hgL : ∀ x z : traceRn n, g x - L * ‖z‖ ≤ g (x - z)) (x : traceRn n) :
    g x - L * (2 * ε) ≤ traceConv K g x := by
  have hpt : ∀ z : traceRn n, K z * (g x - L * (2 * ε)) ≤ K z * g (x - z) := by
    intro z
    by_cases hz : ‖z‖ < 2 * ε
    · refine mul_le_mul_of_nonneg_left ?_ (hKnn z)
      have h := hgL x z
      nlinarith
    · simp [hKsupp z (le_of_not_gt hz)]
  have hstep : (∫ z, K z * (g x - L * (2 * ε))) ≤ ∫ z, K z * g (x - z) :=
    integral_mono (trace_conv_integrable hKc hKcpt continuous_const)
      (trace_conv_integrable hKc hKcpt (hg.comp (continuous_const.sub continuous_id))) hpt
  calc g x - L * (2 * ε) = ∫ z, K z * (g x - L * (2 * ε)) :=
        (traceConv_const hK1 _).symm
    _ ≤ ∫ z, K z * g (x - z) := hstep
    _ = traceConv K g x := rfl

/-- **卷积的 Lipschitz 单向估计**：`(K * g) x ≤ (K * g) y + L‖x - y‖`。 -/
theorem traceConv_le_add_dist {K : traceRn n → ℝ} (hKc : Continuous K)
    (hKcpt : HasCompactSupport K) (hK1 : ∫ z, K z = 1) (hKnn : ∀ z, 0 ≤ K z)
    {g : traceRn n → ℝ} (hg : Continuous g) {L : ℝ}
    (hgL : ∀ x y z : traceRn n, g (x - z) ≤ g (y - z) + L * ‖x - y‖) (x y : traceRn n) :
    traceConv K g x ≤ traceConv K g y + L * ‖x - y‖ := by
  have hpt : ∀ z : traceRn n, K z * g (x - z) ≤ K z * (g (y - z) + L * ‖x - y‖) :=
    fun z => mul_le_mul_of_nonneg_left (hgL x y z) (hKnn z)
  have hstep : (∫ z, K z * g (x - z))
      ≤ ∫ z, K z * (g (y - z) + L * ‖x - y‖) :=
    integral_mono
      (trace_conv_integrable hKc hKcpt (hg.comp (continuous_const.sub continuous_id)))
      (trace_conv_integrable hKc hKcpt
        ((hg.comp (continuous_const.sub continuous_id)).add continuous_const)) hpt
  calc traceConv K g x = ∫ z, K z * g (x - z) := rfl
    _ ≤ ∫ z, K z * (g (y - z) + L * ‖x - y‖) := hstep
    _ = (∫ z, K z * g (y - z)) + L * ‖x - y‖ :=
        trace_conv_add_const hKc hKcpt hK1
          (hg.comp (continuous_const.sub continuous_id)) _
    _ = traceConv K g y + L * ‖x - y‖ := rfl

/-! ## 三、磨光后的边界距离 `d_ε` -/

/-- 磨光后的边界距离 `d_ε = η_ε * d`。 -/
noncomputable def traceBndDistSmooth (U : Set (traceRn n)) (ε : ℝ) (hε : 0 < ε) :
    traceRn n → ℝ :=
  traceConv (molKernel (n := n) ε hε) (traceBndDist U)

/-- 磨光形式与 `mollify` 的定义一致。 -/
theorem traceBndDistSmooth_eq_mollify (U : Set (traceRn n)) {ε : ℝ} (hε : 0 < ε) :
    traceBndDistSmooth U ε hε = mollify ε hε (traceBndDist U) := by
  funext x
  rw [traceBndDistSmooth, traceConv, traceMollify_eq]

theorem traceBndDistSmooth_contDiff {U : Set (traceRn n)} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (traceBndDistSmooth U ε hε) := by
  rw [traceBndDistSmooth_eq_mollify]
  exact mollify_contDiff (traceBndDist_continuous U).locallyIntegrable ε hε

theorem traceBndDistSmooth_continuous {U : Set (traceRn n)} {ε : ℝ} (hε : 0 < ε) :
    Continuous (traceBndDistSmooth U ε hε) :=
  (traceBndDistSmooth_contDiff (U := U) hε).continuous

/-- **`d_ε ≤ d + 2ε`**。 -/
theorem traceBndDistSmooth_le {U : Set (traceRn n)} {ε : ℝ} (hε : 0 < ε) (x : traceRn n) :
    traceBndDistSmooth U ε hε x ≤ traceBndDist U x + 1 * (2 * ε) :=
  traceConv_le_add (continuous_molKernel ε hε) (hasCompactSupport_molKernel ε hε)
    (integral_molKernel ε hε) (molKernel_nonneg ε hε)
    (fun z => molKernel_eq_zero_of_le_dist ε hε) (traceBndDist_continuous U) (L := 1)
    (by norm_num) (fun x z => by simpa using traceBndDist_sub_le (U := U) x z) x

/-- **`d - 2ε ≤ d_ε`**。 -/
theorem le_traceBndDistSmooth {U : Set (traceRn n)} {ε : ℝ} (hε : 0 < ε) (x : traceRn n) :
    traceBndDist U x - 1 * (2 * ε) ≤ traceBndDistSmooth U ε hε x :=
  le_traceConv_sub (continuous_molKernel ε hε) (hasCompactSupport_molKernel ε hε)
    (integral_molKernel ε hε) (molKernel_nonneg ε hε)
    (fun z => molKernel_eq_zero_of_le_dist ε hε) (traceBndDist_continuous U) (L := 1)
    (by norm_num) (fun x z => by simpa using traceBndDist_le_sub (U := U) x z) x

/-- **`d_ε` 与 `d` 一致相差不超过 `2ε`**。 -/
theorem traceBndDistSmooth_abs_sub_le {U : Set (traceRn n)} {ε : ℝ} (hε : 0 < ε)
    (x : traceRn n) :
    |traceBndDistSmooth U ε hε x - traceBndDist U x| ≤ 2 * ε := by
  rw [abs_sub_le_iff]
  constructor
  · simpa [add_comm] using traceBndDistSmooth_le (U := U) hε x
  · linarith [le_traceBndDistSmooth (U := U) hε x]

/-- **`d_ε` 是 `1`-Lipschitz 的**。 -/
theorem traceBndDistSmooth_lipschitzWith {U : Set (traceRn n)} {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith 1 (traceBndDistSmooth U ε hε) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_sub_le_iff]
  have hmain : ∀ a b : traceRn n, traceBndDistSmooth U ε hε a
      ≤ traceBndDistSmooth U ε hε b + ‖a - b‖ := fun a b => by
    simpa [traceBndDistSmooth] using
      traceConv_le_add_dist (continuous_molKernel ε hε)
        (hasCompactSupport_molKernel ε hε) (integral_molKernel ε hε) (molKernel_nonneg ε hε)
        (g := traceBndDist U) (traceBndDist_continuous U) (L := 1)
        (fun x y z => by simpa using traceBndDist_sub_le_add (U := U) x y z) a b
  constructor
  · simpa [add_comm] using hmain x y
  · have h := hmain y x
    rw [norm_sub_rev] at h
    simpa [add_comm] using h

/-- 磨光后的边界距离的一阶导算子范数不超过 `1`。 -/
theorem traceBndDistSmooth_norm_fderiv_le {U : Set (traceRn n)} {ε : ℝ} (hε : 0 < ε)
    (x : traceRn n) : ‖fderiv ℝ (traceBndDistSmooth U ε hε) x‖ ≤ 1 :=
  norm_fderiv_le_of_lipschitz ℝ (traceBndDistSmooth_lipschitzWith (U := U) hε)


/-! ## 四、`Real.smoothTransition` 的导数界与 Lipschitz 常数 -/

/-- **`Real.smoothTransition` 的导数有界**：它是 `C^∞` 的，且在 `(0,1)` 外为常数。 -/
theorem exists_deriv_smoothTransition_abs_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  have hsupp : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) 1 → deriv Real.smoothTransition t = 0 := by
    intro t ht
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds h] with s hs using Real.smoothTransition.zero_of_nonpos hs.le
      rw [he.deriv_eq, deriv_const]
    · have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds h] with s hs using Real.smoothTransition.one_of_one_le hs.le
      rw [he.deriv_eq, deriv_const]
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (s := Set.Icc (0 : ℝ) 1) ⟨0, by norm_num, by norm_num⟩ hcont.abs.continuousOn
  refine ⟨|deriv Real.smoothTransition x₀|, abs_nonneg _, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · exact hx₀ ht
  · rw [hsupp t ht, abs_zero]
    exact abs_nonneg _

/-- **`Real.smoothTransition` 是 Lipschitz 的**（由导数有界 + 一元中值定理）。 -/
theorem exists_smoothTransition_lipschitz :
    ∃ L : ℝ≥0, LipschitzWith L Real.smoothTransition := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_smoothTransition_abs_le
  refine ⟨M.toNNReal, ?_⟩
  have hseg : ∀ a b : ℝ, a ≤ b → |Real.smoothTransition b - Real.smoothTransition a|
      ≤ M * (b - a) := by
    intro a b hab
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := b) (C := M)
      (f := Real.smoothTransition) (f' := fun t => deriv Real.smoothTransition t)
      (fun t _ => ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt
        |>.hasDerivWithinAt)
      (fun t _ => by rw [Real.norm_eq_abs]; exact hM t) b ⟨hab, le_rfl⟩
    rwa [Real.norm_eq_abs] at h
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal M hM0]
  rcases le_total x y with hxy | hxy
  · have h := hseg x y hxy
    have h2 : |x - y| = y - x := by rw [abs_of_nonpos (by linarith)]; ring
    rw [abs_sub_comm (Real.smoothTransition x) (Real.smoothTransition y), h2]
    exact h
  · have h := hseg y x hxy
    have h2 : |x - y| = x - y := abs_of_nonneg (by linarith)
    rw [h2]
    exact h

/-! ## 五、光滑截断 `ζ_δ` -/

/-- 截断的内部尺度 `ε = δ/4` 为正。 -/
theorem traceCutoff_eps_pos {δ : ℝ} (hδ : 0 < δ) : 0 < δ / 4 := by linarith

/-- **光滑截断** `ζ_δ = τ (d_ε / δ - 1)`，其中 `ε = δ/4`、`τ = Real.smoothTransition`。

* `0 ≤ ζ_δ ≤ 1`；
* `ζ_δ ≡ 1` 于 `{d ≥ 3δ}`；
* `ζ_δ ≡ 0` 于 `{d ≤ δ/2}`，故 `tsupport ζ_δ ⊆ {d ≥ δ/2} ⊆ U`；
* `‖∇ζ_δ‖ ≤ L_τ / δ`（`L_τ` 为 `τ` 的任一 Lipschitz 常数）。 -/
noncomputable def traceCutoff (U : Set (traceRn n)) (δ : ℝ) (hδ : 0 < δ) : traceRn n → ℝ :=
  fun x => Real.smoothTransition
    (traceBndDistSmooth U (δ / 4) (traceCutoff_eps_pos hδ) x / δ - 1)

/-- `ζ_δ` 的展开式（定义等号）。 -/
theorem traceCutoff_apply {U : Set (traceRn n)} {δ : ℝ} (hδ : 0 < δ) (x : traceRn n) :
    traceCutoff U δ hδ x = Real.smoothTransition
      (traceBndDistSmooth U (δ / 4) (traceCutoff_eps_pos hδ) x / δ - 1) := rfl

/-- `ζ_δ` 的展开式（函数等号）。 -/
theorem traceCutoff_funeq {U : Set (traceRn n)} {δ : ℝ} (hδ : 0 < δ) :
    traceCutoff U δ hδ = fun x : traceRn n => Real.smoothTransition
      (traceBndDistSmooth U (δ / 4) (traceCutoff_eps_pos hδ) x / δ - 1) := rfl

theorem traceCutoff_nonneg {U : Set (traceRn n)} {δ : ℝ} (hδ : 0 < δ) (x : traceRn n) :
    0 ≤ traceCutoff U δ hδ x :=
  Real.smoothTransition.nonneg _

theorem traceCutoff_le_one {U : Set (traceRn n)} {δ : ℝ} (hδ : 0 < δ) (x : traceRn n) :
    traceCutoff U δ hδ x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- **`ζ_δ ≡ 1` 于 `{d ≥ 3δ}`**。 -/
theorem traceCutoff_eq_one {U : Set (traceRn n)} {δ : ℝ} (hδ : 0 < δ) {x : traceRn n}
    (hx : 3 * δ ≤ traceBndDist U x) : traceCutoff U δ hδ x = 1 := by
  have hε := traceCutoff_eps_pos hδ
  have h1 := le_traceBndDistSmooth (U := U) hε x
  have h2 : 2 * δ ≤ traceBndDistSmooth U (δ / 4) hε x := by linarith
  rw [traceCutoff_apply, Real.smoothTransition.eq_one_iff_one_le]
  have h3 : (2 : ℝ) ≤ traceBndDistSmooth U (δ / 4) hε x / δ := (le_div_iff₀ hδ).mpr (by linarith)
  linarith

/-- **`ζ_δ ≡ 0` 于 `{d ≤ δ/2}`**。 -/
theorem traceCutoff_eq_zero_of_bndDist_le {U : Set (traceRn n)} {δ : ℝ} (hδ : 0 < δ)
    {x : traceRn n} (hx : traceBndDist U x ≤ δ / 2) : traceCutoff U δ hδ x = 0 := by
  have hε := traceCutoff_eps_pos hδ
  have h1 := traceBndDistSmooth_le (U := U) hε x
  have h2 : traceBndDistSmooth U (δ / 4) hε x ≤ δ := by linarith
  rw [traceCutoff_apply, Real.smoothTransition.zero_iff_nonpos, sub_nonpos, div_le_one hδ]
  exact h2

/-- **`ζ_δ` 在 `U` 外为零**。 -/
theorem traceCutoff_eq_zero_of_notMem {U : Set (traceRn n)} {δ : ℝ} (hδ : 0 < δ)
    {x : traceRn n} (hx : x ∉ U) : traceCutoff U δ hδ x = 0 :=
  traceCutoff_eq_zero_of_bndDist_le hδ (by rw [traceBndDist_eq_zero_of_notMem hx]; linarith)

/-- **`ζ_δ` 的支撑落在 `{d > δ/2}` 中**。 -/
theorem traceCutoff_support_subset {U : Set (traceRn n)} {δ : ℝ} (hδ : 0 < δ) :
    Function.support (traceCutoff U δ hδ) ⊆ {x : traceRn n | δ / 2 < traceBndDist U x} := by
  intro x hx
  simp only [Set.mem_ofPred_eq]
  have hε := traceCutoff_eps_pos hδ
  have h1 := traceBndDistSmooth_le (U := U) hε x
  have hpos : 0 < traceBndDistSmooth U (δ / 4) hε x / δ - 1 := by
    by_contra h
    exact hx (by rw [traceCutoff_apply, Real.smoothTransition.zero_iff_nonpos]; linarith)
  have h2 : (1 : ℝ) < traceBndDistSmooth U (δ / 4) hε x / δ := by linarith
  rw [lt_div_iff₀ hδ] at h2
  linarith

/-- **`tsupport ζ_δ ⊆ U`**。 -/
theorem traceCutoff_tsupport_subset {U : Set (traceRn n)} {δ : ℝ} (hδ : 0 < δ) :
    tsupport (traceCutoff U δ hδ) ⊆ U := by
  have hsupp := traceCutoff_support_subset (U := U) hδ
  have hcl : tsupport (traceCutoff U δ hδ)
      ⊆ {x : traceRn n | δ / 2 ≤ traceBndDist U x} := by
    rw [tsupport]
    refine closure_minimal ?_ (isClosed_le continuous_const (traceBndDist_continuous U))
    intro x hx
    exact le_of_lt (show δ / 2 < traceBndDist U x from hsupp hx)
  intro x hx
  have h2 : δ / 2 ≤ traceBndDist U x := hcl hx
  exact traceBndDist_mem_of_pos (by linarith)

/-- **`ζ_δ` 具紧支撑**（`U` 有界时）。 -/
theorem traceCutoff_hasCompactSupport {U : Set (traceRn n)} {δ : ℝ} (hδ : 0 < δ)
    (hUb : Bornology.IsBounded U) : HasCompactSupport (traceCutoff U δ hδ) := by
  have hsub := traceCutoff_tsupport_subset (U := U) hδ
  have hbdd : Bornology.IsBounded (tsupport (traceCutoff U δ hδ)) :=
    hUb.closure.subset (subset_trans hsub (subset_closure))
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _, hbdd⟩

/-- **`ζ_δ` 光滑**。 -/
theorem traceCutoff_contDiff {U : Set (traceRn n)} {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (traceCutoff U δ hδ) := by
  have hε := traceCutoff_eps_pos hδ
  have h1 : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x : traceRn n => traceBndDistSmooth U (δ / 4) hε x / δ - 1) :=
    ((traceBndDistSmooth_contDiff (U := U) hε).div_const δ).sub contDiff_const
  rw [traceCutoff_funeq]
  exact Real.smoothTransition.contDiff.comp h1

/-- **`ζ_δ` 的导数估计**：`‖∇ζ_δ‖ ≤ L_τ / δ`。 -/
theorem traceCutoff_norm_fderiv_le {U : Set (traceRn n)} {δ : ℝ} (hδ : 0 < δ) {Lτ : ℝ≥0}
    (hLτ : LipschitzWith Lτ Real.smoothTransition) (x : traceRn n) :
    ‖fderiv ℝ (traceCutoff U δ hδ) x‖ ≤ (Lτ : ℝ) / δ := by
  have hε := traceCutoff_eps_pos hδ
  have hτbd : ∀ y : ℝ, ‖fderiv ℝ Real.smoothTransition y‖ ≤ (Lτ : ℝ) := fun y =>
    norm_fderiv_le_of_lipschitz ℝ hLτ
  have hbase : DifferentiableAt ℝ (traceBndDistSmooth U (δ / 4) hε) x :=
    ((traceBndDistSmooth_contDiff (U := U) hε).differentiable (by simp)).differentiableAt
  have h4 : HasFDerivAt (fun y : traceRn n => traceBndDistSmooth U (δ / 4) hε y / δ - 1)
      ((δ⁻¹) • fderiv ℝ (traceBndDistSmooth U (δ / 4) hε) x) x := by
    have h5 := hbase.hasFDerivAt
    have h6 : HasFDerivAt (fun y : traceRn n => traceBndDistSmooth U (δ / 4) hε y / δ)
        ((δ⁻¹) • fderiv ℝ (traceBndDistSmooth U (δ / 4) hε) x) x := by
      simpa [div_eq_inv_mul] using h5.const_mul (δ⁻¹)
    simpa using h6.sub_const 1
  have hgnorm : ‖(δ⁻¹) • fderiv ℝ (traceBndDistSmooth U (δ / 4) hε) x‖ ≤ δ⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < δ⁻¹)]
    have hb := traceBndDistSmooth_norm_fderiv_le (U := U) hε x
    calc δ⁻¹ * ‖fderiv ℝ (traceBndDistSmooth U (δ / 4) hε) x‖ ≤ δ⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = δ⁻¹ := by ring
  have hτd : DifferentiableAt ℝ Real.smoothTransition
      (traceBndDistSmooth U (δ / 4) hε x / δ - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt
  have hcomp := hτd.hasFDerivAt.comp x h4
  have hfderiv : fderiv ℝ (traceCutoff U δ hδ) x
      = (fderiv ℝ Real.smoothTransition (traceBndDistSmooth U (δ / 4) hε x / δ - 1)).comp
          ((δ⁻¹) • fderiv ℝ (traceBndDistSmooth U (δ / 4) hε) x) := by
    rw [traceCutoff_funeq]
    exact hcomp.fderiv
  rw [hfderiv]
  calc ‖(fderiv ℝ Real.smoothTransition (traceBndDistSmooth U (δ / 4) hε x / δ - 1)).comp
        ((δ⁻¹) • fderiv ℝ (traceBndDistSmooth U (δ / 4) hε) x)‖
      ≤ ‖fderiv ℝ Real.smoothTransition (traceBndDistSmooth U (δ / 4) hε x / δ - 1)‖ *
          ‖(δ⁻¹) • fderiv ℝ (traceBndDistSmooth U (δ / 4) hε) x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Lτ : ℝ) * δ⁻¹ := by
        refine mul_le_mul (hτbd _) hgnorm (by positivity) ?_
        exact Lτ.coe_nonneg
    _ = (Lτ : ℝ) / δ := by rw [div_eq_mul_inv]


/-! ## 六、第 1 步：有限拉平覆盖与 Lebesgue 数 -/

/-- **线段上的边界点**：设 `U` 开、`x ∈ U`、`y ∉ U`。则线段 `[x,y]` 上存在边界点 `y'`
使 `dist x y' ≤ dist x y`。

证明：令 `c t = x + t(y-x)`、`S = {t ≥ 0 | c t ∉ U}`，取 `s = inf S`。`S` 闭且含 `1`，
故 `s ∈ S`、`0 < s ≤ 1`；`0 ≤ t < s` 时 `c t ∈ U`，故 `c s ∈ closure U` 而不在 `U` 中，
即 `c s ∈ ∂U`。最后 `dist x (c s) = s‖y-x‖ ≤ ‖y-x‖ = dist x y`。 -/
theorem trace_exists_frontier_le_dist {U : Set (traceRn n)} (hU : IsOpen U) {x : traceRn n}
    (hx : x ∈ U) {y : traceRn n} (hy : y ∉ U) :
    ∃ y' ∈ frontier U, dist x y' ≤ dist x y := by
  classical
  set c : ℝ → traceRn n := fun t => x + t • (y - x) with hc
  have hc1 : c 1 = y := by simp [hc]
  have hccont : Continuous c := by fun_prop
  set S : Set ℝ := {t | 0 ≤ t ∧ c t ∉ U} with hSdef
  have hS1 : (1 : ℝ) ∈ S := by
    refine ⟨by norm_num, ?_⟩
    rw [hc1]
    exact hy
  have hSne : S.Nonempty := ⟨1, hS1⟩
  have hSclosed : IsClosed S := by
    have h1 : IsClosed {t : ℝ | c t ∉ U} := hU.isClosed_compl.preimage hccont
    exact isClosed_Ici.inter h1
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  set s : ℝ := sInf S with hs
  have hsmem : s ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hs0 : 0 ≤ s := hsmem.1
  have hsc : c s ∉ U := hsmem.2
  have hs1 : s ≤ 1 := csInf_le hSbdd hS1
  -- `y ≠ x`
  have hyx : y - x ≠ 0 := by
    intro h
    exact hsc (by simpa [hc, h] using hx)
  have hnormpos : 0 < ‖y - x‖ := norm_pos_iff.mpr hyx
  -- `s > 0`
  obtain ⟨r, hr0, hr⟩ := Metric.isOpen_iff.mp hU x hx
  have hlower : ∀ t ∈ S, r / ‖y - x‖ ≤ t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hct : c t ∉ U := ht.2
    have h1 : r ≤ dist (c t) x := by
      by_contra h
      exact hct (hr (by rw [Metric.mem_ball]; exact lt_of_not_ge h))
    have h2 : dist (c t) x = t * ‖y - x‖ := by
      rw [hc, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [h2] at h1
    rw [div_le_iff₀ hnormpos]
    linarith
  have hpos : 0 < s := by
    have h := le_csInf hSne hlower
    have h2 : 0 < r / ‖y - x‖ := div_pos hr0 hnormpos
    linarith
  -- `c s ∈ closure U`（用 `s = inf S` 与连续性逼近）
  have hcl : c s ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hmem : ∀ᶠ u in 𝓝 s, dist (c u) (c s) < ε :=
      hccont.continuousAt.eventually (Metric.ball_mem_nhds (c s) hε)
    obtain ⟨d, hd0, hd⟩ := Metric.mem_nhds_iff.mp hmem
    have hmin : 0 < min d s := lt_min hd0 hpos
    set t : ℝ := s - min d s / 2 with htdef
    have ht_lt : t < s := by
      simp only [htdef]
      linarith
    have ht0 : 0 ≤ t := by
      have h2 : min d s ≤ s := min_le_right _ _
      simp only [htdef]
      linarith
    have htU : c t ∈ U := by
      by_contra hcu
      have htS : t ∈ S := ⟨ht0, hcu⟩
      have h2 : s ≤ t := csInf_le hSbdd htS
      linarith
    refine ⟨c t, htU, ?_⟩
    rw [dist_comm]
    refine hd ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith : t - s ≤ 0)]
    have h2 : min d s ≤ d := min_le_left _ _
    simp only [htdef]
    linarith
  refine ⟨c s, ?_, ?_⟩
  · simp only [frontier, hU.interior_eq]
    exact ⟨hcl, hsc⟩
  · rw [dist_comm x (c s), dist_eq_norm, dist_eq_norm]
    have hsub : c s - x = s • (y - x) := by
      simp [hc]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    calc s * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
      _ = ‖x - y‖ := by rw [one_mul, norm_sub_rev]
      _ = dist x y := by rw [dist_eq_norm]

/-- **有限拉平覆盖**：`∂U` 的有限 `C¹` 坐标卡族，每张卡的半径折半的球覆盖 `∂U`。 -/
structure traceChartCover (U : Set (traceRn n)) where
  /-- 坐标卡的指标类型。 -/
  ι : Type
  /-- 有限性。 -/
  fintype : Fintype ι
  /-- 每张卡的中心点（在 `∂U` 上）。 -/
  x : ι → traceRn n
  /-- 每张卡拉平的坐标方向。 -/
  i : ι → Fin n
  /-- 每张卡的旋转。 -/
  e : ι → traceRn n ≃ₗᵢ[ℝ] traceRn n
  /-- 每张卡的半径。 -/
  r : ι → ℝ
  /-- 每张卡的拉平函数。 -/
  f : ι → traceRn n → ℝ
  r_pos : ∀ j, 0 < r j
  f_contDiff : ∀ j, ContDiff ℝ 1 (f j)
  f_axis : ∀ j (z : traceRn n) (t : ℝ),
    f j (z + t • EuclideanSpace.single (i j) 1) = f j z
  image_U : ∀ j, e j '' (U ∩ Metric.ball (x j) (r j))
    = {z : traceRn n | f j z < z (i j)} ∩ Metric.ball (e j (x j)) (r j)
  image_frontier : ∀ j, e j '' (frontier U ∩ Metric.ball (x j) (r j))
    = {z : traceRn n | z (i j) = f j z} ∩ Metric.ball (e j (x j)) (r j)
  cover : frontier U ⊆ ⋃ j, Metric.ball (x j) (r j / 2)

attribute [instance] traceChartCover.fintype

/-- **有限拉平覆盖的存在性**：由 `traceIsC1Boundary`（逐点给卡）与 `∂U` 紧
（`U` 有界）抽出有限子覆盖。 -/
theorem trace_exists_chartCover {U : Set (traceRn n)} (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) : Nonempty (traceChartCover U) := by
  classical
  have hcomp : IsCompact (frontier U) := trace_isCompact_frontier hUb
  choose i_ e_ r_ f_ hAll using hC1
  have hcov : frontier U ⊆ ⋃ z : {w : traceRn n // w ∈ frontier U},
      Metric.ball z.1 (r_ z.1 z.2 / 2) := by
    intro z hz
    refine Set.mem_iUnion.2 ⟨⟨z, hz⟩, ?_⟩
    rw [Metric.mem_ball, dist_self]
    have hr := (hAll z hz).1
    linarith
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
    (fun z : {w : traceRn n // w ∈ frontier U} => Metric.ball z.1 (r_ z.1 z.2 / 2))
    (fun _ => Metric.isOpen_ball) hcov
  refine ⟨{
    ι := {j : {w : traceRn n // w ∈ frontier U} // j ∈ t}
    fintype := inferInstance
    x := fun j => j.1.1
    i := fun j => i_ j.1.1 j.1.2
    e := fun j => e_ j.1.1 j.1.2
    r := fun j => r_ j.1.1 j.1.2
    f := fun j => f_ j.1.1 j.1.2
    r_pos := fun j => (hAll j.1.1 j.1.2).1
    f_contDiff := fun j => (hAll j.1.1 j.1.2).2.1
    f_axis := fun j => (hAll j.1.1 j.1.2).2.2.1
    image_U := fun j => (hAll j.1.1 j.1.2).2.2.2.1
    image_frontier := fun j => (hAll j.1.1 j.1.2).2.2.2.2
    cover := by
      intro z hz
      obtain ⟨j, hjt, hjb⟩ := Set.mem_iUnion₂.mp (ht hz)
      exact Set.mem_iUnion.mpr ⟨⟨j, hjt⟩, hjb⟩ }⟩

/-- 坐标卡的 Lebesgue 数 `δ₀ = (inf_j r_j)/2`（无卡片时取 `1`）。 -/
noncomputable def traceChartCover.delta₀ {U : Set (traceRn n)} (C : traceChartCover U) : ℝ := by
  classical
  exact if h : Nonempty C.ι then (Finset.univ.inf' Finset.univ_nonempty C.r) / 2 else 1

theorem traceChartCover.delta₀_pos {U : Set (traceRn n)} (C : traceChartCover U) :
    0 < C.delta₀ := by
  classical
  rw [traceChartCover.delta₀]
  split_ifs with h
  · have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty C.r := by
      rw [Finset.lt_inf'_iff]
      intro j _
      exact C.r_pos j
    linarith
  · norm_num

theorem traceChartCover.delta₀_le {U : Set (traceRn n)} (C : traceChartCover U)
    (j : C.ι) : C.delta₀ ≤ C.r j / 2 := by
  classical
  rw [traceChartCover.delta₀]
  split_ifs with h
  · refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact Finset.inf'_le _ (Finset.mem_univ j)
  · exact absurd ⟨j⟩ h

/-- **第 1 步的结论（覆盖 + Lebesgue 数）**：`U` 内且 `d < δ`（`δ ≤ δ₀`）的点落在
某张卡的全部球 `ball x_j r_j` 内。 -/
theorem traceChartCover.layer_cover {U : Set (traceRn n)} (C : traceChartCover U)
    (hU : IsOpen U) (hUc : Uᶜ.Nonempty) {δ : ℝ} (hδ : δ ≤ C.delta₀)
    {x : traceRn n} (hxU : x ∈ U) (hx : traceBndDist U x < δ) :
    ∃ j : C.ι, x ∈ Metric.ball (C.x j) (C.r j) := by
  classical
  obtain ⟨y, hyUc, hxy⟩ := (Metric.infDist_lt_iff hUc).mp hx
  obtain ⟨y', hy'f, hy'd⟩ := trace_exists_frontier_le_dist hU hxU hyUc
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (C.cover hy'f)
  refine ⟨j, ?_⟩
  have h1 : dist x y' < δ := lt_of_le_of_lt hy'd hxy
  have h2 : dist x y' < C.r j / 2 := lt_of_lt_of_le h1 (le_trans hδ (C.delta₀_le j))
  rw [Metric.mem_ball] at hj ⊢
  have h3 : dist x (C.x j) ≤ dist x y' + dist y' (C.x j) := dist_triangle _ _ _
  have h4 : C.r j / 2 + C.r j / 2 = C.r j := by ring
  linarith

end LeanProject.PDE
