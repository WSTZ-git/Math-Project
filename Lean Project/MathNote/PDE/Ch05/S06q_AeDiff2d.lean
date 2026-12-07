import MathNote.PDE.AdditionalTopics.Exercises
import MathNote.PDE.WeakDeriv.Ch05DensePoleSeries
import MathNote.PDE.WeakDeriv.WkpComplete

/-!
# §5.6 反例（`n = 2` 临界情形）：`W^{1,2}` 函数**不必**有 a.e. 可微的等价形

本文件补 `S06n_AeDiffCounter.lean` 中曾登记为「未覆盖」的 `n = 2` 情形
（该登记已同步为「已覆盖」）。
`S06n` 用幂核 `‖x - r_k‖^{-α}`（要求 `(α+1)·2 < n`），在 `n = 2` 时无正解；
临界情形必须换用 `log log` 核

  `v_k(x) = log log (1 + 1/‖x - r_k‖)`，

其弱梯度是 `∂_i v_k(x) = -x_i / (‖x‖²(‖x‖+1) log(1+1/‖x‖))`（平移后），
并且 `v_k` 在 `B⁰(0,1)` 上属于 `W^{1,2}`——这正是 `AdditionalTopics/Exercises.lean`
中习题 10（`exercise10_loglog_memWkp`，取 `n = 2`）的内容：
`∫_0 r·(d/dr log log(1+1/r))² dr = ∫_0 dr/(r log²(1/r)) < ∞`。

## 关键复用记录：习题 10 已经给出临界核的 `W^{1,n}` 归属

`S06n` 文件头原先的登记把 `n = 2` 估计为「需 400–650 行」：重做一遍磨光核极限
（把 `(‖x‖²+ε²)^{-α/2}` 换成 `log log(1+(‖x‖²+ε²)^{-1/2})`），并补
`∫_0 dr/(r log²(1/r)) < ∞`。这个估计**已经不需要**：

`AdditionalTopics/Exercises.lean` 的习题 10 早已证成
`exercise10_loglog_memWkp [NeZero n] (hn : 1 < n) :
  MemWkpOn (ofReal n) 1 (B⁰(0,1)) (fun x => log log(1 + 1/‖x‖))`，
即 `1 < n` 时 `u₀(x) = log log(1 + 1/‖x‖) ∈ W^{1,n}(B⁰(0,1))`。其证明正是所需的磨光核极限：

* 光滑核 `K_ε(x) = log log(1 + (‖x‖²+ε²)^{-1/2})`（`exercise10_K`）与 `K_ε → u₀`；
* 弱梯度候选 `exercise10_g i x = -x_i / (‖x‖²(‖x‖+1) log(1+1/‖x‖))`（`exercise10_hasWeakDeriv`）；
* `u₀` 的 `Lⁿ` 归属用一元估计 `|log log(1+t)| ≤ 4(√t + 1/√t)`
  （`exercise10_loglog_bound`；`ℝⁿ` 版本 `exercise10_u_bound`）压到 `‖x‖^{-1/2}`；
  弱梯度用更精细的 `|∂_i u₀| ≤ 1/(‖x‖ log(1+1/‖x‖))`（`exercise10_g_bound'`）与**二进壳分解**：
  第 `k` 个壳 `2^{-(k+1)} ≤ ‖x‖ < 2^{-k}` 上 `|∂_i u₀| ≤ 2^{k+3}/(k+1)`
  （`exercise10_g_shell_bound`），乘以壳体积 `≍ 2^{-kn}` 后得
  `∑_k (k+1)^{-n} < ∞`（`exercise10_memLp_g`），这正是 `∫_0 dr/(r log²(1/r)) < ∞` 的离散化；
* 全部在 `1 < n` 时成立，取 `n = 2` 即得临界核在 `B⁰(0,1) ⊆ ℝ²` 上的 `W^{1,2}` 归属。

因此本文件**没有**重做这 400–650 行，而是直接以 `n = 2` 调用 `exercise10_loglog_memWkp`
（经 `loglogKernel_hasWeakDeriv`、`loglogKernel_memLp_ball_two`、`loglogGrad_memLp_ball_two`
落到本文件需要的 `L²` 形式）。本文件实际补的是：

1. 平移核 `v_k` 与 `k` 无关的 `L²` 界（`eLpNorm_loglogKernelAt_le` / `eLpNorm_loglogGradAt_le`，
   用球的平移不变性 `lintegral_ball_sub_right` 压到 `B⁰(0,2)`）；
2. 级数 `u = ∑_k 2^{-k} v_k` 的尾项几何估计与 `L²` Cauchy 列
   （`eLpNorm_geom_tail_le`、`loglogCauchy`），过 `W^{k,p}` 完备性得 `u ∈ W^{1,2}(U)`；
3. a.e. 下界 `2^{-k} v_k(x) - 2c ≤ u(x)`（`loglogPartial_ge` + a.e. 收敛子列）；
4. 与 `S06n` 平行的连续性/有界性矛盾论证，得
   `exists_memWkp_not_ae_differentiable_two`。

本文件的构造与 `S06n` 平行：在 `U = B⁰(0,1) ⊆ ℝ²` 中取可数稠密极点列 `r_k`，令

  `u(x) = ∑_k 2^{-k} v_k(x)`，

则 `u ∈ W^{1,2}(U)`，且 `u` 在 `U` 的每个非空开子集上（a.e.）无界。
于是与 `S06n` 相同的论证给出：不存在与 `u` a.e. 相等且 a.e. 可微的代表元。

## 与 `S06n` 的分工

* `S06n`：`n ≥ 3`（幂核），声明 `exists_memWkp_not_ae_differentiable`；
* 本文件：`n = 2`（临界 `log log` 核），声明 `exists_memWkp_not_ae_differentiable_two`。

两者互不引用，`S06n` 的既有声明不改动。
-/

open MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

namespace LeanProject.PDE

noncomputable section

/-! ## 一、临界核 `u₀(x) = log log(1 + 1/‖x‖)`（`ℝ²` 上） -/

/-- 临界核 `u₀(x) = log log(1 + 1/‖x‖)`（`x = 0` 处按 `ℝ` 的约定取 `0`）。

这是 `exercise10_loglog_memWkp` 中函数在 `n = 2` 时的形状：它在 `x = 0` 附近
无界（`x → 0` 时 `→ +∞`），但属于 `W^{1,2}(B⁰(0,1))`。 -/
def loglogKernel (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (Real.log (1 + ‖x‖⁻¹))

theorem loglogKernel_def (x : EuclideanSpace ℝ (Fin 2)) :
    loglogKernel x = Real.log (Real.log (1 + ‖x‖⁻¹)) := rfl

theorem measurable_loglogKernel : Measurable loglogKernel :=
  exercise10_measurable_u (n := 2)

/-- **临界核的弱导数**：`∂_i u₀ = exercise10_g i`（全局弱导数）。

由习题 10 的 `exercise10_hasWeakDeriv` 取 `n = 2` 得到（此时 `p = n = 2`）。 -/
theorem loglogKernel_hasWeakDeriv (i : Fin 2) :
    HasWeakDeriv loglogKernel (exercise10_g (n := 2) i) i :=
  exercise10_hasWeakDeriv (n := 2) (by norm_num) i

/-- 临界核的逐点界：`|u₀(x)| ≤ 4(‖x‖^{-1/2} + ‖x‖^{1/2})`（习题 10 的一元估计）。 -/
theorem loglogKernel_pointwise_bound (x : EuclideanSpace ℝ (Fin 2)) :
    |loglogKernel x| ≤ 4 * (‖x‖ ^ (-(1 / 2) : ℝ) + ‖x‖ ^ ((1 / 2) : ℝ)) :=
  exercise10_u_bound (n := 2) x

/-- `‖x‖ ≤ 2` 时 `‖x‖^{1/2} ≤ 3‖x‖^{-1/2}`。 -/
theorem rpow_half_le_three_rpow_neg_half {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3) :
    r ^ ((1 / 2) : ℝ) ≤ 3 * r ^ (-(1 / 2) : ℝ) := by
  rcases eq_or_lt_of_le hr0 with h | h
  · rw [← h]
    simp
  · have h1 : r ^ ((1 / 2) : ℝ) = r * r ^ (-(1 / 2) : ℝ) := by
      have h2 : (1 : ℝ) = (1 / 2) + 1 / 2 := by ring
      calc r ^ ((1 / 2) : ℝ) = r ^ ((1 : ℝ) - 1 / 2) := by ring_nf
        _ = r ^ (1 : ℝ) * r ^ (-(1 / 2) : ℝ) := by
            rw [show (1 : ℝ) - 1 / 2 = 1 + (-(1 / 2)) by ring,
              Real.rpow_add h]
        _ = r * r ^ (-(1 / 2) : ℝ) := by rw [Real.rpow_one]
    rw [h1]
    exact mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hr0 _)

/-- 球 `B⁰(0,2)` 内的逐点界：`|u₀(x)| ≤ 16 ‖x‖^{-1/2}`。 -/
theorem loglogKernel_bound_ball {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ 2) :
    |loglogKernel x| ≤ 16 * ‖x‖ ^ (-(1 / 2) : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [loglogKernel]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hb := loglogKernel_pointwise_bound x
    have h3 : ‖x‖ ^ ((1 / 2) : ℝ) ≤ 3 * ‖x‖ ^ (-(1 / 2) : ℝ) :=
      rpow_half_le_three_rpow_neg_half (norm_nonneg x) (by linarith)
    have hnn : (0 : ℝ) ≤ ‖x‖ ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (norm_nonneg x) _
    calc |loglogKernel x|
        ≤ 4 * (‖x‖ ^ (-(1 / 2) : ℝ) + ‖x‖ ^ ((1 / 2) : ℝ)) := hb
      _ ≤ 4 * (‖x‖ ^ (-(1 / 2) : ℝ) + 3 * ‖x‖ ^ (-(1 / 2) : ℝ)) := by linarith
      _ = 16 * ‖x‖ ^ (-(1 / 2) : ℝ) := by ring

/-- **`u₀ ∈ L²(B⁰(0,2))`**：由 `|u₀| ≤ 16 ‖x‖^{-1/2}` 与 `‖x‖^{-1}` 在二维球上可积。 -/
theorem loglogKernel_memLp_ball_two :
    MemLp loglogKernel 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) := by
  rw [memLp_two_iff_integrable_sq measurable_loglogKernel.aestronglyMeasurable]
  have hdom : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) => (256 : ℝ) * ‖x‖ ^ (-(1 : ℝ)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) volume :=
    (integrableOn_ball_norm_rpow' (n := 2) (β := -1) (by norm_num) (by norm_num) 2).const_mul 256
  refine hdom.mono' ?_ ?_
  · exact (measurable_loglogKernel.pow_const 2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx2 : ‖x‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hb := loglogKernel_bound_ball (le_of_lt hx2)
    have hb2 : loglogKernel x ^ 2 ≤ (16 * ‖x‖ ^ (-(1 / 2) : ℝ)) ^ 2 := by
      nlinarith [abs_nonneg (loglogKernel x), neg_abs_le (loglogKernel x),
        le_abs_self (loglogKernel x), hb, Real.rpow_nonneg (norm_nonneg x) (-(1 / 2))]
    have hsq : (‖x‖ ^ (-(1 / 2) : ℝ)) ^ 2 = ‖x‖ ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_natCast (‖x‖ ^ (-(1 / 2) : ℝ)) 2, ← Real.rpow_mul (norm_nonneg x)]
      congr 1
      norm_num
    have hpow : (16 * ‖x‖ ^ (-(1 / 2) : ℝ)) ^ 2 = 256 * ‖x‖ ^ (-(1 : ℝ)) := by
      rw [mul_pow, hsq]
      norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (loglogKernel x))]
    exact le_trans hb2 (le_of_eq hpow)

/-- **`exercise10_g i ∈ L²(B⁰(0,2))`**：单位球内由习题 10 给出，环域 `1 ≤ ‖x‖ ≤ 2`
上 `|g| ≤ ‖x‖^{-1} ≤ 1` 有界。 -/
theorem loglogGrad_memLp_ball_two (i : Fin 2) :
    MemLp (exercise10_g (n := 2) i) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) := by
  have hin : MemLp (exercise10_g (n := 2) i) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    simpa using exercise10_memLp_g (n := 2) (by norm_num) i
  have hinner : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) => ‖exercise10_g (n := 2) i x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume := by
    rw [memLp_two_iff_integrable_sq_norm
      (exercise10_measurable_g (n := 2) i).aestronglyMeasurable] at hin
    exact hin
  have houter : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) => ‖exercise10_g (n := 2) i x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume := by
    have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) < ⊤ := by
      refine lt_of_le_of_lt (measure_mono (Set.sdiff_subset)) ?_
      exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).measure_lt_top
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := isFiniteMeasure_restrict.2 hfin.ne
    have hb : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)),
        ‖‖exercise10_g (n := 2) i x‖ ^ 2‖ ≤ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with x hx
      have hx1 : (1 : ℝ) ≤ ‖x‖ := by
        by_contra h
        exact hx.2 (by simpa [Metric.mem_ball, dist_zero_right] using lt_of_not_ge h)
      have hg := exercise10_g_bound (n := 2) i x
      have hg1 : ‖exercise10_g (n := 2) i x‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        refine le_trans hg ?_
        have : ‖x‖ ^ (-(1 : ℝ)) = ‖x‖⁻¹ := Real.rpow_neg_one ‖x‖
        rw [this]
        exact inv_le_one_of_one_le₀ hx1
      have : ‖‖exercise10_g (n := 2) i x‖ ^ 2‖ = ‖exercise10_g (n := 2) i x‖ ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [this]
      nlinarith [norm_nonneg (exercise10_g (n := 2) i x)]
    refine Integrable.mono' (g := fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ))
      (integrable_const (1 : ℝ)) ?_ hb
    exact ((exercise10_measurable_g (n := 2) i).norm.pow_const 2).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm (exercise10_measurable_g (n := 2) i).aestronglyMeasurable]
  have hunion := hinner.union houter
  rw [Set.union_comm,
    Set.sdiff_union_of_subset (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2))] at hunion
  exact hunion


/-! ## 二、平移核：局部 W^{1,2} 归属与统一的 L² 界 -/

section Translated

variable {U : Set (EuclideanSpace ℝ (Fin 2))} {r : ℕ → EuclideanSpace ℝ (Fin 2)}

/-- 极点 
 k 处的平移核 _k(x) = u₀(x - r k)。 -/
def loglogKernelAt (r : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x => loglogKernel (x - r k)

/-- 平移核的候选弱导数 ∂_i v_k(x) = ∂_i u₀(x - r k)。 -/
def loglogGradAt (r : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) (i : Fin 2) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x => exercise10_g (n := 2) i (x - r k)

theorem measurable_loglogKernelAt (r : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    Measurable (loglogKernelAt r k) :=
  measurable_loglogKernel.comp (measurable_id.sub measurable_const)

theorem measurable_loglogGradAt (r : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) (i : Fin 2) :
    Measurable (loglogGradAt r k i) :=
  (exercise10_measurable_g (n := 2) i).comp (measurable_id.sub measurable_const)

/-- U ⊆ B⁰(0,1) 且 
 k ∈ U 时 U ⊆ B⁰(r k, 2)。 -/
theorem subset_ball_pole_two {U : Set (EuclideanSpace ℝ (Fin 2))}
    {r : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) (k : ℕ) :
    U ⊆ Metric.ball (r k) 2 := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hU hx
  have h2 : ‖r k‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hU (hr k)
  calc ‖x - r k‖ ≤ ‖x‖ + ‖r k‖ := norm_sub_le x (r k)
    _ < 2 := by linarith

/-- **平移核的统一 L² 界**：‖v_k‖_{L²(U)} 不超过 ‖u₀‖_{L²(B⁰(0,2))}，与 k 无关。 -/
theorem eLpNorm_loglogKernelAt_le
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) (k : ℕ) :
    eLpNorm (loglogKernelAt r k) 2 (volume.restrict U) ≤
      eLpNorm loglogKernel 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) := by
  have hball := subset_ball_pole_two hU hr k
  refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono hball le_rfl)) ?_
  have hae1 : AEStronglyMeasurable (loglogKernelAt r k)
      (volume.restrict (Metric.ball (r k) 2)) :=
    (measurable_loglogKernelAt r k).aestronglyMeasurable
  have hae2 : AEStronglyMeasurable loglogKernel
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) :=
    measurable_loglogKernel.aestronglyMeasurable
  have hmain : eLpNorm (loglogKernelAt r k) 2 (volume.restrict (Metric.ball (r k) 2))
      = eLpNorm loglogKernel 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) hae1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) hae2]
    congr 1
    have h := lintegral_ball_sub_right (n := 2) 2 (r k)
      (fun y => ‖loglogKernel y‖ₑ ^ (ENNReal.toReal (2 : ℝ≥0∞)))
    simpa [loglogKernelAt] using h
  exact le_of_eq hmain

/-- 平移核属于 L²(U)。 -/
theorem memLp_loglogKernelAt
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) (k : ℕ) :
    MemLp (loglogKernelAt r k) 2 (volume.restrict U) := by
  rw [memLp_iff]
  exact lt_of_le_of_lt (eLpNorm_loglogKernelAt_le hU hr k)
    loglogKernel_memLp_ball_two.eLpNorm_lt_top

/-- **平移梯度的统一 L² 界**：‖∂_i v_k‖_{L²(U)} 与 k 无关。 -/
theorem eLpNorm_loglogGradAt_le
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) (k : ℕ)
    (i : Fin 2) :
    eLpNorm (loglogGradAt r k i) 2 (volume.restrict U) ≤
      eLpNorm (exercise10_g (n := 2) i) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) := by
  have hball := subset_ball_pole_two hU hr k
  refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono hball le_rfl)) ?_
  have hae1 : AEStronglyMeasurable (loglogGradAt r k i)
      (volume.restrict (Metric.ball (r k) 2)) :=
    (measurable_loglogGradAt r k i).aestronglyMeasurable
  have hae2 : AEStronglyMeasurable (exercise10_g (n := 2) i)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) :=
    (exercise10_measurable_g (n := 2) i).aestronglyMeasurable
  have hmain : eLpNorm (loglogGradAt r k i) 2 (volume.restrict (Metric.ball (r k) 2))
      = eLpNorm (exercise10_g (n := 2) i) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) hae1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) hae2]
    congr 1
    have h := lintegral_ball_sub_right (n := 2) 2 (r k)
      (fun y => ‖exercise10_g (n := 2) i y‖ₑ ^ (ENNReal.toReal (2 : ℝ≥0∞)))
    simpa [loglogGradAt] using h
  exact le_of_eq hmain

/-- 平移梯度属于 L²(U)。 -/
theorem memLp_loglogGradAt
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) (k : ℕ)
    (i : Fin 2) :
    MemLp (loglogGradAt r k i) 2 (volume.restrict U) := by
  rw [memLp_iff]
  exact lt_of_le_of_lt (eLpNorm_loglogGradAt_le hU hr k i)
    (loglogGrad_memLp_ball_two i).eLpNorm_lt_top

/-- **平移核的局部弱导数**：∂_i v_k = loglogGradAt r k i 于 U 上。 -/
theorem extHasWeakDerivOn_loglogKernelAt (k : ℕ) (i : Fin 2) :
    extHasWeakDerivOn (loglogKernelAt r k) (loglogGradAt r k i) U i := by
  have h0 : extHasWeakDerivOn loglogKernel (exercise10_g (n := 2) i) Set.univ i :=
    extHasWeakDerivOn.of_hasWeakDeriv (loglogKernel_hasWeakDeriv i)
  have h1 : extHasWeakDerivOn loglogKernel (exercise10_g (n := 2) i)
      ((fun y : EuclideanSpace ℝ (Fin 2) => y - r k) '' U) i :=
    h0.mono (Set.subset_univ _)
  exact extHasWeakDerivOn_comp_sub_right (u := loglogKernel)
    (g := exercise10_g (n := 2) i) (Ω := U) (a := r k) (i := i) h1

/-! ## 三、级数：部分和、尾项与几何级数估计 -/

section Series

variable {U : Set (EuclideanSpace ℝ (Fin 2))} {r : ℕ → EuclideanSpace ℝ (Fin 2)}

/-- 级数的部分和 `u_m = ∑_{k≤m} 2^{-k} v_k`。 -/
def loglogPartial (r : ℕ → EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  ∑ k ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ k) • loglogKernelAt r k

/-- 梯度部分和 `t_m = ∑_{k≤m} 2^{-k} ∂_i v_k`（第 `i` 个分量）。 -/
def loglogGradPartial (r : ℕ → EuclideanSpace ℝ (Fin 2)) (m : ℕ) (i : Fin 2) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  ∑ k ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ k) • loglogGradAt r k i

/-- 尾项 `∑_{m<k≤m+N} 2^{-k} v_k`。 -/
def loglogTail (r : ℕ → EuclideanSpace ℝ (Fin 2)) (m N : ℕ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ (m + 1 + k)) • loglogKernelAt r (m + 1 + k)

/-- 梯度尾项。 -/
def loglogGradTail (r : ℕ → EuclideanSpace ℝ (Fin 2)) (m N : ℕ) (i : Fin 2) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ (m + 1 + k)) • loglogGradAt r (m + 1 + k) i

/-- **几何级数尾项的 `eLpNorm` 估计**（与 `N` 无关，只依赖各项的一致界 `C`）。 -/
theorem eLpNorm_geom_tail_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {C : ℝ≥0∞}
    (hC : ∀ k, eLpNorm (f k) 2 μ ≤ C) (m N : ℕ) :
    eLpNorm (∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ (m + 1 + k)) • f (m + 1 + k)) 2 μ
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * C := by
  classical
  have hsingle : ∀ k, eLpNorm (((1 / 2 : ℝ) ^ (m + 1 + k)) • f (m + 1 + k)) 2 μ
      = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k)) * eLpNorm (f (m + 1 + k)) 2 μ := by
    intro k
    rw [eLpNorm_const_smul]
    congr 1
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1 + k))]
  have hsum : ∑ k ∈ Finset.range N,
        eLpNorm (((1 / 2 : ℝ) ^ (m + 1 + k)) • f (m + 1 + k)) 2 μ
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * C := by
    calc ∑ k ∈ Finset.range N,
          eLpNorm (((1 / 2 : ℝ) ^ (m + 1 + k)) • f (m + 1 + k)) 2 μ
        = ∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k))
            * eLpNorm (f (m + 1 + k)) 2 μ :=
          Finset.sum_congr rfl fun k _ => hsingle k
      _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k)) * C :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_right (hC (m + 1 + k)) (ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k)))
      _ = (∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k))) * C :=
          (Finset.sum_mul ..).symm
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * C := by
          have hle : (∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k)))
              ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpw : ∀ k, ((1 : ℝ) / 2) ^ (m + 1 + k)
                = ((1 : ℝ) / 2) ^ (m + 1) * ((1 : ℝ) / 2) ^ k := by
              intro k
              rw [pow_add]
            simp only [hpw]
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (geom_half_sum_le_two N) (by positivity)
          calc (∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k))) * C
              = C * (∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k))) :=
                mul_comm _ _
            _ ≤ C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) := mul_le_mul_right hle C
            _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * C := mul_comm _ _
  calc eLpNorm (∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ (m + 1 + k)) • f (m + 1 + k)) 2 μ
      ≤ ∑ k ∈ Finset.range N,
          eLpNorm (((1 / 2 : ℝ) ^ (m + 1 + k)) • f (m + 1 + k)) 2 μ :=
        eLpNorm_sum_le (p := 2) (by norm_num)
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * C := hsum

/-- **部分和的 `eLpNorm` 估计**（几何级数控制）。 -/
theorem eLpNorm_geom_partial_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {C : ℝ≥0∞}
    (hC : ∀ k, eLpNorm (f k) 2 μ ≤ C) (m : ℕ) :
    eLpNorm (∑ k ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ k) • f k) 2 μ
      ≤ ENNReal.ofReal 2 * C := by
  classical
  have hsingle : ∀ k, eLpNorm (((1 / 2 : ℝ) ^ k) • f k) 2 μ
      = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * eLpNorm (f k) 2 μ := by
    intro k
    rw [eLpNorm_const_smul]
    congr 1
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)]
  calc eLpNorm (∑ k ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ k) • f k) 2 μ
      ≤ ∑ k ∈ Finset.range (m + 1), eLpNorm (((1 / 2 : ℝ) ^ k) • f k) 2 μ :=
        eLpNorm_sum_le (p := 2) (by norm_num)
    _ = ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * eLpNorm (f k) 2 μ :=
        Finset.sum_congr rfl fun k _ => hsingle k
    _ ≤ ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * C :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_right (hC k) (ENNReal.ofReal ((1 / 2 : ℝ) ^ k))
    _ = (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) * C :=
        (Finset.sum_mul ..).symm
    _ ≤ ENNReal.ofReal 2 * C := by
        have hle : (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k))
            ≤ ENNReal.ofReal 2 := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
          exact ENNReal.ofReal_le_ofReal (geom_half_sum_le_two (m + 1))
        calc (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) * C
            = C * (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) :=
              mul_comm _ _
          _ ≤ C * ENNReal.ofReal 2 := mul_le_mul_right hle C
          _ = ENNReal.ofReal 2 * C := mul_comm _ _

/-! ### 级数的部分和 = 前面部分 + 尾项 -/

theorem loglogPartial_eq_add_tail (m N : ℕ) :
    loglogPartial r (m + N) = loglogPartial r m + loglogTail r m N := by
  have hmn : m + N + 1 = (m + 1) + N := by omega
  simp only [loglogPartial, loglogTail, hmn, Finset.sum_range_add]

theorem loglogGradPartial_eq_add_tail (m N : ℕ) (i : Fin 2) :
    loglogGradPartial r (m + N) i = loglogGradPartial r m i + loglogGradTail r m N i := by
  have hmn : m + N + 1 = (m + 1) + N := by omega
  simp only [loglogGradPartial, loglogGradTail, hmn, Finset.sum_range_add]

/-! ### 一致性界与 Cauchy 估计 -/

/-- 核部分和的一致 `L²` 界。 -/
theorem eLpNorm_loglogPartial_le
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) (m : ℕ) :
    eLpNorm (loglogPartial r m) 2 (volume.restrict U)
      ≤ ENNReal.ofReal 2 *
        eLpNorm loglogKernel 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) :=
  eLpNorm_geom_partial_le (fun k => eLpNorm_loglogKernelAt_le hU hr k) m

/-- 核部分和属于 `L²(U)`。 -/
theorem memLp_loglogPartial
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) (m : ℕ) :
    MemLp (loglogPartial r m) 2 (volume.restrict U) := by
  rw [memLp_iff]
  refine lt_of_le_of_lt (eLpNorm_loglogPartial_le hU hr m) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top loglogKernel_memLp_ball_two.eLpNorm_lt_top

/-- 梯度部分和的一致 `L²` 界。 -/
theorem eLpNorm_loglogGradPartial_le
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) (m : ℕ)
    (i : Fin 2) :
    eLpNorm (loglogGradPartial r m i) 2 (volume.restrict U)
      ≤ ENNReal.ofReal 2 *
        eLpNorm (exercise10_g (n := 2) i) 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) :=
  eLpNorm_geom_partial_le (fun k => eLpNorm_loglogGradAt_le hU hr k i) m

/-- 梯度部分和属于 `L²(U)`。 -/
theorem memLp_loglogGradPartial
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) (m : ℕ)
    (i : Fin 2) :
    MemLp (loglogGradPartial r m i) 2 (volume.restrict U) := by
  rw [memLp_iff]
  refine lt_of_le_of_lt (eLpNorm_loglogGradPartial_le hU hr m i) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (loglogGrad_memLp_ball_two i).eLpNorm_lt_top

/-- 核尾项的 `L²` 界。 -/
theorem eLpNorm_loglogTail_le
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) (m N : ℕ) :
    eLpNorm (loglogTail r m N) 2 (volume.restrict U)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) *
        eLpNorm loglogKernel 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) :=
  eLpNorm_geom_tail_le (fun k => eLpNorm_loglogKernelAt_le hU hr k) m N

/-- 梯度尾项的 `L²` 界。 -/
theorem eLpNorm_loglogGradTail_le
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) (m N : ℕ)
    (i : Fin 2) :
    eLpNorm (loglogGradTail r m N i) 2 (volume.restrict U)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) *
        eLpNorm (exercise10_g (n := 2) i) 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) :=
  eLpNorm_geom_tail_le (fun k => eLpNorm_loglogGradAt_le hU hr k i) m N

/-- **Cauchy 估计（函数）**：`m ≤ n` 时 `‖u_n - u_m‖_{L²} ≤ 2^{-(m+1)}·2·C`。 -/
theorem eLpNorm_loglogPartial_sub_le
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U)
    {m l : ℕ} (hml : m ≤ l) :
    eLpNorm (loglogPartial r l - loglogPartial r m) 2 (volume.restrict U)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) *
        eLpNorm loglogKernel 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) := by
  have hN : l = m + (l - m) := by omega
  rw [hN, loglogPartial_eq_add_tail, add_sub_cancel_left]
  exact eLpNorm_loglogTail_le hU hr m (l - m)

/-- **Cauchy 估计（梯度）**。 -/
theorem eLpNorm_loglogGradPartial_sub_le
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U)
    {m l : ℕ} (hml : m ≤ l) (i : Fin 2) :
    eLpNorm (loglogGradPartial r l i - loglogGradPartial r m i) 2 (volume.restrict U)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) *
        eLpNorm (exercise10_g (n := 2) i) 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) := by
  have hN : l = m + (l - m) := by omega
  rw [hN, loglogGradPartial_eq_add_tail, add_sub_cancel_left]
  exact eLpNorm_loglogGradTail_le hU hr m (l - m) i

/-- 几何尾项乘上有限常数趋于 `0`。 -/
theorem tendsto_ofReal_geom_mul {C : ℝ≥0∞} (hC : C < ⊤) :
    Tendsto (fun m : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * C) atTop (𝓝 0) := by
  have hgeo : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun m : ℕ => (1 / 2 : ℝ) ^ m) 1).mpr hgeo
  have hreal : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1) * 2 * C.toReal) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1) * 2) atTop (𝓝 0) := by
      simpa using hpow.mul_const 2
    simpa using h2.mul_const C.toReal
  have hEq : (fun m : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * C)
      = fun m : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2 * C.toReal) := by
    funext m
    have h1 : ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2 * C.toReal)
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) * ENNReal.ofReal 2
          * ENNReal.ofReal C.toReal := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) * 2),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1))]
    rw [h1, ENNReal.ofReal_toReal hC.ne,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1))]
  rw [hEq]
  exact ENNReal.tendsto_ofReal hreal

/-! ### 部分和的弱导数与 `extMemWkpOnLoc` -/

theorem extHasWeakDerivOn_loglogPartial
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) (m : ℕ)
    (i : Fin 2) :
    extHasWeakDerivOn (loglogPartial r m) (loglogGradPartial r m i) U i := by
  classical
  have hLIu : ∀ k ∈ Finset.range (m + 1),
      LocallyIntegrableOn (((1 / 2 : ℝ) ^ k) • loglogKernelAt r k) U volume :=
    fun k _ => (ext_locallyIntegrableOn_of_memLp (memLp_loglogKernelAt hU hr k)
      (by norm_num)).smul _
  have hLIg : ∀ k ∈ Finset.range (m + 1),
      LocallyIntegrableOn (((1 / 2 : ℝ) ^ k) • loglogGradAt r k i) U volume :=
    fun k _ => (ext_locallyIntegrableOn_of_memLp (memLp_loglogGradAt hU hr k i)
      (by norm_num)).smul _
  have hstep : ∀ k ∈ Finset.range (m + 1),
      extHasWeakDerivOn (((1 / 2 : ℝ) ^ k) • loglogKernelAt r k)
        (((1 / 2 : ℝ) ^ k) • loglogGradAt r k i) U i :=
    fun k _ => extHasWeakDerivOn.const_mul _
      (ext_locallyIntegrableOn_of_memLp (memLp_loglogKernelAt hU hr k) (by norm_num))
      (ext_locallyIntegrableOn_of_memLp (memLp_loglogGradAt hU hr k i) (by norm_num))
      (extHasWeakDerivOn_loglogKernelAt k i)
  exact extHasWeakDerivOn_finset_sum hLIu hLIg hstep

/-- 部分和属于 `W^{1,2}_{loc}(U)`。 -/
theorem extMemWkpOnLoc_loglogPartial
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) (m : ℕ) :
    extMemWkpOnLoc 2 1 U (loglogPartial r m) :=
  extMemWkpOnLoc_one (memLp_loglogPartial hU hr m) fun i =>
    ⟨loglogGradPartial r m i, extHasWeakDerivOn_loglogPartial hU hr m i,
      memLp_loglogGradPartial hU hr m i⟩

/-- 射流的 `[i]` 分量为 `loglogGradPartial`（a.e. 相等）。 -/
theorem ae_eq_extWkpJetOf_cons
    (hUo : IsOpen U)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U)
    {m : ℕ} (hu : extMemWkpOnLoc 2 1 U (loglogPartial r m)) (i : Fin 2) :
    (extWkpJetOf hu).jet [i] =ᵐ[volume.restrict U] loglogGradPartial r m i := by
  have h1 : extHasWeakDerivMultiOn (loglogPartial r m) [i] ((extWkpJetOf hu).jet [i]) U :=
    (extWkpJetOf hu).toMultiOn [i] (by simp)
  have h2 : extHasWeakDerivMultiOn (loglogPartial r m) [i] (loglogGradPartial r m i) U :=
    ⟨loglogPartial r m, rfl, extHasWeakDerivOn_loglogPartial hU hr m i⟩
  have hl1 : LocallyIntegrableOn ((extWkpJetOf hu).jet [i]) U :=
    ext_locallyIntegrableOn_of_memLp ((extWkpJetOf hu).memLp [i] (by simp)) (by norm_num)
  have hl2 : LocallyIntegrableOn (loglogGradPartial r m i) U :=
    ext_locallyIntegrableOn_of_memLp (memLp_loglogGradPartial hU hr m i) (by norm_num)
  exact extHasWeakDerivMultiOn.ae_eq_restrict hUo h1 h2 hl1 hl2

/-- **`W^{1,2}` 射流的 Cauchy 条件**（`k = 1`：只有 `[]` 与 `[i]` 两阶）。 -/
theorem loglogCauchy
    (hUo : IsOpen U)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U)
    (hu : ∀ m, extMemWkpOnLoc 2 1 U (loglogPartial r m)) :
    ∀ (is : MultiIndex 2), is.length ≤ 1 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ m : ℕ, N ≤ m → ∀ l : ℕ, N ≤ l →
        eLpNorm (fun x => (extWkpJetOf (hu m)).jet is x - (extWkpJetOf (hu l)).jet is x)
          2 (volume.restrict U) < ENNReal.ofReal ε := by
  intro is his ε hε
  have hε0 : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  rcases is with _ | ⟨i, is⟩
  · -- `is = []`
    have hCv : eLpNorm loglogKernel 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) < ⊤ :=
      loglogKernel_memLp_ball_two.eLpNorm_lt_top
    have hev := ((tendsto_ofReal_geom_mul hCv).eventually (isOpen_Iio.mem_nhds hε0))
    simp only [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun m hm l hl => ?_⟩
    have hfun : (fun x => (extWkpJetOf (hu m)).jet [] x - (extWkpJetOf (hu l)).jet [] x)
        = loglogPartial r m - loglogPartial r l := by
      funext x
      rw [(extWkpJetOf (hu m)).nil, (extWkpJetOf (hu l)).nil]
      rfl
    rw [hfun]
    rcases le_total m l with hml | hlm
    · rw [show loglogPartial r m - loglogPartial r l
          = -(loglogPartial r l - loglogPartial r m) from by
            funext x
            simp only [Pi.sub_apply, Pi.neg_apply]
            ring, eLpNorm_neg]
      exact lt_of_le_of_lt (eLpNorm_loglogPartial_sub_le hU hr hml) (hN m hm)
    · exact lt_of_le_of_lt (eLpNorm_loglogPartial_sub_le hU hr hlm) (hN l hl)
  · rcases is with _ | ⟨j, is⟩
    · -- `is = [i]`
      have hCg : eLpNorm (exercise10_g (n := 2) i) 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)) < ⊤ :=
        (loglogGrad_memLp_ball_two i).eLpNorm_lt_top
      have hev := ((tendsto_ofReal_geom_mul hCg).eventually (isOpen_Iio.mem_nhds hε0))
      simp only [eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine ⟨N, fun m hm l hl => ?_⟩
      have hae : (fun x => (extWkpJetOf (hu m)).jet [i] x - (extWkpJetOf (hu l)).jet [i] x)
          =ᵐ[volume.restrict U] (loglogGradPartial r m i - loglogGradPartial r l i) :=
        ((ae_eq_extWkpJetOf_cons hUo hU hr (hu m) i).sub
          (ae_eq_extWkpJetOf_cons hUo hU hr (hu l) i))
      rw [eLpNorm_congr_ae hae]
      rcases le_total m l with hml | hlm
      · rw [show loglogGradPartial r m i - loglogGradPartial r l i
            = -(loglogGradPartial r l i - loglogGradPartial r m i) from by
              funext x
              simp only [Pi.sub_apply, Pi.neg_apply]
              ring, eLpNorm_neg]
        exact lt_of_le_of_lt (eLpNorm_loglogGradPartial_sub_le hU hr hml i) (hN m hm)
      · exact lt_of_le_of_lt (eLpNorm_loglogGradPartial_sub_le hU hr hlm i) (hN l hl)
    · -- `is` 长度 ≥ 2，与 `is.length ≤ 1` 矛盾
      simp only [List.length_cons] at his
      omega

/-! ### 常数、逐点下界与临界核的增长 -/

/-- 常数 `c = |log log(3/2)|`（正数）：`‖y‖ ≤ 2` 时 `loglogKernel y ≥ -c`。 -/
def loglogC : ℝ := -Real.log (Real.log (3 / 2))

theorem loglogC_pos : 0 < loglogC := by
  have h1 : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h2 : Real.log (3 / 2) < 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith
  have h3 : Real.log (Real.log (3 / 2)) < 0 := Real.log_neg h1 h2
  unfold loglogC
  linarith

/-- `loglogKernel` 在 `B⁰(0,2)` 上的下界：`loglogKernel y ≥ -loglogC`。 -/
theorem loglogKernel_ge_neg_c {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 2) :
    -loglogC ≤ loglogKernel y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · have h0 : loglogKernel 0 = 0 := by simp [loglogKernel]
    rw [h0]
    linarith [loglogC_pos]
  · have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have h1 : (3 / 2 : ℝ) ≤ 1 + ‖y‖⁻¹ := by
      have h2 : (1 / 2 : ℝ) ≤ ‖y‖⁻¹ := by
        rw [← one_div]
        exact one_div_le_one_div_of_le hr hy
      linarith
    have h3 : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have h4 : Real.log (3 / 2) ≤ Real.log (1 + ‖y‖⁻¹) := Real.log_le_log (by norm_num) h1
    have h5 : Real.log (Real.log (3 / 2)) ≤ Real.log (Real.log (1 + ‖y‖⁻¹)) :=
      Real.log_le_log h3 h4
    have h6 : -loglogC = Real.log (Real.log (3 / 2)) := by
      unfold loglogC
      ring
    rw [h6]
    exact h5

/-- **临界核在原点附近的增长**：`y → 0` 时 `loglogKernel y → +∞`（定量形式）。 -/
theorem loglogKernel_growth (M : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : EuclideanSpace ℝ (Fin 2), 0 < ‖y‖ → ‖y‖ < ρ →
      M < loglogKernel y := by
  refine ⟨Real.exp (-Real.exp M), Real.exp_pos _, fun y hy0 hy => ?_⟩
  have hr : 0 < ‖y‖ := hy0
  have hρ : (0 : ℝ) < Real.exp (-Real.exp M) := Real.exp_pos _
  have h1 : Real.exp (Real.exp M) < ‖y‖⁻¹ := by
    have h2 : (Real.exp (-Real.exp M))⁻¹ = Real.exp (Real.exp M) := by
      rw [Real.exp_neg, inv_inv]
    rw [← h2]
    exact (inv_lt_inv₀ hρ hr).2 hy
  have h2 : Real.exp (Real.exp M) < 1 + ‖y‖⁻¹ := by
    linarith [inv_pos.mpr hr]
  have h3 : Real.exp M < Real.log (1 + ‖y‖⁻¹) := by
    have h := Real.log_lt_log (Real.exp_pos (Real.exp M)) h2
    rwa [Real.log_exp] at h
  have h4 : (0 : ℝ) < Real.exp M := Real.exp_pos M
  have h5 : M < Real.log (Real.log (1 + ‖y‖⁻¹)) := by
    have h := Real.log_lt_log h4 h3
    rwa [Real.log_exp] at h
  exact h5

/-! ### 部分和的逐点下界 -/

/-- **部分和的逐点下界**：只要 `k ≤ m` 且 `x ∈ U`，就有
`2^{-k} v_k(x) - 2c ≤ u_m(x)`（其中 `c = loglogC`）。

依据：每个 `v_j(x) ≥ -c`（因 `‖x - r_j‖ < 2`），而 `∑_{j≠k} 2^{-j} ≤ 2`。 -/
theorem loglogPartial_ge
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U)
    {m k : ℕ} (hkm : k ≤ m) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) :
    (1 / 2 : ℝ) ^ k * loglogKernelAt r k x - 2 * loglogC ≤ loglogPartial r m x := by
  classical
  -- 每个 `x - r j` 的长度 < 2
  have hball : ∀ j, ‖x - r j‖ < 2 := by
    intro j
    have h1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hU hx
    have h2 : ‖r j‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hU (hr j)
    calc ‖x - r j‖ ≤ ‖x‖ + ‖r j‖ := norm_sub_le x (r j)
      _ < 2 := by linarith
  have hterm : ∀ j : ℕ, (1 / 2 : ℝ) ^ j * (-loglogC) ≤
      (1 / 2 : ℝ) ^ j * loglogKernelAt r j x := by
    intro j
    have h := loglogKernel_ge_neg_c (le_of_lt (hball j))
    have hj : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
    exact mul_le_mul_of_nonneg_left h hj
  -- 展开部分和
  have hexp : loglogPartial r m x
      = ∑ j ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ j * loglogKernelAt r j x) := by
    rw [loglogPartial, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
  rw [hexp]
  have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase (s := Finset.range (m + 1))
    (f := fun j => (1 / 2 : ℝ) ^ j * loglogKernelAt r j x) hmem]
  -- 其余项之和 ≥ -2c
  have hrest : -2 * loglogC ≤
      ∑ j ∈ (Finset.range (m + 1)).erase k, ((1 / 2 : ℝ) ^ j * loglogKernelAt r j x) := by
    have h1 : ∑ j ∈ (Finset.range (m + 1)).erase k, ((1 / 2 : ℝ) ^ j * (-loglogC))
        ≤ ∑ j ∈ (Finset.range (m + 1)).erase k, ((1 / 2 : ℝ) ^ j * loglogKernelAt r j x) :=
      Finset.sum_le_sum fun j _ => hterm j
    have h2 : ∑ j ∈ (Finset.range (m + 1)).erase k, ((1 / 2 : ℝ) ^ j * (-loglogC))
        = -loglogC * ∑ j ∈ (Finset.range (m + 1)).erase k, (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ j ∈ (Finset.range (m + 1)).erase k, (1 / 2 : ℝ) ^ j ≤ 2 := by
      refine le_trans ?_ (geom_half_sum_le_two (m + 1))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun j _ _ => by positivity)
    have h4 : 0 ≤ loglogC := le_of_lt loglogC_pos
    have h5 : -loglogC * (∑ j ∈ (Finset.range (m + 1)).erase k, (1 / 2 : ℝ) ^ j)
        ≥ -2 * loglogC := by nlinarith
    linarith
  linarith

/-! ### 主引理：临界核级数属于 `W^{1,2}` 且有 a.e. 下界 -/

/-- **主引理**：设 `U ⊆ ℝ²` 开、`U ⊆ B⁰(0,1)`、极点 `r k ∈ U`。则级数
`u = ∑_k 2^{-k} loglogKernel(· - r k)` 的极限 `u` 满足

* `u ∈ W^{1,2}(U)`（`p = 2`）；
* 对每个 `k`，`a.e. x ∈ U` 有 `2^{-k} v_k(x) - 2c ≤ u(x)`。

（这里没有用到 `r` 的稠密性；稠密性只在最后一步的「无界」论证里用。） -/
theorem exists_loglogSeries
    (hUo : IsOpen U)
    (hUmeas : MeasurableSet U)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hr : ∀ k, r k ∈ U) :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      MemWkp (ENNReal.ofReal 2) 1 U u ∧
      (∀ k : ℕ, ∀ᵐ x ∂(volume.restrict U),
        (1 / 2 : ℝ) ^ k * loglogKernelAt r k x - 2 * loglogC ≤ u x) := by
  classical
  -- 1. 完备性：部分和列的极限
  let hu : ∀ m, extMemWkpOnLoc 2 1 U (loglogPartial r m) :=
    fun m => extMemWkpOnLoc_loglogPartial hU hr m
  obtain ⟨u, J, hmem, hmk, hjet⟩ :=
    extMemWkpOnLoc.exists_tendsto_of_cauchy (p := 2) (by norm_num) (k := 1) hUo hu
      (loglogCauchy hUo hU hr hu)
  -- 2. `[]` 阶的 `L²` 收敛
  have hconv : Tendsto (fun m => eLpNorm (loglogPartial r m - u) 2
      (volume.restrict U)) atTop (𝓝 0) := by
    have h0 := hjet [] (by simp)
    refine h0.congr' (Filter.Eventually.of_forall fun m => ?_)
    congr 1
    funext x
    rw [(extWkpJetOf (hu m)).nil, J.nil]
    rfl
  -- 3. 取 a.e. 收敛子列
  have hTIM : TendstoInMeasure (volume.restrict U) (fun m => loglogPartial r m) atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hconv
  obtain ⟨ns, hns_mono, hns_ae⟩ := hTIM.exists_seq_tendsto_ae
  refine ⟨u, ?_, ?_⟩
  · refine ⟨?_, hmk⟩
    exact ext_locallyIntegrableOn_of_memLp hmem (by norm_num)
  · intro k
    filter_upwards [hns_ae, ae_restrict_mem hUmeas] with x hx hxU
    refine ge_of_tendsto hx ?_
    have hev : ∀ᶠ j : ℕ in atTop, k ≤ ns j :=
      hns_mono.tendsto_atTop.eventually (eventually_ge_atTop k)
    filter_upwards [hev] with j hj
    exact loglogPartial_ge hU hr hj hxU

/-! ## 五、主定理：`n = 2` 的反例 -/

/-- **反例（`n = 2`，临界情形 `p = n`）**：存在 `u ∈ W^{1,2}(B⁰(0,1) ⊆ ℝ²)`，
使**不存在**与 `u` a.e. 相等且 a.e. 可微的 `u'`。

构造与 `S06n` 的 `n ≥ 3` 情形平行，但幂核 `‖x‖^{-α}` 换成临界核
`log log(1 + 1/‖x‖)`：取 `U = B⁰(0,1)` 中的可数稠密序列 `r_k`，令
`u = ∑_k 2^{-k} loglogKernel(· - r_k)`。由 `exists_loglogSeries`，
`u ∈ W^{1,2}(U)` 且对每个 `k`，`u` 在 `r_k` 附近 a.e. 大于任意给定常数；
于是与 `S06n` 相同的连续性/有界性论证给出矛盾。 -/
theorem exists_memWkp_not_ae_differentiable_two :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      MemWkp (ENNReal.ofReal 2) 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) u ∧
        ¬ ∃ u' : EuclideanSpace ℝ (Fin 2) → ℝ,
          u' =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] u ∧
            ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)),
              DifferentiableAtReal u' x := by
  classical
  set U : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 with hUdef
  -- ── Step 1：`U` 中的可数稠密序列 `r`
  haveI : Nonempty ↥U := ⟨⟨0, by rw [hUdef]; exact mem_ball_self one_pos⟩⟩
  let s : ℕ → ↥U := TopologicalSpace.denseSeq ↥U
  have hsdense : DenseRange s := TopologicalSpace.denseRange_denseSeq ↥U
  let r : ℕ → EuclideanSpace ℝ (Fin 2) := fun k => (s k : EuclideanSpace ℝ (Fin 2))
  have hr : ∀ k, r k ∈ U := fun k => (s k).2
  have hdense : ∀ x ∈ U, x ∈ closure (Set.range r) := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx' : (⟨x, hx⟩ : ↥U) ∈ closure (Set.range s) := hsdense ⟨x, hx⟩
    rw [Metric.mem_closure_iff] at hx'
    obtain ⟨y, ⟨k, rfl⟩, hxy⟩ := hx' ε hε
    exact ⟨r k, ⟨k, rfl⟩, by simpa [r, Subtype.dist_eq] using hxy⟩
  have hUo : IsOpen U := by rw [hUdef]; exact Metric.isOpen_ball
  have hUmeas : MeasurableSet U := hUo.measurableSet
  have hUsub : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rw [hUdef]
  -- ── Step 2：临界核级数
  obtain ⟨u, hmem, hlow⟩ := exists_loglogSeries (U := U) (r := r) hUo hUmeas hUsub hr
  refine ⟨u, hmem, ?_⟩
  -- ── Step 3：设存在 a.e. 可微的等价形 `u'`，导出矛盾
  rintro ⟨u', hu'ae, hu'diff⟩
  -- ── Step 3a：存在 `u'` 的连续点 `x₀ ∈ U`（可微 ⟹ 连续）
  have hUpos : 0 < volume U := by
    rw [hUdef]
    exact Metric.isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩
  have hex : ∃ x ∈ U, DifferentiableAtReal u' x := by
    by_contra hcon
    push Not at hcon
    have hzero : volume.restrict U {x : EuclideanSpace ℝ (Fin 2) | ¬ DifferentiableAtReal u' x}
        = 0 := MeasureTheory.ae_iff.mp hu'diff
    have hsub : U ⊆ {x : EuclideanSpace ℝ (Fin 2) | ¬ DifferentiableAtReal u' x} :=
      fun x hx => hcon x hx
    have hle : volume.restrict U U
        ≤ volume.restrict U {x : EuclideanSpace ℝ (Fin 2) | ¬ DifferentiableAtReal u' x} :=
      MeasureTheory.measure_mono hsub
    rw [hzero, Measure.restrict_apply hUmeas, Set.inter_self] at hle
    exact absurd hle (not_le.mpr hUpos)
  obtain ⟨x₀, hx₀U, hx₀diff⟩ := hex
  have hx₀cont : ContinuousAt u' x₀ := hx₀diff.continuousAt
  -- ── Step 3b：`u'` 在某个球 `B(x₀,ρ)` 上连续且 `B(x₀,ρ) ⊆ U`
  obtain ⟨ρ, hρpos, hρU⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀U
  obtain ⟨σ, hσpos, hσbd⟩ := Metric.continuousAt_iff.mp hx₀cont 1 one_pos
  -- ── Step 3c：`u ≤ M := |u' x₀| + 1` a.e. 于 `B(x₀, min ρ σ)`
  set M : ℝ := |u' x₀| + 1 with hMdef
  have hMpos : 0 < M := by rw [hMdef]; positivity
  have hτpos : 0 < min ρ σ := lt_min hρpos hσpos
  have hτU : Metric.ball x₀ (min ρ σ) ⊆ U :=
    (Metric.ball_subset_ball (min_le_left ρ σ)).trans hρU
  have hbdd : ∀ y ∈ Metric.ball x₀ (min ρ σ), |u' y| ≤ M := by
    intro y hy
    have hdist : (dist y x₀ : ℝ) < min ρ σ := hy
    have h1 : dist (u' y) (u' x₀) < 1 := hσbd (lt_of_lt_of_le hdist (min_le_right ρ σ))
    have h2 : |u' y| ≤ |u' y - u' x₀| + |u' x₀| := by
      calc |u' y| = |(u' y - u' x₀) + u' x₀| := by rw [sub_add_cancel]
        _ ≤ |u' y - u' x₀| + |u' x₀| := abs_add_le _ _
    rw [Real.dist_eq] at h1
    rw [hMdef]
    linarith
  have hle_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (min ρ σ))), u x ≤ M := by
    have haeU : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ∈ U → u' x = u x := by
      rw [← MeasureTheory.ae_restrict_iff' hUmeas]
      exact hu'ae
    rw [MeasureTheory.ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [haeU] with x hxU hxball
    rw [← hxU (hτU hxball)]
    exact le_trans (le_abs_self (u' x)) (hbdd x hxball)
  -- ── Step 4：矛盾——某个子球上 `u > M` a.e.
  -- 取 `k` 使 `r k` 落在 `B(x₀, min ρ σ / 2)` 内
  have hx₀cl : x₀ ∈ closure (Set.range r) := hdense x₀ hx₀U
  rw [Metric.mem_closure_iff] at hx₀cl
  obtain ⟨y₀, ⟨k, rfl⟩, hdist_k⟩ := hx₀cl ((min ρ σ) / 2) (by linarith)
  -- 增长半径：`‖y‖ < ρ'` 时 `(M + 2c)·2^k < loglogKernel y`
  obtain ⟨ρ', hρ'pos, hρ'growth⟩ := loglogKernel_growth ((M + 2 * loglogC) * 2 ^ k)
  set σ' : ℝ := min ((min ρ σ) / 2) ρ' with hσ'def
  have hσ'pos : 0 < σ' := lt_min (by linarith) hρ'pos
  have hσ'le : σ' ≤ (min ρ σ) / 2 := min_le_left _ _
  have hσ'ρ' : σ' ≤ ρ' := min_le_right _ _
  -- `B(r k, σ') ⊆ B(x₀, min ρ σ)`
  have hsub_ball : Metric.ball (r k) σ' ⊆ Metric.ball x₀ (min ρ σ) := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    have h1 : dist z (r k) < (min ρ σ) / 2 := lt_of_lt_of_le hz hσ'le
    calc dist z x₀ ≤ dist z (r k) + dist (r k) x₀ := dist_triangle _ _ _
      _ < (min ρ σ) / 2 + (min ρ σ) / 2 := by
        rw [dist_comm] at hdist_k
        exact add_lt_add h1 hdist_k
      _ = min ρ σ := by ring
  -- 在子球上 `u > M` a.e.
  have hgt_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball (r k) σ')), M < u x := by
    have hae_ne : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ≠ r k := by
      rw [MeasureTheory.ae_iff]
      simp
    have hlow' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
        x ∈ U → (1 / 2 : ℝ) ^ k * loglogKernelAt r k x - 2 * loglogC ≤ u x := by
      rw [← MeasureTheory.ae_restrict_iff' hUmeas]
      exact hlow k
    rw [MeasureTheory.ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [hae_ne, hlow'] with x hxne hxU hxball
    have hdist : ‖x - r k‖ < σ' := by
      rw [← dist_eq_norm]
      exact hxball
    have hpos : 0 < ‖x - r k‖ := by
      rw [norm_pos_iff]
      exact sub_ne_zero.mpr hxne
    have hgrowth := hρ'growth (x - r k) hpos (lt_of_lt_of_le hdist hσ'ρ')
    -- 乘 `2^{-k}`：`M + 2c < 2^{-k} loglogKernel(x - r k)`
    have hk : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have h3 := mul_lt_mul_of_pos_right hgrowth hk
    have hpow : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    have h5 : loglogKernel (x - r k) * (1 / 2 : ℝ) ^ k
        = (1 / 2 : ℝ) ^ k * loglogKernelAt r k x := by
      rw [mul_comm]
      rfl
    have h4 : M + 2 * loglogC < (1 / 2 : ℝ) ^ k * loglogKernelAt r k x := by
      rw [mul_assoc, hpow, mul_one] at h3
      rwa [h5] at h3
    have hxU' : (1 / 2 : ℝ) ^ k * loglogKernelAt r k x - 2 * loglogC ≤ u x :=
      hxU (hτU (hsub_ball hxball))
    linarith
  -- ── Step 5：两个 a.e. 断言矛盾
  have hle_ae' : ∀ᵐ x ∂(volume.restrict (Metric.ball (r k) σ')), u x ≤ M :=
    hle_ae.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hsub_ball le_rfl))
  have hfalse : ∀ᵐ x ∂(volume.restrict (Metric.ball (r k) σ')), False := by
    filter_upwards [hle_ae', hgt_ae] with x h1 h2
    linarith
  have hzero : volume (Metric.ball (r k) σ') = 0 := by
    have h0 : volume.restrict (Metric.ball (r k) σ') Set.univ = 0 := by
      rw [MeasureTheory.ae_iff] at hfalse
      simpa using hfalse
    rwa [Measure.restrict_apply_univ] at h0
  have hpos : 0 < volume (Metric.ball (r k) σ') :=
    Metric.isOpen_ball.measure_pos volume ⟨r k, mem_ball_self hσ'pos⟩
  exact absurd hzero (ne_of_gt hpos)

end Series

end Translated

end

end LeanProject.PDE
