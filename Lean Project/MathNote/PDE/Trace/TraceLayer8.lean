import MathNote.PDE.Trace.TraceLayer7

/-!
# `traceOperatorCore_kernel` 的 `⇐` 方向：三项 `ENNReal` 估计

本文件把 `v_m = ζ_m a_m` 与 `u` 的差按 `TraceKernel.lean` 中的分解写成三项
（`α = []` 时两项），并对每一项给出 `∫⁻ ofReal|·|^q` 形式的定量控制。

## 记号

`q := p.toReal`、`ζ_δ := traceCutoff U δ hδ`、`a_m := (traceApproxData G hu).1 m`、
`g_α := (traceApproxData G hu).2 α`。

## 分解

* 零阶：`ζ a - g₀ = (a - g₀) - (1 - ζ) a`；
* 一阶：`∂ᵢ(ζ a) - g_i = ζ (∂ᵢa - g_i) + (ζ - 1) g_i + (∂ᵢζ) a`。

三项分别由「`L^p` 逼近」（第一项）、「固定函数 + 收缩层」（第二项）、
「加强层估计 ÷ `δ^p`」（第三项）控制。

## 本文件内容

1. `trace_layer_lintegral_approx_tendsto_zero`：**两项分解**——`w_k → w` 于 `L^q(U)` 且
   `η_k → 0` 时，`∫_{U ∩ {d<η_k}} |w_k|^q → 0`；
2. `trace_lintegral_cutoff_mul_le`：`|ζ| ≤ 1`；
3. `trace_lintegral_cutoff_sub_one_mul_le`：`(ζ-1)` 在 `{d ≥ 3δ}` 上为零；
4. `trace_lintegral_cutoff_deriv_mul_le`：`|∂ᵢζ| ≤ L_τ/δ` 且 `∂ᵢζ` 在 `{d ≥ 3δ}` 上为零；
5. `trace_rpow_one_sub_mul_rpow_le`：`δ^{1-q} ε^q ≤ δ`（`0 ≤ ε ≤ δ`、`q ≥ 0`）；
6. `traceJetDensity_le_add`：jet 和的两项分解。

**书写约定**：本文件中所有 `∫⁻` 都写在 `∫⁻ x in U, …`（即 `volume.restrict U`）形式下，
并且凡是与别的项相加，都写成 `(∫⁻ x in s, f x) + (∫⁻ x in s, g x)`，
**给积分体显式加括号**，否则 `∫⁻ x in s, f + g` 会被解析成 `∫⁻ x in s, (f + g)`。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal NNReal Pointwise BigOperators

namespace LeanProject.PDE

variable {m : ℕ}

/-! ## 一、两项分解：边界层上的近似收敛 -/

set_option maxHeartbeats 1000000 in
/-- **边界层上的近似收敛（两项分解）**。

设 `1 ≤ p < ∞`，`U` 有界开、`Uᶜ` 非空，`w_k → w` 于 `L^q(U)`（`q = p.toReal`，以
`∫⁻ ofReal|·|^q` 形式陈述），`∫⁻ ofReal|w|^q < ⊤`，`η_k → 0`、`η_k > 0`。则
`∫_{U ∩ {d < η_k}} ofReal|w_k|^q → 0`。

证明：`w_k = (w_k - w) + w`，逐点用 `trace_ofReal_abs_add_rpow_le` 得
`∫_{层}|w_k|^q ≤ 2^{q-1}(∫_U |w_k - w|^q + ∫_{层}|w|^q)`；
第一项由 `L^q` 收敛趋于零，第二项是**固定函数**在收缩层上的积分
（`trace_lintegral_layer_shrink_tendsto_zero`），也趋于零。 -/
theorem trace_layer_lintegral_approx_tendsto_zero {U : Set (traceRn (m + 1))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Uᶜ.Nonempty)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {w : ℕ → traceRn (m + 1) → ℝ} {wlim : traceRn (m + 1) → ℝ}
    (hwk : ∀ k, AEStronglyMeasurable (w k) (volume.restrict U))
    (hwlim : AEStronglyMeasurable wlim (volume.restrict U))
    (hconv : Tendsto (fun k => ∫⁻ x in U,
      ENNReal.ofReal |w k x - wlim x| ^ p.toReal) atTop (nhds 0))
    (hfinw : (∫⁻ x in U, ENNReal.ofReal |wlim x| ^ p.toReal) ≠ ⊤)
    {η : ℕ → ℝ} (hη0 : ∀ n, 0 < η n) (hη : Tendsto η atTop (nhds 0)) :
    Tendsto (fun k => ∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
      ENNReal.ofReal |w k x| ^ p.toReal) atTop (nhds 0) := by
  classical
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hshrink := trace_lintegral_layer_shrink_tendsto_zero hU hUb hUc hfinw hη0 hη
  have hle : ∀ k, (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
        ENNReal.ofReal |w k x| ^ p.toReal)
      ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          ((∫⁻ x in U, ENNReal.ofReal |w k x - wlim x| ^ p.toReal)
            + (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
                ENNReal.ofReal |wlim x| ^ p.toReal)) := by
    intro k
    have hsU : U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k} ⊆ U :=
      Set.inter_subset_left
    have hmeasA : AEMeasurable (fun x : traceRn (m + 1) =>
        ENNReal.ofReal |w k x - wlim x| ^ p.toReal)
        (volume.restrict (U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k})) :=
      ((by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal |t| ^ p.toReal).comp_aemeasurable
        ((hwk k).aemeasurable.sub hwlim.aemeasurable)).mono_measure
        (Measure.restrict_mono_set volume hsU)
    calc (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
          ENNReal.ofReal |w k x| ^ p.toReal)
        = (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
            ENNReal.ofReal |((w k x - wlim x) + wlim x)| ^ p.toReal) := by
          refine lintegral_congr fun x => ?_
          rw [sub_add_cancel]
      _ ≤ (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
            ENNReal.ofReal (2 ^ (p.toReal - 1)) *
              (ENNReal.ofReal |w k x - wlim x| ^ p.toReal
                + ENNReal.ofReal |wlim x| ^ p.toReal)) :=
          lintegral_mono fun x => trace_ofReal_abs_add_rpow_le hq1 _ _
      _ = ENNReal.ofReal (2 ^ (p.toReal - 1)) *
            (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
              (ENNReal.ofReal |w k x - wlim x| ^ p.toReal
                + ENNReal.ofReal |wlim x| ^ p.toReal)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (2 ^ (p.toReal - 1)) *
            ((∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
                ENNReal.ofReal |w k x - wlim x| ^ p.toReal)
              + (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
                ENNReal.ofReal |wlim x| ^ p.toReal)) := by
          rw [lintegral_add_left' hmeasA]
      _ ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
            ((∫⁻ x in U, ENNReal.ofReal |w k x - wlim x| ^ p.toReal)
              + (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
                  ENNReal.ofReal |wlim x| ^ p.toReal)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) bot_le
          exact lintegral_mono_set hsU
  have hsum : Tendsto (fun k => ENNReal.ofReal (2 ^ (p.toReal - 1)) *
        ((∫⁻ x in U, ENNReal.ofReal |w k x - wlim x| ^ p.toReal)
          + (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
              ENNReal.ofReal |wlim x| ^ p.toReal))) atTop (nhds 0) := by
    have h0 : Tendsto (fun k => ((∫⁻ x in U,
          ENNReal.ofReal |w k x - wlim x| ^ p.toReal)
          + (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
              ENNReal.ofReal |wlim x| ^ p.toReal))) atTop (nhds (0 + 0)) :=
      hconv.add hshrink
    have h1 := trace_tendsto_const_mul_zero
      (C := ENNReal.ofReal (2 ^ (p.toReal - 1))) ENNReal.ofReal_ne_top
      (by simpa using h0)
    simpa using h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun k => bot_le) (Eventually.of_forall hle)

/-! ## 二、`ζ` 的三个逐点估计 -/

/-- **`|ζ| ≤ 1`**：`∫_U |ζ y|^q ≤ ∫_U |y|^q`。 -/
theorem trace_lintegral_cutoff_mul_le {U : Set (traceRn (m + 1))} {p : ℝ≥0∞}
    {δ : ℝ} (hδ : 0 < δ) {y : traceRn (m + 1) → ℝ} :
    (∫⁻ x in U, ENNReal.ofReal |traceCutoff U δ hδ x * y x| ^ p.toReal)
      ≤ (∫⁻ x in U, ENNReal.ofReal |y x| ^ p.toReal) := by
  refine lintegral_mono fun x => ?_
  have h1 : |traceCutoff U δ hδ x * y x| ≤ |y x| := by
    rw [abs_mul]
    calc |traceCutoff U δ hδ x| * |y x| ≤ 1 * |y x| :=
          mul_le_mul_of_nonneg_right (traceCutoff_abs_le_one hδ x) (abs_nonneg _)
      _ = |y x| := one_mul _
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) ENNReal.toReal_nonneg

/-- **`(ζ - 1)` 在 `{d ≥ 3δ}` 上为零**：`∫_U |(ζ-1) y|^q ≤ ∫_{U ∩ {d<3δ}} |y|^q`。 -/
theorem trace_lintegral_cutoff_sub_one_mul_le {U : Set (traceRn (m + 1))} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) (hU : IsOpen U)
    {y : traceRn (m + 1) → ℝ} :
    (∫⁻ x in U, ENNReal.ofReal |(traceCutoff U δ hδ x - 1) * y x| ^ p.toReal)
      ≤ (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < 3 * δ},
          ENNReal.ofReal |y x| ^ p.toReal) := by
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  refine trace_lintegral_le_of_zero_outside hU.measurableSet
    (measurableSet_lt (traceBndDist_continuous U).measurable measurable_const) ?_ ?_
  · intro x _ hx
    have hx' : 3 * δ ≤ traceBndDist U x := le_of_not_gt hx
    rw [traceCutoff_sub_one_eq_zero hδ hx']
    simp only [zero_mul, abs_zero, ENNReal.ofReal_zero]
    exact ENNReal.zero_rpow_of_pos hq0
  · intro x _
    have h1 : |(traceCutoff U δ hδ x - 1) * y x| ≤ |y x| := by
      rw [abs_mul]
      calc |traceCutoff U δ hδ x - 1| * |y x| ≤ 1 * |y x| :=
            mul_le_mul_of_nonneg_right (traceCutoff_abs_sub_one_le hδ x) (abs_nonneg _)
        _ = |y x| := one_mul _
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) ENNReal.toReal_nonneg

/-- **`|∂ᵢζ| ≤ L_τ/δ` 且 `∂ᵢζ` 在 `{d ≥ 3δ}` 上为零**。 -/
theorem trace_lintegral_cutoff_deriv_mul_le {U : Set (traceRn (m + 1))} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ) {Lτ : ℝ≥0}
    (hLτ : LipschitzWith Lτ Real.smoothTransition) (i : Fin (m + 1))
    {y : traceRn (m + 1) → ℝ} :
    (∫⁻ x in U, ENNReal.ofReal |iterDeriv (traceCutoff U δ hδ) [i] x * y x| ^ p.toReal)
      ≤ ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) *
          (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < 3 * δ},
            ENNReal.ofReal |y x| ^ p.toReal) := by
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hL0 : (0 : ℝ) ≤ (Lτ : ℝ) / δ := by positivity
  have hbound : ∀ x : traceRn (m + 1),
      |iterDeriv (traceCutoff U δ hδ) [i] x| ≤ (Lτ : ℝ) / δ := by
    intro x
    simp only [iterDeriv_cons, iterDeriv_nil]
    calc |(fderiv ℝ (traceCutoff U δ hδ) x) (EuclideanSpace.single i 1)|
        ≤ ‖fderiv ℝ (traceCutoff U δ hδ) x‖ * ‖EuclideanSpace.single i 1‖ :=
          (fderiv ℝ (traceCutoff U δ hδ) x).le_opNorm _
      _ = ‖fderiv ℝ (traceCutoff U δ hδ) x‖ := by simp
      _ ≤ (Lτ : ℝ) / δ := traceCutoff_norm_fderiv_le hδ hLτ x
  have hstep : (∫⁻ x in U,
        ENNReal.ofReal |iterDeriv (traceCutoff U δ hδ) [i] x * y x| ^ p.toReal)
      ≤ (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < 3 * δ},
          (ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) *
            ENNReal.ofReal |y x| ^ p.toReal)) := by
    refine trace_lintegral_le_of_zero_outside hU.measurableSet
      (measurableSet_lt (traceBndDist_continuous U).measurable measurable_const) ?_ ?_
    · intro x _ hx
      have hx' : 3 * δ ≤ traceBndDist U x := le_of_not_gt hx
      have hz : iterDeriv (traceCutoff U δ hδ) [i] x = 0 := by
        simp only [iterDeriv_cons, iterDeriv_nil]
        rw [traceCutoff_fderiv_eq_zero_of_three_le hδ hx']
        simp
      rw [hz]
      simp only [zero_mul, abs_zero, ENNReal.ofReal_zero]
      exact ENNReal.zero_rpow_of_pos hq0
    · intro x _
      have h2 : |iterDeriv (traceCutoff U δ hδ) [i] x * y x| ≤ ((Lτ : ℝ) / δ) * |y x| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _)
      have h3 : ENNReal.ofReal |iterDeriv (traceCutoff U δ hδ) [i] x * y x| ^ p.toReal
          ≤ ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) *
              ENNReal.ofReal |y x| ^ p.toReal := by
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hL0 _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |iterDeriv (traceCutoff U δ hδ) [i] x * y x| ^ p.toReal
            ≤ (((Lτ : ℝ) / δ) * |y x|) ^ p.toReal :=
              Real.rpow_le_rpow (abs_nonneg _) h2 hq0.le
          _ = ((Lτ : ℝ) / δ) ^ p.toReal * |y x| ^ p.toReal :=
              Real.mul_rpow hL0 (abs_nonneg _)
      exact h3
  calc (∫⁻ x in U,
        ENNReal.ofReal |iterDeriv (traceCutoff U δ hδ) [i] x * y x| ^ p.toReal)
      ≤ (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < 3 * δ},
          (ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) *
            ENNReal.ofReal |y x| ^ p.toReal)) := hstep
    _ = ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) *
          (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < 3 * δ},
            ENNReal.ofReal |y x| ^ p.toReal) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-! ## 三、`δ^{1-q} ε^q ≤ δ` -/

/-- **`δ^{1-q} ε^q ≤ δ`**（`0 < δ`、`0 ≤ ε ≤ δ`、`0 ≤ q`）。 -/
theorem trace_rpow_one_sub_mul_rpow_le {q δ ε : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hε0 : 0 ≤ ε)
    (hεδ : ε ≤ δ) : δ ^ (1 - q) * ε ^ q ≤ δ := by
  have h1 : ε ^ q ≤ δ ^ q := Real.rpow_le_rpow hε0 hεδ hq
  have h2 : δ ^ (1 - q) * δ ^ q = δ := by
    rw [← Real.rpow_add hδ]
    norm_num
  calc δ ^ (1 - q) * ε ^ q ≤ δ ^ (1 - q) * δ ^ q :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hδ.le _)
    _ = δ := h2

/-! ## 四、jet 和的两项分解 -/

/-- **jet 和的两项分解**：`Σ_j |∂_j w|^q ≤ 2^{q-1}(Σ_j |∂_j w - v_j|^q + Σ_j |v_j|^q)`。 -/
theorem traceJetDensity_le_add {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {w : traceRn (m + 1) → ℝ} {v : Fin (m + 1) → traceRn (m + 1) → ℝ}
    (x : traceRn (m + 1)) :
    traceJetDensity p w x ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
      ((∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv w [j] x - v j x| ^ p.toReal)
        + (∑ j : Fin (m + 1), ENNReal.ofReal |v j x| ^ p.toReal)) := by
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hpt : ∀ j : Fin (m + 1), ENNReal.ofReal (|iterDeriv w [j] x| ^ p.toReal)
      ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          (ENNReal.ofReal |iterDeriv w [j] x - v j x| ^ p.toReal
            + ENNReal.ofReal |v j x| ^ p.toReal) := by
    intro j
    have h := trace_ofReal_abs_add_rpow_le hq1 (iterDeriv w [j] x - v j x) (v j x)
    have hsub : (iterDeriv w [j] x - v j x) + v j x = iterDeriv w [j] x := by ring
    rw [hsub] at h
    rwa [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
  have h1 : traceJetDensity p w x = ∑ j : Fin (m + 1),
      ENNReal.ofReal (|iterDeriv w [j] x| ^ p.toReal) := rfl
  rw [h1]
  calc (∑ j : Fin (m + 1), ENNReal.ofReal (|iterDeriv w [j] x| ^ p.toReal))
      ≤ ∑ j : Fin (m + 1), ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          (ENNReal.ofReal |iterDeriv w [j] x - v j x| ^ p.toReal
            + ENNReal.ofReal |v j x| ^ p.toReal) := Finset.sum_le_sum fun j _ => hpt j
    _ = ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          ∑ j : Fin (m + 1), (ENNReal.ofReal |iterDeriv w [j] x - v j x| ^ p.toReal
            + ENNReal.ofReal |v j x| ^ p.toReal) := by
        rw [Finset.mul_sum]
    _ = ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          ((∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv w [j] x - v j x| ^ p.toReal)
            + (∑ j : Fin (m + 1), ENNReal.ofReal |v j x| ^ p.toReal)) := by
        rw [Finset.sum_add_distrib]

end LeanProject.PDE
