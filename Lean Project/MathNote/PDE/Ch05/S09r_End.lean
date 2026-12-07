import MathNote.PDE.Ch05.S09q_Assemble

/-!
# 第 5 章 §9 定理 4：第 5 步的部分工具（由 `S09s`、`S09t` 接手）

对应 LaTeX：`contents/Chapter-05/section-09.tex`
（`theorem:ch05-更好空间映射`，`Step 2` L358–370、`Step 3` L372–376）。

## 一、已交付（本文件）

* 平台截断 `χ_δ`（`cutoff`）及其全部性质：`ContDiff`、在 `[2δ, T-2δ]` 上为 `1`、
  在 `(δ, T-δ)` 外为 `0`、导数支在 `(δ,2δ) ∪ (T-2δ,T-δ)` 内、导数界 `4·stK/δ`；
* 收缩带上的 `L¹` 估计：`tendsto_integral_strip_left`、
  `tendsto_integral_strip_right`；
* 磨光曲线的 `L²` 归属：`norm_ospTimeMollify_le`、`memLp_umoll`、`memLp_umollD`。

这些正是第 42 条「截断 `ψ_δ → 1`、边界项靠 `φ(0)=φ(T)=0` 与
`∫_{(δ,2δ)∪(T-2δ,T-δ)}|Φ₀| → 0` 控制」所需的部件。

## 二、当时未交付、由后续文件接手的部分

第 5 步的落点 `energyIdentity_H1`（`HasWeakDerivTime T Φ₀ G₀` 与
`S09m.osp_w1pTime_calculus`（`p = 1`）的合成）与第 6 步的 `h1_estimate_H1`、
`theorem4_ii`（消去 `hB`）后由 `S09s_II.lean`、`S09t_IIfin.lean` 完成。缺口按依赖顺序：

1. **`ε → 0` 的极限**：`∫ φ' Φ_ε → ∫ φ' Φ₀` 与 `∫ φ G_ε → ∫ φ G₀`
   （后者只在紧子区间 `(δ, T-δ)` 上成立，见 `S09q.umollD_tendsto_eLpNorm`）
   当时尚未拼装。可用的部件已在 `S09q`：`tendsto_integral_inner_of_eLpNorm`、
   `tendsto_eLpNorm_smul_of_bound`、`memLp_smul_of_bound`、
   `integrable_inner_of_memLp`；本文件另补了 `MemLp` 归属。
   注意：因子 `W (i::α)` 的 `MemLp` 需对**所有** `ε`（含 `ε ≤ 0`）成立，
   故 `S09q.memLp_umoll` 的 `0 < ε` 前提需绕开（用 `if 0 < ε then … else 0`
   延拓族，或补 `ε ≤ 0` 时磨光核的界）。
2. **截断论证**：对一般检验函数 `φ`（其 `Function.support φ ⊆ (0,T)` 但
   `tsupport φ` 可能触到端点，例如 `φ t = t·χ(t)`）用 `φ·χ_δ` 令 `δ → 0`。
   需要：`deriv (φ·χ_δ) = deriv φ·χ_δ + φ·deriv χ_δ` 的乘积法则、
   `∫ deriv φ·χ_δ·Φ₀ → ∫ deriv φ·Φ₀`（控制收敛）、
   `∫ φ·deriv χ_δ·Φ₀ → 0`（用 `|φ| ≤ C·dist(·,{0,T})` 与收缩带估计）。
3. **第 6 步**：逐层 `α` 用 `S09m.h1_estimate_of_energyIdentities` 得
   `‖W γ t‖` 的极大值估计（注意 `W` 需索引到长度 `m+2`，因为层 `α` 的能量
   恒等式含 `D_i²D^α`，`|α| ≤ m`），再代入 `S09o.theorem4_ii_reduction`。未开始。

因此 `S09o` 的 `hB` 接口仍在，定理 4 的 (ii) **仍未证成**。
-/


set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

local notation "Vol" => (volume : Measure (EuclideanSpace ℝ (Fin n)))
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "L2v" => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## 1. 平台截断函数 `χ_δ` 与两个初等估计 -/

section CutoffUtility

/-- `st` 在 `(-∞, 0)` 上恒为 `0`，故其导数为 `0`。 -/
theorem deriv_smoothTransition_eq_zero_of_neg {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have heq : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hx)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (Set.mem_Iio.mp hy).le
  rw [heq.deriv_eq]
  simp

/-- `st` 在 `(1, ∞)` 上恒为 `1`，故其导数为 `0`。 -/
theorem deriv_smoothTransition_eq_zero_of_one_lt {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have heq : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)] with y hy
    exact Real.smoothTransition.one_of_one_le (Set.mem_Ioi.mp hy).le
  rw [heq.deriv_eq]
  simp

/-- `st` 在 `(-∞, 0]` 上恒为 `0`，故其导数在那里为 `0`。 -/
theorem deriv_smoothTransition_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    deriv Real.smoothTransition x = 0 := by
  rcases lt_or_eq_of_le hx with h | h
  · exact deriv_smoothTransition_eq_zero_of_neg h
  · subst h
    have hcont : Continuous (deriv Real.smoothTransition) :=
      Real.smoothTransition.contDiff.continuous_deriv (n := ↑(⊤ : ℕ∞)) (by simp)
    have hleft : Tendsto (fun y : ℝ => deriv Real.smoothTransition y) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y ∈ Set.Iio (0 : ℝ))
      exact (deriv_smoothTransition_eq_zero_of_neg (Set.mem_Iio.mp hy)).symm
    exact tendsto_nhds_unique (hcont.continuousAt.mono_left nhdsWithin_le_nhds) hleft

/-- **`smoothTransition` 的导数有界**。 -/
theorem exists_bound_deriv_smoothTransition :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ K := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    Real.smoothTransition.contDiff.continuous_deriv (n := ↑(⊤ : ℕ∞)) (by simp)
  have hsupp : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hcon
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hcon
    rcases hcon with h | h
    · exact hx (deriv_smoothTransition_eq_zero_of_nonpos h.le)
    · exact hx (deriv_smoothTransition_eq_zero_of_one_lt h)
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hc
  exact ⟨C, le_trans (abs_nonneg _) (hC 0), fun x => by simpa [Real.norm_eq_abs] using hC x⟩

/-- **平台截断函数** `χ_δ`。 -/
noncomputable def cutoff (T δ : ℝ) : ℝ → ℝ :=
  fun t => Real.smoothTransition ((t - δ) / δ) * Real.smoothTransition (((T - t) - δ) / δ)

theorem cutoff_contDiff (T δ : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (cutoff T δ) := by
  unfold cutoff
  refine ContDiff.mul ?_ ?_
  · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)
  · exact Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub contDiff_id).sub contDiff_const).div_const δ)

theorem cutoff_nonneg (T δ : ℝ) (t : ℝ) : 0 ≤ cutoff T δ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem cutoff_le_one (T δ : ℝ) (t : ℝ) : cutoff T δ t ≤ 1 := by
  unfold cutoff
  calc Real.smoothTransition ((t - δ) / δ) * Real.smoothTransition (((T - t) - δ) / δ)
      ≤ 1 * 1 := by
        refine mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := mul_one 1

theorem cutoff_eq_one {T δ : ℝ} (hδ : 0 < δ) {t : ℝ} (h1 : 2 * δ ≤ t) (h2 : t ≤ T - 2 * δ) :
    cutoff T δ t = 1 := by
  unfold cutoff
  have hA : 1 ≤ (t - δ) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hB : 1 ≤ ((T - t) - δ) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [Real.smoothTransition.one_of_one_le hA, Real.smoothTransition.one_of_one_le hB, mul_one]

theorem cutoff_eq_zero_of_le {T δ : ℝ} (hδ : 0 < δ) {t : ℝ} (h : t ≤ δ) : cutoff T δ t = 0 := by
  unfold cutoff
  have hA : (t - δ) / δ ≤ 0 := by rw [div_le_iff₀ hδ]; linarith
  have hzero : Real.smoothTransition ((t - δ) / δ) = 0 :=
    Real.smoothTransition.zero_of_nonpos hA
  rw [hzero, zero_mul]

theorem cutoff_eq_zero_of_le' {T δ : ℝ} (hδ : 0 < δ) {t : ℝ} (h : T - δ ≤ t) :
    cutoff T δ t = 0 := by
  unfold cutoff
  have hB : ((T - t) - δ) / δ ≤ 0 := by rw [div_le_iff₀ hδ]; linarith
  have hzero : Real.smoothTransition (((T - t) - δ) / δ) = 0 :=
    Real.smoothTransition.zero_of_nonpos hB
  rw [hzero, mul_zero]

theorem support_cutoff_subset {T δ : ℝ} (hδ : 0 < δ) :
    ∀ t : ℝ, cutoff T δ t ≠ 0 → t ∈ Set.Ioo δ (T - δ) := by
  intro t ht
  constructor
  · by_contra hcon
    exact ht (cutoff_eq_zero_of_le hδ (not_lt.mp hcon))
  · by_contra hcon
    exact ht (cutoff_eq_zero_of_le' hδ (not_lt.mp hcon))

/-- `χ_δ` 的显式导数公式（乘积法则）。 -/
theorem deriv_cutoff_eq (T δ t : ℝ) :
    deriv (cutoff T δ) t
      = deriv Real.smoothTransition ((t - δ) / δ) * (1 / δ)
          * Real.smoothTransition (((T - t) - δ) / δ)
        + Real.smoothTransition ((t - δ) / δ)
          * (deriv Real.smoothTransition (((T - t) - δ) / δ) * (-1 / δ)) := by
  have hdA : HasDerivAt (fun y : ℝ => Real.smoothTransition ((y - δ) / δ))
      (deriv Real.smoothTransition ((t - δ) / δ) * (1 / δ)) t := by
    have h1 : HasDerivAt (fun y : ℝ => (y - δ) / δ) (1 / δ) t := by
      have h := ((hasDerivAt_id t).sub_const δ).div_const δ
      simpa using h
    exact ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      ((t - δ) / δ)).hasDerivAt.comp t h1
  have hdB : HasDerivAt (fun y : ℝ => Real.smoothTransition (((T - y) - δ) / δ))
      (deriv Real.smoothTransition (((T - t) - δ) / δ) * (-1 / δ)) t := by
    have h1 : HasDerivAt (fun y : ℝ => ((T - y) - δ) / δ) (-1 / δ) t := by
      have h2 : HasDerivAt (fun y : ℝ => (T - y) - δ) (-1) t := by
        simpa using ((hasDerivAt_id t).const_sub T).sub_const δ
      have h := h2.div_const δ
      simpa [div_eq_mul_inv] using h
    exact ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      (((T - t) - δ) / δ)).hasDerivAt.comp t h1
  have h := hdA.mul hdB
  rw [show cutoff T δ = ((fun y : ℝ => Real.smoothTransition ((y - δ) / δ))
      * fun y : ℝ => Real.smoothTransition (((T - y) - δ) / δ)) from rfl]
  exact h.deriv

/-- **截断函数的导数支在 `(δ, T-δ)` 内**。 -/
theorem deriv_cutoff_eq_zero {T δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (h : t ∉ Set.Ioo δ (T - δ)) : deriv (cutoff T δ) t = 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h
  rw [deriv_cutoff_eq]
  have hAev : t ≤ δ → Real.smoothTransition ((t - δ) / δ) = 0 := by
    intro hy
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [div_le_iff₀ hδ]; linarith
  have hAderiv : t ≤ δ → deriv Real.smoothTransition ((t - δ) / δ) = 0 := by
    intro hy
    refine deriv_smoothTransition_eq_zero_of_nonpos ?_
    rw [div_le_iff₀ hδ]; linarith
  have hBev : T - δ ≤ t → Real.smoothTransition (((T - t) - δ) / δ) = 0 := by
    intro hy
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [div_le_iff₀ hδ]; linarith
  have hBderiv : T - δ ≤ t → deriv Real.smoothTransition (((T - t) - δ) / δ) = 0 := by
    intro hy
    refine deriv_smoothTransition_eq_zero_of_nonpos ?_
    rw [div_le_iff₀ hδ]; linarith
  rcases h with h | h
  · rw [hAderiv h, hAev h]
    simp
  · rw [hBev h, hBderiv h]
    simp

/-- **截断函数导数的界** `|χ_δ'| ≤ 4K/δ`。 -/
theorem abs_deriv_cutoff_le {T δ K : ℝ} (hδ : 0 < δ)
    (hK : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ K) (t : ℝ) :
    |deriv (cutoff T δ) t| ≤ 4 * (K / δ) := by
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  have hpos : (0 : ℝ) < 1 / δ := by positivity
  rw [deriv_cutoff_eq]
  have hst1 : |Real.smoothTransition ((t - δ) / δ)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hst2 : |Real.smoothTransition (((T - t) - δ) / δ)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hd1 : |deriv Real.smoothTransition ((t - δ) / δ) * (1 / δ)| ≤ K * (1 / δ) := by
    rw [abs_mul, abs_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_right (hK _) hpos.le
  have hd2 : |deriv Real.smoothTransition (((T - t) - δ) / δ) * (-1 / δ)| ≤ K * (1 / δ) := by
    rw [abs_mul, show |(-1 : ℝ) / δ| = 1 / δ from by
      rw [abs_div, abs_neg, abs_one, abs_of_pos hδ]]
    exact mul_le_mul_of_nonneg_right (hK _) hpos.le
  have hmain : |deriv Real.smoothTransition ((t - δ) / δ) * (1 / δ)
          * Real.smoothTransition (((T - t) - δ) / δ)
        + Real.smoothTransition ((t - δ) / δ)
          * (deriv Real.smoothTransition (((T - t) - δ) / δ) * (-1 / δ))|
      ≤ K * (1 / δ) * 1 + 1 * (K * (1 / δ)) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hd1 hst2 (abs_nonneg _) (by positivity)
    · rw [abs_mul]
      exact mul_le_mul hst1 hd2 (abs_nonneg _) zero_le_one
  refine hmain.trans ?_
  have h1 : K * (1 / δ) = K / δ := by ring
  rw [h1]
  nlinarith [div_nonneg hK0 hδ.le]

/-- `smoothTransition` 的导数界常数（取定一次）。 -/
noncomputable def stK : ℝ := Classical.choose exists_bound_deriv_smoothTransition

theorem stK_nonneg : 0 ≤ stK := (Classical.choose_spec exists_bound_deriv_smoothTransition).1

theorem abs_deriv_smoothTransition_le (x : ℝ) : |deriv Real.smoothTransition x| ≤ stK :=
  (Classical.choose_spec exists_bound_deriv_smoothTransition).2 x

theorem abs_deriv_cutoff_le' {T δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |deriv (cutoff T δ) t| ≤ 4 * (stK / δ) :=
  abs_deriv_cutoff_le hδ abs_deriv_smoothTransition_le t

end CutoffUtility


/-! ## 2. 收缩区间上的 `L¹` 估计 -/

section StripTendsto

theorem tendsto_indicator_strip_left (f : ℝ → ℝ) (t : ℝ) :
    Tendsto (fun δ : ℝ => (Set.Ioo δ (2 * δ)).indicator f t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
  rcases le_or_gt t 0 with ht | ht
  · refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ ∈ Set.Ioi (0 : ℝ))
    have hnot : t ∉ Set.Ioo δ (2 * δ) := fun h => absurd h.1 (by linarith [Set.mem_Ioi.mp hδ, ht])
    exact (Set.indicator_of_notMem hnot f).symm
  · refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t / 2 by linarith)] with δ hδ
    have hnot : t ∉ Set.Ioo δ (2 * δ) := fun h => absurd h.2 (not_lt.mpr (by linarith [hδ.2]))
    exact (Set.indicator_of_notMem hnot f).symm

theorem tendsto_indicator_strip_right (f : ℝ → ℝ) (T t : ℝ) :
    Tendsto (fun δ : ℝ => (Set.Ioo (T - 2 * δ) (T - δ)).indicator f t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds
  rcases lt_or_ge t T with ht | ht
  · refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (T - t) / 2 by linarith)] with δ hδ
    have hnot : t ∉ Set.Ioo (T - 2 * δ) (T - δ) :=
      fun h => absurd h.1 (not_lt.mpr (by linarith [hδ.2]))
    exact (Set.indicator_of_notMem hnot f).symm
  · refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ ∈ Set.Ioi (0 : ℝ))
    have hnot : t ∉ Set.Ioo (T - 2 * δ) (T - δ) :=
      fun h => absurd h.2 (by linarith [Set.mem_Ioi.mp hδ, h.2, ht])
    exact (Set.indicator_of_notMem hnot f).symm

/-- **左端收缩带上的积分趋于零**（`f ∈ L¹(0,T)`）。 -/
theorem tendsto_integral_strip_left {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Set.Ioo 0 T))) :
    Tendsto (fun δ : ℝ => ∫ t in Set.Ioo δ (2 * δ), f t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  have hmain : Tendsto (fun δ : ℝ => ∫ t in Set.Ioo 0 T, (Set.Ioo δ (2 * δ)).indicator f t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioo 0 T))
      (F := fun δ t => (Set.Ioo δ (2 * δ)).indicator f t) (f := fun _ => 0)
      (fun t => |f t|)
      (Eventually.of_forall fun δ => hf.aestronglyMeasurable.indicator measurableSet_Ioo)
      (Eventually.of_forall fun δ => Eventually.of_forall fun t => by
        by_cases ht : t ∈ Set.Ioo δ (2 * δ)
        · rw [Set.indicator_of_mem ht, Real.norm_eq_abs]
        · rw [Set.indicator_of_notMem ht f]
          simpa using abs_nonneg (f t)
          )
      hf.abs
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t _ => tendsto_indicator_strip_left f t))
    simpa using h
  refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < T / 2 by linarith)] with δ hδ
  have hmem : ∀ t ∉ Set.Ioo 0 T, (Set.Ioo δ (2 * δ)).indicator f t = 0 := by
    intro t ht
    refine Set.indicator_of_notMem ?_ f
    intro hcon
    exact ht ⟨by linarith [hδ.1, hcon.1], by linarith [hδ.2, hcon.2]⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hmem, integral_indicator measurableSet_Ioo]

/-- **右端收缩带上的积分趋于零**（`f ∈ L¹(0,T)`）。 -/
theorem tendsto_integral_strip_right {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Set.Ioo 0 T))) :
    Tendsto (fun δ : ℝ => ∫ t in Set.Ioo (T - 2 * δ) (T - δ), f t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  have hmain : Tendsto
      (fun δ : ℝ => ∫ t in Set.Ioo 0 T, (Set.Ioo (T - 2 * δ) (T - δ)).indicator f t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioo 0 T))
      (F := fun δ t => (Set.Ioo (T - 2 * δ) (T - δ)).indicator f t) (f := fun _ => 0)
      (fun t => |f t|)
      (Eventually.of_forall fun δ => hf.aestronglyMeasurable.indicator measurableSet_Ioo)
      (Eventually.of_forall fun δ => Eventually.of_forall fun t => by
        by_cases ht : t ∈ Set.Ioo (T - 2 * δ) (T - δ)
        · rw [Set.indicator_of_mem ht, Real.norm_eq_abs]
        · rw [Set.indicator_of_notMem ht f]
          simpa using abs_nonneg (f t)
          )
      hf.abs
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t _ => tendsto_indicator_strip_right f T t))
    simpa using h
  refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < T / 2 by linarith)] with δ hδ
  have hmem : ∀ t ∉ Set.Ioo 0 T, (Set.Ioo (T - 2 * δ) (T - δ)).indicator f t = 0 := by
    intro t ht
    refine Set.indicator_of_notMem ?_ f
    intro hcon
    exact ht ⟨by linarith [hδ.1, hδ.2, hcon.1], by linarith [hδ.1, hcon.2]⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hmem, integral_indicator measurableSet_Ioo]

end StripTendsto

/-! ## 3. 磨光曲线的 `L²` 归属 -/

section MollLp

/-- `timeCurve` 的范数可积（全空间）。 -/
theorem integrable_norm_timeCurve {T : ℝ} {f : ℝ → En → ℝ}
    (hf : MemLpTime 2 T (fun t => h1ZeroLpVol (f t))) :
    Integrable (fun t => ‖timeCurve T f t‖) volume := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; simp [Real.volume_Ioo]⟩
  have hsupp : Function.support (fun t => ‖timeCurve T f t‖) ⊆ Set.Ioo 0 T := by
    intro t ht
    by_contra hcon
    rw [Function.mem_support] at ht
    exact ht (by rw [timeCurve_apply_of_notMem hcon, norm_zero])
  refine (integrableOn_iff_integrable_of_support_subset hsupp).mp ?_
  exact (((timeCurve_memLp (T := T) hf).norm).mono_measure Measure.restrict_le_self).integrable
    (by norm_num)

/-- 磨光曲线的范数一致界：`‖(ρ*U)(t)‖ ≤ M ∫ ‖U‖`。 -/
theorem norm_ospTimeMollify_le {ρ : ℝ → ℝ} {U : ℝ → L2v} {M : ℝ}
    (hM : ∀ h, |ρ h| ≤ M) (hρc : Continuous ρ)
    (hU : MemLp U 2 volume) (hU1 : Integrable (fun s => ‖U s‖) volume) (t : ℝ) :
    ‖ospTimeMollify ρ U t‖ ≤ M * ∫ s, ‖U s‖ := by
  have hmeas : AEStronglyMeasurable (fun s => ρ (t - s) • U s) volume :=
    ((hρc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).smul
      hU.aestronglyMeasurable
  have hpoint : ∀ s, ‖ρ (t - s) • U s‖ ≤ M * ‖U s‖ := by
    intro s
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM (t - s)) (norm_nonneg _)
  have hInt : Integrable (fun s => ρ (t - s) • U s) volume :=
    Integrable.mono' (hU1.const_mul M) hmeas (Eventually.of_forall hpoint)
  have hInt2 : Integrable (fun s => M * ‖U s‖) volume := hU1.const_mul M
  calc ‖∫ s, ρ (t - s) • U s‖ ≤ ∫ s, ‖ρ (t - s) • U s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, M * ‖U s‖ := integral_mono hInt.norm hInt2 hpoint
    _ = M * ∫ s, ‖U s‖ := integral_const_mul M _

/-- 磨光曲线属于 `L²(μ)`（`μ` 为有限测度）。 -/
theorem memLp_ospTimeMollify {ρ : ℝ → ℝ} {U : ℝ → L2v} {r M : ℝ} (hr : 0 ≤ r)
    (hM : ∀ h, |ρ h| ≤ M) (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0) (hρc : Continuous ρ)
    (hU : MemLp U 2 volume) (hU1 : Integrable (fun s => ‖U s‖) volume)
    {μ : Measure ℝ} [IsFiniteMeasure μ] :
    MemLp (ospTimeMollify ρ U) 2 μ :=
  MemLp.of_bound
    ((osp_continuous_ospTimeMollify_abs (X := L2v) hr hM hρsupp hρc hU).aestronglyMeasurable)
    (M * ∫ s, ‖U s‖) (Eventually.of_forall fun t => norm_ospTimeMollify_le hM hρc hU hU1 t)

/-- 磨光曲线 `ū_ε` 属于 `L²(μ)`。 -/
theorem memLp_umoll {T ε : ℝ} (hε : 0 < ε) {u : ℝ → En → ℝ}
    (hu : MemLpTime 2 T (fun s => h1ZeroLpVol (u s)))
    {μ : Measure ℝ} [IsFiniteMeasure μ] :
    MemLp (umoll T ε u) 2 μ :=
  memLp_ospTimeMollify (ρ := ospKernel ε) (U := timeCurve T u) (M := (∫ x, ospBump ε x)⁻¹)
    hε.le (fun h => by
      rw [abs_of_nonneg (ospKernel_nonneg ε h)]
      exact ospKernel_le h)
    (fun h hh => ospKernel_eq_zero_of_rOut_lt hε hh) (ospKernel_continuous ε)
    (timeCurve_memLp hu) (integrable_norm_timeCurve hu)

/-- 磨光曲线 `ū_ε'` 属于 `L²(μ)`。 -/
theorem memLp_umollD {T ε : ℝ} (hε : 0 < ε) {u : ℝ → En → ℝ}
    (hu : MemLpTime 2 T (fun s => h1ZeroLpVol (u s)))
    {μ : Measure ℝ} [IsFiniteMeasure μ] :
    MemLp (umollD T ε u) 2 μ := by
  obtain ⟨M', hM'⟩ := ospKernel_deriv_bound hε
  exact memLp_ospTimeMollify (ρ := deriv (ospKernel ε)) (U := timeCurve T u) (M := max M' 0)
    hε.le (fun h => (hM' h).trans (le_max_left _ _))
    (fun h hh => ospKernel_deriv_eq_zero hε hh)
    ((ospKernel_contDiff ε).continuous_deriv (n := ↑(⊤ : ℕ∞)) (by simp))
    (timeCurve_memLp hu) (integrable_norm_timeCurve hu)

end MollLp

