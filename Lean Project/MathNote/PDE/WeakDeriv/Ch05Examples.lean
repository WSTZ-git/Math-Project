import MathNote.PDE.WeakDeriv.OneDimHolder

/-!
# Evans 第 5 章 §2：弱导数的几个基本例子

对应 LaTeX：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-02.tex`。

## 本文件内容

已完成（本文件形式化）：

* `\label{example:ch05-弱导例1}`（`section-02.tex:472`）—— **已证**，
  定理 `ch05_weakDeriv_example1`：
  `U = (0,2)`、`u(x) = x`（`0 < x ≤ 1`）、`u(x) = 1`（`1 ≤ x < 2`），
  则 `u` 的一阶弱导数为 `v(x) = 1`（`0 < x < 1`）、`v(x) = 0`（`1 < x < 2`）。

在另一个文件里形式化：

* `\label{example:ch05-弱导例2}`（`section-02.tex:511`）—— **已证**，见
  `WeakDeriv/Ch05Example2.lean` 的 `ch05_weakDeriv_example2`：
  `U = (0,2)`、`u(x) = x`（`0 < x ≤ 1`）、`u(x) = 2`（`1 < x < 2`），
  则 `u` **没有**由 `L^1_{loc}(U)` 函数表示的弱导数。

尚未形式化（**没有**对应定理与 label）：

* `|x|^γ` 的例子（`section-01.tex:109`，未引用 label 字符串）：
  `U = (-1,1)`、`u(x) = |x|^γ`（`0 < γ < 1`）：
  `u` 在 `U` 上 `γ` 阶 Hölder 连续（属于 `C^{0,γ}(\overline U)`），但在原点不可微。
  精确缺口：需 `Real.rpow_add_le_add_rpow` 给出的次可加性
  `(a+b)^γ ≤ a^γ + b^γ` 推出 `||x|^γ - |y|^γ| ≤ |x-y|^γ`（已确认该引理在
  Mathlib 中），再接 `EuclideanSpace ℝ (Fin 1)` 的 `‖x-y‖ = |x₀-y₀|`；
  不可微性需 `tendsto_rpow_neg_nhdsGT_zero`（`γ-1 < 0` 时 `t^{γ-1} → +∞`）
  与差商极限矛盾。
* 稠密点奇异例子（`section-02.tex:1038`，本文件未涉及）：
  需要 `W^{1,p}` 中的级数（`∑ 2^{-k}‖x-r_k‖^{-α}`）及其在每个非空开集上无界，
  依赖 `WeakDeriv/SobolevBasic.lean` 的 `radial_hasWeakDeriv`、`memLp_radial_norm`、
  `memLp_radial_grad` 与 `MemWkpOn.completeSpace`。

## 与笔记的对应与差别（如实记录）

本文件用 `HasWeakDerivOnInterval`（`WeakDeriv/OneDimHolder.lean`）作为 `n = 1` 时
`definition:ch05-弱偏导数` 的直接翻译：`∫_ℝ u ψ' = -∫_ℝ v ψ` 对一切
`ψ ∈ C_c^∞((0,2))` 成立。它严格对应 `U = (0,2)` 上的局部定义（试验函数的支撑落在 `U` 内，
故分部积分没有边界项）。

笔记中第二个弱导数例子（`section-02.tex:511`–`656`）的证明用磨光子列
`φ_m → δ_1` 得到 `1 = 0`；本文件尚未写出这一段（见上「尚未形式化」）。
-/

open MeasureTheory intervalIntegral Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

/-! ## 工具：紧支撑函数在支撑外导数恒为零 -/

/-- 若 `x` 不在 `ψ` 的拓扑支撑内，则 `ψ` 在 `x` 的某邻域上恒为零，故 `deriv ψ x = 0`。 -/
theorem deriv_eq_zero_of_notMem_tsupport {ψ : ℝ → ℝ} {x : ℝ} (h : x ∉ tsupport ψ) :
    deriv ψ x = 0 := by
  have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
  have heq : ψ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds h] with y hy using image_eq_zero_of_notMem_tsupport hy
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
  exact (h0.congr_of_eventuallyEq heq).deriv

/-! ## 例 1：有尖点但有弱导数 -/

/-- `\label{example:ch05-弱导例1}` 的被求导函数：`u(x) = x`（`x ≤ 1`）、`u(x) = 1`（`x > 1`）。
在 `(0,2)` 上就是 `u(x) = x`（`0 < x ≤ 1`）、`u(x) = 1`（`1 ≤ x < 2`）。 -/
noncomputable def ch05WeakEx1U (x : ℝ) : ℝ := if x ≤ 1 then x else 1

/-- `\label{example:ch05-弱导例1}` 的弱导数候选：`v(x) = 1`（`x < 1`）、`v(x) = 0`（`x ≥ 1`）。 -/
noncomputable def ch05WeakEx1V (x : ℝ) : ℝ := if x < 1 then (1 : ℝ) else 0

theorem ch05WeakEx1U_continuous : Continuous ch05WeakEx1U := by
  have h : ch05WeakEx1U = fun x : ℝ => min x 1 := by
    funext x
    simp only [ch05WeakEx1U, min_def]
  rw [h]
  exact continuous_id.min continuous_const

theorem ch05WeakEx1U_locallyIntegrableOn :
    LocallyIntegrableOn ch05WeakEx1U (Set.Ioo (0 : ℝ) 2) volume :=
  ch05WeakEx1U_continuous.continuousOn.locallyIntegrableOn (isOpen_Ioo.measurableSet)

theorem ch05WeakEx1V_measurable : Measurable ch05WeakEx1V := by
  have h : ch05WeakEx1V = Set.indicator (Set.Iio (1 : ℝ)) (fun _ => (1 : ℝ)) := by
    funext x
    rw [ch05WeakEx1V, Set.indicator]
    by_cases hx : x < 1 <;> simp [hx]
  rw [h]
  exact Measurable.indicator measurable_const measurableSet_Iio

theorem ch05WeakEx1V_locallyIntegrableOn :
    LocallyIntegrableOn ch05WeakEx1V (Set.Ioo (0 : ℝ) 2) volume := by
  have hone : LocallyIntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 2) volume :=
    locallyIntegrableOn_const (1 : ℝ)
  refine hone.mono ch05WeakEx1V_measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [ch05WeakEx1V]
  split_ifs <;> simp

set_option maxHeartbeats 1000000 in
/-- **`\label{example:ch05-弱导例1}`**：`U = (0,2)`、`u(x) = x`（`0 < x ≤ 1`）、
`u(x) = 1`（`1 ≤ x < 2`）。则 `v(x) = 1`（`0 < x < 1`）、`v(x) = 0`（`1 < x < 2`）
是 `u` 的一阶弱导数：对一切 `ψ ∈ C_c^∞((0,2))`，
`∫_ℝ u ψ' = -∫_ℝ v ψ`。

笔记 `section-02.tex:486`–`509` 的分部积分计算：
`∫_0^2 u ψ' = ∫_0^1 x ψ' + ∫_1^2 ψ' = -∫_0^1 ψ + ψ(1) - ψ(1) = -∫_0^2 v ψ`。 -/
theorem ch05_weakDeriv_example1 : HasWeakDerivOnInterval ch05WeakEx1U ch05WeakEx1V 0 2 := by
  refine ⟨ch05WeakEx1U_locallyIntegrableOn, ch05WeakEx1V_locallyIntegrableOn, ?_⟩
  intro ψ hψ hψc hsub
  -- `ψ` 在 `0`、`2` 处为零（支撑落在开区间 `(0,2)` 内）
  have hψ0 : ψ 0 = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    exact absurd (hsub h).1 (lt_irrefl 0)
  have hψ2 : ψ 2 = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    exact absurd (hsub h).2 (lt_irrefl 2)
  -- 左端：支撑落在 `(0,2]`，故可截断到区间 `(0,2)`
  have hsuppL : Function.support (fun x => ch05WeakEx1U x * deriv ψ x) ⊆ Set.Ioc (0 : ℝ) 2 := by
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 2 := by
      by_contra hcon
      have hnot : x ∉ tsupport ψ := fun hmem => hcon (hsub hmem)
      exact hx (by simp [deriv_eq_zero_of_notMem_tsupport hnot])
    exact ⟨hx'.1, le_of_lt hx'.2⟩
  rw [← integral_eq_integral_of_support_subset hsuppL]
  -- 拆成 `(0,1)` 与 `(1,2)`
  have hcont1 : Continuous (fun x : ℝ => ch05WeakEx1U x * deriv ψ x) :=
    ch05WeakEx1U_continuous.mul (hψ.continuous_deriv (by simp))
  rw [← integral_add_adjacent_intervals
    (f := fun x : ℝ => ch05WeakEx1U x * deriv ψ x)
    (hcont1.intervalIntegrable 0 1) (hcont1.intervalIntegrable 1 2)]
  -- 在两段上化为显式函数
  have hpiece1 : ∫ x in (0 : ℝ)..1, ch05WeakEx1U x * deriv ψ x
      = ∫ x in (0 : ℝ)..1, x * deriv ψ x := by
    refine integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1) ?_
    intro x hx
    simp only [ch05WeakEx1U]
    rw [ite_eq_left (le_of_lt hx.2)]
  have hpiece2 : ∫ x in (1 : ℝ)..2, ch05WeakEx1U x * deriv ψ x
      = ∫ x in (1 : ℝ)..2, (1 : ℝ) * deriv ψ x := by
    refine integral_congr_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    intro x hx
    simp only [ch05WeakEx1U]
    rw [ite_eq_right (not_le.mpr hx.1)]
  -- 右端：支撑落在 `(0,1]`
  have hsuppR : Function.support (fun x => ch05WeakEx1V x * ψ x) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx
    have hxV : ch05WeakEx1V x ≠ 0 := (mul_ne_zero_iff.mp hx).1
    have hx1 : x < 1 := by
      by_contra h
      exact hxV (by rw [ch05WeakEx1V, ite_eq_right h])
    have hx' : x ∈ Set.Ioo (0 : ℝ) 2 := by
      by_contra hcon
      exact (mul_ne_zero_iff.mp hx).2 (by
        by_contra hne
        exact hcon (hsub (subset_tsupport ψ hne)))
    exact ⟨hx'.1, le_of_lt hx1⟩
  have hpiece3 : ∫ x in (0 : ℝ)..1, ch05WeakEx1V x * ψ x
      = ∫ x in (0 : ℝ)..1, (1 : ℝ) * ψ x := by
    refine integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1) ?_
    intro x hx
    simp only [ch05WeakEx1V, ite_eq_left hx.2]
  -- 分部积分（两段）
  have hIBP1 : ∫ x in (0 : ℝ)..1, x * deriv ψ x
      = 1 * ψ 1 - 0 * ψ 0 - ∫ x in (0 : ℝ)..1, (1 : ℝ) * ψ x := by
    refine integral_mul_deriv_eq_deriv_mul (u' := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro x _
      exact hasDerivAt_id x
    · intro x _
      exact (hψ.differentiable (by simp) x).hasDerivAt
    · exact intervalIntegrable_const
    · exact (hψ.continuous_deriv (by simp)).intervalIntegrable 0 1
  have hIBP2 : ∫ x in (1 : ℝ)..2, (1 : ℝ) * deriv ψ x
      = 1 * ψ 2 - 1 * ψ 1 - ∫ x in (1 : ℝ)..2, (0 : ℝ) * ψ x := by
    refine integral_mul_deriv_eq_deriv_mul (u' := fun _ => (0 : ℝ)) ?_ ?_ ?_ ?_
    · intro x _
      simpa using hasDerivAt_const (x := x) (c := (1 : ℝ))
    · intro x _
      exact (hψ.differentiable (by simp) x).hasDerivAt
    · exact intervalIntegrable_const
    · exact (hψ.continuous_deriv (by simp)).intervalIntegrable 1 2
  rw [hpiece1, hpiece2, hIBP1, hIBP2,
    ← integral_eq_integral_of_support_subset hsuppR, hpiece3, hψ0, hψ2]
  simp
  ring

end LeanProject.PDE
