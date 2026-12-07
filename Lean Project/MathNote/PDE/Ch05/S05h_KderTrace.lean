import MathNote.PDE.Ch05.S05g_ZeroTrace
import MathNote.PDE.Ch05.S05d_TraceGeneralK
import MathNote.PDE.Ch05.S04k_CkComp
import MathNote.PDE.Trace.TraceLayer6

/-!
# 第 5 章 §5.5 (iii)⊇ 的局部化：曲面测度换算与边界链式法则

对应 LaTeX：`contents/Chapter-05/section-05.tex`，Step 5（第 360–483 行）与 Step 8（第 752–837 行）。

本文件把 `ker T_k ⊆ W^{k,p}_0(U)` 的**局部化**（笔记 Step 5）拆成两件互相独立的事，
并把两件事都证成：

## 一、曲面测度换算（`eq:ch05-证明-曲面Jacobi`，第 136–142 行）

一般 `C¹` 映射的 **Hausdorff 面积公式**在 Mathlib v4.36 中只有线性情形，
而笔记此处**只引用、不证明**。按白名单，它作为**显式命名假设**
`SurfaceAreaFormula`（`hArea`）引入；这是本文件唯一的非白名单外部输入，
且只涉及内蕴曲面测度 `ℋ^{n-1}⌊∂U`（`traceSurfaceMeasure`）与平坦超平面测度
（`traceHyperplaneMeasure`）之间的换算。由此导出 `eLpNorm` 的转移
（`SurfaceAreaFormula.lintegral_comp_le`、`..._eLpNorm_comp_le`、`..._tendsto_eLpNorm_comp`）。

## 二、边界链式法则（第 443–475 行，`eq:ch05-证明-vim链式`）

`v_{i,m} = (ζ_i u_m)∘Ψ_i` 在**开**球上 `C^k`（`u_m` 整体光滑、`Ψ_i` 在开球上 `C^k`），
故 Faà di Bruno 公式（`S04k` 的 `ext_iterDeriv_comp_eq_sum`）在**边界片** `B⁰` 的每一点
都成立（`B⁰` 是开球的内部点）。本文件据此给出 `ext_iterDeriv_comp_eq_sum_chart`
与项表中 `β ≠ []` 的组合事实 `iterTerm_beta_pos`。

## 三、局部结论（第 464–485 行）

合并一、二：若各 `D^β w_m`（`|β| ≤ k-1`）在 `∂U` 上的迹趋于零，则
`D^α(w_m∘Ψ)`（`|α| ≤ k-1`）在 `B⁰` 上的迹也趋于零
（`tendsto_eLpNorm_iterDeriv_comp`）。这正是「`T_k u = 0` ⟹ `T_k^+ v_i = 0`」的分析内核。

## 与整条 (iii)⊇ 的关系

Step 5 的剩余机械部分（把 `tendsto_eLpNorm_iterDeriv_comp` 打包成 `TmPlusZero`、
构造 `v_i ∈ X_k` 的 admissible 序列）与 Step 8 的坐标卡拼接不在本文件内。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、曲面测度换算（`hArea`） -/

/-- **`hArea`：一般 `C¹` 映射的 Hausdorff 面积公式**（笔记 `eq:ch05-证明-曲面Jacobi`，
第 136–142 行）。

**笔记引用，未证明**：笔记 Step 2 直接引用「`ℋ^{n-1}` 在 `C¹` 参数化下的面积公式」，
Mathlib v4.36 只有线性情形。按 `Lean Project/AGENTS.md` 第 5 节的白名单，本结构把它
作为**显式命名假设**引入。

准确陈述（`area` 字段）：设 `U ⊆ ℝⁿ` 有界开、`∂U` 为 `C¹`，`i : Fin n`，
`Ψ` 是拉平卡 `Φ` 的逆（把平坦边界片送到 `∂U`），`B0` 是平坦超平面 `{y | y i = 0}`
中的边界片。则存在函数 `J`（笔记的 `J_i`），使对每个只在
`∂U ∩ Ψ '' B0` 上非零的 `f : ℝⁿ → ℝ≥0∞`，

`∫_{∂U} f dσ = ∫_{B0} f(Ψ y) · J(y) dy'`，

其中 `dy'` 是 `B0 ⊆ {y i = 0}` 上的 `(n-1)` 维 Lebesgue 测度（本库记作
`traceHyperplaneMeasure i`）。这正是笔记第 138–141 行的等式。 -/
structure SurfaceAreaFormula (U : Set (traceRn n)) (i : Fin n)
    (Ψ : traceRn n → traceRn n) (B0 : Set (traceRn n)) where
  /-- 曲面 Jacobi 因子 `J_i`（笔记第 136 行）。 -/
  jac : traceRn n → ℝ
  /-- `J_i` 连续（笔记第 136 行「存在**连续**正函数 `J_i`」）。 -/
  jac_cont : ContinuousOn jac B0
  /-- `J_i` 为正。 -/
  jac_pos : ∀ y ∈ B0, 0 < jac y
  /-- `J_i` 可测（用于 `lintegral` 的换元）。 -/
  jac_meas : Measurable jac
  /-- 边界片 `B0` 紧（实际情形是 `{y i = 0} ∩ closedBall`）。 -/
  B0_compact : IsCompact B0
  /-- 边界片非空。 -/
  B0_nonempty : B0.Nonempty
  /-- 拉平卡的逆可测（实际情形：它在其开源上 `C^k`，故可测）。 -/
  psi_meas : Measurable Ψ
  /-- **面积公式本体**（笔记第 136–142 行）。 -/
  area : ∀ f : traceRn n → ℝ≥0∞, Measurable f →
    (∀ x ∈ frontier U, x ∉ Ψ '' B0 → f x = 0) →
    ∫⁻ x, f x ∂(traceSurfaceMeasure U)
      = ∫⁻ y, f (Ψ y) * ENNReal.ofReal (jac y) ∂((traceHyperplaneMeasure i).restrict B0)

/-- `J_i` 有正下界（笔记第 145 行 `K_i := ‖J_i‖_{L∞}` 的配套：`J_i` 连续为正、
`B0` 紧，故 `1/J_i` 有界）。 -/
theorem SurfaceAreaFormula.exists_lower (D : SurfaceAreaFormula U i Ψ B0) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ B0, c ≤ D.jac y := by
  obtain ⟨x, hx, hmin⟩ := D.B0_compact.exists_isMinOn D.B0_nonempty D.jac_cont
  exact ⟨D.jac x, D.jac_pos x hx, fun y hy => hmin hy⟩

/-- **曲面积分化为平坦积分**（`eq:ch05-证明-曲面Jacobi` 的 `eLpNorm` 前置）：
`∫_{B0} f(Ψ y) dy' ≤ c⁻¹ ∫_{∂U} f dσ`，其中 `c` 是 `J_i` 的正下界。 -/
theorem SurfaceAreaFormula.lintegral_comp_le (D : SurfaceAreaFormula U i Ψ B0)
    {c : ℝ} (hc : 0 < c) (hcl : ∀ y ∈ B0, c ≤ D.jac y)
    {f : traceRn n → ℝ≥0∞} (hf : Measurable f)
    (hsupp : ∀ x ∈ frontier U, x ∉ Ψ '' B0 → f x = 0) :
    ∫⁻ y, f (Ψ y) ∂((traceHyperplaneMeasure i).restrict B0)
      ≤ ENNReal.ofReal c⁻¹ * ∫⁻ x, f x ∂(traceSurfaceMeasure U) := by
  -- `1 ≤ c⁻¹ J(y)` 于 `B0` 上
  have hone : ∀ y ∈ B0, (1 : ℝ≥0∞) ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (D.jac y) := by
    intro y hy
    rw [← ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr hc))]
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from (ENNReal.ofReal_one).symm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : (0 : ℝ) < c⁻¹ := inv_pos.mpr hc
    have h1 : c⁻¹ * c = 1 := inv_mul_cancel₀ (ne_of_gt hc)
    have h2 : c⁻¹ * c ≤ c⁻¹ * D.jac y := mul_le_mul_of_nonneg_left (hcl y hy) (le_of_lt hpos)
    rwa [h1] at h2
  have hle : ∫⁻ y, f (Ψ y) ∂((traceHyperplaneMeasure i).restrict B0)
      ≤ ∫⁻ y, f (Ψ y) * (ENNReal.ofReal c⁻¹ * ENNReal.ofReal (D.jac y))
          ∂((traceHyperplaneMeasure i).restrict B0) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem D.B0_compact.measurableSet] with y hy
    calc f (Ψ y) = f (Ψ y) * 1 := (mul_one _).symm
      _ ≤ f (Ψ y) * (ENNReal.ofReal c⁻¹ * ENNReal.ofReal (D.jac y)) :=
          mul_le_mul_of_nonneg_left (hone y hy) (by positivity)
  refine hle.trans ?_
  have hmeas : Measurable (fun y => f (Ψ y) * ENNReal.ofReal (D.jac y)) :=
    (hf.comp D.psi_meas).mul D.jac_meas.ennreal_ofReal
  rw [show (fun y => f (Ψ y) * (ENNReal.ofReal c⁻¹ * ENNReal.ofReal (D.jac y)))
      = fun y => ENNReal.ofReal c⁻¹ * (f (Ψ y) * ENNReal.ofReal (D.jac y)) from by
    funext y; ring]
  rw [lintegral_const_mul _ hmeas]
  rw [D.area f hf hsupp]

/-- **`L^p` 意义的曲面—平坦换算**（`eLpNorm` 形式）。 -/
theorem SurfaceAreaFormula.eLpNorm_comp_le (D : SurfaceAreaFormula U i Ψ B0)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {c : ℝ} (hc : 0 < c) (hcl : ∀ y ∈ B0, c ≤ D.jac y)
    {g : traceRn n → ℝ} (hg : Measurable g)
    (hsupp : ∀ x ∈ frontier U, x ∉ Ψ '' B0 → g x = 0) :
    eLpNorm (fun y => g (Ψ y)) p ((traceHyperplaneMeasure i).restrict B0)
      ≤ ENNReal.ofReal c⁻¹ ^ (1 / p.toReal) * eLpNorm g p (traceSurfaceMeasure U) := by
  have hq : (0 : ℝ) < 1 / p.toReal := by
    have h := ENNReal.toReal_pos hp0 hptop
    positivity
  have hmeas1 : AEStronglyMeasurable (fun y => g (Ψ y))
      ((traceHyperplaneMeasure i).restrict B0) :=
    (hg.comp D.psi_meas).aestronglyMeasurable
  have hmeas2 : AEStronglyMeasurable g (traceSurfaceMeasure U) := hg.aestronglyMeasurable
  rw [trace_eLpNorm_eq_lintegral_rpow hp0 hptop hmeas1,
    trace_eLpNorm_eq_lintegral_rpow hp0 hptop hmeas2]
  have hf : Measurable (fun x => ENNReal.ofReal |g x| ^ p.toReal) :=
    (hg.abs.ennreal_ofReal).pow_const p.toReal
  have hsupp' : ∀ x ∈ frontier U, x ∉ Ψ '' B0 →
      ENNReal.ofReal |g x| ^ p.toReal = 0 := by
    intro x hx hnot
    rw [hsupp x hx hnot]
    simp [ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hptop)]
  have h := D.lintegral_comp_le hc hcl hf hsupp'
  calc (∫⁻ y, ENNReal.ofReal |g (Ψ y)| ^ p.toReal
        ∂((traceHyperplaneMeasure i).restrict B0)) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal c⁻¹
          * ∫⁻ x, ENNReal.ofReal |g x| ^ p.toReal ∂(traceSurfaceMeasure U)) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow h (le_of_lt hq)
    _ = ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
          * (∫⁻ x, ENNReal.ofReal |g x| ^ p.toReal ∂(traceSurfaceMeasure U)) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hq)]

/-- **消去 `L^p` 收敛**：若 `‖g_m‖_{L^p(∂U;σ)} → 0`，则 `‖g_m∘Ψ‖_{L^p(B0)} → 0`
（`eq:ch05-证明-vim零阶` 与 `eq:ch05-证明-vim拉回` 的测度换算部分）。 -/
theorem SurfaceAreaFormula.tendsto_eLpNorm_comp (D : SurfaceAreaFormula U i Ψ B0)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {c : ℝ} (hc : 0 < c) (hcl : ∀ y ∈ B0, c ≤ D.jac y)
    {g : ℕ → traceRn n → ℝ} (hg : ∀ m, Measurable (g m))
    (hsupp : ∀ m x, x ∈ frontier U → x ∉ Ψ '' B0 → g m x = 0)
    (hconv : Tendsto (fun m => eLpNorm (g m) p (traceSurfaceMeasure U)) atTop (nhds 0)) :
    Tendsto (fun m => eLpNorm (fun y => g m (Ψ y)) p
      ((traceHyperplaneMeasure i).restrict B0)) atTop (nhds 0) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hq : (0 : ℝ) ≤ 1 / p.toReal := by
    have h := ENNReal.toReal_pos hp0 hptop
    positivity
  have hKtop : ENNReal.ofReal c⁻¹ ^ (1 / p.toReal) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hq ENNReal.ofReal_ne_top
  have hbound : ∀ m, eLpNorm (fun y => g m (Ψ y)) p ((traceHyperplaneMeasure i).restrict B0)
      ≤ ENNReal.ofReal c⁻¹ ^ (1 / p.toReal) * eLpNorm (g m) p (traceSurfaceMeasure U) :=
    fun m => D.eLpNorm_comp_le hp0 hptop hc hcl (hg m) (fun x hx hnot => hsupp m x hx hnot)
  have hlim : Tendsto (fun m =>
      ENNReal.ofReal c⁻¹ ^ (1 / p.toReal) * eLpNorm (g m) p (traceSurfaceMeasure U))
      atTop (nhds 0) := tendsto_const_mul_zero hKtop hconv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hbound

/-! ## 二、边界链式法则（第 443–475 行） -/

/-- **边界链式法则**（`eq:ch05-证明-vim链式`，第 450–457 行）。

设拉平卡的逆 `Ψ` 在**开集** `W` 上 `C^k`、`w` 整体 `C^k`、`|α| ≤ k`。则对每一点
`y ∈ W`（**包括边界片 `B⁰ ⊂ W` 上的点**，因为那里 `y` 仍是开集 `W` 的内点），

`D^α(w∘Ψ)(y) = ∑_{β} D^β w(Ψ y) · Q_{αβ}(y)`，

其中 `Q_{αβ}(y)` 是 `Ψ` 的各阶导数（`1 ≤ |γ| ≤ k`）的乘积之和，
即笔记中「只依赖于 `Ψ_i` 与 `α,β` 的 `C¹` 函数 `Q_{αβ}`」。

这正是 `B⁰` 上不需要「到边界为止的链式法则」的原因：`w∘Ψ` 在开球上整体 `C^k`。 -/
theorem ext_iterDeriv_comp_eq_sum_chart {k : ℕ} {W : Set (traceRn n)} (hW : IsOpen W)
    {Ψ : traceRn n → traceRn n} (hΨ : ContDiffOn ℝ (k : ℕ∞) Ψ W)
    {w : traceRn n → ℝ} (hw : ContDiff ℝ (k : ℕ∞) w)
    {α : MultiIndex n} (hα : α.length ≤ k) {y : traceRn n} (hy : y ∈ W) :
    iterDeriv (fun z => w (Ψ z)) α y
      = ((CompTermK.iterTerm α).map
          (fun t => iterDeriv w t.beta (Ψ y) * CompTermK.phiProd Ψ t.gammas y)).sum := by
  have h := ext_iterDeriv_comp_eq_sum hW isOpen_univ hΨ (contDiffOn_univ.mpr hw)
    (fun x _ => Set.mem_univ _) α hα y hy
  simpa only [CompTermK.eval] using h

/-- **项表中的 `β` 非空**：`α ≠ []` 时 `iterTerm α` 的每一项都对 `w` 至少求一次导。
（故第 464–485 行中出现的 `D^β w_m` 满足 `1 ≤ |β| ≤ |α| ≤ k-1`。） -/
theorem iterTerm_beta_pos : ∀ {α : MultiIndex n} {t : CompTermK n},
    t ∈ CompTermK.iterTerm α → α ≠ [] → 1 ≤ t.beta.length := by
  intro α
  induction α with
  | nil => intro t _ h; exact absurd rfl h
  | cons i is ih =>
      intro t ht _
      have hsplit : CompTermK.iterTerm (i :: is)
          = (CompTermK.iterTerm is).flatMap (fun s => CompTermK.deriv s i) := rfl
      rw [hsplit] at ht
      obtain ⟨s, hs, hst⟩ := List.mem_flatMap.mp ht
      rcases List.mem_append.mp hst with h1 | h2
      · obtain ⟨l, hl⟩ := List.mem_ofFn.mp h1
        rw [← hl]
        simp
      · obtain ⟨gs, hgs, hgs'⟩ := List.mem_map.mp h2
        rw [← hgs']
        rcases is with _ | ⟨j, is'⟩
        · have hnil : CompTermK.iterTerm ([] : MultiIndex n) = [⟨[], []⟩] := rfl
          rw [hnil] at hs
          have hsnil : s = (⟨[], []⟩ : CompTermK n) := by simpa using hs
          rw [hsnil] at hgs
          have hnp : CompTermK.phiSet i ([] : List (MultiIndex n × Fin n)) = [] := rfl
          rw [hnp] at hgs
          simp at hgs
        · show 1 ≤ s.beta.length
          exact ih hs (by simp)


/-! ## 三、局部结论：T_k u = 0 ⟹ T_k^+ v_i = 0 的分析内核（第 464–485 行） -/

/-- 项表中每一项的 eLpNorm 估计：‖D^β w_m(Ψ·)·Q‖_{L^p(B0)} 被
M^{|γ|}·‖D^β w_m‖_{L^p(∂U;σ)} 控制（多项式的界来自 |Q| ≤ M^{|γ|}，
L^p(∂U;σ) → L^p(B0) 的一步来自面积公式 D.eLpNorm_comp_le）。

hφm 是 Lean 的**可测性技术条件**（phiProd 只在开集 W 上连续），
不是数学假设：实际情形中测度集中在 B0 ⊆ W 上。 -/
theorem eLpNorm_term_le (D : SurfaceAreaFormula U i Ψ B0)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {c : ℝ} (hc : 0 < c) (hcl : ∀ y ∈ B0, c ≤ D.jac y)
    {k : ℕ} {W : Set (traceRn n)} (hB0W : B0 ⊆ W)
    (hφm : ∀ gs : List (MultiIndex n × Fin n), AEStronglyMeasurable
      (fun y => CompTermK.phiProd Ψ gs y) ((traceHyperplaneMeasure i).restrict B0))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : traceRn n), x ∈ W → |iterDeriv (fun y => Ψ y l) γ x| ≤ M)
    {w : traceRn n → ℝ} (hβ : ∀ β : MultiIndex n, β.length ≤ k → Measurable (iterDeriv w β))
    (hβs : ∀ β : MultiIndex n, β.length ≤ k →
      ∀ x ∈ frontier U, x ∉ Ψ '' B0 → iterDeriv w β x = 0)
    {t : CompTermK n} (ht : TermOK k t) :
    eLpNorm (fun y => iterDeriv w t.beta (Ψ y) * CompTermK.phiProd Ψ t.gammas y) p
        ((traceHyperplaneMeasure i).restrict B0)
      ≤ ENNReal.ofReal (M ^ t.gammas.length)
        * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
            * eLpNorm (iterDeriv w t.beta) p (traceSurfaceMeasure U)) := by
  have hsw : eLpNorm (fun y => iterDeriv w t.beta (Ψ y) * CompTermK.phiProd Ψ t.gammas y) p
      ((traceHyperplaneMeasure i).restrict B0)
      = eLpNorm (fun y => CompTermK.phiProd Ψ t.gammas y * iterDeriv w t.beta (Ψ y)) p
        ((traceHyperplaneMeasure i).restrict B0) := by
    refine eLpNorm_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    exact mul_comm _ _
  rw [hsw]
  have hcomp : AEStronglyMeasurable (fun y => iterDeriv w t.beta (Ψ y))
      ((traceHyperplaneMeasure i).restrict B0) :=
    (((hβ t.beta ht.1).comp D.psi_meas).aestronglyMeasurable)
  have hbnd : ∀ y ∈ B0, |CompTermK.phiProd Ψ t.gammas y| ≤ M ^ t.gammas.length := by
    intro y hy
    refine abs_phiProd_le hM0 (fun q hq => ?_)
    exact hM q.1 (ht.2 q hq).1 (ht.2 q hq).2 q.2 y (hB0W hy)
  have hae : ∀ᵐ y ∂((traceHyperplaneMeasure i).restrict B0),
      |CompTermK.phiProd Ψ t.gammas y| ≤ M ^ t.gammas.length := by
    filter_upwards [ae_restrict_mem D.B0_compact.measurableSet] with y hy
    exact hbnd y hy
  have hstep := ext_eLpNorm_mul_le_of_bound (p := p) (μ := (traceHyperplaneMeasure i).restrict B0)
    (pow_nonneg hM0 _) hcomp (hφm t.gammas) hae
  refine hstep.trans ?_
  gcongr
  exact D.eLpNorm_comp_le (U := U) (i := i) (Ψ := Ψ) (B0 := B0)
    hp0 hptop hc hcl (hβ t.beta ht.1) (hβs t.beta ht.1)

/-- **局部结论**：设各 D^β w_m（|β| ≤ k-1）在 ∂U 上的迹在 L^p(∂U;σ) 中趋于零，
则 D^α(w_m∘Ψ)（|α| ≤ k-1）在 B0 上的迹也在 L^p(B0) 中趋于零。

这正是「T_k u = 0 ⟹ T_k^+ v_i = 0」的分析内核（第 464–485 行）。 -/
theorem tendsto_eLpNorm_iterDeriv_comp (D : SurfaceAreaFormula U i Ψ B0)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {c : ℝ} (hc : 0 < c) (hcl : ∀ y ∈ B0, c ≤ D.jac y)
    {k : ℕ} {W : Set (traceRn n)} (hW : IsOpen W) (hB0W : B0 ⊆ W)
    (hΨ : ContDiffOn ℝ (k : ℕ∞) Ψ W)
    (hφm : ∀ gs : List (MultiIndex n × Fin n), AEStronglyMeasurable
      (fun y => CompTermK.phiProd Ψ gs y) ((traceHyperplaneMeasure i).restrict B0))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : traceRn n), x ∈ W → |iterDeriv (fun y => Ψ y l) γ x| ≤ M)
    {w : ℕ → traceRn n → ℝ} (hw : ∀ m, ContDiff ℝ (k : ℕ∞) (w m))
    (hsuppW : ∀ (m : ℕ) (β : MultiIndex n), β.length ≤ k → tsupport (iterDeriv (w m) β) ⊆ W)
    (hWb : ∀ x ∈ frontier U, x ∉ Ψ '' B0 → x ∉ W)
    (hvan : ∀ β : MultiIndex n, β.length ≤ k - 1 →
      Tendsto (fun m => eLpNorm (iterDeriv (w m) β) p (traceSurfaceMeasure U)) atTop (nhds 0))
    {α : MultiIndex n} (hα : α.length ≤ k - 1) :
    Tendsto (fun m => eLpNorm (fun y => iterDeriv (fun z => w m (Ψ z)) α y) p
      ((traceHyperplaneMeasure i).restrict B0)) atTop (nhds 0) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hαk : α.length ≤ k := by omega
  -- 链式法则（a.e. 于 B0）
  have hch : ∀ m, iterDeriv (fun y => w m (Ψ y)) α
      =ᵐ[((traceHyperplaneMeasure i).restrict B0)]
      fun y => ((CompTermK.iterTerm α).map (fun t =>
        iterDeriv (w m) t.beta (Ψ y) * CompTermK.phiProd Ψ t.gammas y)).sum := by
    intro m
    filter_upwards [ae_restrict_mem D.B0_compact.measurableSet] with y hy
    exact ext_iterDeriv_comp_eq_sum_chart hW hΨ (hw m) hαk (hB0W hy)
  -- 各阶导数的可测性与支集
  have hβmeas : ∀ m (β : MultiIndex n), β.length ≤ k → Measurable (iterDeriv (w m) β) := by
    intro m β hβ
    exact (contDiff_iterDeriv_fin (hw m) β 0 (by omega)).continuous.measurable
  have hβsupp : ∀ m (β : MultiIndex n), β.length ≤ k →
      ∀ x ∈ frontier U, x ∉ Ψ '' B0 → iterDeriv (w m) β x = 0 := by
    intro m β hβ x hx hxn
    exact image_eq_zero_of_notMem_tsupport (fun hc => hWb x hx hxn (hsuppW m β hβ hc))
  have hKtop : ENNReal.ofReal c⁻¹ ^ (1 / p.toReal) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  -- 上界函数
  set S : ℕ → ℝ≥0∞ := fun m => ((CompTermK.iterTerm α).map (fun t =>
    ENNReal.ofReal (M ^ t.gammas.length)
      * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
          * eLpNorm (iterDeriv (w m) t.beta) p (traceSurfaceMeasure U)))).sum with hS
  have hS0 : Tendsto S atTop (nhds 0) := by
    have hgen : ∀ (L : List (CompTermK n)),
        (∀ t ∈ L, t ∈ CompTermK.iterTerm α) →
        Tendsto (fun m => (L.map (fun t => ENNReal.ofReal (M ^ t.gammas.length)
          * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
              * eLpNorm (iterDeriv (w m) t.beta) p (traceSurfaceMeasure U)))).sum)
          atTop (nhds 0) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons t L ih =>
          intro hmem
          have hβle : t.beta.length ≤ k - 1 := by
            have hOK := (iterTerm_termOK (α := α) (t := t) (hmem t (by simp))).1
            omega
          have htail : Tendsto (fun m => (L.map (fun t => ENNReal.ofReal (M ^ t.gammas.length)
              * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
                  * eLpNorm (iterDeriv (w m) t.beta) p (traceSurfaceMeasure U)))).sum)
              atTop (nhds 0) := ih (fun t ht => hmem t (by simp [ht]))
          have hhead : Tendsto (fun m => ENNReal.ofReal (M ^ t.gammas.length)
              * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
                  * eLpNorm (iterDeriv (w m) t.beta) p (traceSurfaceMeasure U)))
              atTop (nhds 0) := by
            have hc0 := hvan t.beta hβle
            have hcon : ENNReal.ofReal (M ^ t.gammas.length)
                * ENNReal.ofReal c⁻¹ ^ (1 / p.toReal) < ⊤ :=
              ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKtop
            have h := tendsto_const_mul_zero hcon hc0
            refine h.congr' (Filter.Eventually.of_forall (fun m => ?_))
            rw [mul_assoc]
          simpa only [List.map_cons, List.sum_cons, add_zero] using hhead.add htail
    exact hgen _ (fun t ht => ht)
  have hbnd : ∀ m, eLpNorm (fun y => iterDeriv (fun z => w m (Ψ z)) α y) p
      ((traceHyperplaneMeasure i).restrict B0) ≤ S m := by
    intro m
    rw [eLpNorm_congr_ae (hch m)]
    have hgen : ∀ (L : List (CompTermK n)),
        (∀ t ∈ L, t ∈ CompTermK.iterTerm α) →
        eLpNorm (fun y => (L.map (fun t =>
          iterDeriv (w m) t.beta (Ψ y) * CompTermK.phiProd Ψ t.gammas y)).sum) p
          ((traceHyperplaneMeasure i).restrict B0)
        ≤ (L.map (fun t => ENNReal.ofReal (M ^ t.gammas.length)
            * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
                * eLpNorm (iterDeriv (w m) t.beta) p (traceSurfaceMeasure U)))).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons t L ih =>
          intro hmem
          have hterm : eLpNorm (fun y => iterDeriv (w m) t.beta (Ψ y)
              * CompTermK.phiProd Ψ t.gammas y) p ((traceHyperplaneMeasure i).restrict B0)
              ≤ ENNReal.ofReal (M ^ t.gammas.length)
                * (ENNReal.ofReal c⁻¹ ^ (1 / p.toReal)
                    * eLpNorm (iterDeriv (w m) t.beta) p (traceSurfaceMeasure U)) :=
            eLpNorm_term_le D hp0 hptop hc hcl hB0W hφm hM0 hM
              (hβmeas m) (hβsupp m)
              ((iterTerm_termOK (α := α) (t := t) (hmem t (by simp))).mono hαk)
          have htail := ih (fun s hs => hmem s (by simp [hs]))
          have hsum := eLpNorm_add_le (μ := (traceHyperplaneMeasure i).restrict B0) hp1 (f := fun y =>
            iterDeriv (w m) t.beta (Ψ y) * CompTermK.phiProd Ψ t.gammas y)
            (g := fun y => (L.map (fun t => iterDeriv (w m) t.beta (Ψ y)
              * CompTermK.phiProd Ψ t.gammas y)).sum)
          rw [List.map_cons, List.sum_cons]
          exact hsum.trans (add_le_add hterm htail)
    exact hgen _ (fun t ht => ht)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS0
    (fun _ => bot_le) hbnd

end LeanProject.PDE
