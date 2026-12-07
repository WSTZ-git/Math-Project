import MathNote.PDE.Ch05.S09m_Final

/-!
# 第 5 章 §9 定理 4：`Step 2` 的磨光实例化（第 34、37 条）

对应 LaTeX：`contents/Chapter-05/section-09.tex`
（`theorem:ch05-更好空间映射`，L327–379；`Step 2` L358–370）。

## 一、这一步要做什么

第 34 条指出：弱分部积分只给出**逐时刻 a.e.** 的恒等式
`2∫_V Dū·Dū' = -2∫_V Δū·ū'`，而要对 `t` 从 `t₀` 积到 `t` 需要
`t ↦ ∫_V|Dū(t)|²` 的**绝对连续性**（「a.e. 导数属于 `L¹`」不蕴含绝对连续，
Cantor 函数即反例）。补法是第 34 条给出的**对 `t` 磨光**：令
`ū_ε(t) := η_ε *_t ū`，此时 `t ↦ Dū_ε(t)` 的恒等式严格成立，积分后令 `ε → 0`。

第 37 条补充：`m = 0` 这一层**不能**把「空间与时间弱导数交换」当作 `L²` 层面的引理
（`ū' ∈ L²(0,T;L²)` 不蕴含 `ū' ∈ L²(0,T;H¹)`，`Dū'` 一般不存在）；`∂ᵢ` 必须搬到
属于 `H²` 的 `ū` 一侧。因此右端只能是

```text
‖Dū(t)‖² - ‖Dū(t₀)‖² = -2∫_{t₀}^{t}∫_V Δū·ū' .
```

## 二、磨光路线的子步骤与本文件的交付

| 步 | 数学内容 | Lean 声明 |
|---|---|---|
| 1 | 磨光与 `∂ᵢ` 交换：`D^γ(η_ε *_t ū)(t) = (η_ε *_t D^γū)(t)` | `hasWeakDeriv_bochner`、`hasWeakDerivMulti_bochner` |
| 2 | (s,s) 层的恒等式：积分与第二因子的弱分部积分 | integral_deriv_mul_deriv_eq_neg_second |

第 1 步的技术核心是：弱导数 `D^γ` 虽然无界，但它**通过 Bochner 积分**
（即 `∫ c(s) • [w(s)] ds` 这种「先取 `L²` 类、再对 `s` 积分」的运算）。
本文件的证明不走 Fubini：把 `D^γ` 的分部积分恒等式**配对到试验函数**
`ψ ∈ C_c^∞(ℝⁿ)` 上，用 `inner_integral_smul_eq`（内积与 Bochner 积分交换）与
逐 `s` 的弱导数恒等式即可，完全避开二元积分。

## 四、由后续文件接手的部分

本文件只完成了磨光路线的**交换性**（上面第 1 步）与 **(s,s') 层的恒等式**（第 2 步）。
以下四块由 `S09p_EnergyId.lean`–`S09t_IIfin.lean` 完成：

1. 磨光曲线的 C^1 性与区间牛顿–莱布尼茨公式
   (d/dt ||u_eps(t)||^2 = 2 <(u_eps)'(t), u_eps(t)>)；
2. 磨光曲线在 L^2(0,T) 中的收敛（u_eps -> u、D^gamma u_eps -> D^gamma u）；
3. 磨光曲线弱导数的极限 (u_eps)' -> u'。注意 (u_eps)' 只在 eps < t < T - eps
   上与 eta_eps *_t u' 相同：两端的边界项消失正是「常值平移处理」的内容；
4. 由此把能量恒等式落到 u 上（右端 -2 ∫_{t0}^{t} ∫_V Delta u . u'），
   再与 S09m 的 	0 引理拼装得定理 4 的 (ii)、与 S09l 的 step3_continuity
   接 (i)。

因此本文件**没有**证成定理 4 的 (i)(ii)，也没有消掉 S09l 的
hder / hcont / hB。

## 三、记号

`h1ZeroLpVol w`（`S09j_Dual.lean`）是「`w` 的 `L²` 类，若 `w ∉ L²` 则取 `0`」，
用它可以写 `∫ s, c s • h1ZeroLpVol (w s)` 而不必在积分号内传递 `MemLp` 见证。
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

local notation "L2v" => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
local notation "Vol" => (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## 1. 磨光交换：弱导数通过 Bochner 积分

设 `c : ℝ → ℝ` 有界且支在 `[a,b]` 内。对一族「点态有弱导数」的曲线
`s ↦ u(s)`、`s ↦ g(s)`（`g(s) = ∂ᵢ u(s)`），定义

```text
U := ∫ s, c s • [u s]   （L²(ℝⁿ) 中的 Bochner 积分）
G := ∫ s, c s • [g s]
```

则 `G = ∂ᵢ U`（弱意义）。这就是「`∂ᵢ` 与 `s` 方向的积分交换」。 -/

section BochnerExchange

/-- **`c` 有界、支在 `[a,b]` ⟹ `s ↦ c s • V s` 可积**（`V ∈ L²(ℝ;L²)`）。

控制函数取 `Icc a b` 上的 `M‖V s‖`：区间外 `c = 0`，区间内 `‖V‖` 可积
（有限测度上 `L² ⊆ L¹`）。 -/
theorem integrable_smul_of_bdd_support {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : ℝ → ℝ} {V : ℝ → X} {M a b : ℝ}
    (hc : AEStronglyMeasurable c (volume : Measure ℝ))
    (hbd : ∀ s, ‖c s‖ ≤ M) (hsupp : ∀ s, s ∉ Set.Icc a b → c s = 0)
    (hV : MemLp V 2 (volume : Measure ℝ)) :
    Integrable (fun s => c s • V s) (volume : Measure ℝ) := by
  classical
  have hImeas : MeasurableSet (Set.Icc a b) := measurableSet_Icc
  have hIfin : volume (Set.Icc a b) < ∞ := isCompact_Icc.measure_lt_top
  have hL2I : MemLp V 2 (volume.restrict (Set.Icc a b)) :=
    hV.mono_measure Measure.restrict_le_self
  have hL1I : Integrable (fun s => ‖V s‖) (volume.restrict (Set.Icc a b)) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Icc a b)) := ⟨by simpa using hIfin⟩
    exact hL2I.norm.integrable (by norm_num)
  have hdom : Integrable ((Set.Icc a b).indicator (fun s => M * ‖V s‖)) volume :=
    (integrable_indicator_iff hImeas).mpr (hL1I.const_mul M)
  refine Integrable.mono' hdom (hc.smul hV.aestronglyMeasurable) ?_
  filter_upwards with s
  by_cases hs : s ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hs, norm_smul]
    exact mul_le_mul_of_nonneg_right (hbd s) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hs, hsupp s hs, zero_smul, norm_zero]

/-- **一步的磨光交换**：`∂ᵢ` 通过 Bochner 积分。

设对每个 `s`，`g s` 是 `u s` 沿 `i` 方向的弱导数；`c` 有界、支在 `[a,b]` 内。
则

```text
∂ᵢ (∫ s, c s • [u s]) = ∫ s, c s • [g s]     （弱导数意义）
```

证明（与 `HasWeakDeriv` 的定义逐字对应，只验证分部积分恒等式）：

对试验函数 `φ ∈ C_c^∞(ℝⁿ)`，
1. 左端 `∫_x U(x)·∂ᵢφ(x) = ⟪U, [∂ᵢφ]⟫`（`inner_toLp_eq_integral_vol`）；
2. 内积与 Bochner 积分交换：`⟪∫ s c s • [u s], [∂ᵢφ]⟫ = ∫ s c s ⟪[u s],[∂ᵢφ]⟫`
   （`inner_integral_smul_eq`）；
3. 逐 `s` 用弱导数：`⟪[u s],[∂ᵢφ]⟫ = ∫_x u(s)·∂ᵢφ = -∫_x g(s)·φ = -⟪[g s],[φ]⟫`；
4. 再反向用一次第 2 步，得 `-⟪G,[φ]⟫ = -∫_x G(x)·φ(x)`。

局部可积性由 `U, G ∈ L²` 给出（`MemLp.locallyIntegrable`）。 -/
theorem hasWeakDeriv_bochner {c : ℝ → ℝ} {M a b : ℝ} {i : Fin n}
    {u g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : AEStronglyMeasurable c (volume : Measure ℝ))
    (hbd : ∀ s, ‖c s‖ ≤ M) (hsupp : ∀ s, s ∉ Set.Icc a b → c s = 0)
    (hu : ∀ s, MemLp (u s) 2 Vol) (hg : ∀ s, MemLp (g s) 2 Vol)
    (hU : MemLp (fun s => h1ZeroLpVol (u s)) 2 (volume : Measure ℝ))
    (hG : MemLp (fun s => h1ZeroLpVol (g s)) 2 (volume : Measure ℝ))
    (hwk : ∀ s, HasWeakDeriv (u s) (g s) i) :
    HasWeakDeriv (fun x => (∫ s, c s • h1ZeroLpVol (u s) : L2v) x)
      (fun x => (∫ s, c s • h1ZeroLpVol (g s) : L2v) x) i := by
  classical
  -- ── 局部可积性 ──
  have hLIU : LocallyIntegrable (fun x => (∫ s, c s • h1ZeroLpVol (u s) : L2v) x) Vol :=
    (Lp.memLp (∫ s, c s • h1ZeroLpVol (u s) : L2v)).locallyIntegrable (by norm_num)
  have hLIG : LocallyIntegrable (fun x => (∫ s, c s • h1ZeroLpVol (g s) : L2v) x) Vol :=
    (Lp.memLp (∫ s, c s • h1ZeroLpVol (g s) : L2v)).locallyIntegrable (by norm_num)
  refine ⟨hLIU, hLIG, ?_⟩
  intro φ hφcd hφc
  -- ── 试验函数与它的一阶导数 ──
  have hDφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv φ [i]) := contDiff_iterDeriv hφcd [i]
  have hDφc : HasCompactSupport (iterDeriv φ [i]) := hasCompactSupport_iterDeriv hφc [i]
  have hDφmem : MemLp (iterDeriv φ [i]) 2 Vol :=
    memLp_of_testFunction_univ ⟨hDφcd, hDφc, Set.subset_univ _⟩
  have hφmem : MemLp φ 2 Vol :=
    memLp_of_testFunction_univ ⟨hφcd, hφc, Set.subset_univ _⟩
  -- ── 逐 `s` 的分部积分（弱导数定义） ──
  have hpair : ∀ s, ⟪h1ZeroLpVol (u s), h1ZeroLpVol (iterDeriv φ [i])⟫
      = -⟪h1ZeroLpVol (g s), h1ZeroLpVol φ⟫ := by
    intro s
    rw [h1ZeroLpVol_eq_toLp (hu s), h1ZeroLpVol_eq_toLp hDφmem,
      h1ZeroLpVol_eq_toLp (hg s), h1ZeroLpVol_eq_toLp hφmem,
      inner_toLp_toLp_eq_integral (hu s) hDφmem,
      inner_toLp_toLp_eq_integral (hg s) hφmem]
    have h := (hwk s).integral_eq_neg hφcd hφc
    simpa [iterDeriv_cons, iterDeriv_nil] using h
  -- ── 可积性（两个 Bochner 积分） ──
  have hintu : Integrable (fun s => c s • h1ZeroLpVol (u s)) volume :=
    integrable_smul_of_bdd_support hc hbd hsupp hU
  have hintg : Integrable (fun s => c s • h1ZeroLpVol (g s)) volume :=
    integrable_smul_of_bdd_support hc hbd hsupp hG
  -- ── 恒等式链 ──
  have hleft : (∫ x, (∫ s, c s • h1ZeroLpVol (u s) : L2v) x
      * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      = ∫ s, c s * ⟪h1ZeroLpVol (u s), h1ZeroLpVol (iterDeriv φ [i])⟫ := by
    rw [show (fun x => (∫ s, c s • h1ZeroLpVol (u s) : L2v) x
        * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
        = (fun x => (∫ s, c s • h1ZeroLpVol (u s) : L2v) x * iterDeriv φ [i] x) from by
      funext x; rw [iterDeriv_cons, iterDeriv_nil]]
    rw [← inner_toLp_eq_integral_vol (y := (∫ s, c s • h1ZeroLpVol (u s) : L2v)) hDφmem,
      h1ZeroLpVol_eq_toLp hDφmem]
    exact inner_integral_smul_eq hintu
  have hright : (∫ x, (∫ s, c s • h1ZeroLpVol (g s) : L2v) x * φ x)
      = ∫ s, c s * ⟪h1ZeroLpVol (g s), h1ZeroLpVol φ⟫ := by
    rw [← inner_toLp_eq_integral_vol (y := (∫ s, c s • h1ZeroLpVol (g s) : L2v)) hφmem,
      h1ZeroLpVol_eq_toLp hφmem]
    exact inner_integral_smul_eq hintg
  rw [hleft, hright]
  -- ── 用逐 `s` 的恒等式把右端取负 ──
  have hcongr : (fun s => c s * ⟪h1ZeroLpVol (u s), h1ZeroLpVol (iterDeriv φ [i])⟫)
      = fun s => -(c s * ⟪h1ZeroLpVol (g s), h1ZeroLpVol φ⟫) := by
    funext s
    rw [hpair s]
    ring
  rw [hcongr, integral_neg]

end BochnerExchange

/-! ## 2. 多重指标版本（对 `γ` 归纳）

`HasWeakDerivMulti` 是按方向逐个迭代定义的，故交换性也逐方向归纳：
若 `W γ s` 是 `u s` 的 `γ` 阶弱导数，则 `∫ s c s • [W γ s]` 是
`∫ s c s • [u s]` 的 `γ` 阶弱导数。 -/

section BochnerMulti

/-- **磨光交换（多重指标）**：若对每个 `s`，`W γ s` 是 `u s` 的 `γ` 阶弱导数，
则 `∫ s, c s • [W γ s]` 是 `∫ s, c s • [u s]` 的 `γ` 阶弱导数。 -/
theorem hasWeakDerivMulti_bochner {c : ℝ → ℝ} {M a b : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {W : MultiIndex n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : AEStronglyMeasurable c (volume : Measure ℝ))
    (hbd : ∀ s, ‖c s‖ ≤ M) (hsupp : ∀ s, s ∉ Set.Icc a b → c s = 0)
    (hu : ∀ s, MemLp (u s) 2 Vol) (hW : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hU : MemLp (fun s => h1ZeroLpVol (u s)) 2 (volume : Measure ℝ))
    (hWh : ∀ γ, MemLp (fun s => h1ZeroLpVol (W γ s)) 2 (volume : Measure ℝ))
    (hwk : ∀ s γ, HasWeakDerivMulti (u s) γ (W γ s)) :
    ∀ γ : MultiIndex n,
      HasWeakDerivMulti (fun x => (∫ s, c s • h1ZeroLpVol (u s) : L2v) x) γ
        (fun x => (∫ s, c s • h1ZeroLpVol (W γ s) : L2v) x) := by
  intro γ
  induction γ with
  | nil =>
      -- `W [] s = u s`（定义展开），故两个 Bochner 积分相等
      have hfun : (fun x => (∫ s, c s • h1ZeroLpVol (W [] s) : L2v) x)
          = fun x => (∫ s, c s • h1ZeroLpVol (u s) : L2v) x := by
        have hWs : ∀ s, W [] s = u s := fun s => hwk s []
        simp only [hWs]
      rw [hfun]
      exact hasWeakDerivMulti_nil _
  | cons i is ih =>
      -- 逐 `s`：`W is s` 是 `u s` 的 `is` 阶弱导数，且 `W (i::is) s` 是它沿 `i` 的弱导数
      have hstep : ∀ s, HasWeakDeriv (W is s) (W (i :: is) s) i := by
        intro s
        obtain ⟨h', hh', hg'⟩ := hwk s (i :: is)
        -- `h'` 与 `W is s` 只差零测集
        have hae : h' =ᵐ[Vol] W is s := HasWeakDerivMulti.ae_eq hh' (hwk s is)
        exact hg'.congr hae (Filter.EventuallyEq.refl _ _)
      -- 归纳假设 + 一步交换
      have hone : HasWeakDeriv (fun x => (∫ s, c s • h1ZeroLpVol (W is s) : L2v) x)
          (fun x => (∫ s, c s • h1ZeroLpVol (W (i :: is) s) : L2v) x) i :=
        hasWeakDeriv_bochner hc hbd hsupp (fun s => hW is s) (fun s => hW (i :: is) s)
          (hWh is) (hWh (i :: is)) hstep
      exact ⟨_, ih, hone⟩

end BochnerMulti

/-! ## 3. 时间磨光曲线：与 `∂ᵢ` 交换（第 1 步的实例化）

取磨光核 `ospKernel ε`（`MollifyL2.lean`：非负、`∫ = 1`、`C^∞`、支在 `|h| ≤ ε` 内）。
时间磨光曲线定义为 `L²(ℝⁿ)` 中的 Bochner 积分

```text
ū_ε(t) := ∫ s, η_ε(t - s) • [ū(s)] ds .
```

把第 1、2 节的交换性用到 `c s = η_ε(t - s)` 上，立刻得到
`D^γ ū_ε(t) = ∫ s, η_ε(t - s) • [D^γū(s)] ds`：**空间弱导数与时间磨光交换**。
这正是第 35 条要的「`D^α` 与 `t` 方向卷积交换」，而在 `m = 0` 这一层它只是
一个 `L²` 类的积分恒等式（第 37 条强调的正是这一点：不要把它当成 `L²(0,T;H¹)`
层面的引理）。 -/

section TimeMollify

/-- **时间磨光曲线与空间弱导数交换**。

设 `W γ s` 是 `w s` 的 `γ` 阶弱导数（对每个 `s`），则
`∫ s, η_ε(t-s) • [W γ s]` 是磨光曲线 `∫ s, η_ε(t-s) • [w s]` 的 `γ` 阶弱导数。 -/
theorem hasWeakDerivMulti_timeMollify {ε t : ℝ} (hε : 0 < ε)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {W : MultiIndex n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ s, MemLp (w s) 2 Vol) (hW : ∀ γ s, MemLp (W γ s) 2 Vol)
    (hU : MemLp (fun s => h1ZeroLpVol (w s)) 2 (volume : Measure ℝ))
    (hWh : ∀ γ, MemLp (fun s => h1ZeroLpVol (W γ s)) 2 (volume : Measure ℝ))
    (hwk : ∀ s γ, HasWeakDerivMulti (w s) γ (W γ s)) (γ : MultiIndex n) :
    HasWeakDerivMulti
      (fun x => (∫ s, ospKernel ε (t - s) • h1ZeroLpVol (w s) : L2v) x) γ
      (fun x => (∫ s, ospKernel ε (t - s) • h1ZeroLpVol (W γ s) : L2v) x) := by
  refine hasWeakDerivMulti_bochner (c := fun s => ospKernel ε (t - s))
    (M := (∫ x, ospBump ε x)⁻¹) (a := t - ε) (b := t + ε)
    ?_ ?_ ?_ hu hW hU hWh hwk γ
  · -- 可测性
    exact ((ospKernel_continuous ε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · -- 一致界
    intro s
    rw [Real.norm_eq_abs, abs_of_nonneg (ospKernel_nonneg ε (t - s))]
    exact ospKernel_le (t - s)
  · -- 支在 `[t - ε, t + ε]` 内
    intro s hs
    have hne : ε < |t - s| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    exact ospKernel_eq_zero_of_rOut_lt hε hne

end TimeMollify



/-! ## 5. `(s, s')` 层的恒等式（第 2 步的配对部分）

笔记 L361–362 的 `2∫_V Dū·Dū' = -2∫_V Δū·ū'` 按字面要求 `Dū'` 存在。
磨光路线的正确读法是**固定一对时刻** `(s, s')`，把 `∂ᵢ` 从其中一个因子搬到
另一个因子（后者属于 `H²`）：

```text
⟪[∂ᵢū(s)], [∂ᵢū(s')]⟫ = -⟪[∂ᵢ²ū(s')], [ū(s)]⟫ ,     0 ≤ s, s' ≤ T .
```

右边的 `∂ᵢ²ū(s')` 由 `ū(s') ∈ H²` 提供，`ū(s)` 只需 `H¹` 且**紧支撑**
（应用中 `ū = Eu` 在 `V` 中紧支撑，第 3 条）。这样 `Dū'` 完全不必出现 ——
这正是第 37 条要求的规避方式。 -/

section PairIdentity

/-- **`(s, s')` 层的弱分部积分**：`∫ ∂ᵢū(s)·∂ᵢū(s') = -∫ ∂ᵢ²ū(s')·ū(s)`。

`f = ū(s')` 属于 `H²`（`hf1`、`hf2`），`g = ū(s)` 属于 `H¹` 且紧支撑（`hgc`）。
这就是 `S09m_Final.lean` 的 `integral_weakDeriv_mul_weakDeriv` 在固有时刻对上的读法。 -/
theorem integral_deriv_mul_deriv_eq_neg_second
    {f f1 f2 g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    {g1 : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf1 : HasWeakDeriv f f1 i) (hf2 : HasWeakDeriv f1 f2 i)
    (hg : ∀ j : Fin n, HasWeakDeriv g (g1 j) j)
    (hmf1 : MemLp f1 2 Vol) (hmf2 : MemLp f2 2 Vol)
    (hmg : MemLp g 2 Vol) (hmg1 : ∀ j, MemLp (g1 j) 2 Vol)
    (hgc : HasCompactSupport g) :
    ∫ x, g1 i x * f1 x = -∫ x, f2 x * g x := by
  -- `g` 一侧的 `H¹` 数据（`[]` 与单方向）
  set Dg : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun γ =>
    match γ with
    | [] => g
    | j :: _ => g1 j with hDg
  have hDgwk : ∀ (γ : MultiIndex n), γ.length ≤ 1 → HasWeakDerivMulti g γ (Dg γ) := by
    intro γ hγ
    match γ with
    | [] => exact hasWeakDerivMulti_nil g
    | [j] => exact hasWeakDerivMulti_singleton (hg j)
    | _ :: _ :: _ => simp at hγ
  have hDgmem : ∀ (γ : MultiIndex n) (_ : γ.length ≤ 1), MemLp (Dg γ) 2 Vol := by
    intro γ hγ
    match γ with
    | [] => exact hmg
    | [j] => exact hmg1 j
    | _ :: _ :: _ => simp at hγ
  have key := integral_weakDeriv_mul_weakDeriv (f := f) (g := g) (f1 := f1) (f2 := f2)
    (Dg := Dg) (i := i) hf1 hf2 hDgwk hDgmem hgc hmf1 hmf2
  rw [show (fun x => g1 i x * f1 x) = fun x => f1 x * g1 i x from by
    funext x; ring]
  simpa [hDg] using key

end PairIdentity

end ch05s09

end LeanProject.PDE
