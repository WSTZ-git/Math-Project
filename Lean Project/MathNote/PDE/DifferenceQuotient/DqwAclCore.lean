import MathNote.PDE.Compactness.Compactness
import MathNote.PDE.DifferenceQuotient.DifferenceQuotient

/-!
# ACL 路线的一维核心：平均差商（`theorem:ch05-差商弱导数` 的换路线尝试）

本文件是 `DifferenceQuotientW1p.memW1p_of_diffQuot_bounded` 的**换路线**（Evans 5.8.2 的
ACL 路线）的第一块可编译成果。原定理仍未关闭，本文件给出路线评估与已证部分。

## 一、原阻塞的复述

原陈述要求：由差商在 `Lᵖ(U)` 上的一致界得到弱导数 `g`（带 `‖g‖_{Lᵖ} ≤ C`）。
`hC` 只给出一致有界，要得到 `g` 必须从差商族中**取出收敛子列**。上一轮判定这需要
`Lᵖ` 弱紧性 / Riesz 表示 `(L^{p'})* ≃ L^p`，Mathlib v4.36 没有。

## 二、本轮的换路线：一维平均差商 + limsup 组装（不需要弱紧性、不需要 Arzelà–Ascoli）

在一维（`v : ℝ → ℝ`）情形，ACL 路线可以完全避开弱紧性，关键是把「差商」换成
**平均差商**：

`dqwAvg v h t = (dqwPrim v (t+h) - dqwPrim v t)/h`，其中 `dqwPrim v t = ∫ s in 0..t, v s`。

对局部可积的 `v`，`dqwAvg v h` 连续；且由区间积分的可加性与平移不变性（本文件已证）：

`dqwAvg v h t - dqwAvg v h s = ∫ u in s..t, D^h v u`（`D^h v u = (v (u+h) - v u)/h`）。

由此可得一维 ACL 的完整路线（每一步都不需要弱紧性）：

1. **统一 Hölder 界**：若 `∫ ‖D^h v‖^r ≤ C^r`（`1 < r = p.toReal`，`p ≠ ⊤`），则由
   Hölder 不等式 `|∫ u in s..t, D^h v u| ≤ ‖D^h v‖_{L^r} · |t-s|^{1/r'}`，即平均差商族
   对 `h` 一致地 `(1 - 1/r)`-Hölder，常数 `C`。这一步只用 `integral_mul_le_Lp_mul_Lq_of_nonneg`
   与 `eLpNorm` 的 `∫⁻` 形式换算，无数学障碍（本文件只证了第 2 节的恒等式，Hölder 换算未做）。
2. **limsup 组装（本路线的关键；替代 Arzelà–Ascoli）**：取 `h_k = 1/(k+1) → 0`，
   `W_k := dqwAvg v h_k`。由 Lebesgue 微分定理（`LocallyIntegrable.ae_hasDerivAt_integral`）
   有 `W_k → v` a.e.。**定义** `ṽ t := limsup_k W_k t`。由于 `W_k` 关于 `k` 一致 Hölder，
   在任意一个收敛点 `t₀` 处 `|W_k t₀|` 有界，于是 `|W_k t| ≤ M + C|t - t₀|^{1/r'}` 给出
   `ṽ` 处处有限；而 `limsup` 保持统一 Hölder 常数（`limsup_le_iff'`：对 `W_k t ≤ W_k s + K`
   取上极限）。故 `ṽ` 是 Hölder 函数（从而是绝对连续函数），且 `ṽ = v` a.e.。
   **注意：这一步既不需要 `Lᵖ` 弱紧性，也不需要 Arzelà–Ascoli，`sSup`/limsup 就够了。**
3. **Hölder ⟹ 绝对连续**：用 `absolutelyContinuousOnInterval_iff` 的 `ε`-`δ` 判据，
   `∑ |Δ_j| ≤ K ∑ ℓ_j^α ≤ K δ^{α-1} ∑ ℓ_j`。
4. **范数界**：`ṽ` 绝对连续，故 `g := deriv ṽ` a.e. 存在，且由 Fatou
   （`∫⁻` 版本的 `lintegral_liminf_le`，沿 `h_k` 子列）
   `∫ ‖g‖^r ≤ liminf_k ∫ ‖D^{h_k} v‖^r ≤ C^r`。
5. **弱导数恒等式**：由 mathlib 的绝对连续函数分部积分
   `AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub` 用在 `ṽ · ψ` 上（`ψ ∈ C_c^∞`），
   再用 `v =ᵐ ṽ` 换成 `v`。

因此：**一维情形下 ACL 路线成立，且不需要任何形式的弱紧性。**

## 三、多维情形的**真阻塞**（为什么 `memW1p_of_diffQuot_bounded` 仍未关闭）

把上述一维论证逐条直线（`sliceAt`）地使用，需要：

* **(A) 逐线一致界**：对 a.e. 基点 `x`，需要
  `sup_{|h|<δ} ‖D^h v_x‖_{L^r} < ∞`（`v_x(t) = u(x + t e_i)` 是一维切片）。
  而 `hC` 经 Fubini 只能给出**每个固定 `h`** 的界
  `∫_x ‖D^h v_x‖^r_{L^r} dx ≤ C^r`。**由上确界与积分不可交换**，这推不出 a.e. `x` 的
  `sup_h` 有限：对任意常数 `C`，存在 `L¹` 中一致有界（积分 `≤ C`）的可数族 `f_h ≥ 0`
  使 `sup_h f_h = +∞` a.e.（例如取 `f_h` 为总质量 `C`、支集长度趋于 `0` 的峰）。
  补救需要 Hardy–Littlewood 极大函数（`‖Mf‖_{L^r} ≤ C_r ‖f‖_{L^r}`，逐线版本的
  极大不等式）；Mathlib v4.36 **没有**极大函数。这是与弱紧性**不同**的另一处缺口。
* **(B) 可测性组装**：即使每条线都有 `g_x`，把 `g(x + t e_i) := g_x(t)` 组装成 `ℝⁿ` 上的
  可测函数并验证 `MemLp`，需要切片族的联合可测性；本轮的 limsup 构造在每维是逐线进行的，
  联合可测性需要额外论证（`sliceAt` 的 Fubini 机制已在 `LineIntegral.lean` 中具备，但
  「逐线 limsup」的联合可测性未证）。

结论：**一维 ACL 路线通畅（本文件给出第 2 节恒等式这一块 + 完整路线），多维情形卡在
(A) 逐线上确界（缺极大函数）与 (B) 可测性组装，而非卡在弱紧性。**
因此原定理 `memW1p_of_diffQuot_bounded` 仍未关闭。

## 四、本文件已证的声明

| 声明 | 内容 |
|---|---|
| `dqwDQ1` / `dqwPrim` / `dqwAvg` | 一维差商 / 变上限积分 / 平均差商 |
| `dqw_intervalIntegrable` | 局部可积 ⟹ 每个有限区间上区间可积 |
| `dqwPrim_continuous` | 变上限积分连续 |
| `dqwAvg_continuous` | 平均差商连续（limsup 组装所需的连续性） |
| `dqwPrim_sub` | `dqwPrim v (t+h) - dqwPrim v t = ∫ u in t..t+h, v u` |
| `dqwAvg_sub` | **平均差商之差 = 差商的区间积分**（路线第 1 步的核心恒等式） |
| `dqwAvg_tendsto_ae` | 平均差商族沿 `h_k → 0` a.e. 收敛到 `v`（路线第 2 步前提） |
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

/-- 一维差商 `D^h v t = (v (t+h) - v t)/h`。

对应多维的 `diffQuot i h u` 在 `n = 1`、方向唯一时的形式（`translate i h x = x + h`）。 -/
noncomputable def dqwDQ1 (h : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ := (v (t + h) - v t) / h

/-- `v` 的变上限积分（基点 `0`）：ACL 路线中的 `V`。 -/
noncomputable def dqwPrim (v : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, v s

/-- 一维**平均差商**：`dqwAvg v h t = (dqwPrim v (t+h) - dqwPrim v t)/h`。

它是 `v` 在 `[t, t+h]` 上的平均值。与裸差商 `dqwDQ1` 不同，它对局部可积的 `v` 也是
**连续**的（见 `dqwAvg_continuous`），这正是 limsup 组装（模块 docstring 第二节第 2 步）
所需要的正则性。 -/
noncomputable def dqwAvg (v : ℝ → ℝ) (h t : ℝ) : ℝ := (dqwPrim v (t + h) - dqwPrim v t) / h

variable {v : ℝ → ℝ}

/-- 局部可积函数在每个有限区间上区间可积。 -/
theorem dqw_intervalIntegrable (hv : LocallyIntegrable v volume) (a b : ℝ) :
    IntervalIntegrable v volume a b := by
  have hbase := hv.integrableOn_isCompact (isCompact_uIcc (a := a) (b := b))
  have hsub : Set.Ioc a b ⊆ Set.uIcc a b := by
    intro x hx
    rw [Set.mem_Ioc] at hx
    simp only [Set.mem_uIcc]
    exact Or.inl ⟨le_of_lt hx.1, hx.2⟩
  have hsub2 : Set.Ioc b a ⊆ Set.uIcc a b := by
    intro x hx
    rw [Set.mem_Ioc] at hx
    simp only [Set.mem_uIcc]
    exact Or.inr ⟨le_of_lt hx.1, hx.2⟩
  exact ⟨hbase.mono_set hsub, hbase.mono_set hsub2⟩

/-- 变上限积分连续（`intervalIntegral.continuous_primitive`）。 -/
theorem dqwPrim_continuous (hv : LocallyIntegrable v volume) : Continuous (dqwPrim v) :=
  intervalIntegral.continuous_primitive (dqw_intervalIntegrable hv) 0

/-- **平均差商连续**：`t ↦ dqwAvg v h t` 连续。

这是 limsup 组装（把 `w t := limsup_k dqwAvg v h_k t` 当作逐点极限）需要的正则性；
裸差商 `dqwDQ1 h v` 一般不可测/不连续。 -/
theorem dqwAvg_continuous (hv : LocallyIntegrable v volume) (h : ℝ) :
    Continuous (dqwAvg v h) := by
  have hc : Continuous (dqwPrim v) := dqwPrim_continuous hv
  have h1 : Continuous fun t : ℝ => dqwPrim v (t + h) := hc.comp (continuous_id.add continuous_const)
  exact h1.sub hc |>.div_const h

/-- 变上限积分的差是区间积分：`dqwPrim v (t+h) - dqwPrim v t = ∫ u in t..t+h, v u`。 -/
theorem dqwPrim_sub (hv : LocallyIntegrable v volume) (t h : ℝ) :
    dqwPrim v (t + h) - dqwPrim v t = ∫ u in t..(t + h), v u := by
  have h1 : (∫ u in (0:ℝ)..t, v u) + (∫ u in t..(t + h), v u) = ∫ u in (0:ℝ)..(t + h), v u :=
    intervalIntegral.integral_add_adjacent_intervals (dqw_intervalIntegrable hv 0 t)
      (dqw_intervalIntegrable hv t (t + h))
  simp only [dqwPrim]
  linarith

/-- **ACL 路线第 1 步的核心恒等式**：平均差商之差等于差商在 `[s,t]` 上的积分

`dqwAvg v h t - dqwAvg v h s = ∫ u in s..t, D^h v u`。

它把「平均差商的差」换成「裸差商的区间积分」，从而可以把差商的 `L^r` 界经 Hölder 不等式
变成平均差商族的**统一 Hölder 界**（模块 docstring 第二节第 1 步）。

证明：`dqwPrim_sub` 给出两个端点的区间积分；再由
`intervalIntegral.integral_add_adjacent_intervals` 把
`∫_s^{t+h}` 拆成 `∫_s^t + ∫_t^{t+h}` 与 `∫_s^{s+h} + ∫_{s+h}^{t+h}`，
并用 `intervalIntegral.integral_comp_add_right` 把 `∫_{s+h}^{t+h}` 换元为 `∫_s^t v(u+h)`。 -/
theorem dqwAvg_sub (hv : LocallyIntegrable v volume) {h : ℝ} (_hh : h ≠ 0) (s t : ℝ) :
    dqwAvg v h t - dqwAvg v h s = ∫ u in s..t, dqwDQ1 h v u := by
  have hint := dqw_intervalIntegrable hv
  have hA : dqwPrim v (t + h) - dqwPrim v t = ∫ u in t..(t + h), v u := dqwPrim_sub hv t h
  have hB : dqwPrim v (s + h) - dqwPrim v s = ∫ u in s..(s + h), v u := dqwPrim_sub hv s h
  have e1 : (∫ u in s..t, v u) + (∫ u in t..(t + h), v u) = ∫ u in s..(t + h), v u :=
    intervalIntegral.integral_add_adjacent_intervals (hint s t) (hint t (t + h))
  have e2 : (∫ u in s..(s + h), v u) + (∫ u in (s + h)..(t + h), v u) =
      ∫ u in s..(t + h), v u :=
    intervalIntegral.integral_add_adjacent_intervals (hint s (s + h)) (hint (s + h) (t + h))
  have e3 : (∫ u in s..t, v (u + h)) = ∫ u in (s + h)..(t + h), v u :=
    intervalIntegral.integral_comp_add_right (f := v) (a := s) (b := t) (d := h)
  have hIntShift : IntervalIntegrable (fun u : ℝ => v (u + h)) volume s t := by
    simpa using (hint (s + h) (t + h)).comp_add_right h
  have e4 : (∫ u in s..t, dqwDQ1 h v u) = (∫ u in s..t, (v (u + h) - v u)) / h := by
    rw [show dqwDQ1 h v = fun u => (v (u + h) - v u) * (1 / h) from by
      funext u; simp [dqwDQ1, div_eq_mul_inv]]
    rw [intervalIntegral.integral_mul_const]
    ring
  have e5 : (∫ u in s..t, (v (u + h) - v u)) =
      (∫ u in s..t, v (u + h)) - ∫ u in s..t, v u :=
    intervalIntegral.integral_sub hIntShift (hint s t)
  have key : (∫ u in t..(t + h), v u) - (∫ u in s..(s + h), v u) =
      (∫ u in s..t, v (u + h)) - ∫ u in s..t, v u := by
    rw [e3]
    linarith
  have hfin : dqwAvg v h t - dqwAvg v h s =
      ((∫ u in t..(t + h), v u) - ∫ u in s..(s + h), v u) / h := by
    rw [dqwAvg, dqwAvg, hA, hB, div_sub_div_same]
  rw [hfin, key, e4, e5]


/-- **平均差商族沿 `h → 0` 逐点收敛到 `v`（a.e.）**。

由 Lebesgue 微分定理（`LocallyIntegrable.ae_hasDerivAt_integral`）：对 a.e. `t`，
`x ↦ ∫ s in 0..x, v s` 在 `t` 处可微且导数为 `v t`；再用
`HasDerivAt.tendsto_slope_zero` 沿斜率 `h k → 0`（且 `h k ≠ 0`）取极限。

这是 limsup 组装（模块 docstring 第二节第 2 步）的前提之一：`W_k → v` a.e.。 -/
theorem dqwAvg_tendsto_ae (hv : LocallyIntegrable v volume) {h : ℕ → ℝ}
    (hh : ∀ k, h k ≠ 0) (h0 : Tendsto h atTop (nhds (0 : ℝ))) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun k => dqwAvg v (h k) t) atTop (nhds (v t)) := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (f := v) hv] with t ht
  have h1 : HasDerivAt (dqwPrim v) (v t) t := ht 0
  have hs := h1.tendsto_slope_zero
  have h' : Tendsto (fun k => h k) atTop (nhdsWithin (0 : ℝ) {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨h0, Filter.Eventually.of_forall (fun k => by simpa using hh k)⟩
  have := hs.comp h'
  simpa [Function.comp_def, dqwAvg, dqwPrim, smul_eq_mul, div_eq_mul_inv, mul_comm] using this


end LeanProject.PDE
