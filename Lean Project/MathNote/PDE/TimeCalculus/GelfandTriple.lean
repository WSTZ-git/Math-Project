/-
Copyright (c) 2026 LeanProject. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanProject
-/
import MathNote.PDE.TimeCalculus.MollifyGelfand

/-!
# Gelfand 三元组 `H^1_0(U) ⊂ L²(U) ⊂ H^{-1}(U)` 的「更多微积分」：路线 A

对应 Evans《偏微分方程》§5.9.2 定理 3（`theorem:ch05-更多微积分`，
本工程中为 `otherSpaces.moreCalculus`）。

## 一、为什么放弃「`V` 值磨光 + Cauchy 估计」路线

上一轮的计划是：在 `V = H^1_0(U)` 中磨光 `u`，用 `h1z_cauchy_estimate_uniform`
取 `C([0,T];L²)` 的 Cauchy 列，再由 `h1z_energy_estimate` 过渡到能量恒等式。
该路线在**边界处**本质失效，两条硬证据：

1. **边界修正项发散**。零延拓后磨光，`ι(U_ε'(t))` 在 `t ↓ 0` 附近多出
   `ρ_ε(t) • Vt 0` 一项（`Vt 0 = ι(u(0)) ∈ V*` 是迹，见下）。
   `t ↦ ρ_ε(t) • ψ` 的 `L²(0,T;V*)` 范数平方为
   `‖ψ‖² ∫_0^ε ρ_ε(t)² dt`；而 `ρ_ε(t) = ε⁻¹ρ_1(t/ε)` 给出
   `∫_0^ε ρ_ε² = ε⁻¹ ∫_0^1 ρ_1²`，故范数 `≈ ε^{-\frac{1}{2}}‖ρ_1‖_{L²}‖ψ‖ → ∞`。
   因此磨光列在 `W^{1,2}(0,T;V*)` 中**不**Cauchy，`h1z_cauchy_estimate_uniform`
   的右端（`‖w' - z'‖_{L²(0,T;V*)}`）无界。
2. **`C_c^∞(0,T;V)` 在 `W^{1,2}(0,T;V,V*)` 中不稠密**（只稠密于 `W^{1,2}_0`）。
   检验函数紧支这一条件不能把边界项抹掉：`ζ ∈ C_c^∞(0,T)` 只能保证
   `ζ ρ_ε ≡ 0`（当 `ε` 小于 `ζ` 到端点的距离时），不能保证磨光曲线本身收敛。
   标量反例：`V = H = V* = ℝ`、`T = 1`、`u = 1_{(0,1)}`、`v = 0`，
   则 `U_ε'(t) = ρ_ε(t) ≠ 0` 而 `(ρ_ε * v)(t) = 0`。

## 二、路线 A：`V*` 值连续代表元（本文件交付）

关键观察：Thm 3 的 (i)(ii) 只需要**弱导数落在 `V*`**，而
`ι ∘ u : ℝ → V*` 属于 `W^{1,2}(0,T;V*)` 是**已证**的
（`h1z_gelfand_memW1pTime`，弱导数 `F(t) = h1zVStarRep Ω (v t)`）。
于是把一般 Banach 空间值的微积分定理 `osp_w1pTime_calculus` 实例化到
`X = V*`，就得到：

* `gt_vstar_continuous_rep`：**`V*` 值连续代表元 `Vt`**，满足
  `Vt =ᵐ ι ∘ u`、`Vt` 在 `[0,T]` 上绝对连续、**微积分基本定理**
  `Vt t = Vt s + ∫_s^t F`（`0 ≤ s ≤ t ≤ T`）、a.e. `Vt' = F`、
  极大值估计 `‖Vt t‖ ≤ C‖(ι∘u, F)‖_{W^{1,2}(0,T;V*)}`。
  特别地**迹 `Vt 0`、`Vt T` 存在**（这是 Evans 论证中 `u(0)`、`u(T)` 的严格替代）；
* `gt_vstar_eq_trace_add_integral`：`Vt t = Vt 0 + ∫_0^t F`；
* `gt_vstar_apply_h1zMk_ae`：`Vt t (h1zMk ⟨w,hw⟩) = ∫_Ω u(t)·w` a.e.。

即：**Route A 的前半段（`V*` 连续代表元 + 迹）已完成且零 `sorry`。**

## 三、剩余缺口的精确描述

**(a) 全区间精确公式**（Route A 后半段）。数学上成立且已有纸面证明：

`ι(U_ε'(t)) = ∫_{s∈(0,T)} ρ_ε(t-s) • F(s) ds + ρ_ε(t) • Vt 0 - ρ_ε(t-T) • Vt T`
（对**每个** `t`；`t ∈ (ε,T-ε)` 时两个边界项为零，退化为已证的
`h1z_gelfand_mollifyTime_deriv_eq`）。

纸面证明（三步，全部依赖已就绪的砖块）：

1. `ι(U_ε'(t)) = ∫_{s∈(0,T)} ρ_ε'(t-s) • ι(U(s)) ds`
   （`osp_gelfandEmbed_integral_smul` + 零延拓限制到 `(0,T)`）；
2. 用 `Vt =ᵐ ι ∘ u` 把 `ι(U(s))` 换成 `Vt(s)`；
3. 取 `φ(s) = ρ_ε(t-s)`（`φ' = -ρ_ε'(t-s)`），对 `w = Vt`、`w' = F` 用**分部积分**
   `∫_0^T (φ' • Vt + φ • F) = φ(T) • Vt T - φ(0) • Vt 0`，
   再由 `Vt` 的 FTC 表示 `Vt t = Vt 0 + ∫_0^t F` 得到绝对连续性与 a.e. 导数
   （`osp_absolutelyContinuousOnInterval_of_eq_add_intervalIntegral`、
   `osp_integral_deriv_eq_sub`）。

**本轮实测的阻塞（编码层，非数学层）**：在 `V* = H1ZeroSpace Ω →L[ℝ] ℝ` 上，
`Integrable` 的 `ContinuousENorm` 参数有**两条互不统一的实例路径**：
`GelfandDeriv.osp_vstarContinuousENorm`（项目补丁，
`eNorm = ENNReal.ofNNReal ‖x‖₊`）与 `SeminormedAddGroup.toESeminormedAddMonoid`
派生出的那条。于是 `Integrable.mono'` 的结论
（派生路径）与显式写出的假设类型（补丁路径）**不同一**，`exact` 失败
（实测：`GT_v7.lean:121` "Type mismatch ... `SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm`
vs `osp_vstarContinuousENorm`"）。同一现象还使
`AbsolutelyContinuousOnInterval` 在 `V*` 上出现
`ContinuousLinearMap.toPseudoMetricSpace` 与 `SeminormedAddGroup.toPseudoMetricSpace`
两条路径，令 `hac.uniformContinuousOn` 无法在同一文件中复用
（实测：`GT_v8` 前的 22:57 版本 `GelfandTriple.lean:276`）。
**可行的修补方向**（下一轮）：把分部积分**逐点对偶化**——对每个
`W : H1ZeroSpace Ω` 用连续线性泛函 `· W` 把一切压到标量
（`s ↦ Vt s W` 的 AC、导数 `F s W`、标量 FTC），最后用
`ContinuousLinearMap.ext` 合一；代价是 `ContinuousLinearMap.integral_apply`
仍需要 `V*` 值的 `Integrable`，故须先用 `Integrable.mono'` 建立**同一条**
实例路径（不要在 `have` 上写类型标注，让路径由 `mono'` 决定）。

**(b) 能量恒等式（Thm 3 (ii)）**。全区间公式到手后，路线为：

1. 对 `V` 值磨光曲线 `u_ε` 用链式法则
   `d/dt ‖h1zToL2 (u_ε t)‖² = 2⟨ι(u_ε'(t)), u_ε(t)⟩`
   （即 `h1z_energy_estimate` 的逐点形式，`HasDerivAt.norm_sq`）；
2. 代入 (a) 的公式。**注意：`ζ` 的紧支集不能把边界项抹掉**——
   `supp ζ ⊆ Ioo 0 T` 只把支撑关在开区间内，`inf (supp ζ)` 仍可为 `0`
   （例：`ζ(x) = x·φ(x)`，`φ` 是 `(0,1)` 内的 bump，则 `supp ζ = (0,1)`），
   此时 `supp ζ ∩ (0, ε) ≠ ∅`，`ρ_ε` 与 `ζ` 在端点层重叠。正确做法是**证明**
   边界项 `∫_t ζ(t) · (ρ_ε(t) • Vt 0 - ρ_ε(t-T) • Vt T)(u_ε t) dt` 是
   `O(√ε) → 0`：由 `ζ(0) = ζ(T) = 0` 与 `ζ` 在端点的 Lipschitz 界，
   换元 `t = ε s` 得 `∫|ζ(ε s) ρ(s)| ds = O(ε)`、`∫|ζ(ε s) ρ(s)|² ds = O(ε)`。
   于是
   `∫_0^T ζ' ‖u_ε‖² = -2 ∫_0^T ζ ⟨(ρ_ε * F)(t), u_ε(t)⟩ + O(√ε)`；
3. 令 `ε ↓ 0`：左端用 `u_ε → u`（`L²(0,T;V)`，已证
   `h1z_tendsto_eLpNorm_mollify_bump`）与 `‖·‖²` 的 `L¹` 收敛；
   右端拆成
   `∫ζ⟨ρ_ε*F - F, u_ε⟩ + ∫ζ⟨F, u_ε - u⟩ + ∫ζ⟨F,u⟩`，
   第二、三项由 `u_ε → u` 消失，**第一项需要 `ρ_ε * F → F` 于 `L²(0,T;V*)`**；
4. 得到分布意义下的恒等式 `(‖u‖²)' = 2⟨F,u⟩`，再由「`L¹` 函数的分布导数
   属于 `L¹` ⟹ 有绝对连续代表元且 a.e. 导数等于之」升级为 Thm 3 (ii)。

**因此 `moreCalculus` 剩余的真实缺口只有两处**：
(i) 上面的实例路径修补（编码层，机械）；
(ii) `L²(0,T;V*)` 中的磨光收敛 `‖ρ_ε * F - F‖_{L²(0,T;V*)} → 0`
（解析层，标准：`V*` 值 `L²` 函数的平移连续性 + Young 不等式；
`MollifyELp.lean` 已有 `V` 值版本可仿写）。

## 约定

`V = H1ZeroSpace Ω`、`V* = H1ZeroSpace Ω →L[ℝ] ℝ`、`H = L²(Ω)`；
`ι = osp_gelfandEmbed Ω : V →L[ℝ] V*`，`ι W = (W' ↦ ⟪W, W'⟫_{L²})`；
`F(t) = h1zVStarRep Ω (v t) : V*` 是 `u'(t) ∈ H^{-1}` 的 bundled 形式。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace otherSpaces

/-! ## 一、`V*` 值连续代表元（路线 A 的核心装置） -/

/-- **`V*` 值连续代表元**（路线 A 的核心装置）。

设 `u ∈ L²(0,T;H^1_0(U))`、`u' = v ∈ L²(0,T;H^{-1}(U))`（弱导数意义，
`HasWeakDerivTimeHneg1`）。则 `V*` 值曲线 `t ↦ ι(u(t))` 具有**连续代表元**
`Vt : ℝ → V*`，满足

* `Vt` 在 `[0,T]` 上连续（`MemCTime`），特别地**迹 `Vt 0`、`Vt T` 存在**；
* `Vt =ᵐ ι ∘ u`（在 `(0,T)` 上）；
* **微积分基本定理**：`Vt t = Vt s + ∫_s^t F`（`0 ≤ s ≤ t ≤ T`）；
* `Vt` 在 `[0,T]` 上绝对连续；
* a.e. `t ∈ [0,T]`：`HasDerivAt Vt (F t) t`；
* 极大值估计 `‖Vt t‖ ≤ C · ‖(ι∘u, F)‖_{W^{1,2}(0,T;V*)}`。

证明：`ι ∘ u ∈ W^{1,2}(0,T;V*)`（`h1z_gelfand_memW1pTime`，弱导数
`t ↦ h1zVStarRep Ω (v t)`），把一般 Banach 空间值的微积分定理
`osp_w1pTime_calculus` 实例化到 `X = V*` 即得。

这是 Evans 定理 3 (i) 在 `V*` 尺度的精确对应：Evans 直接断言
`u ∈ C([0,T];L²)`，而本编码下先得到的是 `ι ∘ u ∈ C([0,T];V*)`。
两者的差别正是 `moreCalculus` 剩余要做的事（见文件头的缺口分析）。 -/
theorem gt_vstar_continuous_rep {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v) :
    ∃ Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ), MemCTime T Vt ∧
      (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
        =ᵐ[volume.restrict (Set.Ioo 0 T)] Vt ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        Vt t = Vt s + ∫ τ in s..t, h1zVStarRep Ω (v τ)) ∧
      AbsolutelyContinuousOnInterval Vt 0 T ∧
      (∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → HasDerivAt Vt (h1zVStarRep Ω (v t)) t) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
        ‖Vt t‖ ≤ C * w1pTimeNorm 2 T (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
          (fun t => h1zVStarRep Ω (v t)) :=
  osp_w1pTime_calculus (X := H1ZeroSpace Ω →L[ℝ] ℝ) hT (p := 2) (by norm_num) (by simp)
    (h1z_gelfand_memW1pTime hu hv hderiv) (h1z_gelfand_hasWeakDerivTime hu hv hderiv)
    (h1z_memLpTime_vstarRep hv)

/-- **`V*` 值代表元的迹**：`Vt t = Vt 0 + ∫_0^t F`。

把 `gt_vstar_continuous_rep` 的微积分基本定理取 `s = 0`，即得「`Vt 0` 是
整条曲线的起点」这一形式：`Vt 0` 就是 Evans 记号下的 `ι(u(0))`（差一个零测集），
但从编码上它只是一个 `V*` 元素，**不必**是某个 `H^1_0` 元素的像
（这正是边界修正项 `ρ_ε(t) • Vt 0` 只能留在 `V*` 中的原因）。 -/
theorem gt_vstar_eq_trace_add_integral {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hFTC : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      Vt t = Vt s + ∫ τ in s..t, h1zVStarRep Ω (v τ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Vt t = Vt 0 + ∫ τ in (0:ℝ)..t, h1zVStarRep Ω (v τ) :=
  hFTC 0 t le_rfl ht.1 ht.2

/-- **`Vt` 在 `H^1_0` 元素上的求值**：在 `(0,T)` 上 a.e. 有
`Vt t (h1zMk ⟨w, hw⟩) = ∫_Ω u(t)·w`。

这是 `Vt` 作为「`L²` 内积算子」的具体求值公式，也是把 `Vt t` 与标量函数
`t ↦ (u(t),w)_{L²}` 联系起来的桥：它对每个 `w ∈ H^1_0` 把 `Vt` 的取值
化为标量 `L²` 配对，从而 (a) 中「逐点对偶化」的修补方向有了入口。 -/
theorem gt_vstar_apply_h1zMk_ae {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hae : (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      =ᵐ[volume.restrict (Set.Ioo 0 T)] Vt)
    (hwkp : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemWkp0On 2 1 Ω (u t))
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkp0On 2 1 Ω w) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Vt t (h1zMk Ω ⟨w, hw⟩) = ∫ x in Ω, u t x * w x := by
  filter_upwards [hae, hwkp] with t ht hwt
  rw [← ht, h1zMkTime_eq hwt, osp_gelfandEmbed_apply_h1zMk hwt ⟨w, hw⟩]

end otherSpaces

end LeanProject.PDE
