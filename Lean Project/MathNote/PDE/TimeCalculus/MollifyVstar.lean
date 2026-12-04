/-
Copyright (c) 2026 LeanProject. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanProject
-/
import MathNote.PDE.TimeCalculus.MollifyELp
import MathNote.PDE.TimeCalculus.GelfandTriple

/-!
# `V*` 值时间磨光：`‖ρ_ε * F - F‖_{L²(0,T;V*)} → 0`（Evans §5.9 `moreCalculus`）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更多微积分` 的证明）。

## 一、本文件在 `moreCalculus` 证明中的位置

`moreCalculus`（Evans 定理 3 的 `H^1_0 ⊂ L² ⊂ H^{-1}` 情形）在路线 A 下的
最后一块**解析**输入是：把 `V*` 值弱导数
`F(t) = h1zVStarRep Ω (v t) ∈ V* = H1_0(Ω) →L[ℝ] ℝ` 做时间磨光后，
在 `L²(0,T;V*)` 中收敛到自己：

`‖ρ_ε * F - F‖_{L²(0,T;V*)} → 0`（`ε ↓ 0`）。

它出现在能量恒等式的极限过程：`∫₀^T ζ(t)⟨(ρ_ε * F)(t), u_ε(t)⟩ dt` 拆成
`∫ ζ⟨ρ_ε*F - F, u_ε⟩ + ∫ ζ⟨F, u_ε - u⟩ + ∫ ζ⟨F, u⟩`，
第二、三项由 `u_ε → u` 于 `L²(0,T;V)` 消失，**第一项正是本定理**。

## 二、为什么这一条在 `V*` 上不需要新的分析

`V* = H1ZeroSpace Ω →L[ℝ] ℝ` 是**完备实赋范空间**，而
`LpTimeDense.lean`（稠密性 + 平移连续性）与 `MollifyELp.lean`
（磨光曲线的连续性、`eLpNorm` 收敛）的结论**全部在抽象赋范空间 `X` 上陈述**。
因此本节不做任何新的 ε 论证，只把那些结论实例化到 `X = V*`：

1. `L²(0,T;V*)` 的**平移连续性**：
   `osp_tendsto_eLpNorm_sub_translation_restrict`（`X = V*`），输入
   `MemLpTime 2 T F`，即 `h1z_memLpTime_vstarRep`；
2. 磨光核 `ospKernel ε` 的四条初等性质（非负、一致界、支集、`∫ = 1`、连续）
   已在 `MollifyL2.lean` 中对具体核证出；
3. 于是 `osp_tendsto_eLpNorm_mollify_restrict`（`X = V*`）直接给出
   `‖(ρ_ε * F₀) - F₀‖_{L²(0,T;V*)} → 0`，其中 `F₀ = ospTimeZeroExtend T F`
   是 `F` 在 `(0,T)` 外的零延拓（磨光在整个 `ℝ` 上做）。

## 三、实例路径说明（为什么不重写证明）

`V*` 上 `Integrable` / `AbsolutelyContinuousOnInterval` / `ContinuousOn` 的
`ContinuousENorm`、`PseudoMetricSpace` 参数在本版 mathlib 中存在**多条互不统一的
实例路径**（`GelfandDeriv.osp_vstarContinuousENorm` 是工程补丁，
而 `SeminormedAddGroup.toESeminormedAddMonoid` 会派生出另一条）。
本节刻意**只使用**不触碰这些实例的引理：`LpTimeDense.lean` 的平移连续性用
「一致连续 + 紧支撑」而非控制收敛，`MollifyELp.lean` 的 `eLpNorm` 收敛用
`eLpNorm_nnreal_pow_eq_lintegral` 而非 `Integrable`。因此实例化到 `V*` 时
不会触发上述路径冲突（本文件编译验证了这一点）。

## 四、本文件交付的定义与定理（全部零 `sorry`）

| 名称 | 内容 |
|---|---|
| `h1zVStarZeroExtend` | `F(t) = h1zVStarRep Ω (v t)` 在 `(0,T)` 外的**零延拓**（磨光的输入） |
| `h1zVStarMollify` | `V*` 值磨光曲线 `ρ_ε * F` |
| `h1z_vstar_tendsto_eLpNorm_sub_translation` | `V*` 值曲线的**平移连续性**（`L²(ℝ;V*)` 零延拓形式） |
| `h1z_vstar_continuous_mollify` | 一般核族下 `t ↦ (ρ * F)(t)` 的**连续性** |
| `h1z_vstar_tendsto_eLpNorm_mollify` | 一般核族下的 `‖ρ_ε * F - F‖_{L²(0,T;V*)} → 0` |
| `h1z_vstar_tendsto_eLpNorm_mollify_bump` | 具体核 `ospKernel` 的上述收敛（`moreCalculus` 直接使用） |
| `osp_eLpNorm_le_add_eLpNorm_sub` | 三角不等式 `‖A‖ ≤ ‖A - B‖ + ‖B‖` |

## 约定

`V* = H1ZeroSpace Ω →L[ℝ] ℝ`；`F(t) = h1zVStarRep Ω (v t)`；
`ρ_ε = ospKernel ε`（`MollifyL2.ospBump ε` 的归一化）。
-/

/-!
## 五、本文件在 `moreCalculus` 剩余工作中的位置（给下一轮的精确交接）

本文件交付的是 `moreCalculus` 两个剩余缺口中**解析的那个**
（`‖ρ_ε * F - F‖_{L²(0,T;V*)} → 0`）。`moreCalculus` 本身仍是 `sorry`，
剩余工作是纯「取极限 + 编码」的机械链，按依赖顺序：

**(1) 磨光层面已证的两条极限输入**（都在本工程内、零 `sorry`）：

* `h1z_tendsto_eLpNorm_mollify_bump`（`MollifyELp.lean`）：`u_ε → u` 于 `L²(0,T;V)`；
* `h1z_vstar_tendsto_eLpNorm_mollify_bump`（本文件）：`F_ε → F` 于 `L²(0,T;V*)`。

**(2) 对偶化（逐点 → 标量）**。对 `W : H1ZeroSpace Ω`，`s ↦ Vt s W` 满足
`AbsolutelyContinuousOnInterval`、a.e. 导数 `F s W`、标量 FTC
`Vt t W = Vt s W + ∫_τ F τ W`。这些**不要**通过 `V*` 层面的
`AbsolutelyContinuousOnInterval` 引理（其 `PseudoMetricSpace` 实例路径与标量侧不同一），
而应直接从 `hac`/`hderiv` 的定义展开、用
`|Vt x W - Vt y W| ≤ ‖W‖ * ‖Vt x - Vt y‖` 与控制收敛/标量 FTC 得到。

**(3) 能量恒等式（分布形式）**。关键观察：**不需要**全区间精确公式
`ι(U_ε'(t)) = ∫ ρ_ε(t-s) • F(s) ds + ρ_ε(t) • Vt 0 - ρ_ε(t-T) • Vt T`。
代替做法是把 `∫_t ζ(t) (ι(U_ε'(t)))(u_ε t) dt` 写成 `(t,s)` 上的二重积分
（内层 `ι(U_ε'(t)) = ∫_s ρ_ε'(t-s) • ι(U s) ds`，来自 `MollifyGelfand.lean`
的 `osp_gelfandEmbed_integral_smul`，对**每个** `t` 成立、无边界项），
再对固定的 `t` 关于 `s` 分部积分（用 (2) 的标量 FTC，取 `Vt` 代表元，
用 `Vt =ᵐ ι∘U` 换掉 `ι(U s)`）。此时两个边界项是
`ρ_ε(t) • (Vt 0)` 与 `ρ_ε(t-T) • (Vt T)` 与 `ζ(t)` 的乘积。
**这两项不能靠「取 `ε < dist(supp ζ, {0,T})`」消掉**（早先的审计在此处有误）：
`supp ζ ⊆ Ioo 0 T` 只把支撑关在开区间内，`inf (supp ζ)` 仍可为 `0`
（例 `ζ(x) = x·φ(x)`，`φ` 为 `(0,1)` 内的 bump），此时 `supp ζ ∩ (0,ε) ≠ ∅`。
必须**证明**它是 `O(√ε) → 0`：由 `ζ(0) = ζ(T) = 0` 与 `ζ` 在端点的 Lipschitz 界，
换元 `t = ε s` 得 `∫|ζ(ε s) ρ(s)| ds = O(ε)` 与 `∫|ζ(ε s) ρ(s)|² ds = O(ε)`。于是
`∫₀^T ζ'(t) ‖u_ε(t)‖²_{L²} dt = -2∫₀^T ζ(t) (F_ε(t))(h1zMkTime (u_ε t)) dt`
（`u_ε = h1zMollifyTime T (ospKernel ε) u`，链式法则来自 `MollifyDeriv.lean`）。

**(4) 取 `ε ↓ 0`**。左端用 `‖u_ε‖² → ‖u‖²` 于 `L¹(0,T)`
（Hölder：`‖‖u_ε‖² - ‖u‖²‖₁ ≤ ‖‖u_ε‖ - ‖u‖‖₂ ‖‖u_ε‖ + ‖u‖‖₂`，
`‖u_ε‖_{L²(0,T;L²)}` 最终有界），右端拆成
`∫ ζ (F_ε - F)(u_ε) + ∫ ζ F(u_ε - u) + ∫ ζ F(u)`：
第一项用 (1) 的 `F_ε → F` 与 `u_ε` 的 `L²` 有界性（Hölder），第二项用 `u_ε → u`。
得到 `∀ ζ ∈ C_c^∞(0,T)`：`∫ ζ' ‖u‖² = -2∫ ζ (F)(u)`。

**(5) 升级为 (ii)**。由 (4) 的分布恒等式得 `t ↦ ‖u(t)‖²_{L²}` 的 a.e. 相等代表元
绝对连续、a.e. 导数为 `2 (F t)(h1zMkTime (u t)) = 2 v t (ut t)`（再用
`h1zMkTime` 的 a.e. 相等把 `F t` 的取值化为 `v t` 在 `ut t` 上的值），
以及 `C([0,T];L²)` 的连续性（`u_ε` 的 Cauchy 估计 `h1z_cauchy_estimate_uniform`
+ Hölder）与极大值估计（`gt_vstar_continuous_rep` 的 `C · w1pTimeNorm` 界，
再用 `‖·‖_{L²} ≤ ‖·‖_V` 与 `‖F‖_{V*} ≤ (n+1)‖v‖_{H^{-1}}` 换算）。

**已知的 Lean 层小障碍**：本文件中「磨光曲线最终有界」
（`eLpNorm (h1zVStarMollify ε) ≤ eLpNorm F + 1`，`ε` 小）与
`MemLp` 的两条便利引理没有保留——对局部假设
`h : Tendsto (fun ε => eLpNorm (fun t => ...) 2 μ) (𝓝[>] 0) (𝓝 0)` 使用
`ENNReal.tendsto_nhds_zero.mp h` 时，`whnf` 在 `V*` 的大函数项上心跳超时
（实测 4M 心跳仍超时；同样的模式在 `MollifyELp.lean` 的 `∫⁻` 版本上正常）。
它们只是 `eLpNorm_add_le` + 收敛性的直接推论，第 (4) 步若要严格的「最终有界」
可用 `eLpNorm (F_ε) ≤ eLpNorm (F_ε - F) + eLpNorm F` 与 `Tendsto` 的
`∀ a > 0, ∀ᶠ ... ≤ a` 形式（`Tendsto.eventually` 的显式 filter 形式）绕过，
或把「最终有界」直接并入收敛定理的结论（合取）以避免对局部假设做逆推。

-/

open MeasureTheory Filter
open scoped Topology ENNReal Pointwise

namespace LeanProject.PDE

namespace otherSpaces

variable {n : ℕ}

-- 磨光核的支集/界论证与 `eLpNorm` 的 `ℝ≥0∞` 算术需要较高的心拍上限；
-- `V*` 上的算子范数还涉及较重的实例合成。
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
-- 证明中 `haveI` 与 `have` 无区别（proof irrelevance），风格 linter 无意义。
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-! ## 一、`V*` 值弱导数的零延拓与磨光（定义） -/

/-- **`V*` 值弱导数的零延拓**：`F(t) = h1zVStarRep Ω (v t)`（`v t ∈ H^{-1}(Ω)` 的
bundled 形式）在 `(0,T)` 外取 `0`。

磨光 `ρ_ε * F` 在整个 `ℝ` 上做，边界效应由零延拓编码；这与 `V` 值磨光
（`MollifyELp.h1zMollifyTime` 的零延拓）完全平行。 -/
noncomputable def h1zVStarZeroExtend (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ) :=
  ospTimeZeroExtend T (fun s => h1zVStarRep Ω (v s))

/-- 零延拓在 `(0,T)` 内等于 `F`。 -/
theorem h1zVStarZeroExtend_of_mem {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    h1zVStarZeroExtend Ω T v t = h1zVStarRep Ω (v t) :=
  ospTimeZeroExtend_of_mem ht

/-- 零延拓在 `(0,T)` 外为零。 -/
theorem h1zVStarZeroExtend_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} {t : ℝ} (ht : t ∉ Set.Ioo 0 T) :
    h1zVStarZeroExtend Ω T v t = 0 :=
  ospTimeZeroExtend_of_notMem ht

/-- **零延拓的 `L²` 归属**：若 `F ∈ L²(0,T;V*)`，则其零延拓属于
`L²(ℝ;V*)`，从而（限制回 `(0,T)`）属于 `L²(0,T;V*)`。 -/
theorem h1zVStarZeroExtend_memLp {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemL2Hneg1Time Ω T v) :
    MemLpTime 2 T (h1zVStarZeroExtend Ω T v) :=
  (osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_vstarRep hv)).mono_measure
    Measure.restrict_le_self

/-- **`V*` 值磨光曲线** `ρ_ε * F`：`t ↦ ∫ s, ρ_ε (t - s) • F₀(s) ds`，
其中 `F₀ = h1zVStarZeroExtend Ω T v` 是零延拓。 -/
noncomputable def h1zVStarMollify (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) (ε : ℝ) :
    ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ) :=
  ospTimeMollify (ospKernel ε) (h1zVStarZeroExtend Ω T v)

/-- 磨光曲线的求值形式（定义展开）。 -/
theorem h1zVStarMollify_apply {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} {ε t : ℝ} :
    h1zVStarMollify Ω T v ε t =
      ∫ s, ospKernel ε (t - s) • h1zVStarZeroExtend Ω T v s :=
  rfl

/-! ## 二、`V*` 值曲线的平移连续性 -/

/-- **`V*` 值弱导数的平移连续性**（`L²(ℝ;V*)` 的零延拓形式）。

设 `v ∈ L²(0,T;H^{-1}(Ω))`（`MemL2Hneg1Time`，其第 4 条已含
`t ↦ h1zVStarRep Ω (v t)` 的 `V*` 值强可测性）。则

`‖F₀(· - h) - F₀‖_{L²(ℝ;V*)} → 0`（`h → 0`），

其中 `F₀ = h1zVStarZeroExtend Ω T v`。

这是 `osp_tendsto_eLpNorm_sub_translation_restrict` 在 `X = V*` 的实例化：
`LpTimeDense.lean` 的该定理对任意完备实赋范空间值域成立，其证明只用
「连续紧支撑稠密 + 一致连续 + 紧支撑」与平移的测度不变性，
**不触碰 `V*` 上 `ContinuousENorm` / `PseudoMetricSpace` 的实例路径**。 -/
theorem h1z_vstar_tendsto_eLpNorm_sub_translation
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemL2Hneg1Time Ω T v) :
    Tendsto (fun h : ℝ => eLpNorm (fun t =>
      h1zVStarZeroExtend Ω T v (t - h) - h1zVStarZeroExtend Ω T v t) 2 volume)
      (𝓝 0) (𝓝 0) :=
  osp_tendsto_eLpNorm_sub_translation_restrict (X := H1ZeroSpace Ω →L[ℝ] ℝ)
    (h1z_memLpTime_vstarRep hv)

/-! ## 三、`V*` 值磨光曲线的连续性与磨光收敛 -/

/-- **`V*` 值磨光曲线连续**：若 `ρ` 非负、`ρ ≤ M`、`ρ` 在半径 `r` 外为零、`ρ` 连续，
则 `t ↦ ∫ s, ρ (t - s) • F₀(s) ds` 连续（`V*` 值）。

这是 `osp_continuous_ospTimeMollify`（`MollifyELp.lean`，抽象 `X` 版本）在
`X = V*` 的实例化。连续性同时给出磨光曲线的强可测性，后者是
`eLpNorm` 取有限值、进而 `MemLp` 成立的前提。 -/
theorem h1z_vstar_continuous_mollify
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemL2Hneg1Time Ω T v)
    {ρ : ℝ → ℝ} {r M : ℝ} (hr : 0 ≤ r)
    (hρ0 : ∀ h, 0 ≤ ρ h) (hρle : ∀ h, ρ h ≤ M) (hM0 : 0 ≤ M)
    (hρsupp : ∀ h : ℝ, r < |h| → ρ h = 0) (hρc : Continuous ρ) :
    Continuous (ospTimeMollify ρ (h1zVStarZeroExtend Ω T v)) :=
  osp_continuous_ospTimeMollify (X := H1ZeroSpace Ω →L[ℝ] ℝ) hr hρ0 hρle hM0 hρsupp hρc
    (osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_vstarRep hv))

/-- **`V*` 值磨光收敛**（一般核族，`L²(0,T;V*)` 中）。

对满足下列条件的核族 `ρ r : ℝ → ℝ`（`r > 0`）：
`0 ≤ ρ r`、`ρ r ≤ M r`、`r < |h| ⇒ ρ r h = 0`、`ρ r` 连续、`∫ ρ r = 1`，
有 `‖ρ r * F - F‖_{L²(0,T;V*)} → 0`（`r ↓ 0`）。

这是 `osp_tendsto_eLpNorm_mollify_restrict`（`MollifyELp.lean`，抽象 `X` 版本）
在 `X = V*` 的实例化；该定理的证明链是
「`MollifyL2.osp_tendsto_lintegral_eNorm_sq_mollify`（点态范数压缩 + Tonelli 换元
+ 平移连续性）→ rpow 算术」，全程只用 `eLpNorm` 与 `∫⁻`，不经过 `Integrable`，
故在 `V*` 上不存在实例路径问题。 -/
theorem h1z_vstar_tendsto_eLpNorm_mollify
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemL2Hneg1Time Ω T v)
    {ρ : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    (hρ0 : ∀ r, 0 < r → ∀ h, 0 ≤ ρ r h)
    (hρle : ∀ r, 0 < r → ∀ h, ρ r h ≤ M r)
    (hM0 : ∀ r, 0 < r → 0 ≤ M r)
    (hρsupp : ∀ r, 0 < r → ∀ h : ℝ, r < |h| → ρ r h = 0)
    (hρc : ∀ r, 0 < r → Continuous (ρ r))
    (hρ1 : ∀ r, 0 < r → ∫ h, ρ r h ∂volume = 1) :
    Tendsto (fun r : ℝ => eLpNorm (fun t =>
        ospTimeMollify (ρ r) (h1zVStarZeroExtend Ω T v) t -
          h1zVStarZeroExtend Ω T v t) 2
        (volume.restrict (Set.Ioo 0 T))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  osp_tendsto_eLpNorm_mollify_restrict (X := H1ZeroSpace Ω →L[ℝ] ℝ)
    hρ0 hρle hM0 hρsupp hρc hρ1
    (osp_memLp_ospTimeZeroExtend_iff.mpr (h1z_memLpTime_vstarRep hv))

/-- **`V*` 值磨光收敛**（具体核 `ospKernel ε`，即 `moreCalculus` 实际使用的形式）。

`‖ρ_ε * F - F‖_{L²(0,T;V*)} → 0`（`ε ↓ 0`），其中 `ρ_ε = ospKernel ε`
是 `ContDiffBump.normed` 的缩放版（`MollifyL2.ospBump ε` 的归一化）。

这是能量恒等式取极限时**唯一**需要的解析输入（见文件头第一节）。 -/
theorem h1z_vstar_tendsto_eLpNorm_mollify_bump
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemL2Hneg1Time Ω T v) :
    Tendsto (fun ε : ℝ => eLpNorm (fun t =>
        h1zVStarMollify Ω T v ε t - h1zVStarZeroExtend Ω T v t) 2
        (volume.restrict (Set.Ioo 0 T))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  h1z_vstar_tendsto_eLpNorm_mollify hv
    (fun ε _ h => ospKernel_nonneg ε h) (fun ε _ h => ospKernel_le h)
    (fun ε _ => ospBump_integral_nonneg ε)
    (fun ε hε h hh => ospKernel_eq_zero_of_rOut_lt hε hh)
    (fun ε _ => ospKernel_continuous ε)
    (fun ε _ => ospKernel_integral ε)

/-! ## 四、磨光曲线的 `L²(0,T;V*)` 可积性与一致有界性

能量恒等式取极限时的 Hölder 估计需要 `‖ρ_ε * F‖_{L²(0,T;V*)}` 对 `ε → 0`
**最终有界**（不必一致有界）。下面的两条引理把它从上面的收敛性直接读出：
`‖ρ_ε * F‖ ≤ ‖ρ_ε * F - F‖ + ‖F‖`，而当 `ε` 小时第一项 `≤ 1`。

注意 `MemLp f p μ` 在本版 mathlib 中就是 `eLpNorm f p μ < ∞`（`memLp_iff`），
故这两条只是三角不等式与 `ENNReal.add_lt_top` 的直接推论。 -/

/-- **`eLpNorm` 的「加上被减项」三角不等式**：
`‖A‖ ≤ ‖A - B‖ + ‖B‖`（`L²` 半范数形式，对任意实赋范空间值函数成立）。

证明：`A = (A - B) + B` 逐点成立，故 `eLpNorm A = eLpNorm ((A - B) + B)`，
再对 `f = A - B`、`g = B` 用 `eLpNorm_add_le`（`p = 2 ≥ 1`）。 -/
theorem osp_eLpNorm_le_add_eLpNorm_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure ℝ} (A B : ℝ → X) :
    eLpNorm A 2 μ ≤ eLpNorm (A - B) 2 μ + eLpNorm B 2 μ := by
  have h : A =ᵐ[μ] (A - B) + B := Eventually.of_forall (fun t => by simp)
  rw [eLpNorm_congr_ae h]
  exact eLpNorm_add_le (p := 2) (f := A - B) (g := B) (by norm_num)

end otherSpaces

end LeanProject.PDE
