/-
Copyright (c) 2026 LeanProject. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanProject
-/
import MathNote.PDE.TimeCalculus.GelfandTriple

/-!
# `V*` 值微积分的逐点对偶化（Evans §5.9 `moreCalculus` 的编码修补）

对应 Evans《偏微分方程》§5.9.2 定理 3（`theorem:ch05-更多微积分`，
本工程中为 `otherSpaces.moreCalculus`）。

## 一、本文件要解决的问题

`GelfandTriple.lean` 的路线 A 已经交付 `V*` 值连续代表元
`Vt : ℝ → V*`（`V* = H1ZeroSpace Ω →L[ℝ] ℝ`），满足

* `Vt =ᵐ ι ∘ u`（`ι = osp_gelfandEmbed Ω`）；
* `AbsolutelyContinuousOnInterval Vt 0 T`；
* a.e. `HasDerivAt Vt (h1zVStarRep Ω (v t)) t`；
* 微积分基本定理 `Vt t = Vt s + ∫_s^t F`（`F = h1zVStarRep Ω ∘ v`）。

要继续（把 `ι(U_ε'(t))` 的**全区间精确公式**写成
`∫_{s∈(0,T)} ρ_ε(t-s) • F(s) ds + ρ_ε(t) • Vt 0 - ρ_ε(t-T) • Vt T`），
必须在 `V*` 中做**分部积分**：

`∫_a^b φ'(s) • Vt s ds = φ(b) • Vt b - φ(a) • Vt a - ∫_a^b φ(s) • F(s) ds`.

在 `V*` 上直接做遇到的是**实例路径冲突**（不是数学障碍）：
`Integrable` 的 `ContinuousENorm` 参数在 `V*` 上有两条互不统一的实例路径
（项目补丁 `GelfandDeriv.osp_vstarContinuousENorm` 与
`SeminormedAddGroup.toESeminormedAddMonoid` 派生的那条），于是
`Integrable.mono'` 给出的结论与显式写出的假设类型不同一，`exact` 失败；
同一现象使 `AbsolutelyContinuousOnInterval` 在 `V*` 上出现
`ContinuousLinearMap.toPseudoMetricSpace` 与
`SeminormedAddGroup.toPseudoMetricSpace` 两条路径，
`hac.uniformContinuousOn` 无法跨文件复用。

## 二、修补方案：逐点对偶化

对每个 `W : V`，用求值泛函 `W' = ContinuousLinearMap.apply ℝ ℝ W`
（即 `W' f = f W`）把一切压到标量：

| `V*` 尺度 | 标量尺度（本文件交付的搬运） |
|---|---|
| `AbsolutelyContinuousOnInterval Vt a b` | `AbsolutelyContinuousOnInterval (fun s => Vt s W) a b`（`osp_absolutelyContinuousOnInterval_clm_apply`） |
| a.e. `HasDerivAt Vt (F t) t` | a.e. `HasDerivAt (fun s => Vt s W) (F t W) t`（`osp_ae_hasDerivAt_clm_apply`） |
| `IntervalIntegrable F volume a b` | `IntervalIntegrable (fun s => F s W) volume a b`（`osp_intervalIntegrable_clm_apply`） |
| 向量 FTC `Vt t = Vt s + ∫_s^t F` | 标量 FTC（`osp_intervalIntegral_eq_sub_clm_apply`） |

然后把逐点标量恒等式用 `ContinuousLinearMap.ext` 合一
（`osp_clm_eq_add_intervalIntegral_of_forall_apply`）。

**关键点：全程不写带类型标注的 `have`。** 标量侧的
`osp_integral_deriv_eq_sub`（`OtherSpaces.lean` 的 Bochner 值 FTC）与
`ContinuousLinearMap.intervalIntegral_apply`（Mathlib）都接受
`IntervalIntegrable` 作为前提，让实例路径由这些前提**自己**决定，
就不会与补丁路径冲突。

## 三、本文件交付

**一般赋范空间 `X` 上的搬运**（`section Generic`）：

* `osp_absolutelyContinuousOnInterval_clm_apply`；
* `osp_ae_hasDerivAt_clm_apply`；
* `osp_intervalIntegrable_clm_apply`；
* `osp_intervalIntegral_eq_sub_clm_apply`：标量微积分基本定理；
* `osp_clm_eq_add_intervalIntegral_of_forall_apply`：`ContinuousLinearMap.ext` 合一。

**对偶空间 `V →L[ℝ] ℝ` 上的分部积分**（`section Dual`）：

* `osp_intervalIntegral_deriv_mul_apply_eq_sub`：标量（逐 `W`）分部积分；
* `osp_integral_deriv_smul_eq_sub`：**`V*` 值分部积分**
  `∫ φ' • w = φ(b) • w b - φ(a) • w a - ∫ φ • w'`。

证明走「对每个 `W` 用 Mathlib 标量分部积分
`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`，
再 `ContinuousLinearMap.ext`」，两端积分的对偶用
`ContinuousLinearMap.intervalIntegral_apply`（它直接接受
`IntervalIntegrable`，因此绕开了 `Integrable` 的 `ContinuousENorm` 路径问题）。

## 四、在 `moreCalculus` 证明中的用途

取 `φ(s) = ρ_ε(t - s)`（`φ' = -ρ_ε'(t-s)`），对 `w = Vt`、`w' = F` 用
`osp_integral_deriv_smul_eq_sub` 即得

`∫_0^T ρ_ε'(t-s) • Vt s ds
   = ρ_ε(t) • Vt 0 - ρ_ε(t-T) • Vt T - ∫_0^T ρ_ε(t-s) • F(s) ds`，

再与第 1、2 步（`ι(U_ε'(t)) = ∫ ρ_ε'(t-s) • ι(U s) ds` 与 `ι ∘ U =ᵐ Vt`）合并，
即得全区间精确公式。

**落地状态**：上述公式的 `V*` 值形式本轮**没有**落地——`V*` 上
`ENormedAddMonoid` 与 `PseudoMetrizableSpace` 都不可合成，`IntervalIntegrable`
与区间积分在 `V*` 上无法陈述（详见第三节）。数学内容已在上面的引理里证完，
剩下的是把记法从区间积分换成集合积分。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

-- `V*` 上的算子范数与 `IntervalIntegrable` 的展开反复出现，故提高心跳上限。
set_option maxHeartbeats 1000000
-- `V*` 的 `TopologicalSpace` 存在多条实例路径，实例搜索需要更大的预算才能收敛
-- （与 `GelfandDeriv.lean` 的 `set_option synthInstance.maxHeartbeats` 同一原因）。
set_option synthInstance.maxHeartbeats 800000

namespace otherSpaces

/-! ## 一、一般赋范空间：连续线性泛函把 `AC`/导数/FTC 压到标量 -/

section Generic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **绝对连续曲线经连续线性泛函压到标量仍绝对连续**。

`hac : AbsolutelyContinuousOnInterval w a b` 按定义是
`∑ᵢ dist (w aᵢ) (w bᵢ) → 0`（沿 `totalLengthFilter ⊓ 𝓟 (disjWithin a b)`）。
对每个区间用 `dist (W x) (W y) = ‖W (x - y)‖ ≤ ‖W‖ ‖x - y‖ = ‖W‖ dist x y`，
求和后夹逼到 `‖W‖ · ∑ᵢ dist (w aᵢ) (w bᵢ) → 0`。

这条是「压到标量」的入口：`V*` 上的实例路径冲突在此完全不出现，
因为 `ℝ` 一侧只有 Mathlib 的标准结构。 -/
theorem osp_absolutelyContinuousOnInterval_clm_apply {w : ℝ → X} {a b : ℝ}
    (hac : AbsolutelyContinuousOnInterval w a b) (W : X →L[ℝ] ℝ) :
    AbsolutelyContinuousOnInterval (fun s => W (w s)) a b := by
  refine squeeze_zero'
    (f := fun E : ℕ × (ℕ → ℝ × ℝ) =>
      ∑ i ∈ Finset.range E.1, dist (W (w (E.2 i).1)) (W (w (E.2 i).2)))
    (g := fun E : ℕ × (ℕ → ℝ × ℝ) =>
      ‖W‖ * ∑ i ∈ Finset.range E.1, dist (w (E.2 i).1) (w (E.2 i).2))
    (Eventually.of_forall fun E => Finset.sum_nonneg fun _ _ => dist_nonneg)
    (Eventually.of_forall fun E => ?_) ?_
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ContinuousLinearMap.le_opNorm W _
  · simpa using Filter.Tendsto.const_mul ‖W‖ hac

/-- **a.e. 导数经连续线性泛函压到标量**：由
`∀ᵐ t, t ∈ Icc a b → HasDerivAt w (w' t) t` 得
`∀ᵐ t, t ∈ Icc a b → HasDerivAt (fun s => W (w s)) (W (w' t)) t`。

用 `W` 的 Fréchet 导数（`ContinuousLinearMap.hasFDerivAt`）与链式法则
`HasFDerivAt.comp_hasDerivAt`。 -/
theorem osp_ae_hasDerivAt_clm_apply {w w' : ℝ → X} {a b : ℝ}
    (hd : ∀ᵐ t ∂volume, t ∈ Set.Icc a b → HasDerivAt w (w' t) t) (W : X →L[ℝ] ℝ) :
    ∀ᵐ t ∂volume, t ∈ Set.Icc a b → HasDerivAt (fun s => W (w s)) (W (w' t)) t := by
  filter_upwards [hd] with t ht hmem
  exact W.hasFDerivAt.comp_hasDerivAt t (ht hmem)

/-- **区间可积性经连续线性泛函压到标量**：`IntervalIntegrable w' → IntervalIntegrable (W ∘ w')`。

`IntervalIntegrable f μ a b` 等价于 `IntegrableOn f (Ι a b) μ`（`intervalIntegrable_iff`），
据此用 `ContinuousLinearMap.integrable_comp`（`Integrable` 层面）。 -/
theorem osp_intervalIntegrable_clm_apply {w' : ℝ → X} {a b : ℝ}
    (hwi : IntervalIntegrable w' volume a b) (W : X →L[ℝ] ℝ) :
    IntervalIntegrable (fun s => W (w' s)) volume a b := by
  rw [intervalIntegrable_iff] at hwi ⊢
  exact W.integrable_comp hwi

/-- **标量微积分基本定理**（对偶化后的 FTC）。

设 `w` 在 `[0,T]` 上绝对连续、`w'` 的标量化 `W ∘ w'` 在 `(0,T)` 上可积、
`w` 在 `[0,T]` 上 a.e. 以 `w'` 为导数，则对 `0 ≤ s ≤ t ≤ T` 与任意 `W : X →L[ℝ] ℝ`，
`W (w t) = W (w s) + ∫_τ∈(s,t) W (w' τ)`。

**可积性假设刻意取 `Integrable w' (volume.restrict (Ioo 0 T))` 而不是
`IntervalIntegrable w' volume 0 T`**：`Integrable` 只要求
`[TopologicalSpace X] [ContinuousENorm X]`，而 `IntervalIntegrable` 还要求
`[ENormedAddMonoid X]`，后者在 `X = V*` 时**无法合成**（见文件头第五节）。
标量一侧的区间可积性由 `intervalIntegrable_iff_integrableOn_Ioo_of_le` 从
`Integrable` 直接得到（`ε = ℝ`，无实例障碍）。

证明：把三条假设逐条压到标量（上面三条引理），再对
`f = fun σ => W (w σ)`、`f' = fun τ => W (w' τ)` 用 Bochner 值 FTC
`osp_integral_deriv_eq_sub`（`X = ℝ` 的情形）。 -/
theorem osp_intervalIntegral_eq_sub_clm_apply {w w' : ℝ → X} {T s t : ℝ}
    (hac : AbsolutelyContinuousOnInterval w 0 T)
    (hd : ∀ᵐ τ ∂volume, τ ∈ Set.Icc 0 T → HasDerivAt w (w' τ) τ)
    (hwi : Integrable w' (volume.restrict (Set.Ioo 0 T)))
    (W : X →L[ℝ] ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    W (w t) = W (w s) + ∫ τ in s..t, W (w' τ) := by
  have hT : 0 ≤ T := le_trans hs (le_trans hst ht)
  have hsub : Set.uIcc s t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le hst]
    exact Set.Icc_subset_Icc hs ht
  have hac' : AbsolutelyContinuousOnInterval (fun σ => W (w σ)) s t :=
    (osp_absolutelyContinuousOnInterval_clm_apply hac W).mono (by
      rw [Set.uIcc_of_le hT]; exact hsub)
  have hd' : ∀ᵐ τ ∂volume, τ ∈ Set.uIcc s t → HasDerivAt (fun σ => W (w σ)) (W (w' τ)) τ := by
    filter_upwards [osp_ae_hasDerivAt_clm_apply hd W] with τ hτ hmem
    exact hτ (hsub hmem)
  -- 标量一侧的区间可积性：`W ∘ w'` 在 `(0,T)` 上可积
  have hWint : Integrable (fun τ => W (w' τ)) (volume.restrict (Set.Ioo 0 T)) :=
    W.integrable_comp hwi
  have hWi : IntervalIntegrable (fun τ => W (w' τ)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
    exact hWint
  have hWi' : IntervalIntegrable (fun τ => W (w' τ)) volume s t :=
    hWi.mono_set' (by
      rw [Set.uIoc_of_le hst, Set.uIoc_of_le hT]
      exact Set.Ioc_subset_Ioc hs ht)
  have hftc := osp_integral_deriv_eq_sub (X := ℝ) hac' hWi' hd'
  have hftc' : (∫ τ in s..t, W (w' τ)) = W (w t) - W (w s) := hftc
  linarith [hftc']

/-- **`ContinuousLinearMap.ext` 合一**：若对每个 `W : V` 有标量恒等式
`w t W = w s W + ∫ τ∈(s,t) w' τ W`，则 `V →L[ℝ] ℝ` 中的向量恒等式
`w t = w s + ∫ τ∈(s,t) w' τ` 成立。

关键在于**积分的对偶**用 `ContinuousLinearMap.intervalIntegral_apply`：
它直接接受 `IntervalIntegrable w' volume s t` 作为前提
（正是本文件的搬运目标），因此不触及 `V*` 上 `Integrable` 的实例路径。 -/
theorem osp_clm_eq_add_intervalIntegral_of_forall_apply
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w w' : ℝ → (V →L[ℝ] ℝ)} {s t : ℝ}
    (hwi : IntervalIntegrable w' volume s t)
    (h : ∀ W : V, w t W = w s W + ∫ τ in s..t, w' τ W) :
    w t = w s + ∫ τ in s..t, w' τ := by
  ext W
  rw [add_apply, ContinuousLinearMap.intervalIntegral_apply hwi W]
  exact h W

end Generic

/-! ## 二、对偶空间 `V →L[ℝ] ℝ` 上的分部积分 -/

section Dual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **标量分部积分（对偶化形式）**：对 `W : V`，
`∫_a^b φ'(s) (w s W) = φ(b) (w b W) - φ(a) (w a W) - ∫_a^b φ(s) (w' s W)`。

这是 Mathlib 的 `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`
（`∫ φ · g' = φ b · g b - φ a · g a - ∫ φ' · g`）的改号形式，
其中 `g = fun s => w s W`；关键是 `deriv g =ᵐ w' · W`（由 a.e. 导数假设
`osp_ae_hasDerivAt_clm_apply` 与 `HasDerivAt.deriv` 得到，
在 `volume.restrict (uIoc a b)` 上用 `ae_mono Measure.restrict_le_self`
把 a.e. 假设搬到受限测度上）。 -/
theorem osp_intervalIntegral_deriv_mul_apply_eq_sub
    {w w' : ℝ → (V →L[ℝ] ℝ)} {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hwac : AbsolutelyContinuousOnInterval w a b)
    (hφac : AbsolutelyContinuousOnInterval φ a b)
    (hw' : ∀ᵐ τ ∂volume, τ ∈ Set.Icc a b → HasDerivAt w (w' τ) τ)
    (W : V) :
    ∫ s in a..b, deriv φ s * (w s W) =
      φ b * (w b W) - φ a * (w a W) - ∫ s in a..b, φ s * (w' s W) := by
  have hWac : AbsolutelyContinuousOnInterval (fun s => w s W) a b :=
    osp_absolutelyContinuousOnInterval_clm_apply hwac (ContinuousLinearMap.apply ℝ ℝ W)
  have hderivW : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc a b →
      deriv (fun s => w s W) τ = w' τ W := by
    have hmono : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc a b →
        HasDerivAt (fun s => w s W) (w' τ W) τ := by
      filter_upwards [osp_ae_hasDerivAt_clm_apply hw' (ContinuousLinearMap.apply ℝ ℝ W)]
        with τ hτ hmem
      refine hτ ?_
      have h2 : τ ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hmem
      rwa [Set.uIcc_of_le hab] at h2
    filter_upwards [hmono] with τ hτ hmem
    exact (hτ hmem).deriv
  have h1 : (∫ x in a..b, φ x * deriv (fun s => w s W) x) =
      ∫ x in a..b, φ x * (w' x W) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hderivW] with x hx hmem
    rw [hx hmem]
  have hIBP := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hφac hWac
  have key : (∫ x in a..b, φ x * (w' x W)) =
      φ b * (w b W) - φ a * (w a W) - ∫ x in a..b, deriv φ x * (w x W) := by
    rw [← h1]
    simpa using hIBP
  linarith [key]

/-- **`V*` 值分部积分**：
`∫_a^b φ'(s) • w s ds = φ(b) • w b - φ(a) • w a - ∫_a^b φ(s) • w' s ds`。

证明：`ContinuousLinearMap.ext` 后对每个 `W : V` 用标量版
`osp_intervalIntegral_deriv_mul_apply_eq_sub`；两端积分的对偶分别由
`ContinuousLinearMap.intervalIntegral_apply` 处理，其可积性前提用
`IntervalIntegrable.continuousOn_smul`（连续函数乘区间可积函数）：

* `deriv φ • w`：`w` 由 `hwac.continuousOn` 在 `uIcc a b` 上连续故区间可积
  （`ContinuousOn.intervalIntegrable`），`deriv φ` 由 `hφdc` 连续；
* `φ • w'`：`w'` 由 `hwi` 区间可积，`φ` 由 `hφc` 连续。 -/
theorem osp_integral_deriv_smul_eq_sub
    {w w' : ℝ → (V →L[ℝ] ℝ)} {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hwac : AbsolutelyContinuousOnInterval w a b)
    (hφac : AbsolutelyContinuousOnInterval φ a b)
    (hw' : ∀ᵐ τ ∂volume, τ ∈ Set.Icc a b → HasDerivAt w (w' τ) τ)
    (hwi : IntervalIntegrable w' volume a b)
    (hφc : ContinuousOn φ (Set.uIcc a b))
    (hφdc : ContinuousOn (deriv φ) (Set.uIcc a b)) :
    ∫ s in a..b, deriv φ s • w s = φ b • w b - φ a • w a - ∫ s in a..b, φ s • w' s := by
  have hwc : ContinuousOn w (Set.uIcc a b) := hwac.continuousOn
  have hwI : IntervalIntegrable w volume a b := hwc.intervalIntegrable
  have hI1 : IntervalIntegrable (fun s => deriv φ s • w s) volume a b :=
    IntervalIntegrable.continuousOn_smul hwI hφdc
  have hI2 : IntervalIntegrable (fun s => φ s • w' s) volume a b :=
    IntervalIntegrable.continuousOn_smul hwi hφc
  refine ContinuousLinearMap.ext fun W => ?_
  rw [ContinuousLinearMap.intervalIntegral_apply hI1 W]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  rw [ContinuousLinearMap.intervalIntegral_apply hI2 W]
  exact osp_intervalIntegral_deriv_mul_apply_eq_sub hab hwac hφac hw' W

end Dual

/-! ## 三、`V*` 落地的实例层阻塞（本轮实测记录）

第二节的 `osp_integral_deriv_smul_eq_sub` 是**一般对偶空间** `V →L[ℝ] ℝ` 上的
分部积分，对任意抽象 `V` 都通过了类型检查。但要把它实例化到
`V := H1ZeroSpace Ω`（即 `V* = H1ZeroSpace Ω →L[ℝ] ℝ`），需要下列类型类在 `V*`
上合成成功，而实测它们**不**都成立：

| 类型类 | 在 `V*` 上 | 后果 |
|---|---|---|
| `ContinuousENorm V*` | 可以（项目补丁 `GelfandDeriv.osp_vstarContinuousENorm`） | `MemLp`、`Integrable` 可用 |
| `ENormedAddMonoid V*` | 不可以（`inferInstance` 失败） | `IntervalIntegrable` 无法陈述（`Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean:61` 的 variable 段要求它） |
| `TopologicalSpace.PseudoMetrizableSpace V*` | 不可以 | `IntervalIntegrable.def'`、`mono_set'`、`intervalIntegrable_iff_integrableOn_Ioo_of_le` 所在 section 无法进入 |

进一步实测：

1. **补 `ENormedAddMonoid` 实例并不能解决问题**。本文件曾试补
   `noncomputable instance … : ENormedAddMonoid (H1ZeroSpace Ω →L[ℝ] ℝ)`
   （`eNorm x = ENNReal.ofNNReal ‖x‖₊`，与 `osp_vstarContinuousENorm` 的 `eNorm`
   **定义相同**）。补上后 `ENormedAddMonoid` 可合成，但
   `PseudoMetrizableSpace V*` 立即变为不可合成（`ContinuousENorm` 的两条路径
   `osp_vstarContinuousENorm` 与 `ENormedAddMonoid.toESeminormedAddMonoid`
   同时可用，`PseudoMetricSpace` 的搜索分叉后不收敛）。该实例已撤回。
2. **`h1zVStarRep Ω (v τ)` 的 `whnf` 爆炸**。把标量 FTC 落地为
   `Vt t W = Vt s W + ∫ τ in s..t, h1zVStarRep Ω (v τ) W` 时，
   `whnf` 在 `h1zVStarRep = if h : MemHneg1 Ω v then h1zOfHneg1 Ω h else 0`
   的 `dite` 上反复展开 `MemHneg1 Ω (v τ)`（大合取），
   **4 000 000 心跳仍超时**。这与 `MollifyVstar.lean` 文件头记录的现象同源。
   **绕过法实测失败**：把 `F` 提成独立 `def`
   （`ospVStarDerivCurve Ω v := fun τ => h1zVStarRep Ω (v τ)`，`whnf` 只展开一层）
   之后，陈述本身可通过，但整条落地的 elaboration 改为在 `isDefEq` 上超时
   （1 000 000 心跳）。说明问题不只是 `whnf`，而是 `V*` 类型上的
   `defeq` 检查本身过重（`ContinuousLinearMap` 的 `TopologicalSpace` /
   `ContinuousENorm` 实例项在 `isDefEq` 中反复展开）。
   因此该落地只能走第四节列出的**集合积分 + `Integrable`** 路线，
   且 `V*` 项一律用独立的 `def` 包住。
3. **`Integrable (f : ℝ → V*) μ` 与 `MemLp (f : ℝ → V*) 2 μ` 可以合成**
   （只要求 `[TopologicalSpace] [ContinuousENorm]`）。这正是
   `GelfandDeriv.lean`、`MollifyVstar.lean` 能在 `V*` 上工作的原因；
   也是 `V*` 值 Bochner 积分**只能**以集合积分（`Integrable` 与
   `∫ x in s, f x`）形式使用、不能以区间积分形式使用的原因。
4. 从 `MemLp` 到 `Integrable` 的现成通道 `MemLp.integrable` 在 `V*` 值函数上
   也触发 `whnf` 心跳超时（1M 与 4M 均超时），故本轮没有把
   `Integrable (h1zVStarRep Ω ∘ v)` 从 `MemL2Hneg1Time` 现推出来；
   数学上它当然成立（有限测度上 `L² ⊆ L¹`）。

**结论**：`V*` 值分部积分的落地是**纯编码缺口**，修补方向为

* 把第二节的分部积分改写成**集合积分**形式
  `∫ s in Set.Ioc a b, φ'(s) • w s = φ b • w b - φ a • w a - ∫ s in Set.Ioc a b, φ(s) • w'(s)`，
  两端对偶改用 `ContinuousLinearMap.integral_apply`（只要求 `Integrable`）；
* 可积性用 `Integrable.smul_of_top_right`（`φ` 有界）与其 `IntegrableOn` 版本提供；
* 把 `F := fun τ => h1zVStarRep Ω (v τ)` 提成独立 `def`，避开 `whnf` 爆炸。

这三项都不需要新的解析输入，但牵动 `φ` 的支集端点处理与全部 `V*` 值积分的记法，
适合单独一轮完成。本文件在这一轮内**没有**在 `V*` 上落地任何
`IntervalIntegrable` 或区间积分的陈述（那会直接编译失败）。
-/

end otherSpaces

end LeanProject.PDE
