import MathNote.PDE.TimeCalculus.OtherSpaces
import MathNote.PDE.TimeCalculus.H1ZeroTriple
import MathNote.PDE.Tools.LpValuedMeasurable

/-!
# `V*` 值弱导数桥：Gelfand 三层 `V ⊂ L² ⊂ V*`（Evans §5.9）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更多微积分` 的证明前提）。

## 一、为什么要写 `V*` 值（而不是 `V` 值）的弱导数

`moreCalculus` 的假设是 `u ∈ L²(0,T;H^1_0)`、`u' = v ∈ L²(0,T;H^{-1})`，
弱导数恒等式 `HasWeakDerivTimeHneg1` 只对 `w ∈ H^1_0` 给出**标量**等式
`∫ φ'(t)·(u(t),w)_{L²} dt = -∫ φ(t)·⟨v(t),w⟩ dt`，
其中左边的配对是 **`L²` 内积**（不是 `H^1_0` 内积），右边的 `⟨v(t),w⟩` 是
`H^{-1}`–`H^1_0` 对偶配对。

因此**不能**把 `u'` 写成 `V = H^1_0(Ω)` 值函数：若 `MemW1pTime 2 T U`（`U` 取值于 `V`，
弱导数也取值于 `V`），由 `HasWeakDerivTime` 的定义（配对是 `V` 的 Hilbert 内积
`⟪·,·⟫_V`）它等价于
`∀ w, ∫ φ' ⟪u(t),w⟫_{H^1_0} dt = -∫ φ ⟨u'(t),w⟩ dt`。
而 `h1zMk_inner` 给出 `⟪h1zMk p, h1zMk q⟫_V = ∫_Ω p₁q₁ + Σ_i ∫_Ω ∂_i p₁ ∂_i q₁`，
即左边的配对是 `H^1_0` 内积，与假设里的 `L²` 内积**不同**。取 `u(t) = a(t)φ₁ + b(t)φ₂`
（`φ₁, φ₂` 在 `L²` 中正交、在 `H^1_0` 中不正交），`HasWeakDerivTimeHneg1` 成立
（`v(t) = a'(t)φ₁ + b'(t)φ₂`），而上述 `H^1_0` 配对恒等式要求 `L²` 与 `H^1_0` 两个
Gram 矩阵在 `span{φ₁,φ₂}` 上相等，这是假的。故 `V` 值弱导数的陈述在本设定下**为假**。

正确的对象是 Gelfand 三层 `V ⊂ H = L² ⊂ V*` 中的 `V*` 值弱导数：把 `U(t) ∈ V`
经 `V ↪ L² ↪ V*` 嵌入 `V*`，
即 `ι(W) = (W' ↦ ⟪W, W'⟫_{L²})`（`osp_gelfandEmbed`），而导数取值 `V*`
（`h1zVStarRep Ω (v t)`，见 `H1ZeroTriple.lean`）。本文件交付这一条：

* `osp_gelfandEmbed`、`osp_gelfandEmbed_apply`、`osp_gelfandEmbed_norm_le`：
  嵌入的定义、求值公式、压缩性；
* `h1zToL2_h1zMk`：`h1zToL2 Ω (h1zMk Ω p) = h1ZeroLp Ω p.1`（嵌入的逐点形式）；
* `osp_gelfandEmbed_apply_h1zMk`：配对公式 `ι (h1zMk ⟨w,hw⟩) (h1zMk p) = ∫_Ω w·p.1`；
* `h1z_memLpTime_gelfandEmbed`：`t ↦ ι(U(t)) ∈ L²(0,T;V*)`（**无条件**成立，
  只用 `MemL2H1ZeroTime`）；
* `osp_h1z_gelfand_weakDeriv`（**主交付**）：`V*` 值的弱导数恒等式
  `(∫ φ'(t) • ι(U(t)) dt) W = -∫ φ(t) · (F(t) W) dt`
  对一切检验函数 `φ`、一切 `W ∈ V` 成立，其中 `F(t) = h1zVStarRep Ω (v t)`。
  这是 Lions–Magenes 论证中「`u' ∈ L²(0,T;V*)` 且 `V*` 值弱导数为 `u'`」的
  精确形式；左边是**真正的 `V*` 值 Bochner 积分**（可积性在本文件内证明），
  右边只要求标量积分（a.e. 等式 + `integral_congr_ae`），因此**不需要**
  事先知道 `t ↦ F(t)` 的强可测性。

## 二、实例补丁：`V*` 上的 `ContinuousENorm`

mathlib v4.36 在连续线性映射空间 `E →L[ℝ] ℝ` 上**不能**自动合成
`ContinuousENorm`（`SeminormedAddGroup.toESeminormedAddMonoid` 的
`TopologicalSpace` 参数在实例搜索中无法确定），因此 `Integrable` / 带值
Bochner 积分对 `V*` 值函数不可用。这是编码缺口，不是数学缺口：算子范数当然是范数，
`‖·‖ₑ` 当然连续。本文件补一条**局部**实例 `osp_vstarContinuousENorm`
（只对 `H1ZeroSpace Ω →L[ℝ] ℝ` 声明，且 `eNorm` 取 `‖·‖₊` 的强制转换，
与 `NNNorm.toENorm` 的定义一致）。

## 三、`V*` 值导数属于 `L²(0,T;V*)` 与 Bochner 形式的弱导数（2026-11-28 第四轮已交付）

把上面的「逐元素」形式升级为 `HasWeakDerivTime T (fun t => ι(U t))
(fun t => h1zVStarRep Ω (v t))`（即 `V*` 中的 Bochner 积分等式）原本缺两块，
现在都已补齐：

1. **`V*` 值导数的 `L²` 界**：`h1zVStarRep_norm_le_hneg1ENorm`
   （`‖h1zVStarRep Ω v‖_{V*} ≤ (n+1)·(hneg1ENorm Ω v).toReal`，由
   `OtherSpaces.osp_hneg1HilbertENorm_toReal_le_hneg1ENorm` 与
   `wkpENorm` 的齐次性 `osp_wkpENorm_const_mul` 得到），据此
   `h1z_memLpTime_vstarRep`：`t ↦ h1zVStarRep Ω (v t) ∈ L²(0,T;V*)`。
2. **`V*` 值强可测性**：`MemL2Hneg1Time` 现在第 4 条就是
   `AEStronglyMeasurable (fun t => ospVStarRep Ω (v t))`
   （定义在 `OtherSpaces.lean`，与 `h1zVStarRep` **定义相等**，
   见 `h1zVStarRep_eq_ospVStarRep`），并由此得到
   `h1z_aestronglyMeasurable_vstarRep`。把这一条写进定义而不是从弱可测性推导，
   是因为后者需要 Pettis 定理 + `V*` 可分性，而 mathlib v4.36 两者都没有。

在此基础上：

* `h1z_gelfand_hasWeakDerivTime`：**Bochner 形式**的 `V*` 值弱导数
  `∫ φ' • ι(U) = -∫ φ • F`（对 `V*` 中元素相等；用
  `ContinuousLinearMap.ext` + `ContinuousLinearMap.integral_apply` 两边求值，
  被积函数的可积性由 `φ'`、`φ` 的界与 `ι∘U`、`F` 的 `L²` 性给出）；
* `h1z_gelfand_memW1pTime`：`ι ∘ U ∈ W^{1,2}(0,T;V*)`，
  弱导数为 `t ↦ h1zVStarRep Ω (v t)`。这是 Lions–Magenes 磨光的出发点。

**仍然缺的一步**：真正的磨光（`V` 值 Bochner 卷积
`u_ε = ρ_ε * U`、`L²(0,T;V)` 的平移连续性、`h1z_cauchy_estimate_uniform` +
Hölder、`C([0,T];L²)` 极限、以及把 `‖u_ε(t)‖²_{L²}` 的导数极限与
`2 v t (u t)` 比较）。这一步需要 `V` 值 Bochner 积分/卷积的基础设施
（本工程尚未建立），见 `moreCalculus` 的 docstring。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace otherSpaces

/-! ## 一、实例补丁：`V* = H^1_0(Ω) →L[ℝ] ℝ` 上的连续 e-范数 -/

/-- **`V*` 上的 `ContinuousENorm` 实例补丁**：算子范数是范数，故
`‖·‖ₑ = (‖·‖₊ : ℝ≥0∞)` 连续。

mathlib v4.36 在 `E →L[ℝ] ℝ` 上不能自动合成 `ContinuousENorm`
（`SeminormedAddGroup.toESeminormedAddMonoid` 的 `TopologicalSpace` 参数
在实例搜索中无法确定），而没有它就无法对 `V*` 值函数使用 `Integrable`
与 `ContinuousLinearMap.integral_apply`。本实例只对 `H1ZeroSpace Ω →L[ℝ] ℝ`
声明，`eNorm` 的取值与 `NNNorm.toENorm` 相同。 -/
noncomputable instance osp_vstarContinuousENorm (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ContinuousENorm (H1ZeroSpace Ω →L[ℝ] ℝ) where
  eNorm x := ENNReal.ofNNReal ‖x‖₊
  continuous_eNorm := ENNReal.continuous_coe.comp continuous_nnNorm

/-- **`t ↦ h1zVStarRep Ω (v t)` 强可测**（由 `MemL2Hneg1Time` 的第 4 条搬运）。

`MemL2Hneg1Time` 的第 4 条说的是同一子模写法下的 `ospVStarRep` 强可测；两者逐点相等
（`h1zVStarRep_eq_ospVStarRep`），故可测性沿函数相等搬运。 -/
theorem h1z_aestronglyMeasurable_vstarRep {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemL2Hneg1Time Ω T v) :
    AEStronglyMeasurable (fun t => h1zVStarRep Ω (v t))
      (volume.restrict (Set.Ioo 0 T)) := by
  have hfun : (fun t => h1zVStarRep Ω (v t)) = fun t => ospVStarRep Ω (v t) := by
    funext t
    exact h1zVStarRep_eq_ospVStarRep
  rw [hfun]
  exact hv.2.2.2

/-- **`V*` 值导数属于 `L²(0,T;V*)`**：若 `v ∈ L²(0,T;H^{-1}(U))`
（`MemL2Hneg1Time`，其第 4 条已含 `V*` 值强可测性），则
`t ↦ h1zVStarRep Ω (v t) ∈ L²(0,T;V*)`。

范数界用 `h1zVStarRep_norm_le_hneg1ENorm`
（`‖F t‖_{V*} ≤ (n+1)·(hneg1ENorm Ω (v t)).toReal`）与
`MemL2Hneg1Time` 第二个条件的 `L²` 可积性（常数倍）。 -/
theorem h1z_memLpTime_vstarRep {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemL2Hneg1Time Ω T v) :
    MemLpTime 2 T (fun t => h1zVStarRep Ω (v t)) := by
  refine lt_of_le_of_lt
    (eLpNorm_mono_ae_real (h1z_aestronglyMeasurable_vstarRep hv) ?_)
    (hv.2.1.const_mul ((n : ℝ) + 1))
  filter_upwards [hv.1] with t ht
  exact h1zVStarRep_norm_le_hneg1ENorm ht

/-! ## 二、Gelfand 嵌入 `ι : V → V*` -/

/-- **Gelfand 嵌入 `ι : V → V*`**：`ι W = (W' ↦ ⟪W, W'⟫_{L²})`，
即 `V ↪ L²`（`h1zToL2`）之后接 `L² ↪ V*`（`h1zL2ToDual`）。

这是 `V ⊂ H = L² ⊂ V*` 中第一个嵌入的 `V*` 侧版本：它把取 `V` 值的曲线
`U(t)` 变成取 `V*` 值的曲线 `ι ∘ U`，从而可以写「`u'` 是 `ι ∘ U` 的 `V*` 值弱导数」
（Lions–Magenes 的标准形式）。 -/
noncomputable def osp_gelfandEmbed (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    H1ZeroSpace Ω →L[ℝ] (H1ZeroSpace Ω →L[ℝ] ℝ) :=
  (h1zL2ToDual Ω).comp (h1zToL2 Ω)

/-- `osp_gelfandEmbed` 的求值公式：`ι W W' = ⟪⟦W⟧, ⟦W'⟧⟫_{L²}`。 -/
theorem osp_gelfandEmbed_apply {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W W' : H1ZeroSpace Ω) :
    osp_gelfandEmbed Ω W W' = ⟪h1zToL2 Ω W, h1zToL2 Ω W'⟫ := by
  rw [osp_gelfandEmbed, ContinuousLinearMap.comp_apply, h1zL2ToDual_apply]

/-- **压缩性**：`‖ι W‖_{V*} ≤ ‖W‖_V`。 -/
theorem osp_gelfandEmbed_norm_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (W : H1ZeroSpace Ω) : ‖osp_gelfandEmbed Ω W‖ ≤ ‖W‖ := by
  rw [osp_gelfandEmbed, ContinuousLinearMap.comp_apply]
  exact (h1zL2ToDual_norm_le Ω (h1zToL2 Ω W)).trans (h1zToL2_norm_le W)

/-- **`h1zToL2` 在 `h1zMk` 上的取值**：`⟦h1zMk p⟧ = [p.1]`（第 `0` 个分量）。 -/
theorem h1zToL2_h1zMk {Ω : Set (EuclideanSpace ℝ (Fin n))} (p : H1Submodule Ω) :
    h1zToL2 Ω (h1zMk Ω p) = h1ZeroLp Ω p.1 := by
  have h : h1zToL2 Ω (h1zMk Ω p) = (memLp_of_memWkp0On p.2).toLp p.1 := by
    rw [h1zToL2_apply, h1zMk_coe, imgH_apply_zero]
    simp only [imgFun]
  rw [h, h1ZeroLp_eq_toLp (memLp_of_memWkp0On p.2)]

/-- **配对公式**：`ι (h1zMk ⟨w,hw⟩)` 在 `h1zMk p` 上取值 `∫_Ω w · p.1`，
即 `L²` 内积配对。 -/
theorem osp_gelfandEmbed_apply_h1zMk {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkp0On 2 1 Ω w) (p : H1Submodule Ω) :
    osp_gelfandEmbed Ω (h1zMk Ω ⟨w, hw⟩) (h1zMk Ω p) = ∫ x in Ω, w x * p.1 x := by
  rw [osp_gelfandEmbed_apply, h1zToL2_h1zMk, h1zToL2_h1zMk,
    h1ZeroLp_eq_toLp (memLp_of_memWkp0On hw),
    h1ZeroLp_eq_toLp (memLp_of_memWkp0On p.2)]
  exact inner_toLp_toLp_eq_integral _ _

/-! ## 三、`t ↦ ι(U(t))` 属于 `L²(0,T;V*)`（无条件） -/

/-- **`ι ∘ U ∈ L²(0,T;V*)`**：若 `u ∈ L²(0,T;H^1_0)`（`MemL2H1ZeroTime`），则
`t ↦ ι (h1zMkTime Ω (u t))` 是 Bochner 空间
`Lp (V*) 2 (volume.restrict (Ioo 0 T))` 的元素。

证明：`ι` 连续（强可测性沿连续映射搬运，
`h1z_memL2H1ZeroTime_comp_aestronglyMeasurable`），范数由压缩性
`‖ι W‖ ≤ ‖W‖ ≤ (n+1)·(h1ZeroENorm Ω (u t)).toReal` 控制（`h1z_norm_h1zMk_le`），
再用 `eLpNorm_mono_ae_real` 与 `MemL2H1ZeroTime` 的 `L²` 条件。 -/
theorem h1z_memLpTime_gelfandEmbed {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemL2H1ZeroTime Ω T u) :
    MemLpTime 2 T (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t))) := by
  classical
  have hAE : AEStronglyMeasurable (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      (volume.restrict (Set.Ioo 0 T)) :=
    h1z_memL2H1ZeroTime_comp_aestronglyMeasurable (u := u) hu
      (osp_gelfandEmbed Ω).continuous
  have hLp' : MemLp (fun t => ((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal)
      2 (volume.restrict (Set.Ioo 0 T)) := hu.2.1.const_mul ((n : ℝ) + 1)
  refine lt_of_le_of_lt (eLpNorm_mono_ae_real hAE ?_) hLp'
  filter_upwards [hu.1] with t ht
  rw [h1zMkTime_eq ht]
  exact (osp_gelfandEmbed_norm_le (h1zMk Ω ⟨u t, ht⟩)).trans (h1z_norm_h1zMk_le ht)

/-! ## 四、主定理：`V*` 值的弱导数恒等式 -/

/-- **`V*` 值弱导数桥（主交付）**。

设 `u ∈ L²(0,T;H^1_0(Ω))`、`v ∈ L²(0,T;H^{-1}(Ω))`，且 `v` 是 `u` 的时间弱导数
（`HasWeakDerivTimeHneg1`，即对一切 `w ∈ H^1_0` 的标量恒等式）。则对一切检验函数
`φ ∈ C_c^∞(0,T)` 与一切 `W ∈ V = H^1_0(Ω)`，

`(∫₀^T φ'(t) • ι(U(t)) dt) W = -∫₀^T φ(t) · (F(t) W) dt`，

其中 `U(t) = h1zMkTime Ω (u t) ∈ V`、`ι : V → V*` 是 `L²` 嵌入
（`osp_gelfandEmbed`）、`F(t) = h1zVStarRep Ω (v t) ∈ V*`。

左边是**真正的 `V*` 值 Bochner 积分**（本定理内证明 `t ↦ φ'(t) • ι(U(t))` 可积，
用 `φ'` 在 `[0,T]` 上的常数界 + `t ↦ (h1ZeroENorm Ω (u t)).toReal ∈ L²`），
右边只涉及标量积分（`t ↦ F(t) W` 与 `v t w` a.e. 相等，用 `integral_congr_ae` 过渡），
故右端**不需要** `t ↦ F(t)` 的强可测性。这正是 Lions–Magenes 论证需要的
「`u'` 是 `ι ∘ U` 的 `V*` 值弱导数」的逐元素形式。 -/
theorem osp_h1z_gelfand_weakDeriv {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v) :
    ∀ (φ : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      Function.support φ ⊆ Set.Ioo 0 T → ∀ W : H1ZeroSpace Ω,
      (∫ t in Set.Ioo 0 T, deriv φ t • osp_gelfandEmbed Ω (h1zMkTime Ω (u t))) W =
        -(∫ t in Set.Ioo 0 T, φ t * (h1zVStarRep Ω (v t) W)) := by
  intro φ hφ hc hsupp W
  classical
  -- 把 `W` 写成 `h1zMk Ω p`（`h1zSub` 就是 `imgH` 的像）
  obtain ⟨p, hp⟩ := h1zSub_mem_iff.mp W.2
  have hW : h1zMk Ω p = W := Subtype.ext (by simpa using hp)
  rw [← hW]
  -- 测度有限（`L²` 的可积性要用）
  have hfin : volume (Set.Ioo (0 : ℝ) T) < ∞ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hfinI : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  haveI := hfinI
  -- `φ'` 在 `[0,T]` 上的常数界
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuous_deriv (by simp)).continuousOn
  set M : ℝ := max M₀ 0 with hMdef
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖deriv φ t‖ ≤ M := fun t ht =>
    (hM₀ t ht).trans (le_max_left _ _)
  -- 强可测性
  have hUae : AEStronglyMeasurable (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      (volume.restrict (Set.Ioo 0 T)) :=
    h1z_memL2H1ZeroTime_comp_aestronglyMeasurable (u := u) hu
      (osp_gelfandEmbed Ω).continuous
  -- 控制函数可积
  have hdom : Integrable (fun t => M * (((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal))
      (volume.restrict (Set.Ioo 0 T)) :=
    ((hu.2.1.const_mul ((n : ℝ) + 1)).const_mul M).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  -- 逐点界
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ‖deriv φ t • osp_gelfandEmbed Ω (h1zMkTime Ω (u t))‖
        ≤ M * (((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal) := by
    filter_upwards [hu.1, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have h0 : ‖deriv φ t • osp_gelfandEmbed Ω (h1zMkTime Ω (u t))‖
        ≤ ‖deriv φ t‖ * ‖osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩)‖ := by
      rw [h1zMkTime_eq ht]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
      rw [smul_apply, smul_eq_mul]
      calc ‖deriv φ t * (osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩) x)‖
          = ‖deriv φ t‖ * ‖osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩) x‖ :=
            norm_mul _ _
        _ ≤ ‖deriv φ t‖ * (‖osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩)‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x) (norm_nonneg _)
        _ = (‖deriv φ t‖ * ‖osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩)‖) * ‖x‖ := by
            ring
    have h1 : ‖osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩)‖ ≤ ‖h1zMk Ω ⟨u t, ht⟩‖ :=
      osp_gelfandEmbed_norm_le _
    have h2 : ‖h1zMk Ω ⟨u t, ht⟩‖ ≤ ((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal :=
      h1z_norm_h1zMk_le ht
    have h3 : ‖deriv φ t‖ ≤ M := hM t (Set.Ioo_subset_Icc_self hmem)
    have h4 : (0 : ℝ) ≤ ((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal := by
      have h5 : (0 : ℝ) ≤ (h1ZeroENorm Ω (u t)).toReal := ENNReal.toReal_nonneg
      have h6 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      exact mul_nonneg h6 h5
    refine h0.trans ?_
    calc ‖deriv φ t‖ * ‖osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩)‖
        ≤ ‖deriv φ t‖ * (((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
      _ ≤ M * (((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal) :=
          mul_le_mul_of_nonneg_right h3 h4
  -- 左边的 `V*` 值积分可积
  have hFae : AEStronglyMeasurable
      (fun t => deriv φ t • osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      (volume.restrict (Set.Ioo 0 T)) :=
    (hφ.continuous_deriv (by simp)).aestronglyMeasurable.smul hUae
  have hFint : Integrable
      (fun t => deriv φ t • osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.mono'
      (f := fun t => deriv φ t • osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      hdom hFae hbound
  -- 求值：把 `V*` 积分变成标量积分
  have hL1 : (∫ t in Set.Ioo 0 T, deriv φ t • osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
        (h1zMk Ω p) =
      ∫ t in Set.Ioo 0 T, deriv φ t * (∫ x in Ω, u t x * p.1 x) := by
    rw [ContinuousLinearMap.integral_apply hFint]
    refine integral_congr_ae ?_
    filter_upwards [hu.1] with t ht
    rw [smul_apply, smul_eq_mul, h1zMkTime_eq ht,
      osp_gelfandEmbed_apply_h1zMk ht p]
  -- 右边把 `F t` 换成 `v t`
  have hR : (∫ t in Set.Ioo 0 T, φ t * (h1zVStarRep Ω (v t) (h1zMk Ω p))) =
      ∫ t in Set.Ioo 0 T, φ t * (v t p.1) := by
    refine integral_congr_ae ?_
    filter_upwards [h1zVStarRep_ae_apply hv] with t ht
    rw [ht p]
  have hscal := hderiv φ hφ hc hsupp p.1 p.2
  rw [hL1, hscal, hR]

/-! ## 五、`V*` 值弱导数的 Bochner 形式与 `MemW1pTime`

`osp_h1z_gelfand_weakDeriv` 给的是**逐元素**形式（对一切 `W ∈ V` 配对后相等）。
本节把它升级为 `V*` 中的 Bochner 积分等式 `∫ φ' • ι(U) = -∫ φ • F`，即
`HasWeakDerivTime T (ι ∘ U) F`，从而 `ι ∘ U ∈ W^{1,2}(0,T;V*)`。
这是 Lions–Magenes 磨光（`V*` 值磨光 + Cauchy 估计）的出发点。

关键工具：两个 `V*` 元素相等当且仅当对一切 `W` 配对相等
（`ContinuousLinearMap.ext`）；Bochner 积分求值用
`ContinuousLinearMap.integral_apply`，它要求被积函数可积：

* 左端 `t ↦ φ'(t) • ι(U(t))`：`φ'` 在 `[0,T]` 上有界，
  `‖ι(U t)‖_{V*} ≤ (n+1)‖u t‖_{H^1_0}` 而后者属于 `L²(0,T)`；
* 右端 `t ↦ φ(t) • F(t)`：`φ` 有界（紧支撑连续），`F ∈ L²(0,T;V*)`
  （`h1z_memLpTime_vstarRep`；有限测度上 `L² ⊆ L¹`）。

逐元素形式 `osp_h1z_gelfand_weakDeriv` 恰好给出两个标量积分的等式。 -/

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- **`V*` 值弱导数（Bochner 形式）**：若 `u ∈ L²(0,T;H^1_0)`、
`v ∈ L²(0,T;H^{-1})`、`v` 是 `u` 的（标量）时间弱导数，则
`ι ∘ U ∈ W^{1,2}(0,T;V*)`，其 `V*` 值弱导数就是 `t ↦ h1zVStarRep Ω (v t)`。 -/
theorem h1z_gelfand_hasWeakDerivTime {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v) :
    HasWeakDerivTime T (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      (fun t => h1zVStarRep Ω (v t)) := by
  intro φ hφ hc hsupp
  classical
  -- 有限测度
  have hfin : volume (Set.Ioo (0 : ℝ) T) < ∞ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hfinI : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  haveI := hfinI
  -- `φ'` 在 `[0,T]` 上的常数界
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuous_deriv (by simp)).continuousOn
  set M : ℝ := max M₀ 0 with hMdef
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖deriv φ t‖ ≤ M := fun t ht =>
    (hM₀ t ht).trans (le_max_left _ _)
  -- `φ` 的常数界（紧支撑连续：支撑闭包的紧性 + `[0,T]` 外的零）
  obtain ⟨Mφ₀, hMφ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuous.continuousOn
  set Mφ : ℝ := max Mφ₀ 0 with hMφdef
  have hMφnn : 0 ≤ Mφ := le_max_right _ _
  have hMφ : ∀ t, ‖φ t‖ ≤ Mφ := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) T
    · exact (hMφ₀ t ht).trans (le_max_left _ _)
    · have hzero : φ t = 0 := by
        by_contra h
        exact ht (Set.Ioo_subset_Icc_self (hsupp h))
      rw [hzero, norm_zero]
      exact hMφnn
  -- 左端：`ι ∘ U` 强可测
  have hUae : AEStronglyMeasurable (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      (volume.restrict (Set.Ioo 0 T)) :=
    h1z_memL2H1ZeroTime_comp_aestronglyMeasurable (u := u) hu
      (osp_gelfandEmbed Ω).continuous
  -- 控制函数可积
  have hdom : Integrable (fun t => M * (((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal))
      (volume.restrict (Set.Ioo 0 T)) :=
    ((hu.2.1.const_mul ((n : ℝ) + 1)).const_mul M).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  -- 逐点界
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ‖deriv φ t • osp_gelfandEmbed Ω (h1zMkTime Ω (u t))‖
        ≤ M * (((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal) := by
    filter_upwards [hu.1, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have h0 : ‖deriv φ t • osp_gelfandEmbed Ω (h1zMkTime Ω (u t))‖
        ≤ ‖deriv φ t‖ * ‖osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩)‖ := by
      rw [h1zMkTime_eq ht]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
      rw [smul_apply, smul_eq_mul]
      calc ‖deriv φ t * (osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩) x)‖
          = ‖deriv φ t‖ * ‖osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩) x‖ :=
            norm_mul _ _
        _ ≤ ‖deriv φ t‖ * (‖osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩)‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x) (norm_nonneg _)
        _ = (‖deriv φ t‖ * ‖osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩)‖) * ‖x‖ := by
            ring
    have h1 : ‖osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩)‖ ≤ ‖h1zMk Ω ⟨u t, ht⟩‖ :=
      osp_gelfandEmbed_norm_le _
    have h2 : ‖h1zMk Ω ⟨u t, ht⟩‖ ≤ ((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal :=
      h1z_norm_h1zMk_le ht
    have h3 : ‖deriv φ t‖ ≤ M := hM t (Set.Ioo_subset_Icc_self hmem)
    have h4 : (0 : ℝ) ≤ ((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal := by
      have h5 : (0 : ℝ) ≤ (h1ZeroENorm Ω (u t)).toReal := ENNReal.toReal_nonneg
      have h6 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      exact mul_nonneg h6 h5
    refine h0.trans ?_
    calc ‖deriv φ t‖ * ‖osp_gelfandEmbed Ω (h1zMk Ω ⟨u t, ht⟩)‖
        ≤ ‖deriv φ t‖ * (((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
      _ ≤ M * (((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal) :=
          mul_le_mul_of_nonneg_right h3 h4
  have hFae : AEStronglyMeasurable
      (fun t => deriv φ t • osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      (volume.restrict (Set.Ioo 0 T)) :=
    (hφ.continuous_deriv (by simp)).aestronglyMeasurable.smul hUae
  have hFint : Integrable
      (fun t => deriv φ t • osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.mono'
      (f := fun t => deriv φ t • osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      hdom hFae hbound
  -- 右端：`F ∈ L²` ⟹ 可积；`φ` 有界 ⟹ `φ • F` 可积
  have hFmem : MemLpTime 2 T (fun t => h1zVStarRep Ω (v t)) := h1z_memLpTime_vstarRep hv
  have hFint' : Integrable (fun t => h1zVStarRep Ω (v t))
      (volume.restrict (Set.Ioo 0 T)) :=
    hFmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hFs : AEStronglyMeasurable (fun t => φ t • h1zVStarRep Ω (v t))
      (volume.restrict (Set.Ioo 0 T)) :=
    hφ.continuous.aestronglyMeasurable.smul (h1z_aestronglyMeasurable_vstarRep hv)
  -- 逐点界：`‖φ t • F t‖ ≤ Mφ · ‖F t‖ ≤ Mφ · (n+1) · ‖v t‖_{H^{-1}}`
  have hbnd2 : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ‖φ t • h1zVStarRep Ω (v t)‖
        ≤ Mφ * (((n : ℝ) + 1) * (hneg1ENorm Ω (v t)).toReal) := by
    filter_upwards [hv.1] with t ht
    have h1 : ‖φ t • h1zVStarRep Ω (v t)‖ ≤ Mφ * ‖h1zVStarRep Ω (v t)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
      rw [smul_apply, smul_eq_mul]
      calc ‖φ t * (h1zVStarRep Ω (v t)) x‖
          = ‖φ t‖ * ‖(h1zVStarRep Ω (v t)) x‖ := norm_mul _ _
        _ ≤ Mφ * ‖(h1zVStarRep Ω (v t)) x‖ :=
            mul_le_mul_of_nonneg_right (hMφ t) (by positivity)
        _ ≤ Mφ * (‖h1zVStarRep Ω (v t)‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x) hMφnn
        _ = Mφ * ‖h1zVStarRep Ω (v t)‖ * ‖x‖ := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left (h1zVStarRep_norm_le_hneg1ENorm ht) hMφnn)
  have hdom2 : Integrable
      (fun t => Mφ * (((n : ℝ) + 1) * (hneg1ENorm Ω (v t)).toReal))
      (volume.restrict (Set.Ioo 0 T)) :=
    ((hv.2.1.const_mul ((n : ℝ) + 1)).const_mul Mφ).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hGint : Integrable (fun t => φ t • h1zVStarRep Ω (v t))
      (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.mono' (f := fun t => φ t • h1zVStarRep Ω (v t)) hdom2 hFs hbnd2
  -- 两边都化成标量积分
  apply ContinuousLinearMap.ext
  intro W
  have hL : (∫ t in Set.Ioo 0 T, deriv φ t • osp_gelfandEmbed Ω (h1zMkTime Ω (u t))) W
      = ∫ t in Set.Ioo 0 T, deriv φ t * (osp_gelfandEmbed Ω (h1zMkTime Ω (u t)) W) := by
    rw [ContinuousLinearMap.integral_apply hFint]
    exact integral_congr_ae (Eventually.of_forall (fun t => by
      simp only [smul_apply, smul_eq_mul]))
  have hR : (∫ t in Set.Ioo 0 T, φ t • h1zVStarRep Ω (v t)) W
      = ∫ t in Set.Ioo 0 T, φ t * (h1zVStarRep Ω (v t) W) := by
    rw [ContinuousLinearMap.integral_apply hGint]
    exact integral_congr_ae (Eventually.of_forall (fun t => by
      simp only [smul_apply, smul_eq_mul]))
  have hscal := osp_h1z_gelfand_weakDeriv hu hv hderiv φ hφ hc hsupp W
  rw [hL] at hscal
  rw [hL, ContinuousLinearMap.neg_apply, hR]
  exact hscal

/-- **`ι ∘ U ∈ W^{1,2}(0,T;V*)`**（Lions–Magenes 的三元组形式）：

若 `u ∈ L²(0,T;H^1_0(Ω))`（`MemL2H1ZeroTime`）、`v ∈ L²(0,T;H^{-1}(Ω))`
（`MemL2Hneg1Time`）且 `v` 是 `u` 的时间弱导数，则
`t ↦ ι(h1zMkTime Ω (u t))` 属于 `W^{1,2}(0,T;V*)`，其弱导数为
`t ↦ h1zVStarRep Ω (v t)`。 -/
theorem h1z_gelfand_memW1pTime {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v) :
    MemW1pTime 2 T (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t))) :=
  ⟨h1z_memLpTime_gelfandEmbed hu, fun t => h1zVStarRep Ω (v t),
    h1z_gelfand_hasWeakDerivTime hu hv hderiv, h1z_memLpTime_vstarRep hv⟩

end otherSpaces

end LeanProject.PDE
