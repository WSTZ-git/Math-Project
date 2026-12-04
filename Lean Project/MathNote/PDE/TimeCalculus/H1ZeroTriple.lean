import MathNote.PDE.TimeCalculus.H1ZeroSpace
import MathNote.PDE.WeakDeriv.Uniqueness
import MathNote.PDE.WeakDeriv.MultiUniqueness

/-!
# `V = H^1_0(Ω)` 的 Gelfand 三元组（Evans §5.9）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更多微积分` 的证明前提）。

`H1ZeroSpace.lean` 已经造出 bundled 的 `V = H1ZeroSpace Ω`（完备实内积空间，
`h1zSub_completeSpace`）。`OtherSpaces.lean` 的 `moreCalculus` 仍为 `sorry`，
其精确阻塞是 **Gelfand 三元组** `V ⊆ H ⊆ V*`（`H = L²(Ω)`）：要在 `V` 中磨光、
用 `C([0,T];H)` 中的 Cauchy 估计、以 `V*` 范数控制磨光导数。

本文件补齐这条链上**不依赖磨光构造**的部分：

## 一、`V → H` 的单射性（本轮闭合的缺口）

`H1ZeroSpace.lean` 的模块说明列出的第一条未证项：
`⟦u⟧ = 0 ⇒ ⟦∂ᵢu⟧ = 0`（等价地 `x ↦ x 0` 在 `V` 上单射）。
这里的证明把 `H1ZeroSpace.lean` 主引理 `h1z_exists_memWkp0On_imgH_eq` 给出的
两条限制测度上的 a.e. 等式（`Ψ =ᵐ[volume.restrict Ωᶜ] 0` 与
`Ψ =ᵐ[volume.restrict Ω] 0`）合成 `volume` 上的 a.e. 等式
（`h1z_ae_eq_zero_of_restrict`，用 Mathlib 的
`ae_of_ae_restrict_of_ae_restrict_compl`，**不需要 `Ω` 可测**），
再用弱导数唯一性 `HasWeakDeriv.ae_eq` 把 `Ψ =ᵐ 0` 传给 `weakDerivRep Ψ i`。

## 二、连续线性嵌入及其范数比较

* `h1zToL2 Ω : H1ZeroSpace Ω →L[ℝ] L2 Ω`（`v ↦ ⟦v⟧`），算子范数 `≤ 1`；
* `h1zL2ToDual Ω : L2 Ω →L[ℝ] (H1ZeroSpace Ω →L[ℝ] ℝ)`，
  `h ↦ (v ↦ ⟪h, h1zToL2 v⟫)`，算子范数 `≤ 1`：**`L²` 对偶嵌入 `V*` 是压缩的**
  （`‖v‖_{V*} ≤ ‖v‖_{L²} ≤ ‖v‖_V`，即 `h1zVStarNorm_le`）。

## 三、磨光 Cauchy 估计的能量内核

* `h1z_energy_estimate`：对 `V` 中的 `C¹` 曲线 `w`，
  `‖[w t]‖²_{L²} ≤ ‖[w 0]‖²_{L²} + 2 ∫₀^t ‖w'(s)‖_{V*} ‖w(s)‖_V ds`；
* `h1z_cauchy_estimate`：两条曲线 `w`、`z` 的差版本；
* `h1z_cauchy_estimate_uniform`：把右端积分换成整段 `[0,T]`（`L^∞(0,T;L²)` 形式），
  这正是 Lions–Magenes 用来取 `sup_{0≤t≤T}` 并得 `C([0,T];L²)` 中 Cauchy 性的形式。

其中 `‖·‖_{V*} = h1zVStarNorm` 是「以 `V` 的单位球取上确界」的对偶范数，
满足 `‖f‖_{V*} ≤ ‖⟦f⟧‖_{L²} ≤ ‖f‖_V`（`h1zVStarNorm_le`）。
磨光本身的构造（`ContDiffBump` 的 Bochner 卷积、`Ut_ε → Ut` 于 `L^p(0,T;V)`、
`Ut_ε' → Ut'` 于 `L^p(0,T;V*)`）仍待补齐。它的两个**编码层前提**已在
2026-11-28 第二轮补齐：

* `MemL2H1ZeroTime` 现在对**每个** `i : Fin n` 都给出 `t ↦ [∂_i u t]` 的
  `L²(Ω)` 值强可测性（`TODO(statement fixed)`），连同原有的零阶类，
  `imgH (u t) = (⟦u t⟧, ⟦∂₁u t⟧, …, ⟦∂ₙu t⟧)` 的**全部 `n+1` 个坐标**都强可测
  （`osp_memLpTime_h1ZeroLp`、`osp_memLpTime_h1ZeroLp_deriv`）；
* 谓词层的 `H^{-1}` 已桥接成 bundled `V* = H1ZeroSpace Ω →L[ℝ] ℝ`
  （本文件第四节：`h1zOfHneg1`、`h1zVStarRep`），故磨光导数 `Ut_ε'` 有合法的
  取值空间。

剩下的缺口是**纯基础设施**：「`n+1` 个坐标各自 `AEStronglyMeasurable`」⟹
「`t ↦ imgH (u t)`（从而 `t ↦ h1zMk ⟨u t, _⟩`）本身 `AEStronglyMeasurable`」
需要 `PiLp`/子类型的强可测性搬运算子。这条**不能**走 `Measurable`/`BorelSpace`
路线：Mathlib v4.36 没有 `Lp` 的 `MeasurableSpace` 实例（`Lp` 只有
`NormedAddCommGroup`），只能用 `SimpleFunc` 逼近直接构造
（子模情形还需闭凸集上的 1-Lipschitz 投影把简单函数的取值拉回子模）。
它不只影响磨光：`MemLpTime 2 T (fun t => h1zMk Ω ⟨u t, _⟩)`（即 `u ∈ L²(0,T;V)`）
同样依赖它。

## 四、`H^{-1}(Ω)` 的编码桥：`MemHneg1` → bundled `V*`（2026-11-28 第二轮）

* `h1zSub_eq_imgHRange`：`h1zSub Ω = range (imgHLin Ω)`（`V` 的两种写法一致）；
* `h1zToImgHRange` / `h1zToImgHRange_norm`：典范线性映射及其等距性；
* `h1zOfHneg1 : MemHneg1 Ω f → (H1ZeroSpace Ω →L[ℝ] ℝ)`：
  谓词层 `H^{-1}` 元素变成 bundled `V*` 元素，配对一致
  （`h1zOfHneg1_apply_h1zMk`），算子界
  `‖·‖ ≤ (hneg1HilbertENorm f).toReal`（`h1zOfHneg1_norm_le`）；
* `h1zVStarRep`：`V*` 值的总函数（`MemHneg1` 时取 `h1zOfHneg1`，否则取 `0`），
  连同 `h1zVStarRep_apply_h1zMk` / `h1zVStarRep_norm_le` / `h1zVStarRep_ae_apply`
  （后者把 `MemL2Hneg1Time` 与 bundled `V*` 接通）。

良定义性不需要新证明：它就是 `OtherSpaces.lean` 的 `MemHneg1.congr_img`
（「`imgH p = imgH q ⟹ f p = f q`」，证明用 `MemHneg1` 的可加性、齐次性与
`wkpENorm` 差为零）。本节只是把它**打包**成 `V*` 的连续线性映射。

## 五、`V` 值平移连续性（磨光收敛的标准输入，2026-11-28 第二轮）

* `h1z_tendsto_translation_of_continuous`（对**任意**实赋范空间 `V`）：
  `Ū` 连续 ⟹ `∫₀^T ‖Ū(t+h) - Ū t‖² dt → 0`（Heine–Cantor + 积分单调）；
* `h1z_translation_continuity`：`U ∈ W^{1,2}(0,T;V)` 有处处连续代表元 `Ū`，
  `U =ᵐ[volume.restrict (Ioo 0 T)] Ū`，且其 `L²(0,T;V)` 平移模为零。

这两条**不依赖 `V` 值强可测性**（被积函数是实值连续函数），所以它们能在现有
基础设施下交付；磨光路线剩下的缺口只在「谓词层 `u` ⟹ `V` 值函数」这一步。

## 记号

* `Ω : Set (EuclideanSpace ℝ (Fin n))`，`T : ℝ`；
* `L2 Ω = Lp ℝ 2 (volume.restrict Ω)`（`OtherSpaces.L2`）；
* `h1zSub Ω = range (imgH Ω)`，`H1ZeroSpace Ω = ↥(h1zSub Ω)`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-! ## 一、`V → H` 的单射性 -/

/-- **两条限制测度上的 a.e. 等式合成整体 a.e. 等式**。

若 `Ψ` 在 `Ω` 上与在 `Ωᶜ` 上都 a.e. 为零，则 `Ψ` 在 `volume` 上 a.e. 为零。
用 Mathlib 的 `ae_of_ae_restrict_of_ae_restrict_compl`，它由
`μ {x | ¬p x} ≤ μ ({x | ¬p x} ∩ t) + μ ({x | ¬p x} ∩ tᶜ)` 得到，
**不需要 `Ω` 可测**（比 `Measure.restrict_add_restrict_compl₀` 的适用范围更广）。 -/
theorem h1z_ae_eq_zero_of_restrict {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h1 : Ψ =ᵐ[volume.restrict Ω] 0) (h2 : Ψ =ᵐ[volume.restrict Ωᶜ] 0) :
    Ψ =ᵐ[volume] 0 :=
  ae_of_ae_restrict_of_ae_restrict_compl Ω h1 h2

/-- 若 `f` 的 `L²(Ω)` 类是零，则 `f` 在 `Ω` 上 a.e. 为零。 -/
theorem h1z_ae_eq_zero_of_toLp_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (h : hf.toLp f = 0) : f =ᵐ[volume.restrict Ω] 0 := by
  have hcoe : (hf.toLp f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] f :=
    MemLp.coeFn_toLp hf
  have hz : (hf.toLp f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] 0 := by
    rw [h]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict Ω)
  exact hcoe.symm.trans hz

/-- **闭包中的元素可用 `imgH` 逼近**：`x ∈ h1zClosedSub Ω` 时存在
`Ps : ℕ → H1Submodule Ω` 使 `imgH Ω (Ps k) → x`。 -/
theorem h1z_exists_seq_imgH {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : H1Hilb Ω}
    (hx : x ∈ h1zClosedSub Ω) :
    ∃ Ps : ℕ → H1Submodule Ω, Tendsto (fun k => imgH Ω (Ps k)) atTop (𝓝 x) := by
  classical
  have hx' : x ∈ closure ((h1zSub Ω) : Set (H1Hilb Ω)) := by
    have h := hx
    simp only [h1zClosedSub] at h
    exact h
  have hseq : ∀ k : ℕ, ∃ y ∈ (h1zSub Ω : Set (H1Hilb Ω)), dist x y < ((k : ℝ) + 1)⁻¹ :=
    fun k => Metric.mem_closure_iff.1 hx' _ (by positivity)
  choose y hy hdist using hseq
  choose Ps hPs using fun k => h1zSub_mem_iff.mp (hy k)
  refine ⟨Ps, ?_⟩
  have hδ : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hzero : Tendsto (fun k => imgH Ω (Ps k) - x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) hδ
    rw [← dist_eq_norm, dist_comm, hPs k]
    exact le_of_lt (hdist k)
  have h1 := hzero.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  simpa using h1

/-- **复合步骤**：主引理的 `Ψ` 在 `Ω` 上 a.e. 为零时，`imgH ⟨Ψ, hΨ⟩` 的所有分量都为零。

由 `Ψ =ᵐ[volume] 0`（`h1z_ae_eq_zero_of_restrict`）与弱导数唯一性
`HasWeakDeriv.ae_eq`，得 `weakDerivRep Ψ i =ᵐ[volume] 0`，故它在 `L²(Ω)` 中的类为零。 -/
theorem h1z_imgH_eq_zero_of_ae_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : MemWkp0On 2 1 Ω Ψ)
    (hΨvol : Ψ =ᵐ[volume] 0) : imgH Ω ⟨Ψ, hΨ⟩ = 0 := by
  apply PiLp.ext
  intro j
  refine Fin.cases ?_ ?_ j
  · -- 零阶分量：`⟦Ψ⟧ = 0`
    show (imgH Ω ⟨Ψ, hΨ⟩).ofLp 0 = (0 : H1Hilb Ω).ofLp 0
    rw [h1z_imgH_zero_eq]
    have hz : (memLp_of_memWkp0On hΨ).toLp Ψ
        = (show MemLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ω) by
            simp).toLp 0 :=
      (MemLp.toLp_eq_toLp_iff _ _).mpr hΨvol.restrict
    rw [hz, MemLp.toLp_zero]
    simp
  · -- 一阶分量：`⟦∂ᵢΨ⟧ = 0`
    intro i
    show (imgH Ω ⟨Ψ, hΨ⟩).ofLp i.succ = (0 : H1Hilb Ω).ofLp i.succ
    rw [h1z_imgH_succ_eq]
    have hder0 : HasWeakDeriv Ψ (0 : EuclideanSpace ℝ (Fin n) → ℝ) i :=
      HasWeakDeriv.congr (hasWeakDeriv_zero i) hΨvol.symm (EventuallyEq.refl _ 0)
    have hweq : weakDerivRep Ψ i =ᵐ[volume] 0 :=
      HasWeakDeriv.ae_eq (hasWeakDeriv_weakDerivRep
        (exists_hasWeakDeriv_of_memWkp0On hΨ i)) hder0
    have hz : (memLp_weakDerivRep_of_memWkp0On hΨ i).toLp (weakDerivRep Ψ i)
        = (show MemLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ω) by
            simp).toLp 0 :=
      (MemLp.toLp_eq_toLp_iff _ _).mpr hweq.restrict
    rw [hz, MemLp.toLp_zero]
    simp

/-- **单射性的核心**：`V` 的闭包 `H1ZeroHilb Ω` 中，第 `0` 个分量（即 `⟦u⟧`）
为零的元素必为零。

证明：取 `imgH (Ps k) → x`，用主引理把 `x` 写成 `imgH ⟨Ψ, hΨ⟩` 且
`Ψ =ᵐ[volume.restrict Ωᶜ] 0`；由 `x 0 = 0` 得 `Ψ =ᵐ[volume.restrict Ω] 0`；
合成得 `Ψ =ᵐ[volume] 0`，再用 `h1z_imgH_eq_zero_of_ae_zero` 得 `x = 0`。 -/
theorem h1z_eq_zero_of_apply_zero {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : H1Hilb Ω}
    (hx : x ∈ h1zClosedSub Ω) (h0 : (x : Fin (n + 1) → L2 Ω) 0 = 0) : x = 0 := by
  classical
  obtain ⟨Ps, hxlim⟩ := h1z_exists_seq_imgH hx
  obtain ⟨Ψ, hΨae, hΨ, himg⟩ := h1z_exists_memWkp0On_imgH_eq hxlim
  have h0' : (imgH Ω ⟨Ψ, hΨ⟩) 0 = 0 := by rw [himg, h0]
  have hΨΩ : Ψ =ᵐ[volume.restrict Ω] 0 := by
    refine h1z_ae_eq_zero_of_toLp_eq_zero (memLp_of_memWkp0On hΨ) ?_
    rw [← h1z_imgH_zero_eq (p := ⟨Ψ, hΨ⟩)]
    exact h0'
  have hΨvol : Ψ =ᵐ[volume] 0 := h1z_ae_eq_zero_of_restrict hΨΩ hΨae
  rw [← himg]
  exact h1z_imgH_eq_zero_of_ae_zero hΨ hΨvol

/-- **`V = H1ZeroSpace Ω` 中第 `0` 个分量为零的元素必为零**（`h1zSub` 版本）。 -/
theorem h1zSub_eq_zero_of_apply_zero {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : H1Hilb Ω}
    (hx : x ∈ h1zSub Ω) (h0 : (x : Fin (n + 1) → L2 Ω) 0 = 0) : x = 0 :=
  h1z_eq_zero_of_apply_zero (h1zSub_le_closedSub Ω hx) h0

/-- **`H1ZeroSpace Ω → L²(Ω)` 的连续线性嵌入**：`x ↦ x` 的第 `0` 个坐标
（即 `⟦u⟧`）。算子范数 `≤ 1`。 -/
noncomputable def h1zToL2 (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    H1ZeroSpace Ω →L[ℝ] L2 Ω :=
  LinearMap.mkContinuous
    { toFun := fun x => (x.1 : Fin (n + 1) → L2 Ω) 0
      map_add' := by
        intro x y
        show (((x + y : H1ZeroSpace Ω).1 : Fin (n + 1) → L2 Ω) 0)
          = ((x.1 : Fin (n + 1) → L2 Ω) 0 + (y.1 : Fin (n + 1) → L2 Ω) 0)
        rw [Submodule.coe_add, PiLp.add_apply]
      map_smul' := by
        intro c x
        show (((c • x : H1ZeroSpace Ω).1 : Fin (n + 1) → L2 Ω) 0)
          = c • ((x.1 : Fin (n + 1) → L2 Ω) 0)
        rw [Submodule.coe_smul, PiLp.smul_apply] }
    1
    (fun x => by
      have h : ‖((x.1 : Fin (n + 1) → L2 Ω) 0)‖ ≤ ‖x.1‖ := PiLp.norm_apply_le x.1 0
      simpa using h)

/-- `h1zToL2` 的逐点形式：`h1zToL2 Ω x = ⟦x⟧`（第 `0` 个分量）。 -/
@[simp]
theorem h1zToL2_apply {Ω : Set (EuclideanSpace ℝ (Fin n))} (x : H1ZeroSpace Ω) :
    h1zToL2 Ω x = (x.1 : Fin (n + 1) → L2 Ω) 0 := rfl

/-- **`V ↪ L²` 的压缩性**：`‖⟦u⟧‖_{L²} ≤ ‖u‖_V`。 -/
theorem h1zToL2_norm_le {Ω : Set (EuclideanSpace ℝ (Fin n))} (x : H1ZeroSpace Ω) :
    ‖h1zToL2 Ω x‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x.1 0

/-- **`V → L²` 单射**：`h1zToL2 Ω` 是单射。 -/
theorem h1zToL2_injective (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Function.Injective (h1zToL2 Ω) := by
  intro x y hxy
  have h0 : h1zToL2 Ω (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have h0' : (((x - y).1 : Fin (n + 1) → L2 Ω) 0) = 0 := h0
  have hxy0 : x - y = 0 := Subtype.ext (h1zSub_eq_zero_of_apply_zero (x - y).2 h0')
  exact sub_eq_zero.mp hxy0

/-- **`h1zClosedToL2` 单射**：闭包版本（`H1ZeroHilb Ω`）的 `V → L²` 嵌入是单射。 -/
theorem h1zClosedToL2_injective (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Function.Injective (h1zClosedToL2 Ω) := by
  intro x y hxy
  have h0 : h1zClosedToL2 Ω (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have h0' : (((x - y).1 : Fin (n + 1) → L2 Ω) 0) = 0 := h0
  have hxy0 : x - y = 0 := Subtype.ext (h1z_eq_zero_of_apply_zero (x - y).2 h0')
  exact sub_eq_zero.mp hxy0

/-- **`⟦u⟧ = 0 ⇒ ⟦∂ᵢu⟧ = 0`**（`H1ZeroSpace.lean` 模块说明的第一条未证项）。

对 `H1ZeroSpace Ω` 中的元素：零阶分量为零蕴含每个一阶分量也为零。 -/
theorem h1z_succ_eq_zero_of_zero_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x : H1ZeroSpace Ω} (h0 : (x.1 : Fin (n + 1) → L2 Ω) 0 = 0) (i : Fin n) :
    (x.1 : Fin (n + 1) → L2 Ω) i.succ = 0 := by
  have hx0 : x = 0 := Subtype.ext (h1zSub_eq_zero_of_apply_zero x.2 h0)
  rw [hx0]
  rfl

/-! ## 二、连续线性嵌入 `V ↪ L²` 与 `L² ↪ V*` -/

/-- `L²` 元素 `h` 在 `V` 上的对偶作用：`v ↦ ⟪h, ⟦v⟧⟫_{L²}`。

这是 Gelfand 三元组中 `L² ↪ V*` 的逐元素形式：
由 `V ⊂ L²` 与内积的连续性，`h ↦ (v ↦ ⟪h, ⟦v⟧⟫)` 是 `L² → V*` 的连续线性映射。 -/
noncomputable def h1zL2Dual (Ω : Set (EuclideanSpace ℝ (Fin n))) (h : L2 Ω) :
    H1ZeroSpace Ω →L[ℝ] ℝ :=
  (innerSL ℝ h).comp (h1zToL2 Ω)

/-- `h1zL2Dual` 的求值公式：`⟪h, ⟦v⟧⟫_{L²}`。 -/
theorem h1zL2Dual_apply {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : L2 Ω)
    (v : H1ZeroSpace Ω) :
    h1zL2Dual Ω h v = ⟪h, h1zToL2 Ω v⟫ :=
  rfl

/-- `h1zL2Dual` 在 `h` 上可加。 -/
theorem h1zL2Dual_add {Ω : Set (EuclideanSpace ℝ (Fin n))} (h₁ h₂ : L2 Ω) :
    h1zL2Dual Ω (h₁ + h₂) = h1zL2Dual Ω h₁ + h1zL2Dual Ω h₂ := by
  ext v
  change inner ℝ (h₁ + h₂) (h1zToL2 Ω v)
    = inner ℝ h₁ (h1zToL2 Ω v) + inner ℝ h₂ (h1zToL2 Ω v)
  rw [inner_add_left]

/-- `h1zL2Dual` 在 `h` 上齐次。 -/
theorem h1zL2Dual_smul {Ω : Set (EuclideanSpace ℝ (Fin n))} (c : ℝ) (h : L2 Ω) :
    h1zL2Dual Ω (c • h) = c • h1zL2Dual Ω h := by
  ext v
  change inner ℝ (c • h) (h1zToL2 Ω v) = c • inner ℝ h (h1zToL2 Ω v)
  rw [inner_smul_left]
  simp

/-- **`L² → V*` 的连续线性映射**：`h ↦ (v ↦ ⟪h, ⟦v⟧⟫_{L²})`。

`V*` 取 `H1ZeroSpace Ω →L[ℝ] ℝ`（`V` 的对偶作为赋范空间）。 -/
noncomputable def h1zL2ToDual (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    L2 Ω →L[ℝ] (H1ZeroSpace Ω →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := h1zL2Dual Ω
      map_add' := h1zL2Dual_add
      map_smul' := h1zL2Dual_smul }
    1
    (fun h => by
      have hb : ‖h1zL2Dual Ω h‖ ≤ ‖h‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => ?_)
        calc ‖h1zL2Dual Ω h v‖ = ‖⟪h, h1zToL2 Ω v⟫‖ := rfl
          _ ≤ ‖h‖ * ‖h1zToL2 Ω v‖ := norm_inner_le_norm _ _
          _ ≤ ‖h‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_left (h1zToL2_norm_le v) (norm_nonneg _)
      simpa using hb)

/-- `h1zL2ToDual` 的求值公式。 -/
theorem h1zL2ToDual_apply {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : L2 Ω)
    (v : H1ZeroSpace Ω) :
    h1zL2ToDual Ω h v = ⟪h, h1zToL2 Ω v⟫ :=
  rfl

/-- **`L²` 对偶嵌入 `V*` 是压缩的**：`‖h‖_{V*} ≤ ‖h‖_{L²}`。

这里 `‖h‖_{V*}` 就是 `h` 在 `V` 上的对偶作用 `v ↦ ⟪h, ⟦v⟧⟫` 的算子范数。 -/
theorem h1zL2ToDual_norm_le (Ω : Set (EuclideanSpace ℝ (Fin n))) (h : L2 Ω) :
    ‖(h1zL2ToDual Ω h : H1ZeroSpace Ω →L[ℝ] ℝ)‖ ≤ ‖h‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => ?_)
  calc ‖(h1zL2ToDual Ω h : H1ZeroSpace Ω →L[ℝ] ℝ) v‖ = ‖⟪h, h1zToL2 Ω v⟫‖ := rfl
    _ ≤ ‖h‖ * ‖h1zToL2 Ω v‖ := norm_inner_le_norm _ _
    _ ≤ ‖h‖ * ‖v‖ := mul_le_mul_of_nonneg_left (h1zToL2_norm_le v) (norm_nonneg _)

/-- **`V*` 范数**（对来自 `L²` 的元素）：`‖f‖_{V*} = sup_{‖v‖_V ≤ 1} |⟪⟦f⟧, ⟦v⟧⟫_{L²}|`，
即对偶作用 `v ↦ ⟪⟦f⟧, ⟦v⟧⟫` 的算子范数。

对 `f ∉ L²`（即 `H^{-1} \ L²` 的元素）这个定义不适用，但那正是本文件不需要的：
磨光后的 `Ut_ε'` 取值于 `V ⊆ L²`，其 `V*` 范数就是这里的 `h1zVStarNorm`。 -/
noncomputable def h1zVStarNorm (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : H1ZeroSpace Ω) : ℝ :=
  ‖(h1zL2ToDual Ω (h1zToL2 Ω f) : H1ZeroSpace Ω →L[ℝ] ℝ)‖

/-- `h1zVStarNorm` 非负。 -/
theorem h1zVStarNorm_nonneg (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : H1ZeroSpace Ω) :
    0 ≤ h1zVStarNorm Ω f := by
  rw [h1zVStarNorm]
  positivity

/-- p ↦ ‖p‖_{V*} 作为 L² → ℝ 的连续性（V* 范数对 L² 变量连续）。 -/
theorem h1zVStarNorm_continuous (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Continuous (fun p : L2 Ω => ‖(h1zL2ToDual Ω p : H1ZeroSpace Ω →L[ℝ] ℝ)‖) :=
  (continuous_norm (E := H1ZeroSpace Ω →L[ℝ] ℝ)).comp (h1zL2ToDual Ω).continuous

/-- **三层压缩链**：`‖f‖_{V*} ≤ ‖⟦f⟧‖_{L²} ≤ ‖f‖_V`。

这是 Gelfand 三元组 `V ⊂ H ⊂ V*` 的范数比较：`V ↪ L²` 与 `L² ↪ V*` 都是压缩的。 -/
theorem h1zVStarNorm_le (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : H1ZeroSpace Ω) :
    h1zVStarNorm Ω f ≤ ‖f‖ :=
  calc h1zVStarNorm Ω f ≤ ‖h1zToL2 Ω f‖ := h1zL2ToDual_norm_le Ω _
    _ ≤ ‖f‖ := h1zToL2_norm_le f

/-- **配对界**：`|⟪⟦f⟧, ⟦v⟧⟫_{L²}| ≤ ‖f‖_{V*} ‖v‖_V`（对偶范数的定义性质）。 -/
theorem h1z_abs_inner_le_vStarNorm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (f v : H1ZeroSpace Ω) :
    |⟪h1zToL2 Ω f, h1zToL2 Ω v⟫| ≤ h1zVStarNorm Ω f * ‖v‖ := by
  have h1 : h1zL2ToDual Ω (h1zToL2 Ω f) v = ⟪h1zToL2 Ω f, h1zToL2 Ω v⟫ := rfl
  calc |⟪h1zToL2 Ω f, h1zToL2 Ω v⟫|
      = ‖(h1zL2ToDual Ω (h1zToL2 Ω f) : H1ZeroSpace Ω →L[ℝ] ℝ) v‖ := by
          rw [h1, Real.norm_eq_abs]
    _ ≤ ‖(h1zL2ToDual Ω (h1zToL2 Ω f) : H1ZeroSpace Ω →L[ℝ] ℝ)‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = h1zVStarNorm Ω f * ‖v‖ := rfl

/-! ## 三、磨光 Cauchy 估计的能量内核 -/

-- 本节的项涉及 V →L[ℝ] ℝ 的算子范数与 PiLp 范数的反复展开，故提高心跳上限。
set_option maxHeartbeats 1000000

/-- **能量估计**（Lions–Magenes 磨光 Cauchy 估计的解析内核）。

设 `w : ℝ → V = H1ZeroSpace Ω` 在 `[0,T]` 上可微、导数 `w'` 连续，则
`‖⟦w(t)⟧‖²_{L²} ≤ ‖⟦w(0)⟧‖²_{L²} + 2 ∫₀^t ‖w'(s)‖_{V*} ‖w(s)‖_V ds`
（`‖w'‖_{V*} = h1zVStarNorm`，`t ∈ [0,T]`）。

这正是 Lions–Magenes 在 `V` 中磨光时对 `w = Ut_ε - Ut_δ` 使用的不等式：
`d/dt ⟪w, w⟫_{L²} = 2⟪w', w⟫_{L²} ≤ 2‖w'‖_{V*}‖w‖_V`
（Cauchy–Schwarz 加 `h1z_abs_inner_le_vStarNorm`），再对 FTC 表示逐点积分。

证明：
1. `t ↦ ‖⟦w(t)⟧‖²` 的导数为 `2⟪⟦w(t)⟧, ⟦w'(t)⟧⟫`
   （`HasDerivAt.norm_sq` 与 `h1zToL2` 的连续性）；
2. 微积分基本定理（`intervalIntegral.integral_eq_sub_of_hasDerivAt`）；
3. 逐点估计 `2⟪⟦w(s)⟧, ⟦w'(s)⟧⟫ ≤ 2‖w'(s)‖_{V*}‖w(s)‖_V`
   （内积对称性、`le_abs_self`、`h1z_abs_inner_le_vStarNorm`）后积分单调。 -/
theorem h1z_energy_estimate (Ω : Set (EuclideanSpace ℝ (Fin n))) {T : ℝ} (hT : 0 ≤ T)
    {w w' : ℝ → H1ZeroSpace Ω}
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt w (w' t) t)
    (hcont : ContinuousOn w' (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T,
      ‖h1zToL2 Ω (w t)‖ ^ 2 ≤
        ‖h1zToL2 Ω (w 0)‖ ^ 2 +
          2 * ∫ s in (0)..t, h1zVStarNorm Ω (w' s) * ‖w s‖ := by
  intro t ht
  have hwcont : ContinuousOn w (Set.Icc 0 T) := HasDerivAt.continuousOn hderiv
  -- 1. `t ↦ ‖⟦w(t)⟧‖²` 的导数
  have hFderiv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun τ => ‖h1zToL2 Ω (w τ)‖ ^ 2)
        (2 * ⟪h1zToL2 Ω (w s), h1zToL2 Ω (w' s)⟫) s := by
    intro s hs
    have h1 : HasDerivAt (fun τ => h1zToL2 Ω (w τ)) (h1zToL2 Ω (w' s)) s :=
      (h1zToL2 Ω).hasFDerivAt.comp_hasDerivAt s (hderiv s hs)
    exact h1.norm_sq
  -- 区间 `[0,t]` 上的连续性
  have hwt : ContinuousOn w (Set.Icc 0 t) :=
    hwcont.mono (Set.Icc_subset_Icc_right ht.2)
  have hw't : ContinuousOn w' (Set.Icc 0 t) :=
    hcont.mono (Set.Icc_subset_Icc_right ht.2)
  have hG : ContinuousOn (fun s => 2 * ⟪h1zToL2 Ω (w s), h1zToL2 Ω (w' s)⟫) (Set.Icc 0 t) :=
    ((h1zToL2 Ω).continuous.comp_continuousOn hwt).inner
      ((h1zToL2 Ω).continuous.comp_continuousOn hw't) |>.const_mul 2
  have hH : ContinuousOn (fun s => 2 * (h1zVStarNorm Ω (w' s) * ‖w s‖)) (Set.Icc 0 t) := by
    have h2 : ContinuousOn (fun s => h1zVStarNorm Ω (w' s)) (Set.Icc 0 t) :=
      (h1zVStarNorm_continuous Ω).comp_continuousOn
        ((h1zToL2 Ω).continuous.comp_continuousOn hw't)
    have h3 : ContinuousOn (fun s => ‖w s‖) (Set.Icc 0 t) := hwt.norm
    exact (h2.mul h3).const_mul 2
  have hGint : IntervalIntegrable
      (fun s => 2 * ⟪h1zToL2 Ω (w s), h1zToL2 Ω (w' s)⟫) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le ht.1]
  have hHint : IntervalIntegrable (fun s => 2 * (h1zVStarNorm Ω (w' s) * ‖w s‖))
      volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le ht.1]
  -- 2. 微积分基本定理
  have hFderiv' : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (fun τ => ‖h1zToL2 Ω (w τ)‖ ^ 2)
        (2 * ⟪h1zToL2 Ω (w s), h1zToL2 Ω (w' s)⟫) s := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    exact hFderiv s ⟨hs.1, le_trans hs.2 ht.2⟩
  have hFTC : (∫ s in (0)..t, 2 * ⟪h1zToL2 Ω (w s) , h1zToL2 Ω (w' s)⟫)
      = ‖h1zToL2 Ω (w t)‖ ^ 2 - ‖h1zToL2 Ω (w 0)‖ ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv' hGint
  -- 3. 逐点估计与积分单调
  have hle : ∀ s ∈ Set.Icc 0 t,
      2 * ⟪h1zToL2 Ω (w s), h1zToL2 Ω (w' s)⟫
        ≤ 2 * (h1zVStarNorm Ω (w' s) * ‖w s‖) := by
    intro s hs
    have hsym : ⟪h1zToL2 Ω (w s), h1zToL2 Ω (w' s)⟫
        = ⟪h1zToL2 Ω (w' s), h1zToL2 Ω (w s)⟫ := real_inner_comm _ _
    have hb : ⟪h1zToL2 Ω (w' s), h1zToL2 Ω (w s)⟫
        ≤ h1zVStarNorm Ω (w' s) * ‖w s‖ :=
      le_trans (le_abs_self _) (h1z_abs_inner_le_vStarNorm (w' s) (w s))
    rw [hsym]
    linarith
  have hIntLe : (∫ s in (0)..t, 2 * ⟪h1zToL2 Ω (w s), h1zToL2 Ω (w' s)⟫)
      ≤ ∫ s in (0)..t, 2 * (h1zVStarNorm Ω (w' s) * ‖w s‖) :=
    intervalIntegral.integral_mono_on ht.1 hGint hHint hle
  have hIntEq : (∫ s in (0)..t, 2 * (h1zVStarNorm Ω (w' s) * ‖w s‖))
      = 2 * ∫ s in (0)..t, h1zVStarNorm Ω (w' s) * ‖w s‖ :=
    intervalIntegral.integral_const_mul 2 _
  linarith [hFTC, hIntLe, hIntEq]

/-- **两条 `V` 曲线的 Cauchy 估计**（Lions–Magenes 的原型不等式）。

对 `V` 中两条 `C¹` 曲线 `w`、`z`，
`‖⟦w(t) - z(t)⟧‖²_{L²} ≤ ‖⟦w(0) - z(0)⟧‖²_{L²}
  + 2 ∫₀^t ‖w'(s) - z'(s)‖_{V*} ‖w(s) - z(s)‖_V ds`。

用于磨光：取 `w = Ut_ε`、`z = Ut_δ` 时右端的 `‖w' - z'‖_{V*}` 与
`‖w - z‖_V` 分别在 `L²(0,T)` 中可控，由 `∫₀^T ‖w'-z'‖_{V*}‖w-z‖_V
≤ ‖w'-z'‖_{L²(V*)} ‖w-z‖_{L²(V)}`（Hölder）即得 `Ut_ε` 在 `C([0,T];L²)` 的 Cauchy 性。 -/
theorem h1z_cauchy_estimate (Ω : Set (EuclideanSpace ℝ (Fin n))) {T : ℝ} (hT : 0 ≤ T)
    {w z w' z' : ℝ → H1ZeroSpace Ω}
    (hw : ∀ t ∈ Set.Icc 0 T, HasDerivAt w (w' t) t)
    (hz : ∀ t ∈ Set.Icc 0 T, HasDerivAt z (z' t) t)
    (hcontw : ContinuousOn w' (Set.Icc 0 T)) (hcontz : ContinuousOn z' (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T,
      ‖h1zToL2 Ω (w t) - h1zToL2 Ω (z t)‖ ^ 2 ≤
        ‖h1zToL2 Ω (w 0) - h1zToL2 Ω (z 0)‖ ^ 2 +
          2 * ∫ s in (0)..t, h1zVStarNorm Ω (w' s - z' s) * ‖w s - z s‖ := by
  intro t ht
  have hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt (w - z) (w' s - z' s) s :=
    fun s hs => (hw s hs).sub (hz s hs)
  have hc : ContinuousOn (w' - z') (Set.Icc 0 T) := hcontw.sub hcontz
  have h := h1z_energy_estimate Ω hT hd hc t ht
  simpa only [Pi.sub_apply, map_sub] using h

/-- 磨光 Cauchy 估计的被积函数 `s ↦ 2‖w'(s) - z'(s)‖_{V*}‖w(s) - z(s)‖` 在 `[0,T]` 上连续。 -/
theorem h1z_cauchyIntegrand_continuousOn (Ω : Set (EuclideanSpace ℝ (Fin n))) {T : ℝ}
    {w z w' z' : ℝ → H1ZeroSpace Ω}
    (hw : ContinuousOn w (Set.Icc 0 T)) (hz : ContinuousOn z (Set.Icc 0 T))
    (hw' : ContinuousOn w' (Set.Icc 0 T)) (hz' : ContinuousOn z' (Set.Icc 0 T)) :
    ContinuousOn (fun s => 2 * (h1zVStarNorm Ω (w' s - z' s) * ‖w s - z s‖))
      (Set.Icc 0 T) := by
  have h1 : ContinuousOn (fun s => h1zVStarNorm Ω (w' s - z' s)) (Set.Icc 0 T) :=
    (h1zVStarNorm_continuous Ω).comp_continuousOn
      ((h1zToL2 Ω).continuous.comp_continuousOn (hw'.sub hz'))
  have h2 : ContinuousOn (fun s => ‖w s - z s‖) (Set.Icc 0 T) := (hw.sub hz).norm
  exact (h1.mul h2).const_mul 2

/-- **`L^∞(0,T;L²)` 形式的磨光 Cauchy 估计**：把 `h1z_cauchy_estimate` 对 `t` 的
积分换成整段 `[0,T]` 上的积分（被积函数非负，用 `integral_mono_interval`）。

这正是 Lions–Magenes 磨光论证用来取 `sup_{0≤t≤T}` 的形式：
右端只依赖 `‖w - z‖_{L²(0,T;V)}` 与 `‖w' - z'‖_{L²(0,T;V*)}`（再用 Hölder），
故磨光列 `Ut_ε` 在 `C([0,T];L²)` 中是 Cauchy 列。 -/
theorem h1z_cauchy_estimate_uniform (Ω : Set (EuclideanSpace ℝ (Fin n))) {T : ℝ} (hT : 0 ≤ T)
    {w z w' z' : ℝ → H1ZeroSpace Ω}
    (hw : ∀ t ∈ Set.Icc 0 T, HasDerivAt w (w' t) t)
    (hz : ∀ t ∈ Set.Icc 0 T, HasDerivAt z (z' t) t)
    (hcontw : ContinuousOn w' (Set.Icc 0 T)) (hcontz : ContinuousOn z' (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T,
      ‖h1zToL2 Ω (w t) - h1zToL2 Ω (z t)‖ ^ 2 ≤
        ‖h1zToL2 Ω (w 0) - h1zToL2 Ω (z 0)‖ ^ 2 +
          2 * ∫ s in (0)..T, h1zVStarNorm Ω (w' s - z' s) * ‖w s - z s‖ := by
  intro t ht
  have hbase := h1z_cauchy_estimate Ω hT hw hz hcontw hcontz t ht
  have hwcont : ContinuousOn w (Set.Icc 0 T) := HasDerivAt.continuousOn hw
  have hzcont : ContinuousOn z (Set.Icc 0 T) := HasDerivAt.continuousOn hz
  set g : ℝ → ℝ := fun s => h1zVStarNorm Ω (w' s - z' s) * ‖w s - z s‖ with hg
  have hfcont : ContinuousOn (fun s => 2 * g s) (Set.Icc 0 T) := by
    have h := h1z_cauchyIntegrand_continuousOn Ω hwcont hzcont hcontw hcontz
    simpa only [hg] using h
  have hfi : IntervalIntegrable (fun s => 2 * g s) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hT]
  have hnonneg : ∀ s ∈ Set.Ioc (0 : ℝ) T, 0 ≤ 2 * g s := by
    intro s _
    have h1 : 0 ≤ h1zVStarNorm Ω (w' s - z' s) := h1zVStarNorm_nonneg Ω _
    have h2 : (0 : ℝ) ≤ ‖w s - z s‖ := norm_nonneg _
    simp only [hg]
    nlinarith [h1, h2]
  have hmono : (∫ s in (0)..t, 2 * g s) ≤ ∫ s in (0)..T, 2 * g s :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg) hfi
  have hgt : (∫ s in (0)..t, 2 * g s)
      = 2 * ∫ s in (0)..t, h1zVStarNorm Ω (w' s - z' s) * ‖w s - z s‖ :=
    intervalIntegral.integral_const_mul 2 _
  have hgT : (∫ s in (0)..T, 2 * g s)
      = 2 * ∫ s in (0)..T, h1zVStarNorm Ω (w' s - z' s) * ‖w s - z s‖ :=
    intervalIntegral.integral_const_mul 2 _
  linarith [hbase, hmono, hgt, hgT]

/-- **`⟦u⟧ = 0 ⇒ ⟦∂ᵢu⟧ = 0`（函数层）**：`p ∈ H^1_0(Ω)` 的零阶 `L²(Ω)` 类为零时，
其一阶弱导数类（`imgH` 的第 `i+1` 个分量，即 `⟦∂ᵢp⟧`）也为零。 -/
theorem h1z_imgH_succ_eq_zero_of_zero_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {p : H1Submodule Ω} (h0 : (imgH Ω p) 0 = 0) (i : Fin n) :
    (imgH Ω p) i.succ = 0 := by
  have hx : imgH Ω p = 0 :=
    h1zSub_eq_zero_of_apply_zero (h1zSub_mem_iff.mpr ⟨p, rfl⟩) h0
  rw [hx]
  rfl

/-- **`⟦u⟧ = 0 ⇒ ∂ᵢu =ᵐ 0`（函数层，a.e. 形式）**：零阶 `L²(Ω)` 类为零时，
弱导数代表元 `weakDerivRep p.1 i` 在 `Ω` 上 a.e. 为零。 -/
theorem h1z_weakDerivRep_ae_eq_zero_of_zero_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {p : H1Submodule Ω}
    (h0 : (memLp_of_memWkp0On p.2).toLp p.1 = 0) (i : Fin n) :
    weakDerivRep p.1 i =ᵐ[volume.restrict Ω] 0 := by
  have h0' : (imgH Ω p) 0 = 0 := by
    rw [h1z_imgH_zero_eq]
    exact h0
  have h1 : (imgH Ω p) i.succ = 0 := h1z_imgH_succ_eq_zero_of_zero_eq_zero h0' i
  rw [h1z_imgH_succ_eq] at h1
  exact h1z_ae_eq_zero_of_toLp_eq_zero (memLp_weakDerivRep_of_memWkp0On p.2 i) h1

/-- `h1zToL2 Ω x = 0 ↔ x = 0`（`V → L²` 嵌入的核为零）。 -/
theorem h1zToL2_eq_zero_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} (x : H1ZeroSpace Ω) :
    h1zToL2 Ω x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0' : ((x.1 : Fin (n + 1) → L2 Ω) 0) = 0 := h
    exact Subtype.ext (h1zSub_eq_zero_of_apply_zero x.2 h0')
  · intro h
    rw [h]
    simp

/-! ## 四、`H^{-1}(Ω)` 的编码桥：`MemHneg1` → bundled `V*`

`OtherSpaces.lean` 把 `H^{-1}(Ω)` 编成**谓词** `MemHneg1 Ω f`：`f` 是定义在
**所有**函数上的总函数，只在 `H^1_0(Ω)` 上要求可加、齐次、有界。
`moreCalculus` 的 Lions–Magenes 路线却需要 `V* = H1ZeroSpace Ω →L[ℝ] ℝ` 的
**bundled** 元素（要取算子范数、要在其中做 Bochner 积分）。本节把谓词编码桥接到
bundled `V*`；这是磨光路线上除「`V` 值可测性」之外的最后一块编码层。

桥接分两步，两步都**不需要新的分析输入**：

1. **良定义性（`f` 只依赖 `V` 中的类）**。`V` 的元素是 `imgH p = (⟦p⟧, ⟦∂₁p⟧, …,
   ⟦∂ₙp⟧)` 的等价类，故「`p`、`q` 同类」即 `imgH p = imgH q`。此时
   `f p.1 = f q.1`，即 `MemHneg1.congr_img`（`OtherSpaces.lean` 已证）：
   它的证明用的正是 `MemHneg1` 的可加性、齐次性与**有界性**——`imgH p = imgH q`
   迫使零阶与全部一阶 `L²` 类相同，从而 `wkpENorm (p - q) = 0`，有界性给出
   `f (p - q) = 0`。
2. **打包成形**。`imgHFunctional Ω f hf : ↥(imgHLin Ω).range →ₗ[ℝ] ℝ` 是上一步
   给出的良定义线性泛函，`imgHFunctional_bound` 给出算子界
   `‖ψ x‖ ≤ (hneg1HilbertENorm f).toReal · ‖x‖`，而 `hneg1HilbertENorm_ne_top`
   保证这个界有限（无需另设假设）。最后 `H1ZeroSpace Ω = ↥(h1zSub Ω)` 与
   `↥(LinearMap.range (imgHLin Ω))` 是**同一个子模的两种写法**
   （`h1zSub_eq_imgHRange`），用 `h1zToImgHRange` 搬运即得 bundled `V*` 元素。

副产品：`hneg1ENorm_ne_top`（`OtherSpaces.lean`）说明谓词层的 `H^{-1}` 范数有限，
故 `MemL2Hneg1Time` 的 `MemLp (fun t => (hneg1ENorm Ω (v t)).toReal)` 条件不是空条件。 -/

/-- **`h1zSub Ω` 就是 `imgHLin` 的像**：bundled 空间 `V` 的两种写法一致
（两个线性映射的 `toFun` 都是 `imgH Ω`，只差证明项）。 -/
theorem h1zSub_eq_imgHRange (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    h1zSub Ω = LinearMap.range (imgHLin Ω) :=
  rfl

/-- `V = H1ZeroSpace Ω` 到 `imgHLin` 的像的典范线性映射（恒等搬运）。 -/
noncomputable def h1zToImgHRange (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    H1ZeroSpace Ω →ₗ[ℝ] ↥(LinearMap.range (imgHLin Ω)) where
  toFun x := ⟨x.1, by rw [← h1zSub_eq_imgHRange]; exact x.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- `h1zToImgHRange` 不改变底层元素。 -/
@[simp]
theorem h1zToImgHRange_coe {Ω : Set (EuclideanSpace ℝ (Fin n))} (x : H1ZeroSpace Ω) :
    (h1zToImgHRange Ω x : H1Hilb Ω) = x.1 := rfl

/-- `h1zToImgHRange` 是等距（两个子模的范数都是环境空间范数的限制）。 -/
@[simp]
theorem h1zToImgHRange_norm {Ω : Set (EuclideanSpace ℝ (Fin n))} (x : H1ZeroSpace Ω) :
    ‖(h1zToImgHRange Ω x : ↥(LinearMap.range (imgHLin Ω)))‖ = ‖x‖ := by
  have h1 : ((h1zToImgHRange Ω x : ↥(LinearMap.range (imgHLin Ω))) : H1Hilb Ω)
      = (x : H1Hilb Ω) := rfl
  rw [← Submodule.norm_coe (x := h1zToImgHRange Ω x), ← Submodule.norm_coe (x := x), h1]

/-- **编码桥（主定义）**：把谓词层的 `H^{-1}(Ω)` 元素 `f` 变成 bundled 的
`V* = H1ZeroSpace Ω →L[ℝ] ℝ` 元素。

构造：`imgHFunctional Ω f hf`（像上的良定义线性泛函，良定义性由
`MemHneg1.congr_img` 保证）沿 `h1zToImgHRange` 拉回，再用
`imgHFunctional_bound` 的界 `(hneg1HilbertENorm f).toReal` 打包成连续线性映射。

**取值**：在 `h1zMk Ω p`（即 `p ∈ H^1_0(Ω)` 对应的 `V` 元素）上取值为 `f p.1`
（`h1zOfHneg1_apply_h1zMk`），即正是 `H^{-1}`–`H^1_0` 配对。 -/
noncomputable def h1zOfHneg1 (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f) :
    H1ZeroSpace Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ((imgHFunctional Ω f hf).comp (h1zToImgHRange Ω))
    (hneg1HilbertENorm Ω f).toReal
    (fun x => by
      have h := imgHFunctional_bound hf (h1zToImgHRange Ω x)
      simpa only [LinearMap.coe_comp, Function.comp_apply, h1zToImgHRange_coe,
        h1zToImgHRange_norm] using h)

/-- **配对一致**：`h1zOfHneg1 hf` 在 `h1zMk Ω p` 上就是 `f p.1`。 -/
theorem h1zOfHneg1_apply_h1zMk {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f) (p : H1Submodule Ω) :
    h1zOfHneg1 Ω hf (h1zMk Ω p) = f p.1 := by
  exact imgHFunctional_apply hf rfl

/-- 逐点算子界：`|F x| ≤ (‖f‖_{H^{-1}} 的内积范数版本) · ‖x‖_V`。 -/
theorem h1zOfHneg1_abs_apply_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f) (x : H1ZeroSpace Ω) :
    |h1zOfHneg1 Ω hf x| ≤ (hneg1HilbertENorm Ω f).toReal * ‖x‖ := by
  show |(imgHFunctional Ω f hf) (h1zToImgHRange Ω x)| ≤
    (hneg1HilbertENorm Ω f).toReal * ‖x‖
  have h := imgHFunctional_bound hf (h1zToImgHRange Ω x)
  simpa only [Real.norm_eq_abs, h1zToImgHRange_norm] using h

/-- 算子范数界：`‖h1zOfHneg1 hf‖ ≤ (hneg1HilbertENorm f).toReal`。 -/
theorem h1zOfHneg1_norm_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hf : MemHneg1 Ω f) :
    ‖h1zOfHneg1 Ω hf‖ ≤ (hneg1HilbertENorm Ω f).toReal :=
  ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun x => by
    simpa only [Real.norm_eq_abs] using h1zOfHneg1_abs_apply_le hf x

/-- **`V*` 值的总函数**：`MemHneg1` 时取 `h1zOfHneg1`，否则取 `0`。

与 `h1ZeroLp` 同一设计：`h1zOfHneg1` 需要 `MemHneg1` 的证明作为参数，
无法直接对 `t ↦ v t` 使用；把 `if` 补成总函数后，才能写
「`t ↦ F t` 是 `V*` 值函数」并在其上做 Bochner 积分/可测性陈述。 -/
noncomputable def h1zVStarRep (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : H1ZeroSpace Ω →L[ℝ] ℝ := by
  classical
  exact if h : MemHneg1 Ω v then h1zOfHneg1 Ω h else 0

/-- 属 `H^{-1}` 时，`h1zVStarRep` 就是 `h1zOfHneg1`。 -/
theorem h1zVStarRep_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemHneg1 Ω v) :
    h1zVStarRep Ω v = h1zOfHneg1 Ω hv := by
  classical
  rw [h1zVStarRep, dite_eq_left hv]

/-- **`H^{-1}` 元素作为 `V*` 元素的配对**：`F (h1zMk p) = v p.1`。 -/
theorem h1zVStarRep_apply_h1zMk {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemHneg1 Ω v) (p : H1Submodule Ω) :
    h1zVStarRep Ω v (h1zMk Ω p) = v p.1 := by
  rw [h1zVStarRep_eq hv]
  exact h1zOfHneg1_apply_h1zMk hv p

/-- **`h1zVStarRep` 的算子范数界**：`‖F‖_{V*} ≤ (hneg1HilbertENorm v).toReal`。 -/
theorem h1zVStarRep_norm_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemHneg1 Ω v) :
    ‖h1zVStarRep Ω v‖ ≤ (hneg1HilbertENorm Ω v).toReal := by
  rw [h1zVStarRep_eq hv]
  exact h1zOfHneg1_norm_le hv

/-- **`h1zVStarRep` 的 `H^{-1}` 范数界（用 `MemL2Hneg1Time` 中的范数）**：
`‖h1zVStarRep Ω v‖_{V*} ≤ (n+1) · (hneg1ENorm Ω v).toReal`。

现有 `h1zVStarRep_norm_le` 给的是内积范数版本 `hneg1HilbertENorm`；两者只差常数
`n+1`（`osp_hneg1HilbertENorm_toReal_le_hneg1ENorm`），故这条把 `V*` 范数与
`MemL2Hneg1Time` 第二个条件所用的 `hneg1ENorm` 直接接通。 -/
theorem h1zVStarRep_norm_le_hneg1ENorm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemHneg1 Ω v) :
    ‖h1zVStarRep Ω v‖ ≤ ((n : ℝ) + 1) * (hneg1ENorm Ω v).toReal :=
  (h1zVStarRep_norm_le hv).trans (osp_hneg1HilbertENorm_toReal_le_hneg1ENorm hv)

/-- 非 `H^{-1}` 元素的 `h1zVStarRep` 是零泛函。 -/
theorem h1zVStarRep_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : ¬ MemHneg1 Ω v) :
    h1zVStarRep Ω v = 0 := by
  classical
  rw [h1zVStarRep, dite_eq_right hv]

/-- **`L²(0,T;H^{-1}(U))` 的 bundled `V*` 形式**：若 `v ∈ L²(0,T;H^{-1}(U))`，则对
a.e. `t`，`h1zVStarRep Ω (v t)` 是 `v t` 在 `V` 上的连续线性实现。

这条把 `MemL2Hneg1Time`（谓词层）与 bundled `V*` 接通：磨光路线中出现的
`Ut_ε' = ρ_ε * Ut'` 正是取值于 `H1ZeroSpace Ω →L[ℝ] ℝ` 的曲线。 -/
theorem h1zVStarRep_ae_apply {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} (hv : MemL2Hneg1Time Ω T v) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ∀ p : H1Submodule Ω,
      h1zVStarRep Ω (v t) (h1zMk Ω p) = v t p.1 := by
  filter_upwards [hv.1] with t ht
  intro p
  exact h1zVStarRep_apply_h1zMk ht p

/-- **`h1zVStarRep` 与 `ospVStarRep` 是同一个 `V*` 值函数**（定义相等）。

两者都是「`v ∈ H^{-1}` 时把 `imgHFunctional`（像上的良定义线性泛函）按
`hneg1HilbertENorm` 打包成连续线性泛函，否则取零」；区别只在子模的写法：
`h1zVStarRep` 用 `h1zSub Ω`（`H1ZeroSpace` 的定义）并经过恒等搬运
`h1zToImgHRange`，`ospVStarRep` 直接用 `LinearMap.range (imgHLin Ω)`。
这两个子模**定义相等**（`h1zSub_eq_imgHRange` 是 `rfl`），而子类型元素由
proof irrelevance 定义相等，故两条定义在默认透明性下就是同一个项。

这条等式让 `MemL2Hneg1Time` 中关于 `ospVStarRep` 的强可测性条件可以原样用于
`h1zVStarRep`（见 `GelfandDeriv.h1z_aestronglyMeasurable_vstarRep`）。 -/
theorem h1zVStarRep_eq_ospVStarRep {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ} :
    h1zVStarRep Ω v = ospVStarRep Ω v := rfl

/-! ## 五、`V` 值平移连续性（磨光收敛的标准输入）

Lions–Magenes 的标准证明在 `V` 中磨光，需要 `L²(0,T;V)` 的**平移连续性**：
`∫₀^T ‖u(t+h) - u(t)‖²_V dt → 0`（`h → 0`），它保证 `ρ_ε * u → u`。
本节交付这一条，形式是「连续代表元的 `L²` 平移模趋于零」：

* `h1z_tendsto_translation_of_continuous`（**对任意实赋范空间 `V` 陈述**）：
  `Ū : ℝ → V` 连续时 `∫₀^T ‖Ū(t+h) - Ū t‖² dt → 0`。
  证明用 Heine–Cantor：`Ū` 在紧区间 `[-1, T+1]` 上一致连续；当 `|h| < δ`、
  `t ∈ [0,T]` 时 `t` 与 `t+h` 都在该区间内，故被积函数被常数 `ε/(T+1)` 控制，
  再对积分作单调估计 `∫₀^T ≤ T·ε/(T+1) < ε`。
* `h1z_translation_continuity`：对 `U ∈ W^{1,2}(0,T;V)`（`MemW1pTime 2 T U`），
  `abstractCalculus` 给出在 `[0,T]` 上连续的代表元 `ut`，把它用
  `t ↦ max 0 (min T t)` 钳制得到**处处连续**的 `Ū`，且
  `U =ᵐ[volume.restrict (Ioo 0 T)] Ū`，于是平移模为零。

**这两条不需要 `V` 值强可测性**：`Ū` 是真正的连续函数，被积函数
`t ↦ ‖Ū(t+h) - Ū t‖²` 是**实值**连续函数，积分走实值 Lebesgue 积分，
不经过 `eLpNorm`/Bochner 值可测性。这正是它能在当前基础设施下交付的原因，
也说明磨光路线的缺口**只在**「谓词层 `u` ⟹ `V` 值函数」这一步
（见 `moreCalculus` 的 docstring）。

窗口取**固定** `(0,T)` 而不是 `(0,T-h)`：这是磨光收敛用到的形式
（`∫₀^T ‖u(t+h) - u(t)‖² dt → 0` 推出所有 `(0,T-δ)` 上的模趋于零）。 -/

set_option maxHeartbeats 1000000 in
/-- **连续赋范空间值函数的 `L²(0,T;V)` 平移模趋于零**（`V` 为任意实赋范空间）。

`Ū : ℝ → V` 连续时，`∫₀^T ‖Ū(t+h) - Ū t‖² dt → 0`（`h → 0`）。

证明（Heine–Cantor + 积分单调）：`Ū` 在紧区间 `[-1, T+1]` 上一致连续，故对
`ε > 0` 存在 `δ > 0`，使 `|h| < δ` 时对一切 `t ∈ [0,T]` 有
`‖Ū(t+h) - Ū t‖² < ε/(T+1)`（注意 `t` 与 `t+h` 都落在 `[-1, T+1]` 内）；
于是 `∫₀^T ‖Ū(t+h) - Ū t‖² ≤ T·ε/(T+1) < ε`。 -/
theorem h1z_tendsto_translation_of_continuous {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {T : ℝ} (hT : 0 < T) {Ū : ℝ → V} (hcont : Continuous Ū) :
    Tendsto (fun h : ℝ => ∫ t in (0)..T, ‖Ū (t + h) - Ū t‖ ^ 2) (𝓝 0) (𝓝 0) := by
  have hT1 : (0 : ℝ) < T + 1 := by linarith
  have huc : UniformContinuousOn Ū (Set.Icc (-1 : ℝ) (T + 1)) :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := T + 1)).uniformContinuousOn_of_continuous
      hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε1 : (0 : ℝ) < ε / (T + 1) := by positivity
  obtain ⟨δ, hδpos, hδ⟩ := huc (Real.sqrt (ε / (T + 1))) (Real.sqrt_pos.2 hε1)
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num),
    Metric.ball_mem_nhds (0 : ℝ) hδpos] with h hh hb
  have hhb : |h| < δ := by
    simpa [Metric.mem_ball, Real.dist_eq] using hb
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖Ū (t + h) - Ū t‖ ^ 2 ≤ ε / (T + 1) := by
    intro t ht
    have ht1 : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht2 : t + h ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩
    have hd : dist (t + h) t < δ := by
      rw [Real.dist_eq]
      have hz : t + h - t = h := by ring
      rw [hz]
      exact hhb
    have h1 : dist (Ū (t + h)) (Ū t) < Real.sqrt (ε / (T + 1)) := hδ _ ht2 _ ht1 hd
    rw [dist_eq_norm] at h1
    have h2 : ‖Ū (t + h) - Ū t‖ ^ 2 < ε / (T + 1) := by
      have h3 := pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)
      rwa [Real.sq_sqrt hε1.le] at h3
    exact le_of_lt h2
  have hc : Continuous (fun t : ℝ => ‖Ū (t + h) - Ū t‖ ^ 2) := by
    have h1 : Continuous (fun t : ℝ => Ū (t + h)) :=
      hcont.comp (continuous_id.add continuous_const)
    have h2 : Continuous (fun t : ℝ => Ū (t + h) - Ū t) := h1.sub hcont
    exact h2.norm.pow 2
  have hnonneg : 0 ≤ ∫ t in (0)..T, ‖Ū (t + h) - Ū t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT.le (fun u _ => by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hmono : ∫ t in (0)..T, ‖Ū (t + h) - Ū t‖ ^ 2 ≤ ∫ t in (0)..T, (ε / (T + 1)) := by
    refine intervalIntegral.integral_mono_on hT.le (hc.intervalIntegrable 0 T)
      intervalIntegrable_const ?_
    intro t ht
    exact hpoint t ht
  have hconst : ∫ t in (0)..T, (ε / (T + 1)) = T * (ε / (T + 1)) := by
    rw [intervalIntegral.integral_const]
    simp
  rw [hconst] at hmono
  have hlt : T * (ε / (T + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hT1]
    nlinarith
  linarith

set_option maxHeartbeats 2000000 in
/-- **`V = H^1_0(Ω)` 值平移连续性**：`U ∈ W^{1,2}(0,T;V)` 有处处连续的代表元 `Ū`
（`[0,T]` 上与原函数一致），且其 `L²(0,T;V)` 平移模趋于零：
`∫₀^T ‖Ū(t+h) - Ū t‖²_V dt → 0`（`h → 0`）。

代表元由 `osp_w1pTime_calculus`（`abstractCalculus`）给出；它只在 `[0,T]` 上连续，
用 `t ↦ max 0 (min T t)` 钳制后得到处处连续的 `Ū`（在 `(0,T)` 上与原代表元相同，
故 `U =ᵐ[volume.restrict (Ioo 0 T)] Ū`），再套用抽象版本
`h1z_tendsto_translation_of_continuous`。 -/
theorem h1z_translation_continuity {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T) {U : ℝ → H1ZeroSpace Ω} (hU : MemW1pTime 2 T U) :
    ∃ Ū : ℝ → H1ZeroSpace Ω, Continuous Ū ∧
      U =ᵐ[volume.restrict (Set.Ioo 0 T)] Ū ∧
      Tendsto (fun h : ℝ => ∫ t in (0)..T, ‖Ū (t + h) - Ū t‖ ^ 2) (𝓝 0) (𝓝 0) := by
  obtain ⟨v, hv, hvLp⟩ := hU.exists_weakDeriv
  obtain ⟨ut, hCtime, hueq, -, -, -, -⟩ :=
    osp_w1pTime_calculus (X := H1ZeroSpace Ω) hT (p := 2) (by norm_num) (by norm_num)
      hU hv hvLp
  have hcont : Continuous (fun t : ℝ => ut (max 0 (min T t))) :=
    hCtime.comp_continuous (by fun_prop)
      (fun x => ⟨le_max_left 0 (min T x), max_le hT.le (min_le_left T x)⟩)
  refine ⟨fun t : ℝ => ut (max 0 (min T t)), hcont, ?_,
    h1z_tendsto_translation_of_continuous (V := H1ZeroSpace Ω) hT hcont⟩
  filter_upwards [hueq, ae_restrict_mem measurableSet_Ioo] with t ht htI
  have h1 : min T t = t := min_eq_right (le_of_lt htI.2)
  have h2 : max 0 t = t := max_eq_right (le_of_lt htI.1)
  rw [h1, h2]
  exact ht

end otherSpaces

end LeanProject.PDE
