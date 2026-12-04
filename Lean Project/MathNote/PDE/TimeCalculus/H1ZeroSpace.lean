import Mathlib
import MathNote.PDE.TimeCalculus.OtherSpaces
import MathNote.PDE.WeakDeriv.Uniqueness
import MathNote.PDE.WeakDeriv.Completeness

/-!
# bundled `H^1_0(Ω)`（Lions–Magenes 的地基）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更多微积分` 的证明前提）。

## 为什么需要本文

`OtherSpaces.lean` 把 `H^1_0(Ω)` 编成**谓词** `MemWkp0On 2 1 Ω`，
`h1HilbertENorm` 是 `ℝ≥0∞` 值的半范数。Lions–Magenes（Gelfand 三元组）的标准证明
要在 `V = H^1_0(Ω)` 中磨光、在 `C([0,T];H)` 中取 Cauchy 列、并对偶空间 `V*` 取范数，
这些都要求 `V` 是 **bundled** 的赋范空间（`NormedAddCommGroup` +
`InnerProductSpace` + `CompleteSpace`）。本文构造这个空间。

## 载体

`H1Submodule Ω`（函数）上的 `h1HilbertENorm` 只是半范数：`u =ᵐ 0` 而 `u ≠ 0` 的函数
范数为 `0`。因此 bundled 空间不能取函数本身，必须取**模去 a.e. 等价**后的像：

`h1zSub Ω = range (imgH Ω) ⊆ H1Hilb Ω`，其中
`imgH : H1Submodule Ω → H1Hilb Ω = PiLp 2 (fun _ : Fin (n+1) => L²(Ω))` 是
`u ↦ (⟦u⟧, ⟦∂₁u⟧, …, ⟦∂ₙu⟧)`。

* 范数：由 `norm_imgH`，`‖h1zMk p‖ = (h1HilbertENorm Ω p.1).toReal`，即内积范数
  `(∫_Ω |u|² + Σ_i |∂_i u|²)^{\frac{1}{2}}` 的 `ℝ` 值版本；
* 内积：由 `h1zMk_inner`，等于 `∫_Ω u v + Σ_i ∫_Ω ∂_i u ∂_i v`；
* `NormedAddCommGroup`、`NormedSpace ℝ`、`InnerProductSpace ℝ`：由子模的实例
  （`Submodule.normedAddCommGroup`、`Submodule.innerProductSpace`）直接得到；
* `CompleteSpace`：**这是本文的主要工作**。`h1zSub Ω` 是 `imgH` 的像，
  `H1Hilb` 完备，故只需证像闭（`h1z_isClosed_range`，已证）。证明用
  「检验函数（`C_c^∞(Ω)`）在 `H^1_0(Ω)` 中稠密」的对角线论证：把 Cauchy 列的每个
  `p_n` 用检验函数逼近、对角线取子列，检验函数的像在 `H1Hilb` 中收敛到 `x`；
  检验函数 `ψ_n` 的零延拓在 `L²(ℝⁿ)` 中 Cauchy，其整体 `L²` 极限 `Ψ`（及 `Ξ_i`）
  满足 `HasWeakDeriv Ψ Ξ_i i`（弱导数对整体 `L²` 极限封闭，`h1z_hasWeakDeriv_of_tendsto`），
  且 `ψ_n` 本身就是 `H^1_0` 的逼近序列，故 `Ψ ∈ H^1_0` 且 `imgH Ψ = x`。

## 已证与未证（精确状态）

**已证**（本文件，零 `sorry`）：

* `h1zSub Ω = range (imgH Ω)` 是子模；`H1ZeroSpace Ω = ↥(h1zSub Ω)` 带
  `NormedAddCommGroup`、`NormedSpace ℝ`、`InnerProductSpace ℝ`（子模实例）；
* 范数公式 `h1zMk_norm`、内积公式 `h1zMk_inner`（即 `h1HilbertENorm` 与
  `∫_Ω uv + Σ_i ∫_Ω ∂_i u ∂_i v`）、`h1zMk_add`/`h1zMk_zero`；
* `H1ZeroHilb Ω = ↥((h1zSub Ω).topologicalClosure)` **带 `CompleteSpace` 实例**
  （`h1zClosedSub_completeSpace`，由 `Submodule.topologicalClosure.completeSpace`
  直接得到，无需任何分析），以及等距 `h1zMkC_norm`、`h1zMkC_dist`；
* `h1zClosedToL2 : H1ZeroHilb Ω →L[ℝ] L²(Ω)`（第 `0` 个坐标，算子范数 `≤ 1`）；
* 弱导数对整体 `L²` 极限封闭（`h1z_hasWeakDeriv_of_tendsto`）、
  `eLpNorm` 在 `restrict Ω` 与 `volume` 之间的换算
  （`h1z_eLpNorm_restrict_eq`，需 `Ω` 可测）、`Lp` 元素差的范数公式
  （`h1z_toReal_eLpNorm_sub`）。

* **像闭 / `H^1_0(Ω)` 完备**：`h1z_isClosed_range : IsClosed (h1zSub Ω)`。
  主引理 `h1z_exists_memWkp0On_imgH_eq` 给出：`imgH (P k) → x` 时存在
  `Ψ`、`hΨ : MemWkp0On 2 1 Ω Ψ` 使 `imgH ⟨Ψ, hΨ⟩ = x`，且 `Ψ =ᵐ[volume.restrict Ωᶜ] 0`
  （`ψ k` 全部支在 `Ω` 内，其 `L²` 极限在 `Ωᶜ` 上 a.e. 为零）。证明是对角线论证：
  把每个 `P k` 用试验函数 `ψ k` 在 `H¹` 半范数下逼近（`h1z_exists_testFunction_close`），
  `ψ k` 的零延拓与其一阶导数在 `L²(ℝⁿ)` 中 Cauchy（三点不等式
  `h1z_toReal_eLpNorm_sub_le` 加 `h1z_toReal_eLpNorm_sub_le_imgH`），
  整体极限 `Ψ`、`Ξ i` 满足 `HasWeakDeriv Ψ (Ξ i) i`
  （`h1z_hasWeakDeriv_of_tendsto`），`ψ k` 本身是 `Ψ` 的试验逼近列，
  故 `Ψ ∈ H^1_0(Ω)` 且 `imgH Ψ = x`。**该结论不需要 `Ω` 可测**：
  零延拓的 `eLpNorm` 等值只用「连续函数的支撑是开集」，见
  `h1z_eLpNorm_restrict_eq_of_support_subset`；
* **`H1ZeroSpace Ω` 自身的 `CompleteSpace` 实例**：`h1zSub_completeSpace`
  （由 `h1z_isClosed_range` 与 `IsComplete.completeSpace_coe` 得到），
  故 `H1ZeroSpace Ω` 就是 Lions–Magenes 的 `V`，不必再取其闭包。

## 未证（剩余缺口）

* ~~**`L²` 嵌入的单射性**~~：**已在 `H1ZeroTriple.lean` 中证明**
  （`h1zToL2_injective`、`h1zClosedToL2_injective`、`h1z_eq_zero_of_apply_zero`）。
  证明不用 `Ω` 可测：主引理给出 `Ψ =ᵐ[restrict Ωᶜ] 0`，而 `(imgH ⟨Ψ, hΨ⟩) 0 = 0`
  给出 `Ψ =ᵐ[restrict Ω] 0`；两者由 Mathlib 的
  `ae_of_ae_restrict_of_ae_restrict_compl` 合成 `Ψ =ᵐ[volume] 0`（不需要
  `NullMeasurableSet Ω volume`），再用 `HasWeakDeriv.ae_eq` 把 `Ψ =ᵐ 0` 传给
  `weakDerivRep Ψ i`；
* **`C_c^∞` 在 `V` 中稠密**：因 `h1zSub Ω` 已闭，这等价于
  `H1Submodule Ω` 的像在 `H1Hilb Ω` 中稠密，即 `h1zSub Ω = ⊤`；需要
  `MemWkp0On` 的逼近序列定义与 `imgFun` 的 proof-irrelevance 透明性。

## 与 `L²` 的关系

`h1zClosedToL2 : H1ZeroHilb Ω →L[ℝ] L²(Ω)`（以及 `H1ZeroSpace Ω` 上的
`h1zToL2 : H1ZeroSpace Ω →L[ℝ] L²(Ω)`，见 `H1ZeroTriple.lean`），
`x ↦ x` 的第 `0` 个坐标（`⟦u⟧`）：连续（算子范数 `≤ 1`）且**单射**
（`h1zClosedToL2_injective`、`h1zToL2_injective`）。这是 Gelfand 三元组
`V ⊆ H ⊆ V*` 中 `V ↪ H` 的嵌入；单射性等价于「`⟦u⟧ = 0` 迫使 `⟦∂_i u⟧ = 0`」，
证明用本文件的主引理 + 弱导数唯一性，见 `H1ZeroTriple.lean` 第一节。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-! ## 一、载体 -/

/-- `imgH` 作为线性映射（`H^1_0(Ω)` 的像的载体）。 -/
noncomputable def h1zImgHLinear (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    H1Submodule Ω →ₗ[ℝ] H1Hilb Ω where
  toFun := imgH Ω
  map_add' := imgH_add
  map_smul' := imgH_smul

/-- `H^1_0(Ω)` 在 `H1Hilb` 中的像，作为子模（即模去 a.e. 等价后的 `H^1_0(Ω)`）。 -/
noncomputable def h1zSub (Ω : Set (EuclideanSpace ℝ (Fin n))) : Submodule ℝ (H1Hilb Ω) :=
  LinearMap.range (h1zImgHLinear Ω)

/-- **bundled 空间 `H^1_0(Ω)`**：`H1Hilb` 中 `imgH` 的像。 -/
abbrev H1ZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) : Type := ↥(h1zSub Ω)

/-- 成员关系：`x` 属于 `h1zSub Ω` 当且仅当它是某个 `p : H1Submodule Ω` 的像。 -/
theorem h1zSub_mem_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : H1Hilb Ω} :
    x ∈ h1zSub Ω ↔ ∃ p : H1Submodule Ω, imgH Ω p = x :=
  Iff.rfl

/-- `H1Submodule Ω` 到 bundled 空间的典范映射 `p ↦ ⟦(u, ∂u)⟧`。 -/
noncomputable def h1zMk (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : H1Submodule Ω) :
    H1ZeroSpace Ω :=
  ⟨imgH Ω p, p, rfl⟩

/-- `h1zMk` 的底层元素就是 `imgH p`。 -/
@[simp]
theorem h1zMk_coe {Ω : Set (EuclideanSpace ℝ (Fin n))} (p : H1Submodule Ω) :
    (h1zMk Ω p : H1Hilb Ω) = imgH Ω p := rfl

/-- **范数公式**：bundled 空间的范数就是 `h1HilbertENorm` 的 `ℝ` 值版本，
即内积范数 `(∫_Ω |u|² + Σ_i |∂_i u|²)^{\frac{1}{2}}`。 -/
theorem h1zMk_norm {Ω : Set (EuclideanSpace ℝ (Fin n))} (p : H1Submodule Ω) :
    ‖h1zMk Ω p‖ = (h1HilbertENorm Ω p.1).toReal :=
  norm_imgH p

/-- `h1zMk` 保持加法。 -/
theorem h1zMk_add {Ω : Set (EuclideanSpace ℝ (Fin n))} (p q : H1Submodule Ω) :
    h1zMk Ω (p + q) = h1zMk Ω p + h1zMk Ω q := by
  apply Subtype.ext
  show imgH Ω (p + q) = imgH Ω p + imgH Ω q
  exact imgH_add p q

/-- `h1zMk` 把零映到零。 -/
theorem h1zMk_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    h1zMk Ω (0 : H1Submodule Ω) = 0 := by
  apply Subtype.ext
  show imgH Ω (0 : H1Submodule Ω) = 0
  exact imgH_zero

/-- **内积公式**：bundled 空间的内积就是 `H^1_0` 的内积
`∫_Ω u v + Σ_i ∫_Ω ∂_i u ∂_i v`。 -/
theorem h1zMk_inner {Ω : Set (EuclideanSpace ℝ (Fin n))} (p q : H1Submodule Ω) :
    ⟪h1zMk Ω p, h1zMk Ω q⟫ =
      (∫ x in Ω, p.1 x * q.1 x) +
        ∑ i : Fin n, ∫ x in Ω, weakDerivRep p.1 i x * weakDerivRep q.1 i x := by
  rw [Submodule.coe_inner, h1zMk_coe, h1zMk_coe, PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [imgH_apply_zero, imgH_apply_succ, imgFun, inner_toLp_toLp_eq_integral]

/-! ## 二、工具 -/

/-- 若 `f` 在 `Ω` 外恒为零，则 `eLpNorm` 在 `volume.restrict Ω` 与 `volume` 下相同。 -/
theorem h1z_eLpNorm_restrict_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : NullMeasurableSet Ω volume) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ x, x ∉ Ω → f x = 0) (p : ℝ≥0∞) :
    eLpNorm f p (volume.restrict Ω) = eLpNorm f p volume := by
  classical
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume) (p := p) (f := f) (s := Ω) hΩ]
  have hind : Ω.indicator f = f := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact (hf x hx).symm
  rw [hind]

/-- `Lp` 元素之差的范数用其代表的 `eLpNorm` 表示。 -/
theorem h1z_toReal_eLpNorm_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) :
    (eLpNorm (fun x => f x - g x) 2 μ).toReal = ‖f - g‖ := by
  rw [Lp.norm_def]
  congr 1
  exact (eLpNorm_congr_ae (Lp.coeFn_sub f g)).symm

/-- 有限和的 `Tendsto`（`ℝ≥0∞` 值）。 -/
theorem h1z_finset_tendsto {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ → ℝ≥0∞)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun m => ∑ i ∈ s, f i m) atTop (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  | insert a s ha ih =>
      have ha' : Tendsto (f a) atTop (𝓝 0) := hf a (Finset.mem_insert_self a s)
      have hs' : Tendsto (fun m => ∑ i ∈ s, f i m) atTop (𝓝 0) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have heq : (fun m => ∑ i ∈ insert a s, f i m) = fun m => f a m + ∑ i ∈ s, f i m := by
        funext m
        rw [Finset.sum_insert ha]
      rw [heq]
      simpa using ha'.add hs'

/-! ## 三、弱导数对整体 `L²` 极限封闭 -/

/-- **弱导数对整体 `L²(ℝⁿ)` 极限封闭**。

`u m → U`、`g m → G` 于 `L²(volume)`，且 `g m` 是 `u m` 沿 `eᵢ` 的弱导数，
则 `G` 是 `U` 的弱导数：把分部积分恒等式中的两个积分用 Hölder 不等式过极限。 -/
theorem h1z_hasWeakDeriv_of_tendsto {u g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {U G : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : ∀ m, HasWeakDeriv (u m) (g m) i)
    (hum : ∀ m, MemLp (u m) 2 volume) (hgm : ∀ m, MemLp (g m) 2 volume)
    (hU : MemLp U 2 volume) (hG : MemLp G 2 volume)
    (hu : Tendsto (fun m => (eLpNorm (fun x => u m x - U x) 2 volume).toReal) atTop (𝓝 0))
    (hg : Tendsto (fun m => (eLpNorm (fun x => g m x - G x) 2 volume).toReal) atTop (𝓝 0)) :
    HasWeakDeriv U G i := by
  classical
  have key : ∀ (w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
      (wLim χ : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ m, MemLp (w m) 2 volume) → MemLp wLim 2 volume → MemLp χ 2 volume →
      Tendsto (fun m => (eLpNorm (fun x => w m x - wLim x) 2 volume).toReal) atTop (𝓝 0) →
      Tendsto (fun m => ∫ x, w m x * χ x) atTop (𝓝 (∫ x, wLim x * χ x)) := by
    intro w wLim χ hwm hwL hχ hconv
    have hsub : ∀ m, (∫ x, w m x * χ x) - ∫ x, wLim x * χ x
        = ∫ x, (w m x - wLim x) * χ x := by
      intro m
      have h1 : Integrable (fun x => w m x * χ x) volume :=
        memLp_one_iff_integrable.mp ((hwm m).mul hχ)
      have h2 : Integrable (fun x => wLim x * χ x) volume :=
        memLp_one_iff_integrable.mp (hwL.mul hχ)
      have h3 : (∫ x, (w m x - wLim x) * χ x)
          = (∫ x, w m x * χ x) - ∫ x, wLim x * χ x := by
        rw [show (fun x => (w m x - wLim x) * χ x)
            = (fun x => w m x * χ x) - (fun x => wLim x * χ x) by
          funext x
          simp only [Pi.sub_apply]
          ring]
        exact integral_sub h1 h2
      exact h3.symm
    have hlimN : Tendsto (fun m => ‖(∫ x, w m x * χ x) - ∫ x, wLim x * χ x‖) atTop (𝓝 0) := by
      simp only [hsub]
      set bound : ℕ → ℝ := fun m =>
        (eLpNorm (fun x => w m x - wLim x) 2 volume).toReal * (eLpNorm χ 2 volume).toReal
      have hbound_tendsto : Tendsto bound atTop (𝓝 0) := by
        simpa [bound] using hconv.mul_const (eLpNorm χ 2 volume).toReal
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tendsto
        (fun m => norm_nonneg _) (fun m => ?_)
      exact norm_integral_mul_le_l2 ((hwm m).sub hwL) hχ
    have hlim : Tendsto (fun m => (∫ x, w m x * χ x) - ∫ x, wLim x * χ x) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hlimN
    have hfin : Tendsto (fun m => ((∫ x, w m x * χ x) - ∫ x, wLim x * χ x)
        + ∫ x, wLim x * χ x) atTop (𝓝 ((0 : ℝ) + ∫ x, wLim x * χ x)) :=
      hlim.add tendsto_const_nhds
    simpa using hfin
  refine ⟨hU.locallyIntegrable (by norm_num), hG.locallyIntegrable (by norm_num),
    fun φ hφ hc => ?_⟩
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous
    (hasCompactSupport_fderiv_apply hc (EuclideanSpace.single i 1))
    (continuous_fderiv_apply hφ _)
  obtain ⟨D, hD⟩ := HasCompactSupport.exists_bound_of_continuous hc hφ.continuous
  have hψ_mem : MemLp (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) 2 volume :=
    memLp_of_bounded_of_hasCompactSupport (le_trans (norm_nonneg _) (hC 0))
      (continuous_fderiv_apply hφ _).aestronglyMeasurable hC
      (hasCompactSupport_fderiv_apply hc _)
  have hφ_mem : MemLp φ 2 volume :=
    memLp_of_bounded_of_hasCompactSupport (le_trans (norm_nonneg _) (hD 0))
      hφ.continuous.aestronglyMeasurable hD hc
  have h1 := key u U (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) hum hU hψ_mem hu
  have h2 := key g G φ hgm hG hφ_mem hg
  have hEq : (fun m => ∫ x, u m x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      = fun m => -(∫ x, g m x * φ x) := by
    funext m
    exact (h m).integral_eq_neg hφ hc
  have h1' : Tendsto (fun m => -(∫ x, g m x * φ x)) atTop
      (𝓝 (∫ x, U x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))) :=
    h1.congr' (Eventually.of_forall fun m => congrFun hEq m)
  have h2' : Tendsto (fun m => -(∫ x, g m x * φ x)) atTop (𝓝 (-(∫ x, G x * φ x))) := by
    simpa using h2.neg
  exact tendsto_nhds_unique h1' h2'

/-! ## 四、完备化：`h1zSub Ω` 的拓扑闭包

`h1zSub Ω = range (imgH Ω)` 是否闭于 `H1Hilb Ω`，等价于「`H^1_0(Ω)` 完备」这一
分析事实（见文末说明）。但它的**拓扑闭包** `h1zClosedSub Ω` 自动是闭子模，
因此自动是完备的内积空间（`Submodule.topologicalClosure.completeSpace`）。
这是 Lions–Magenes 可直接使用的 bundled Hilbert 空间 `V`（`H^1_0` 在 `H^1` 范数下的
完备化），且 `H1Submodule Ω → V` 是等距嵌入（`h1zMkC_norm`）。 -/

/-- `H^1_0(Ω)` 的像在 `H1Hilb` 中的拓扑闭包（自动是闭子模）。 -/
noncomputable def h1zClosedSub (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (H1Hilb Ω) :=
  (h1zSub Ω).topologicalClosure

/-- **完备的 bundled `H^1_0(Ω)`**（`H1Hilb` 中像的闭包），带
`NormedAddCommGroup`、`NormedSpace ℝ`、`InnerProductSpace ℝ` 与 `CompleteSpace` 实例。 -/
abbrev H1ZeroHilb (Ω : Set (EuclideanSpace ℝ (Fin n))) : Type := ↥(h1zClosedSub Ω)

/-- `h1zClosedSub Ω` 是闭子模。 -/
theorem h1zClosedSub_isClosed (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed ((h1zClosedSub Ω : Submodule ℝ (H1Hilb Ω)) : Set (H1Hilb Ω)) :=
  isClosed_closure

/-- **完备性**：`H1ZeroHilb Ω` 是完备的（`H1Hilb Ω` 完备，闭子集完备）。 -/
instance h1zClosedSub_completeSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    CompleteSpace (H1ZeroHilb Ω) :=
  Submodule.topologicalClosure.completeSpace (h1zSub Ω)

/-- `H^1_0(Ω)` 的像含于其闭包。 -/
theorem h1zSub_le_closedSub (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    h1zSub Ω ≤ h1zClosedSub Ω :=
  Submodule.le_topologicalClosure _

/-- `H1Submodule Ω` 映入完备化空间。 -/
noncomputable def h1zMkC (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : H1Submodule Ω) :
    H1ZeroHilb Ω :=
  ⟨imgH Ω p, h1zSub_le_closedSub Ω (h1zSub_mem_iff.mpr ⟨p, rfl⟩)⟩

/-- `h1zMkC` 的底层元素是 `imgH p`。 -/
@[simp]
theorem h1zMkC_coe {Ω : Set (EuclideanSpace ℝ (Fin n))} (p : H1Submodule Ω) :
    (h1zMkC Ω p : H1Hilb Ω) = imgH Ω p := rfl

/-- **等距**：`H^1_0(Ω)` 映入完备化空间时范数不变，
即 `‖u‖ = (h1HilbertENorm u).toReal = (∫_Ω |u|² + Σ_i |∂_i u|²)^{\frac{1}{2}}`。 -/
theorem h1zMkC_norm {Ω : Set (EuclideanSpace ℝ (Fin n))} (p : H1Submodule Ω) :
    ‖h1zMkC Ω p‖ = (h1HilbertENorm Ω p.1).toReal :=
  norm_imgH p

/-- **等距（差的版本）**：`h1zMkC` 保持距离。 -/
theorem h1zMkC_dist {Ω : Set (EuclideanSpace ℝ (Fin n))} (p q : H1Submodule Ω) :
    dist (h1zMkC Ω p) (h1zMkC Ω q) = ‖imgH Ω p - imgH Ω q‖ := by
  rw [dist_eq_norm]
  rfl

/-- `h1zMkC` 保持加法。 -/
theorem h1zMkC_add {Ω : Set (EuclideanSpace ℝ (Fin n))} (p q : H1Submodule Ω) :
    h1zMkC Ω (p + q) = h1zMkC Ω p + h1zMkC Ω q := by
  apply Subtype.ext
  show imgH Ω (p + q) = imgH Ω p + imgH Ω q
  exact imgH_add p q

/-- `h1zMkC` 把零映到零。 -/
theorem h1zMkC_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    h1zMkC Ω (0 : H1Submodule Ω) = 0 := by
  apply Subtype.ext
  show imgH Ω (0 : H1Submodule Ω) = 0
  exact imgH_zero

/-- **`H^1_0(Ω) → L²(Ω)` 的连续线性嵌入**：`x ↦ x` 的第 `0` 个坐标
（即 `⟦u⟧`）。算子范数 `≤ 1`。 -/
noncomputable def h1zClosedToL2 (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    H1ZeroHilb Ω →L[ℝ] L2 Ω :=
  LinearMap.mkContinuous
    { toFun := fun x => (x.1 : Fin (n + 1) → L2 Ω) 0
      map_add' := by
        intro x y
        show ((x + y : H1ZeroHilb Ω).1 : Fin (n + 1) → L2 Ω) 0
          = ((x.1 : Fin (n + 1) → L2 Ω) 0 + (y.1 : Fin (n + 1) → L2 Ω) 0)
        rw [Submodule.coe_add, PiLp.add_apply]
      map_smul' := by
        intro c x
        show ((c • x : H1ZeroHilb Ω).1 : Fin (n + 1) → L2 Ω) 0
          = c • ((x.1 : Fin (n + 1) → L2 Ω) 0)
        rw [Submodule.coe_smul, PiLp.smul_apply] }
    1
    (fun x => by
      have h : ‖((x.1 : Fin (n + 1) → L2 Ω) 0)‖ ≤ ‖x.1‖ := PiLp.norm_apply_le x.1 0
      simpa using h)


/-! ## 五、像的闭性

`h1zSub Ω = range (imgH Ω)` 在 `H1Hilb Ω` 中是闭的，这等价于「`H^1_0(Ω)` 完备」。
证明见 `h1z_exists_memWkp0On_imgH_eq` 的说明。 -/

/-- 试验函数在 `Ω` 外恒为零。 -/
theorem h1z_testFunction_eq_zero_of_notMem {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (h : TestFunction Ω ψ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ Ω) : ψ y = 0 := by
  by_contra hne
  exact hy (h.tsupport_subset (subset_tsupport ψ hne))

/-- 试验函数沿方向 `v` 的方向导数在 `Ω` 外恒为零。 -/
theorem h1z_testFunction_fderiv_apply_eq_zero_of_notMem
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : TestFunction Ω ψ) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∉ Ω)
    (v : EuclideanSpace ℝ (Fin n)) : (fderiv ℝ ψ y) v = 0 := by
  have hy' : y ∉ tsupport ψ := fun hmem => hy (h.tsupport_subset hmem)
  have hev : ∀ᶠ z in 𝓝 y, ψ z = 0 := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy'] with z hz
    by_contra hne
    exact hz (subset_tsupport ψ hne)
  have h0 : HasFDerivAt ψ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y :=
    (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev
  rw [h0.fderiv]
  simp

/-- 若连续函数 `f` 的支撑含于 `Ω`，则 `eLpNorm` 在 `volume.restrict Ω` 与 `volume` 下相同。 -/
theorem h1z_eLpNorm_restrict_eq_of_support_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f)
    (hsupp : Function.support f ⊆ Ω) (p : ℝ≥0∞) :
    eLpNorm f p (volume.restrict Ω) = eLpNorm f p volume := by
  have hzero : ∀ y, y ∉ Function.support f → f y = 0 := fun y hy => by
    simpa [Function.mem_support] using hy
  have h1 : eLpNorm f p (volume.restrict (Function.support f)) = eLpNorm f p volume :=
    h1z_eLpNorm_restrict_eq hf.isOpen_support.measurableSet.nullMeasurableSet hzero p
  have h2 : eLpNorm f p (volume.restrict (Function.support f)) ≤
      eLpNorm f p (volume.restrict Ω) :=
    eLpNorm_mono_measure f (Measure.restrict_mono_set volume hsupp)
  have h3 : eLpNorm f p (volume.restrict Ω) ≤ eLpNorm f p volume :=
    eLpNorm_mono_measure f Measure.restrict_le_self
  exact le_antisymm h3 (h1 ▸ h2)

/-- 试验函数属于 `L²(ℝⁿ)`。 -/
theorem h1z_memLp_testFunction {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (h : TestFunction Ω ψ) : MemLp ψ 2 volume := by
  obtain ⟨C, hC⟩ := h.hasCompactSupport.exists_bound_of_continuous h.contDiff.continuous
  exact memLp_of_bounded_of_hasCompactSupport (le_trans (norm_nonneg _) (hC 0))
    h.contDiff.continuous.aestronglyMeasurable hC h.hasCompactSupport

/-- 试验函数的一阶方向导数属于 `L²(ℝⁿ)`。 -/
theorem h1z_memLp_iterDeriv_testFunction {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (h : TestFunction Ω ψ) (i : Fin n) :
    MemLp (iterDeriv ψ [i]) 2 volume := by
  have hcont : Continuous fun z => (fderiv ℝ ψ z) (EuclideanSpace.single i 1) :=
    continuous_fderiv_apply h.contDiff _
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous
    (hasCompactSupport_fderiv_apply h.hasCompactSupport (EuclideanSpace.single i 1)) hcont
  refine memLp_of_bounded_of_hasCompactSupport (le_trans (norm_nonneg _) (hC 0))
    hcont.aestronglyMeasurable ?_
    (hasCompactSupport_fderiv_apply h.hasCompactSupport _)
  simpa [iterDeriv_cons, iterDeriv_nil] using hC

/-- **局部逼近**：`H^1_0(Ω)` 的元素可用试验函数在 `H^1` 半范数下任意逼近，
且一阶导数收敛到 `WeakDerivRep`（即 `imgH` 使用的弱导数代表）。 -/
theorem h1z_exists_testFunction_close {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p : H1Submodule Ω) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, TestFunction Ω ψ ∧
      eLpNorm (ψ - p.1) 2 (volume.restrict Ω) < ε ∧
      ∀ i : Fin n,
        eLpNorm (iterDeriv ψ [i] - weakDerivRep p.1 i) 2 (volume.restrict Ω) < ε := by
  classical
  obtain ⟨-, uₘ, htest, hder⟩ := p.2
  -- 零阶
  obtain ⟨g₀, hg₀, ht₀⟩ := hder [] (by simp)
  obtain rfl : g₀ = p.1 := hg₀
  -- 一阶：每个方向的弱导数都可以取 `weakDerivRep`
  have hfirst : ∀ i : Fin n, ∃ g, HasWeakDeriv p.1 g i ∧
      Tendsto (fun m => eLpNorm (fun y => iterDeriv (uₘ m) [i] y - g y) 2 (volume.restrict Ω))
        atTop (𝓝 0) := by
    intro i
    obtain ⟨g, hg, ht⟩ := hder [i] (by simp)
    obtain ⟨h, hh, hgh⟩ := hg
    obtain rfl : h = p.1 := hh
    exact ⟨g, hgh, ht⟩
  choose G hG hGt using hfirst
  have hrep : ∀ i : Fin n, G i =ᵐ[volume] weakDerivRep p.1 i :=
    fun i => (weakDerivRep_ae_eq (hG i)).symm
  have ht0 : Tendsto (fun m => eLpNorm (uₘ m - p.1) 2 (volume.restrict Ω))
      atTop (𝓝 0) := ht₀
  have hti : ∀ i : Fin n, Tendsto (fun m => eLpNorm
      (iterDeriv (uₘ m) [i] - weakDerivRep p.1 i) 2 (volume.restrict Ω))
      atTop (𝓝 0) := by
    intro i
    refine (hGt i).congr' (Eventually.of_forall fun m => ?_)
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_of_ae (hrep i)] with y hy
    simp only [Pi.sub_apply, hy]
  have hall : ∀ᶠ m in atTop,
      eLpNorm (uₘ m - p.1) 2 (volume.restrict Ω) < ε ∧
      ∀ i : Fin n, eLpNorm (iterDeriv (uₘ m) [i] - weakDerivRep p.1 i)
        2 (volume.restrict Ω) < ε := by
    refine ((tendsto_order.1 ht0).2 ε (bot_lt_iff_ne_bot.mpr hε)).and ?_
    exact Filter.eventually_all.mpr fun i =>
      (tendsto_order.1 (hti i)).2 ε (bot_lt_iff_ne_bot.mpr hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hall
  exact ⟨uₘ N, htest N, (hN N le_rfl).1, fun i => (hN N le_rfl).2 i⟩


/-- `imgH` 的第 `0` 个分量就是 `⟦u⟧`。 -/
theorem h1z_imgH_zero_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} (p : H1Submodule Ω) :
    (imgH Ω p) 0 = (memLp_of_memWkp0On p.2).toLp p.1 := by
  rw [imgH_apply_zero]
  rfl

/-- `imgH` 的第 `i+1` 个分量就是 `⟦∂ᵢu⟧`。 -/
theorem h1z_imgH_succ_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} (p : H1Submodule Ω) (i : Fin n) :
    (imgH Ω p) i.succ =
      (memLp_weakDerivRep_of_memWkp0On p.2 i).toLp (weakDerivRep p.1 i) := by
  rw [imgH_apply_succ]
  rfl

/-- 试验函数之差的支撑含于 `Ω`。 -/
theorem h1z_support_sub_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ : TestFunction Ω ψ₁)
    (h₂ : TestFunction Ω ψ₂) : Function.support (ψ₁ - ψ₂) ⊆ Ω := by
  intro y hy
  by_contra hyΩ
  refine hy ?_
  show ψ₁ y - ψ₂ y = 0
  rw [h1z_testFunction_eq_zero_of_notMem h₁ hyΩ, h1z_testFunction_eq_zero_of_notMem h₂ hyΩ,
    sub_self]

/-- 试验函数一阶方向导数之差的支撑含于 `Ω`。 -/
theorem h1z_support_iterDeriv_sub_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ : TestFunction Ω ψ₁)
    (h₂ : TestFunction Ω ψ₂) (i : Fin n) :
    Function.support (iterDeriv ψ₁ [i] - iterDeriv ψ₂ [i]) ⊆ Ω := by
  intro y hy
  by_contra hyΩ
  refine hy ?_
  show iterDeriv ψ₁ [i] y - iterDeriv ψ₂ [i] y = 0
  simp only [iterDeriv_cons, iterDeriv_nil]
  rw [h1z_testFunction_fderiv_apply_eq_zero_of_notMem h₁ hyΩ (EuclideanSpace.single i 1),
    h1z_testFunction_fderiv_apply_eq_zero_of_notMem h₂ hyΩ (EuclideanSpace.single i 1),
    sub_self]

/-- 试验函数之差的 `eLpNorm` 在 `volume.restrict Ω` 与 `volume` 下相同。 -/
theorem h1z_eLpNorm_sub_restrict_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ : TestFunction Ω ψ₁)
    (h₂ : TestFunction Ω ψ₂) (p : ℝ≥0∞) :
    eLpNorm (ψ₁ - ψ₂) p (volume.restrict Ω) = eLpNorm (ψ₁ - ψ₂) p volume :=
  h1z_eLpNorm_restrict_eq_of_support_subset
    (h₁.contDiff.continuous.sub h₂.contDiff.continuous) (h1z_support_sub_subset h₁ h₂) p

/-- 试验函数一阶方向导数之差的 `eLpNorm` 在两个测度下相同。 -/
theorem h1z_eLpNorm_iterDeriv_sub_restrict_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h₁ : TestFunction Ω ψ₁)
    (h₂ : TestFunction Ω ψ₂) (i : Fin n) (p : ℝ≥0∞) :
    eLpNorm (iterDeriv ψ₁ [i] - iterDeriv ψ₂ [i]) p (volume.restrict Ω)
      = eLpNorm (iterDeriv ψ₁ [i] - iterDeriv ψ₂ [i]) p volume := by
  have hc₁ : Continuous (iterDeriv ψ₁ [i]) := by
    rw [iterDeriv_cons, iterDeriv_nil]
    exact continuous_fderiv_apply h₁.contDiff _
  have hc₂ : Continuous (iterDeriv ψ₂ [i]) := by
    rw [iterDeriv_cons, iterDeriv_nil]
    exact continuous_fderiv_apply h₂.contDiff _
  exact h1z_eLpNorm_restrict_eq_of_support_subset (hc₁.sub hc₂)
    (h1z_support_iterDeriv_sub_subset h₁ h₂ i) p

/-- `eLpNorm` 的三点不等式（`ℝ` 值）。 -/
theorem h1z_toReal_eLpNorm_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hfg : MemLp (f - g) 2 μ) (hgh : MemLp (g - h) 2 μ) :
    (eLpNorm (f - h) 2 μ).toReal ≤
      (eLpNorm (f - g) 2 μ).toReal + (eLpNorm (g - h) 2 μ).toReal := by
  have heq : f - h = (f - g) + (g - h) := by
    funext y
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have h1 : (eLpNorm (f - h) 2 μ).toReal
      = ‖(hfg.add hgh).toLp ((f - g) + (g - h))‖ := by
    rw [heq]
    exact (Lp.norm_toLp ((f - g) + (g - h)) (hfg.add hgh)).symm
  have h2 : (hfg.add hgh).toLp ((f - g) + (g - h))
      = hfg.toLp (f - g) + hgh.toLp (g - h) := MemLp.toLp_add hfg hgh
  have h4 : ‖hfg.toLp (f - g)‖ = (eLpNorm (f - g) 2 μ).toReal :=
    Lp.norm_toLp (f - g) hfg
  have h5 : ‖hgh.toLp (g - h)‖ = (eLpNorm (g - h) 2 μ).toReal :=
    Lp.norm_toLp (g - h) hgh
  rw [h1, h2, ← h4, ← h5]
  exact norm_add_le _ _

/-- 两个 `MemLp` 函数之差的 `eLpNorm` 的 `toReal` 等于其 `Lp` 元素之差的范数。 -/
theorem h1z_toReal_eLpNorm_sub_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f - g) 2 μ).toReal = ‖hf.toLp f - hg.toLp g‖ := by
  rw [← Lp.norm_toLp (f - g) (hf.sub hg), MemLp.toLp_sub hf hg]

/-- `H^1_0` 两元素零阶差的 `L²(Ω)` 范数不超过其 `imgH` 像的 ℓ² 距离。 -/
theorem h1z_toReal_eLpNorm_sub_le_imgH {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p q : H1Submodule Ω) :
    (eLpNorm (p.1 - q.1) 2 (volume.restrict Ω)).toReal ≤ ‖imgH Ω p - imgH Ω q‖ := by
  have hp : MemLp p.1 2 (volume.restrict Ω) := memLp_of_memWkp0On p.2
  have hq : MemLp q.1 2 (volume.restrict Ω) := memLp_of_memWkp0On q.2
  rw [← Lp.norm_toLp (p.1 - q.1) (hp.sub hq), MemLp.toLp_sub hp hq,
    ← h1z_imgH_zero_eq p, ← h1z_imgH_zero_eq q, ← PiLp.sub_apply]
  exact PiLp.norm_apply_le (imgH Ω p - imgH Ω q) 0

/-- `H^1_0` 两元素的一阶弱导数之差的 `L²(Ω)` 范数不超过其 `imgH` 像的 ℓ² 距离。 -/
theorem h1z_toReal_eLpNorm_weakDerivRep_sub_le_imgH {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p q : H1Submodule Ω) (i : Fin n) :
    (eLpNorm (weakDerivRep p.1 i - weakDerivRep q.1 i) 2 (volume.restrict Ω)).toReal
      ≤ ‖imgH Ω p - imgH Ω q‖ := by
  have hp : MemLp (weakDerivRep p.1 i) 2 (volume.restrict Ω) :=
    memLp_weakDerivRep_of_memWkp0On p.2 i
  have hq : MemLp (weakDerivRep q.1 i) 2 (volume.restrict Ω) :=
    memLp_weakDerivRep_of_memWkp0On q.2 i
  rw [← Lp.norm_toLp (weakDerivRep p.1 i - weakDerivRep q.1 i) (hp.sub hq),
    MemLp.toLp_sub hp hq, ← h1z_imgH_succ_eq (p := p) i, ← h1z_imgH_succ_eq (p := q) i,
    ← PiLp.sub_apply]
  exact PiLp.norm_apply_le (imgH Ω p - imgH Ω q) i.succ


set_option maxHeartbeats 2000000 in
/-- **主引理**：`imgH` 的极限仍在 `imgH` 的像中。

证明见文件开头第七步方案；此处按该方案逐步实现：

1. 对每个 `k`，用 `(Ps k).2 : MemWkp0On 2 1 Ω (Ps k).1` 定义中的试验函数列选 `ψ k`，
   使 `ψ k` 的零阶与一阶分量在 `L²(Ω)` 中与 `Ps k` 的相应分量相差不超过 `(k+1)⁻¹`；
2. 由 `h1z_eLpNorm_sub_restrict_eq`，`ψ k - ψ m` 与 `∂ᵢψ k - ∂ᵢψ m` 的 `eLpNorm`
   在 `volume` 与 `volume.restrict Ω` 下相同，故零延拓后是 `L²(ℝⁿ)` 的 Cauchy 列；
   三点不等式把差分成「`ψ k - Ps k`」、「`Ps k - Ps m`」、「`Ps m - ψ m`」三段，
   中间一段由 `imgH (Ps k)` 的收敛控制（`h1z_toReal_eLpNorm_sub_le_imgH`）；
3. 记整体极限 `Ψ₀`、`Ξ₀ i`；`h1z_hasWeakDeriv_of_tendsto` 给出 `HasWeakDeriv Ψ (Ξ i) i`；
4. `ψ k` 就是 `Ψ` 的试验函数逼近列（`restrict Ω` 的 `eLpNorm` 被 `volume` 的控住），
   故 `MemWkp0On 2 1 Ω Ψ`；
5. `imgH ⟨Ψ, ·⟩` 与 `x` 的各分量都是 `⟦ψ k⟧`（或 `⟦∂ᵢψ k⟧`）在 `L²(Ω)` 中的极限。 -/
theorem h1z_exists_memWkp0On_imgH_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Ps : ℕ → H1Submodule Ω} {x : H1Hilb Ω}
    (hx : Tendsto (fun k => imgH Ω (Ps k)) atTop (𝓝 x)) :
    ∃ Ψ : EuclideanSpace ℝ (Fin n) → ℝ, (∀ᵐ y ∂(volume.restrict Ωᶜ), Ψ y = 0) ∧
      ∃ hΨ : MemWkp0On 2 1 Ω Ψ, imgH Ω ⟨Ψ, hΨ⟩ = x := by
  classical
  -- 步 1：逐 `k` 选试验函数
  have hpick : ∀ k : ℕ, ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ, TestFunction Ω ψ ∧
      eLpNorm (ψ - (Ps k).1) 2 (volume.restrict Ω) < ENNReal.ofReal ((k : ℝ) + 1)⁻¹ ∧
      ∀ i : Fin n, eLpNorm (iterDeriv ψ [i] - weakDerivRep (Ps k).1 i)
        2 (volume.restrict Ω) < ENNReal.ofReal ((k : ℝ) + 1)⁻¹ := by
    intro k
    exact h1z_exists_testFunction_close (Ps k) (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k => Classical.choose (hpick k)
  have hψtest : ∀ k, TestFunction Ω (ψ k) := fun k => (Classical.choose_spec (hpick k)).1
  have hψ0 : ∀ k, eLpNorm (ψ k - (Ps k).1) 2 (volume.restrict Ω)
      < ENNReal.ofReal ((k : ℝ) + 1)⁻¹ := fun k => (Classical.choose_spec (hpick k)).2.1
  have hψi : ∀ k (i : Fin n), eLpNorm (iterDeriv (ψ k) [i] - weakDerivRep (Ps k).1 i)
      2 (volume.restrict Ω) < ENNReal.ofReal ((k : ℝ) + 1)⁻¹ :=
    fun k => (Classical.choose_spec (hpick k)).2.2
  -- 步 2：零延拓后的整体 `L²` 元素
  have hM : ∀ k, MemLp (ψ k) 2 volume := fun k => h1z_memLp_testFunction (hψtest k)
  have hMr : ∀ k, MemLp (ψ k) 2 (volume.restrict Ω) :=
    fun k => MemLp.mono_measure Measure.restrict_le_self (hM k)
  have hMd : ∀ (k : ℕ) (i : Fin n), MemLp (iterDeriv (ψ k) [i]) 2 volume :=
    fun k i => h1z_memLp_iterDeriv_testFunction (hψtest k) i
  have hMdr : ∀ (k : ℕ) (i : Fin n), MemLp (iterDeriv (ψ k) [i]) 2 (volume.restrict Ω) :=
    fun k i => MemLp.mono_measure Measure.restrict_le_self (hMd k i)
  let F : ℕ → Lp ℝ 2 volume := fun k => (hM k).toLp (ψ k)
  let D : ℕ → Fin n → Lp ℝ 2 volume := fun k i => (hMd k i).toLp (iterDeriv (ψ k) [i])
  have hFdef : ∀ k, F k = (hM k).toLp (ψ k) := fun k => rfl
  have hDdef : ∀ k i, D k i = (hMd k i).toLp (iterDeriv (ψ k) [i]) := fun k i => rfl
  -- 步 3：`ℝ` 值的界
  have hbound0 : ∀ k, (eLpNorm (ψ k - (Ps k).1) 2 (volume.restrict Ω)).toReal
      < ((k : ℝ) + 1)⁻¹ := by
    intro k
    have hne : eLpNorm (ψ k - (Ps k).1) 2 (volume.restrict Ω) ≠ ⊤ :=
      MemLp.eLpNorm_ne_top ((hMr k).sub (memLp_of_memWkp0On (Ps k).2))
    have hpos : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
    rw [← ENNReal.toReal_ofReal hpos]
    exact (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).mpr (hψ0 k)
  have hboundi : ∀ (k : ℕ) (i : Fin n),
      (eLpNorm (iterDeriv (ψ k) [i] - weakDerivRep (Ps k).1 i)
        2 (volume.restrict Ω)).toReal < ((k : ℝ) + 1)⁻¹ := by
    intro k i
    have hne : eLpNorm (iterDeriv (ψ k) [i] - weakDerivRep (Ps k).1 i)
        2 (volume.restrict Ω) ≠ ⊤ :=
      MemLp.eLpNorm_ne_top ((hMdr k i).sub (memLp_weakDerivRep_of_memWkp0On (Ps k).2 i))
    have hpos : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
    rw [← ENNReal.toReal_ofReal hpos]
    exact (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).mpr (hψi k i)
  have hδ : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- 步 4：`F`（零阶）的差估计
  have hchainF : ∀ k m, ‖F k - F m‖
      ≤ ((k : ℝ) + 1)⁻¹ + ‖imgH Ω (Ps k) - imgH Ω (Ps m)‖ + ((m : ℝ) + 1)⁻¹ := by
    intro k m
    have hnorm : ‖F k - F m‖ = (eLpNorm (ψ k - ψ m) 2 (volume.restrict Ω)).toReal := by
      have hg : ‖F k - F m‖ = (eLpNorm (ψ k - ψ m) 2 volume).toReal := by
        rw [hFdef k, hFdef m, ← Lp.norm_toLp (ψ k - ψ m) ((hM k).sub (hM m)),
          MemLp.toLp_sub (hM k) (hM m)]
      rw [hg, ← h1z_eLpNorm_sub_restrict_eq (hψtest k) (hψtest m) 2]
    rw [hnorm]
    have hpt := h1z_toReal_eLpNorm_sub_le (f := ψ k) (g := (Ps k).1) (h := ψ m)
      ((hMr k).sub (memLp_of_memWkp0On (Ps k).2))
      ((memLp_of_memWkp0On (Ps k).2).sub (hMr m))
    have hpt2 := h1z_toReal_eLpNorm_sub_le (f := (Ps k).1) (g := (Ps m).1) (h := ψ m)
      ((memLp_of_memWkp0On (Ps k).2).sub (memLp_of_memWkp0On (Ps m).2))
      ((memLp_of_memWkp0On (Ps m).2).sub (hMr m))
    have hneg : (Ps m).1 - ψ m = -(ψ m - (Ps m).1) := by
      funext y
      simp only [Pi.sub_apply, Pi.neg_apply]
      ring
    have hsym : (eLpNorm ((Ps m).1 - ψ m) 2 (volume.restrict Ω)).toReal
        = (eLpNorm (ψ m - (Ps m).1) 2 (volume.restrict Ω)).toReal := by
      rw [hneg, eLpNorm_neg]
    have hmid := h1z_toReal_eLpNorm_sub_le_imgH (Ps k) (Ps m)
    linarith [hbound0 k, hbound0 m, hsym, hmid, hpt, hpt2]
  -- 步 4'：`D`（一阶）的差估计
  have hchainD : ∀ (i : Fin n) k m, ‖D k i - D m i‖
      ≤ ((k : ℝ) + 1)⁻¹ + ‖imgH Ω (Ps k) - imgH Ω (Ps m)‖ + ((m : ℝ) + 1)⁻¹ := by
    intro i k m
    have hnorm : ‖D k i - D m i‖
        = (eLpNorm (iterDeriv (ψ k) [i] - iterDeriv (ψ m) [i])
            2 (volume.restrict Ω)).toReal := by
      have hg : ‖D k i - D m i‖
          = (eLpNorm (iterDeriv (ψ k) [i] - iterDeriv (ψ m) [i]) 2 volume).toReal := by
        rw [hDdef k i, hDdef m i, ← Lp.norm_toLp (iterDeriv (ψ k) [i] - iterDeriv (ψ m) [i])
          ((hMd k i).sub (hMd m i)), MemLp.toLp_sub (hMd k i) (hMd m i)]
      rw [hg, ← h1z_eLpNorm_iterDeriv_sub_restrict_eq (hψtest k) (hψtest m) i 2]
    rw [hnorm]
    have hpt := h1z_toReal_eLpNorm_sub_le (f := iterDeriv (ψ k) [i])
      (g := weakDerivRep (Ps k).1 i) (h := iterDeriv (ψ m) [i])
      ((hMdr k i).sub (memLp_weakDerivRep_of_memWkp0On (Ps k).2 i))
      ((memLp_weakDerivRep_of_memWkp0On (Ps k).2 i).sub (hMdr m i))
    have hpt2 := h1z_toReal_eLpNorm_sub_le (f := weakDerivRep (Ps k).1 i)
      (g := weakDerivRep (Ps m).1 i) (h := iterDeriv (ψ m) [i])
      ((memLp_weakDerivRep_of_memWkp0On (Ps k).2 i).sub
        (memLp_weakDerivRep_of_memWkp0On (Ps m).2 i))
      ((memLp_weakDerivRep_of_memWkp0On (Ps m).2 i).sub (hMdr m i))
    have hneg : weakDerivRep (Ps m).1 i - iterDeriv (ψ m) [i]
        = -(iterDeriv (ψ m) [i] - weakDerivRep (Ps m).1 i) := by
      funext y
      simp only [Pi.sub_apply, Pi.neg_apply]
      ring
    have hsym : (eLpNorm (weakDerivRep (Ps m).1 i - iterDeriv (ψ m) [i])
        2 (volume.restrict Ω)).toReal
        = (eLpNorm (iterDeriv (ψ m) [i] - weakDerivRep (Ps m).1 i)
          2 (volume.restrict Ω)).toReal := by
      rw [hneg, eLpNorm_neg]
    have hmid := h1z_toReal_eLpNorm_weakDerivRep_sub_le_imgH (Ps k) (Ps m) i
    linarith [hboundi k i, hboundi m i, hsym, hmid, hpt, hpt2]
  -- 步 5：Cauchy 性与极限
  have hcauchyF : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε3 : (0 : ℝ) < ε / 3 := by linarith
    have hε6 : (0 : ℝ) < ε / 6 := by linarith
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hδ (ε / 3) hε3
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hx (ε / 6) hε6
    refine ⟨max N1 N2, fun m hm n hn => ?_⟩
    have hm1 : ((m : ℝ) + 1)⁻¹ < ε / 3 := by
      have h := hN1 m (le_trans (le_max_left _ _) hm)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hn1 : ((n : ℝ) + 1)⁻¹ < ε / 3 := by
      have h := hN1 n (le_trans (le_max_left _ _) hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hm2 : ‖imgH Ω (Ps m) - x‖ < ε / 6 := by
      rw [← dist_eq_norm]
      exact hN2 m (le_trans (le_max_right _ _) hm)
    have hn2 : ‖x - imgH Ω (Ps n)‖ < ε / 6 := by
      rw [← dist_eq_norm, dist_comm]
      exact hN2 n (le_trans (le_max_right _ _) hn)
    have hmn : ‖imgH Ω (Ps m) - imgH Ω (Ps n)‖ < ε / 3 := by
      have h := dist_triangle (imgH Ω (Ps m)) x (imgH Ω (Ps n))
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
      linarith
    have hstep := hchainF m n
    rw [dist_eq_norm]
    linarith
  have hcauchyD : ∀ i : Fin n, CauchySeq (fun k => D k i) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε3 : (0 : ℝ) < ε / 3 := by linarith
    have hε6 : (0 : ℝ) < ε / 6 := by linarith
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hδ (ε / 3) hε3
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hx (ε / 6) hε6
    refine ⟨max N1 N2, fun m hm n hn => ?_⟩
    have hm1 : ((m : ℝ) + 1)⁻¹ < ε / 3 := by
      have h := hN1 m (le_trans (le_max_left _ _) hm)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hn1 : ((n : ℝ) + 1)⁻¹ < ε / 3 := by
      have h := hN1 n (le_trans (le_max_left _ _) hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hm2 : ‖imgH Ω (Ps m) - x‖ < ε / 6 := by
      rw [← dist_eq_norm]
      exact hN2 m (le_trans (le_max_right _ _) hm)
    have hn2 : ‖x - imgH Ω (Ps n)‖ < ε / 6 := by
      rw [← dist_eq_norm, dist_comm]
      exact hN2 n (le_trans (le_max_right _ _) hn)
    have hmn : ‖imgH Ω (Ps m) - imgH Ω (Ps n)‖ < ε / 3 := by
      have h := dist_triangle (imgH Ω (Ps m)) x (imgH Ω (Ps n))
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
      linarith
    have hstep := hchainD i m n
    rw [dist_eq_norm]
    linarith
  obtain ⟨Ψ₀, hΨ₀⟩ := cauchySeq_tendsto_of_complete hcauchyF
  have hlimD : ∀ i : Fin n, ∃ Ξ : Lp ℝ 2 volume, Tendsto (fun k => D k i) atTop (𝓝 Ξ) :=
    fun i => cauchySeq_tendsto_of_complete (hcauchyD i)
  choose Ξ₀ hΞ₀ using hlimD
  let Ψ : EuclideanSpace ℝ (Fin n) → ℝ := (Ψ₀ : EuclideanSpace ℝ (Fin n) → ℝ)
  let Ξ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i => (Ξ₀ i : EuclideanSpace ℝ (Fin n) → ℝ)
  have hΨmem : MemLp Ψ 2 volume := Lp.memLp Ψ₀
  have hΞmem : ∀ i : Fin n, MemLp (Ξ i) 2 volume := fun i => Lp.memLp (Ξ₀ i)
  have hΨ₀coe : hΨmem.toLp Ψ = Ψ₀ := Lp.toLp_coeFn Ψ₀ hΨmem
  have hΞcoe : ∀ i : Fin n, (hΞmem i).toLp (Ξ i) = Ξ₀ i :=
    fun i => Lp.toLp_coeFn (Ξ₀ i) (hΞmem i)
  have hnormsF : ∀ k, ‖F k - Ψ₀‖ = (eLpNorm (ψ k - Ψ) 2 volume).toReal := by
    intro k
    rw [hFdef k, ← hΨ₀coe, ← h1z_toReal_eLpNorm_sub_toLp (hM k) hΨmem]
  have hnormsD : ∀ (i : Fin n) k, ‖D k i - Ξ₀ i‖
      = (eLpNorm (iterDeriv (ψ k) [i] - Ξ i) 2 volume).toReal := by
    intro i k
    rw [hDdef k i, ← hΞcoe i, ← h1z_toReal_eLpNorm_sub_toLp (hMd k i) (hΞmem i)]
  have hseqF : Tendsto (fun k => ‖F k - Ψ₀‖) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => Ψ₀) atTop (𝓝 Ψ₀) := tendsto_const_nhds
    have h := (hΨ₀.sub hc).norm
    simpa using h
  have hseqD : ∀ i : Fin n, Tendsto (fun k => ‖D k i - Ξ₀ i‖) atTop (𝓝 0) := by
    intro i
    have hc : Tendsto (fun _ : ℕ => Ξ₀ i) atTop (𝓝 (Ξ₀ i)) := tendsto_const_nhds
    have h := ((hΞ₀ i).sub hc).norm
    simpa using h
  have hconvΨr : Tendsto (fun k => (eLpNorm (ψ k - Ψ) 2 volume).toReal) atTop (𝓝 0) := by
    have hfun : (fun k => ‖F k - Ψ₀‖) = fun k => (eLpNorm (ψ k - Ψ) 2 volume).toReal :=
      funext fun k => hnormsF k
    rw [hfun] at hseqF
    exact hseqF
  have hconvΞr : ∀ i : Fin n,
      Tendsto (fun k => (eLpNorm (iterDeriv (ψ k) [i] - Ξ i) 2 volume).toReal) atTop (𝓝 0) := by
    intro i
    have hfun : (fun k => ‖D k i - Ξ₀ i‖)
        = fun k => (eLpNorm (iterDeriv (ψ k) [i] - Ξ i) 2 volume).toReal :=
      funext fun k => hnormsD i k
    have hthis := hseqD i
    rw [hfun] at hthis
    exact hthis
  have hconvΨe : Tendsto (fun k => eLpNorm (ψ k - Ψ) 2 volume) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => ENNReal.ofReal ‖F k - Ψ₀‖) atTop (𝓝 0) := by
      exact (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hseqF
    refine h2.congr' (Eventually.of_forall fun k => ?_)
    rw [hnormsF k, ENNReal.ofReal_toReal (MemLp.eLpNorm_ne_top ((hM k).sub hΨmem))]
  have hconvΞe : ∀ i : Fin n,
      Tendsto (fun k => eLpNorm (iterDeriv (ψ k) [i] - Ξ i) 2 volume) atTop (𝓝 0) := by
    intro i
    have h2 : Tendsto (fun k => ENNReal.ofReal ‖D k i - Ξ₀ i‖) atTop (𝓝 0) := by
      exact (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp (hseqD i)
    refine h2.congr' (Eventually.of_forall fun k => ?_)
    rw [hnormsD i k, ENNReal.ofReal_toReal (MemLp.eLpNorm_ne_top ((hMd k i).sub (hΞmem i)))]
  -- 步 6：`HasWeakDeriv` 与 `MemWkp0On`
  have hweak : ∀ i : Fin n, HasWeakDeriv Ψ (Ξ i) i := by
    intro i
    refine h1z_hasWeakDeriv_of_tendsto (u := ψ) (g := fun k => iterDeriv (ψ k) [i])
      (U := Ψ) (G := Ξ i) (fun k => ?_) (fun k => hM k) (fun k => hMd k i) hΨmem
      (hΞmem i) hconvΨr (hconvΞr i)
    obtain ⟨h, hh, hgh⟩ := hasWeakDerivMulti_iterDeriv (hψtest k).contDiff [i]
    obtain rfl : h = ψ k := hh
    exact hgh
  have hMemWkp : MemWkpOn 2 1 Ω Ψ := by
    intro is his
    cases is with
    | nil => exact ⟨Ψ, rfl, MemLp.mono_measure Measure.restrict_le_self hΨmem⟩
    | cons i is =>
        cases is with
        | nil => exact ⟨Ξ i, ⟨Ψ, rfl, hweak i⟩,
            MemLp.mono_measure Measure.restrict_le_self (hΞmem i)⟩
        | cons j js => exact absurd his (by simp)
  have happrox : ∀ α : MultiIndex n, α.length ≤ 1 → ∃ g, HasWeakDerivMulti Ψ α g ∧
      Tendsto (fun m => eLpNorm (iterDeriv (ψ m) α - g) 2 (volume.restrict Ω))
        atTop (𝓝 0) := by
    intro α hα
    cases α with
    | nil => exact ⟨Ψ, rfl, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hconvΨe (fun _ => zero_le)
        (fun m => eLpNorm_mono_measure (ψ m - Ψ) Measure.restrict_le_self)⟩
    | cons i is =>
        cases is with
        | nil => exact ⟨Ξ i, ⟨Ψ, rfl, hweak i⟩,
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconvΞe i)
              (fun _ => zero_le)
              (fun m => eLpNorm_mono_measure (iterDeriv (ψ m) [i] - Ξ i)
                Measure.restrict_le_self)⟩
        | cons j js => exact absurd hα (by simp)
  have hmemWkp0 : MemWkp0On 2 1 Ω Ψ := ⟨hMemWkp, ψ, hψtest, happrox⟩
  -- `Ψ` 在 `Ω` 外 a.e. 为零（`ψ k` 全在 `Ω` 内，故它们的 `L²` 极限在 `Ωᶜ` 上 a.e. 为零）
  have hΨae : ∀ᵐ y ∂(volume.restrict Ωᶜ), Ψ y = 0 := by
    have hzero : eLpNorm Ψ 2 (volume.restrict Ωᶜ) = 0 := by
      refine le_antisymm ?_ zero_le
      have hbound : ∀ k, eLpNorm Ψ 2 (volume.restrict Ωᶜ)
          ≤ eLpNorm (Ψ - ψ k) 2 volume := by
        intro k
        have hopen : IsOpen (Function.support (ψ k)) := (hψtest k).contDiff.continuous.isOpen_support
        have hmeas : MeasurableSet (Function.support (ψ k))ᶜ := hopen.measurableSet.compl
        have hsupp : Ωᶜ ⊆ (Function.support (ψ k))ᶜ := by
          intro y hy
          exact not_not.mpr (h1z_testFunction_eq_zero_of_notMem (hψtest k) hy)
        have hforall : ∀ y ∈ (Function.support (ψ k))ᶜ, Ψ y = (Ψ - ψ k) y := by
          intro y hy
          have hy0 : ψ k y = 0 := by
            by_contra hne
            exact hy hne
          simp only [Pi.sub_apply]
          rw [hy0, sub_zero]
        have heqon : Ψ =ᵐ[volume.restrict (Function.support (ψ k))ᶜ] (Ψ - ψ k) :=
          ae_restrict_of_forall_mem hmeas hforall
        calc eLpNorm Ψ 2 (volume.restrict Ωᶜ)
            ≤ eLpNorm Ψ 2 (volume.restrict (Function.support (ψ k))ᶜ) :=
              eLpNorm_mono_measure Ψ (Measure.restrict_mono_set volume hsupp)
          _ = eLpNorm (Ψ - ψ k) 2 (volume.restrict (Function.support (ψ k))ᶜ) :=
              eLpNorm_congr_ae heqon
          _ ≤ eLpNorm (Ψ - ψ k) 2 volume :=
              eLpNorm_mono_measure _ Measure.restrict_le_self
      have htend : Tendsto (fun k => eLpNorm (Ψ - ψ k) 2 volume) atTop (𝓝 0) := by
        have hfun : (fun k => eLpNorm (ψ k - Ψ) 2 volume)
            = fun k => eLpNorm (Ψ - ψ k) 2 volume := by
          funext k
          rw [show Ψ - ψ k = -(ψ k - Ψ) from by
            funext y
            simp only [Pi.sub_apply, Pi.neg_apply]
            ring, eLpNorm_neg]
        exact hfun ▸ hconvΨe
      exact ge_of_tendsto' htend hbound
    exact (eLpNorm_eq_zero_iff (f := Ψ) (μ := volume.restrict Ωᶜ) (p := 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hzero
  refine ⟨Ψ, hΨae, hmemWkp0, ?_⟩
  -- `imgH ⟨Ψ, ·⟩ = x`：逐分量比较
  have hmLp0 : MemLp Ψ 2 (volume.restrict Ω) :=
    MemLp.mono_measure Measure.restrict_le_self hΨmem
  have hΞr : ∀ i : Fin n, MemLp (Ξ i) 2 (volume.restrict Ω) :=
    fun i => MemLp.mono_measure Measure.restrict_le_self (hΞmem i)
  have hvec : ∀ j : Fin (n + 1), Tendsto (fun k => (imgH Ω (Ps k)) j) atTop (𝓝 (x j)) := by
    intro j
    have h1 : Tendsto (fun k => ‖imgH Ω (Ps k) - x‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hx
    have h2 : Tendsto (fun k => ‖(imgH Ω (Ps k)) j - x j‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun k => norm_nonneg _) (fun k => ?_)
      rw [← PiLp.sub_apply]
      exact PiLp.norm_apply_le (imgH Ω (Ps k) - x) j
    exact tendsto_iff_norm_sub_tendsto_zero.mpr h2
  apply PiLp.ext
  intro j
  refine Fin.cases ?_ ?_ j
  · -- 零阶分量
    show (imgH Ω ⟨Ψ, hmemWkp0⟩) 0 = x 0
    rw [h1z_imgH_zero_eq]
    have hB : Tendsto (fun k => (memLp_of_memWkp0On (Ps k).2).toLp (Ps k).1) atTop (𝓝 (x 0)) := by
      simpa only [← h1z_imgH_zero_eq] using hvec 0
    have hdiff0 : ∀ k, ‖(hMr k).toLp (ψ k)
        - (memLp_of_memWkp0On (Ps k).2).toLp (Ps k).1‖ < ((k : ℝ) + 1)⁻¹ := by
      intro k
      rw [← h1z_toReal_eLpNorm_sub_toLp (μ := volume.restrict Ω) (hMr k)
        (memLp_of_memWkp0On (Ps k).2)]
      exact hbound0 k
    have hC : Tendsto (fun k => (hMr k).toLp (ψ k)) atTop (𝓝 (x 0)) := by
      have h0 : Tendsto (fun k => (hMr k).toLp (ψ k)
          - (memLp_of_memWkp0On (Ps k).2).toLp (Ps k).1) atTop (𝓝 0) :=
        squeeze_zero_norm (fun k => le_of_lt (hdiff0 k)) hδ
      have h1 := h0.add hB
      simpa using h1
    have hA : Tendsto (fun k => (hMr k).toLp (ψ k)) atTop (𝓝 (hmLp0.toLp Ψ)) := by
      have h0 : Tendsto (fun k => (hMr k).toLp (ψ k) - hmLp0.toLp Ψ) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k => ?_) hconvΨr
        rw [← h1z_toReal_eLpNorm_sub_toLp (μ := volume.restrict Ω) (hMr k) hmLp0]
        exact ENNReal.toReal_mono (MemLp.eLpNorm_ne_top ((hM k).sub hΨmem))
          (eLpNorm_mono_measure (ψ k - Ψ) Measure.restrict_le_self)
      have h1 := h0.add (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => hmLp0.toLp Ψ) atTop (𝓝 (hmLp0.toLp Ψ)))
      simpa using h1
    exact tendsto_nhds_unique hA hC
  · -- 一阶分量
    intro i
    show (imgH Ω ⟨Ψ, hmemWkp0⟩) i.succ = x i.succ
    rw [h1z_imgH_succ_eq]
    have hB : Tendsto (fun k =>
        (memLp_weakDerivRep_of_memWkp0On (Ps k).2 i).toLp (weakDerivRep (Ps k).1 i))
        atTop (𝓝 (x i.succ)) := by
      simpa only [← h1z_imgH_succ_eq] using hvec i.succ
    have hdiffi : ∀ k, ‖(hMdr k i).toLp (iterDeriv (ψ k) [i])
        - (memLp_weakDerivRep_of_memWkp0On (Ps k).2 i).toLp (weakDerivRep (Ps k).1 i)‖
        < ((k : ℝ) + 1)⁻¹ := by
      intro k
      rw [← h1z_toReal_eLpNorm_sub_toLp (μ := volume.restrict Ω) (hMdr k i)
        (memLp_weakDerivRep_of_memWkp0On (Ps k).2 i)]
      exact hboundi k i
    have hC : Tendsto (fun k => (hMdr k i).toLp (iterDeriv (ψ k) [i])) atTop (𝓝 (x i.succ)) := by
      have h0 : Tendsto (fun k => (hMdr k i).toLp (iterDeriv (ψ k) [i])
          - (memLp_weakDerivRep_of_memWkp0On (Ps k).2 i).toLp (weakDerivRep (Ps k).1 i))
          atTop (𝓝 0) := squeeze_zero_norm (fun k => le_of_lt (hdiffi k)) hδ
      have h1 := h0.add hB
      simpa using h1
    have hA : Tendsto (fun k => (hMdr k i).toLp (iterDeriv (ψ k) [i])) atTop
        (𝓝 ((hΞr i).toLp (Ξ i))) := by
      have h0 : Tendsto (fun k => (hMdr k i).toLp (iterDeriv (ψ k) [i])
          - (hΞr i).toLp (Ξ i)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k => ?_) (hconvΞr i)
        rw [← h1z_toReal_eLpNorm_sub_toLp (μ := volume.restrict Ω) (hMdr k i) (hΞr i)]
        exact ENNReal.toReal_mono (MemLp.eLpNorm_ne_top ((hMd k i).sub (hΞmem i)))
          (eLpNorm_mono_measure (iterDeriv (ψ k) [i] - Ξ i) Measure.restrict_le_self)
      have h1 := h0.add (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (hΞr i).toLp (Ξ i)) atTop (𝓝 ((hΞr i).toLp (Ξ i))))
      simpa using h1
    have hEq : (hΞr i).toLp (Ξ i) = x i.succ := tendsto_nhds_unique hA hC
    rw [← hEq]
    exact MemLp.toLp_congr (memLp_weakDerivRep_of_memWkp0On hmemWkp0 i) (hΞr i)
      (ae_restrict_of_ae (weakDerivRep_ae_eq (hweak i)))


/-- **像闭（`H^1_0(Ω)` 在 `H^1` 范数下完备）**：`h1zSub Ω = range (imgH Ω)` 是 `H1Hilb Ω`
中的闭子模。

这是 Lions–Magenes 论证需要的分析事实，也是 `H1ZeroSpace`（而非其闭包）成为
`CompleteSpace` 的唯一障碍。证明：闭性等价于对收敛列的封闭性（`Metric.mem_closure_iff`
给出逼近序列），再用主引理 `h1z_exists_memWkp0On_imgH_eq` 把极限写成某个
`Ψ ∈ H^1_0(Ω)` 的像。**不需要 `Ω` 可测**：零延拓的 `eLpNorm` 等值
（`h1z_eLpNorm_restrict_eq_of_support_subset`）只用「连续函数的支撑是开集且含于 `Ω`」，
不用 `Ω` 可测。 -/
theorem h1z_isClosed_range (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (h1zSub Ω : Set (H1Hilb Ω)) := by
  classical
  have hle : h1zClosedSub Ω ≤ h1zSub Ω := by
    intro x hx
    have hx' : x ∈ closure ((h1zSub Ω) : Set (H1Hilb Ω)) := by
      have h := hx
      simp only [h1zClosedSub] at h
      exact h
    have hseq : ∀ k : ℕ, ∃ y ∈ (h1zSub Ω : Set (H1Hilb Ω)),
        dist x y < ((k : ℝ) + 1)⁻¹ := by
      intro k
      exact Metric.mem_closure_iff.1 hx' _ (by positivity)
    choose y hy hdist using hseq
    have hpre : ∀ k, ∃ p : H1Submodule Ω, imgH Ω p = y k :=
      fun k => h1zSub_mem_iff.mp (hy k)
    choose Ps hPs using hpre
    have hδ : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hzero : Tendsto (fun k => imgH Ω (Ps k) - x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) hδ
      rw [← dist_eq_norm, dist_comm, hPs k]
      exact le_of_lt (hdist k)
    have hxlim : Tendsto (fun k => imgH Ω (Ps k)) atTop (𝓝 x) := by
      have h1 := hzero.add (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
      simpa using h1
    obtain ⟨Ψ, -, hΨ, himg⟩ := h1z_exists_memWkp0On_imgH_eq hxlim
    rw [← himg]
    exact h1zSub_mem_iff.mpr ⟨⟨Ψ, hΨ⟩, rfl⟩
  have heq : h1zClosedSub Ω = h1zSub Ω := le_antisymm hle (h1zSub_le_closedSub Ω)
  rw [← heq]
  exact h1zClosedSub_isClosed Ω

/-- **完备性**：`H1ZeroSpace Ω = ↥(range (imgH Ω))`（真正模去 a.e. 等价的
`H^1_0(Ω)`）是完备的内积空间，即 Lions–Magenes 的 `V`。 -/
instance h1zSub_completeSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    CompleteSpace (H1ZeroSpace Ω) :=
  IsComplete.completeSpace_coe (h1z_isClosed_range Ω).isComplete

/-! ## 六、实例自检 -/

noncomputable section InstanceCheck

variable (Ω : Set (EuclideanSpace ℝ (Fin n)))

/-- 自检：`H1ZeroSpace Ω` 是赋范可加交换群（范数 = `h1HilbertENorm` 的 `ℝ` 值版本）。 -/
example : NormedAddCommGroup (H1ZeroSpace Ω) := inferInstance

/-- 自检：`H1ZeroSpace Ω` 是实内积空间。 -/
example : InnerProductSpace ℝ (H1ZeroSpace Ω) := inferInstance

/-- 自检：`H1ZeroHilb Ω`（像的闭包）是实内积空间。 -/
example : InnerProductSpace ℝ (H1ZeroHilb Ω) := inferInstance

/-- 自检：`H1ZeroHilb Ω` **完备**（Lions–Magenes 的 `V`）。 -/
example : CompleteSpace (H1ZeroHilb Ω) := inferInstance

/-- 自检：`H1ZeroSpace Ω`（模去 a.e. 等价的 `H^1_0(Ω)`）**完备**。 -/
example : CompleteSpace (H1ZeroSpace Ω) := inferInstance

/-- 自检：`h1zSub Ω = range (imgH Ω)` 闭于 `H1Hilb Ω`。 -/
example : IsClosed (h1zSub Ω : Set (H1Hilb Ω)) := h1z_isClosed_range Ω

/-- 自检：`H1ZeroSpace Ω →L[ℝ] L²(Ω)` 的第 `0` 个坐标投影逐点就是 `⟦u⟧`。 -/
example (x : H1ZeroHilb Ω) : h1zClosedToL2 Ω x = (x.1 : Fin (n + 1) → L2 Ω) 0 := rfl

end InstanceCheck

end otherSpaces

end LeanProject.PDE
