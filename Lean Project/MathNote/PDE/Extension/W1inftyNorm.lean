import MathNote.PDE.Extension.Extension

/-!
# Lipschitz 常数控制 `W^{1,∞}` 弱导数的 `L^∞` 范数

对应 LaTeX：`Chapter-05/section-04.tex`，
`\label{corollary:ch05-Lipschitz-W1infty}` 的**范数估计**部分：

> `U` 有界开、`u` 在 `U` 上 `L`-Lipschitz、`u ∈ W^{1,∞}(U)`
> ⟹ `‖Dᵢu‖_{L^∞(U)} ≤ L`（逐分量）。

`Extension.W1infty_iff_lipschitz_norm` 的证明内部已经用
`norm_fderiv_le_of_lip'`（「`C`-Lipschitz 的邻域 ⟹ `‖fderiv f x₀‖ ≤ C`」）
得到 `‖fderiv u x‖ ≤ C`，但它被埋在 `MemWkpOn ⊤ 1 U u` 的证明里、且用的是
逐点变化（来自 `LocallyLip`）的常数。本文件把这条估计暴露成独立结论：
**逐点形式**（`norm_fderiv_le_of_lipschitzOn`）与
**逐分量的 `L^∞` 形式**（`eLpNorm_fderiv_le_of_lipschitzOn`），
并给出与 `W^{1,∞}` 归属合并的推论。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **逐点估计**：若 `u` 在开集 `U` 上 `L`-Lipschitz（`L ≥ 0`），
则对每个 `x ∈ U`（`U` 开，故有小球含于 `U`），`‖fderiv u x‖ ≤ L`。

由 `norm_fderiv_le_of_lip'`：`u` 在 `x` 的某个邻域上满足
`‖u y - u x‖ ≤ L ‖y - x‖`，故 `‖fderiv u x‖ ≤ L`。 -/
theorem norm_fderiv_le_of_lipschitzOn {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ L * ‖x - y‖) :
    ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ L := by
  intro x hx
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hUo x hx
  refine norm_fderiv_le_of_lip' ℝ hL ?_
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  simpa only [Real.norm_eq_abs] using hlip y (hεsub hy) x hx

/-- **逐分量的 `L^∞` 范数估计**：`‖Dᵢu‖_{L^∞(U)} ≤ L`。

对应 `\label{corollary:ch05-Lipschitz-W1infty}` 的范数估计。注意这里**不需要**
`U` 有界：估计是逐点的一致界，取 `L^∞` 半范数即得。 -/
theorem eLpNorm_fderiv_le_of_lipschitzOn {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ L * ‖x - y‖) (i : Fin n) :
    eLpNorm (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) ⊤ (volume.restrict U)
      ≤ ENNReal.ofReal L := by
  have hmeas : AEStronglyMeasurable
      (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) (volume.restrict U) :=
    (measurable_fderiv_apply_const ℝ u _).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict U),
      ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖ ≤ L := by
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    calc ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖
        ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ u x‖ := by rw [PiLp.norm_single, norm_one, mul_one]
      _ ≤ L := norm_fderiv_le_of_lipschitzOn hUo hL hlip x hx
  calc eLpNorm (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) ⊤ (volume.restrict U)
      ≤ (volume.restrict U) Set.univ ^ (⊤ : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal L :=
        eLpNorm_le_of_ae_bound hmeas hbound
    _ = ENNReal.ofReal L := by simp

/-- **推论**（`\label{corollary:ch05-Lipschitz-W1infty}` 的完整形式）：

设 `U ⊆ ℝⁿ` 有界开，`u` 在 `U` 上 `L`-Lipschitz（`L ≥ 0`）且局部 Lipschitz。
则 `u ∈ W^{1,∞}(U)`，且每个一阶弱导数 `Dᵢu = ∂ᵢu`（实现为
`x ↦ (fderiv u x) eᵢ`）满足 `‖Dᵢu‖_{L^∞(U)} ≤ L`。

前半是 `Extension.W1infty_iff_lipschitz_norm`（`\label{corollary:ch05-Lipschitz-W1infty}`
的归属部分），后半是本文件的 `eLpNorm_fderiv_le_of_lipschitzOn`。 -/
theorem memWkpOn_one_and_eLpNorm_fderiv_le_of_lipschitzOn [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : IsC1Boundary U) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrable u volume)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x : EuclideanSpace ℝ (Fin n), ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, |u y - u z| ≤ C * ‖y - z‖)
    (hlipU : ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ L * ‖x - y‖) :
    MemWkpOn ⊤ 1 U u ∧
      ∀ i : Fin n,
        eLpNorm (fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1)) ⊤ (volume.restrict U)
          ≤ ENNReal.ofReal L :=
  ⟨W1infty_iff_lipschitz_norm hUo hUb hC1 hu hlip,
    fun i => eLpNorm_fderiv_le_of_lipschitzOn hUo hL hlipU i⟩

end LeanProject.PDE
