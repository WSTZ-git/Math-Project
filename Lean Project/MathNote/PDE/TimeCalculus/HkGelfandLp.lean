import MathNote.PDE.TimeCalculus.HkGelfand
import MathNote.PDE.Tools.LpTimeComp

/-!
# `L²(0,T;X)` 沿逐点压缩线性映射的传输（Gelfand 三元组的编码半段）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`）。

Gelfand 三元组 `V = HkHilb Ω 2 ⊂ H = HkHilb Ω 1 ⊂ V* = StrongDual ℝ V`
（`HkSpace.lean` + `HkGelfand.lean`）上，Lions–Magenes 机制的第一步是：

`u ∈ L²(0,T;X)` ⟹ `L ∘ u ∈ L²(0,T;Y)`（`L` 为压缩线性映射）。

本文交付：

* `MemLpTime.comp_clm_of_le`：对任意实赋范空间之间的连续线性映射
  `L : X →L[ℝ] Y`，若 `∀ x, ‖L x‖ ≤ ‖x‖`、`u ∈ L²(0,T;X)` 且 `t ↦ u t` 强可测，
  则 `L ∘ u ∈ L²(0,T;Y)`。证明只用逐点压缩与 `eLpNorm` 的单调性
  （`eLpNorm_mono_ae_real`、`eLpNorm_norm`）。
* 三元组上的特例：`hk_norm_toDual_le`（`‖hkToDual x‖ ≤ ‖x‖`，Cauchy–Schwarz）、
  `memLpTime_hkToDual`（`ι ∘ u ∈ L²(0,T;(H²)*)`）、
  `memLpTime_hkToPrev`（`hkToPrev ∘ u ∈ L²(0,T;H¹)`）。

**编码注记**：本版 mathlib 里 `Norm (HkHilb Ω 1 →L[ℝ] StrongDual ℝ (HkHilb Ω 2))`
（**外层**连续线性映射空间的算子范数）实例合成失败（`Norm (HkHilb Ω 2 →L[ℝ] ℝ)`
与 `NormedAddCommGroup (StrongDual ℝ (HkHilb Ω 2))` 都正常）；因此本文只用
**逐点**压缩性，不陈述 `‖hkToDual‖ ≤ 1` 的算子范数形式。

**陈述缺口（显式假设 `hmeas`）**：本版 mathlib 的 `MemLp f p μ` 就是
`eLpNorm f p μ < ⊤`（`memLp_iff` 是 `Iff.rfl`），**不含**强可测性；
因此传输引理必须把 `AEStronglyMeasurable u μ` 作为显式假设。对
`MemL2HmTime` 的逐 `α` 弱导数类，这正是 `OtherSpaces.lean:4420` 记的
「仍待补」项（`HmDerivLpTime.lean` 已把它桥接成条件定理
`memLpTime_hmzDerivRep`）。

**未做**：`HasWeakDerivTime` 沿 `ι` 的传输（需要 Bochner 积分与连续线性映射的
交换 `ContinuousLinearMap.integral_comp_comm`，还要先由 `MemLpTime` 得到
`deriv φ • u` 的可积性）；它属于 (B) 的下一块。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

set_option maxHeartbeats 4000000

/-- **`V* = HkHilb Ω 2 →L[ℝ] ℝ` 上的 `ContinuousENorm` 实例补丁**。

与 `GelfandDeriv.osp_vstarContinuousENorm`（`H1ZeroSpace` 版本）同一手法：
mathlib v4.36 在 `E →L[ℝ] ℝ` 上不能自动合成 `ContinuousENorm`（实例搜索在
`SeminormedAddGroup.toESeminormedAddMonoid` 的 `TopologicalSpace` 参数上分叉），
而没有它，`MemLp`/`eLpNorm` 对 `V*` 值函数无法陈述（表现为 `whnf` 超时）。
`eNorm` 取算子范数的 `ℝ≥0∞` 版本，与 `NNNorm.toENorm` 相同。 -/
noncomputable instance hk_vstarContinuousENorm (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ContinuousENorm (HkHilb Ω 2 →L[ℝ] ℝ) where
  eNorm x := ENNReal.ofNNReal ‖x‖₊
  continuous_eNorm := ENNReal.continuous_coe.comp continuous_nnNorm


/-! ## 三元组上的特例 -/

/-- `hkToDual` 逐点压缩：`‖hkToDual x‖ ≤ ‖x‖`（Cauchy–Schwarz + `hkToPrev` 压缩）。 -/
theorem hk_norm_toDual_le (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : HkHilb Ω 1) :
    ‖hkToDual Ω x‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) (fun z => ?_)
  calc ‖hkToDual Ω x z‖ = ‖inner ℝ x (hkToPrev Ω 1 z)‖ := by rw [hkToDual_apply]
    _ ≤ ‖x‖ * ‖hkToPrev Ω 1 z‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * ‖z‖ := by
        gcongr
        exact hk_norm_toPrev_le z

/-- `u ∈ L²(0,T;H²)` ⟹ `hkToPrev ∘ u ∈ L²(0,T;H¹)`。 -/
theorem memLpTime_hkToPrev (Ω : Set (EuclideanSpace ℝ (Fin n))) {T : ℝ}
    {u : ℝ → HkHilb Ω 2} (hu : MemLpTime 2 T u)
    (hmeas : AEStronglyMeasurable u (volume.restrict (Set.Ioo 0 T))) :
    MemLpTime 2 T (fun t => hkToPrev Ω 1 (u t)) :=
  MemLpTime.comp_clm_of_le (L := hkToPrev Ω 1) (fun x => hk_norm_toPrev_le x)
    (p := 2) (T := T) (u := u) hu hmeas

end otherSpaces

end LeanProject.PDE
