import MathNote.PDE.TimeCalculus.OtherSpaces

/-!
# `L²(0,T;X)` 沿逐点压缩线性映射的传输（中立工具）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`）。

本文件从非零迹的 `TimeCalculus/HkGelfandLp.lean` 下沉而来，供**零迹线**
（`TimeCalculus/HmZeroVStar.lean`）与非零迹线共用，避免零迹线拖入非零迹的
`HkSpace`/`HkDensity`/`HkGelfand` 依赖链。

内容只有一条：对任意实赋范空间之间的连续线性映射 `L : X →L[ℝ] Y`，
若 `‖L x‖ ≤ ‖x‖`（逐点压缩）、`u ∈ L²(0,T;X)`（`MemLpTime`）且 `t ↦ u t` 强可测，
则 `t ↦ L (u t) ∈ L²(0,T;Y)`。证明只用 `eLpNorm_mono_ae_real` 与 `eLpNorm_norm`。

**陈述缺口（显式假设 `hmeas`）**：本版 mathlib 的 `MemLp f p μ` 就是
`eLpNorm f p μ < ⊤`（`memLp_iff` 是 `Iff.rfl`），**不含**强可测性，
故必须把 `AEStronglyMeasurable u μ` 作为显式假设。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

namespace otherSpaces

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **`L²(0,T;X)` 沿逐点压缩线性映射的传输**。

对 `L : X →L[ℝ] Y`，`∀ x, ‖L x‖ ≤ ‖x‖`，若 `u ∈ L²(0,T;X)`（`MemLpTime`）且
`t ↦ u t` 强可测，则 `t ↦ L (u t) ∈ L²(0,T;Y)`。 -/
theorem MemLpTime.comp_clm_of_le (L : X →L[ℝ] Y) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    {p : ℝ≥0∞} {T : ℝ} {u : ℝ → X} (hu : MemLpTime p T u)
    (hmeas : AEStronglyMeasurable u (volume.restrict (Set.Ioo 0 T))) :
    MemLpTime p T (fun t => L (u t)) := by
  have h1 : eLpNorm (fun t => L (u t)) p (volume.restrict (Set.Ioo 0 T))
      ≤ eLpNorm (fun t => ‖u t‖) p (volume.restrict (Set.Ioo 0 T)) := by
    refine eLpNorm_mono_ae_real (L.continuous.comp_aestronglyMeasurable hmeas) ?_
    filter_upwards with t
    exact hL (u t)
  rw [eLpNorm_norm u hmeas] at h1
  exact lt_of_le_of_lt h1 hu

end otherSpaces

end LeanProject.PDE
