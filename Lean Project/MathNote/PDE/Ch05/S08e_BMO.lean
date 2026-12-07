import MathNote.PDE.Fourier.Fourier

/-!
# 第 5 章 §8 附加课题（续）：`BMO(ℝⁿ)`

对应 LaTeX：`Chapter-05/section-08.tex` 第 79–117 行。

本文件承载 `definition:BMO`（`ballAverage`、`bmoSeminorm`、`MemBMOMean`）。
`theorem:W1n嵌入BMO` 的主声明 `w1n_embedding_bmo` 在 `S08i_PoincareHardy.lean`，
它依赖的球上 Poincaré 在 `S08j_BallHardy.lean`（`ch05_ballPoincareInequality`）、
`theorem:ch05-Poincare` 在 `S08i_PoincareHardy.lean`（`ch05_poincareInequality`）。
逐环境的笔记 label ↔ Lean 声明对照见 `Ch05/ENV_AUDIT.md` §8（v4）。

## 命名说明

本文件里的谓词命名为 `MemBMOMean`，因为 `MathNote/PDE/AdditionalTopics/AdditionalTopics.lean`
已有一个 `LeanProject.PDE.MemBMO`（其定义用 `∃ a, ⨏|u-a|` 而非笔记的均值 `(u)_{x,r}` 与上确界）；
两者数学上等价，但为避免将来两个模块被同一文件 import 时出现重名，此处改用 `MemBMOMean`。
-/

open MeasureTheory
open scoped ENNReal

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-- `u` 在球 `B(x,r)` 上的平均 `(u)_{x,r} = ⨏_{B(x,r)} u dy`（`definition:BMO` 中的 `(u)_{x,r}`）。 -/
def ballAverage (u : fourierEuc n → ℝ) (x : fourierEuc n) (r : ℝ) : ℝ :=
  (volume (Metric.ball x r)).toReal⁻¹ * ∫ y in Metric.ball x r, u y

/-- **`BMO` 半范数**（`definition:BMO`，`[u]_{BMO(ℝⁿ)}`）：

`[u]_{BMO(ℝⁿ)} := sup_{B(x,r) ⊆ ℝⁿ} ⨏_{B(x,r)} |u - (u)_{x,r}| dy`，
上确界取遍一切球 `B(x,r)`（`r > 0`）。 -/
def bmoSeminorm (u : fourierEuc n → ℝ) : ℝ≥0∞ :=
  ⨆ (x : fourierEuc n) (r : ℝ) (_ : 0 < r),
    (volume (Metric.ball x r))⁻¹ *
      ∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - ballAverage u x r|

/-- **有界平均振荡空间 `BMO(ℝⁿ)`**（`definition:BMO`）：

`u ∈ BMO(ℝⁿ)` 当且仅当 `u ∈ L¹_loc(ℝⁿ)` 且 `[u]_{BMO(ℝⁿ)} < ∞`。 -/
def MemBMOMean (u : fourierEuc n → ℝ) : Prop :=
  LocallyIntegrable u volume ∧ bmoSeminorm u < ⊤

/-- `MemBMOMean` 的展开形式：`u ∈ L¹_loc` 且半范数有限。 -/
theorem memBMOMean_iff {u : fourierEuc n → ℝ} :
    MemBMOMean u ↔ LocallyIntegrable u volume ∧ bmoSeminorm u < ⊤ :=
  Iff.rfl

/-- **半范数的上界判据**：`[u]_{BMO(ℝⁿ)} ≤ C`（`C : ℝ≥0∞`）当且仅当一切球的振荡积分都被 `C` 控制；这只是上确界的定义展开。 -/
theorem bmoSeminorm_le_iff {u : fourierEuc n → ℝ} {C : ℝ≥0∞} :
    bmoSeminorm u ≤ C ↔ ∀ (x : fourierEuc n) (r : ℝ), 0 < r →
      (volume (Metric.ball x r))⁻¹ *
        ∫⁻ y in Metric.ball x r, ENNReal.ofReal |u y - ballAverage u x r| ≤ C := by
  simp only [bmoSeminorm, iSup_le_iff]

end

end LeanProject.PDE
