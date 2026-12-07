import Mathlib
import MathNote.PDE.Ch05.S02_WeakDeriv

/-!
# §2 环境 2：紧集的相对紧开邻域

对应 LaTeX：`contents/Chapter-05/section-02.tex:35-96`，
`\label{proposition:紧集的相对紧开邻域}`：

> 设 `A ⊆ ℝⁿ` 为开集，`B ⊆ A` 为紧集。则存在开集 `U ⊆ ℝⁿ`，使得
> `B ⊆ U ⊆ U̅ ⊆ A`，且 `U̅` 为紧集。换言之，存在包含 `B` 的开集 `U`，使得 `U ⊂⊂ A`。

笔记的证明（行 42–96）：

1. 若 `B = ∅`，取 `U = ∅`；
2. 若 `A ≠ ℝⁿ`，由 `B` 紧、`∂A` 闭且与 `B` 不交得
   `δ := dist(B, ∂A) > 0`；取 `r := δ/2`，定义 `U := {x : d_B(x) < r}`，
   其中 `d_B(x) := dist(x, B)`；
3. `d_B` 是 `1`-Lipschitz 的，故连续；于是 `U` 开、`B ⊆ U`（因 `d_B|_B = 0 < r`）、
   `U̅ ⊆ {x : d_B(x) ≤ r}`；
4. `U̅ ⊆ A`：若 `x ∈ U̅` 而 `x ∉ A`，取 `b ∈ B` 使 `‖x-b‖ = d_B(x) ≤ r`，
   在线段 `b → x` 上取首次离开 `A` 的点 `γ(t₀) ∈ ∂A`，得
   `δ ≤ ‖γ(t₀)-b‖ ≤ ‖x-b‖ ≤ r < δ`，矛盾；
5. `U̅` 紧：`B` 有界（设 `‖b‖ ≤ R`），而 `U̅` 中每点距 `B` 不超过 `r`，
   故 `U̅` 有界；`U̅` 闭，由 Heine–Borel 得紧。

Lean 中第 2 步的 `δ > 0` 用 `IsCompact.exists_cthickening_subset_open` 一次给出
（它正是「`B` 与 `Aᶜ` 有正距离」的紧性形式），第 3–5 步按笔记的 `U = thickening r B`
与 `U̅ ⊆ cthickening r B ⊆ cthickening δ B ⊆ A` 走。
-/

open Set Metric

namespace LeanProject.PDE

variable {n : ℕ}

/-- **紧集的相对紧开邻域**（`section-02.tex:35-41`，
`\label{proposition:紧集的相对紧开邻域}`）：

设 `A` 开、`B ⊆ A` 紧。则存在开集 `U` 使 `B ⊆ U`、`closure U ⊆ A`，且 `closure U` 紧。 -/
theorem exists_isOpen_closure_subset_of_isCompact
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsOpen A) (hB : IsCompact B) (hBA : B ⊆ A) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ B ⊆ U ∧ closure U ⊆ A ∧ IsCompact (closure U) := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · -- ── 笔记第 44 行：`B = ∅` 时取 `U = ∅`
    exact ⟨∅, isOpen_empty, subset_rfl, by simp, by simpa using isCompact_empty⟩
  -- ── 笔记第 46–50 行：`δ := dist(B, ∂A) > 0`，取 `r = δ/2`
  obtain ⟨δ, hδ, hδA⟩ := hB.exists_cthickening_subset_open hA hBA
  have hr : 0 < δ / 2 := by linarith
  refine ⟨thickening (δ / 2) B, isOpen_thickening, ?_, ?_, ?_⟩
  · -- ── 笔记第 60 行：`d_B(b) = 0 < r`，故 `B ⊆ U`
    exact self_subset_thickening hr B
  · -- ── 笔记第 60–63 行：`U̅ ⊆ {x : d_B(x) ≤ r}`；第 65–89 行：`{d_B ≤ r} ⊆ A`
    calc closure (thickening (δ / 2) B)
        ⊆ cthickening (δ / 2) B := closure_thickening_subset_cthickening (δ / 2) B
      _ ⊆ cthickening δ B := cthickening_mono (by linarith) B
      _ ⊆ A := hδA
  · -- ── 笔记第 91–95 行：`U̅` 有界且闭，故紧（此处用「闭子集 ⊆ 紧集」的等价形式）
    exact (hB.cthickening (r := δ / 2)).of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening (δ / 2) B)

end LeanProject.PDE
