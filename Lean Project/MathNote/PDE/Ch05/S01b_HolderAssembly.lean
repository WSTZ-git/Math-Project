import MathNote.PDE.Ch05.S01_Holder

/-!
# 第 5 章 §1 环境 12 补件：低阶导数的紧集拼接

对应 LaTeX：`section-01.tex` 第 227–299 行的 `remark`（低阶导数自动 Hölder）。

笔记结论（第 248 行）：

> 因此，从 `j = k-1` 出发，一路递推下去，可知所有 `|β| < k` 的导数 `D^βu` 在 `U` 的
> **任意紧子集**上都是 Lipschitz 连续的，从而也是 `γ` 阶 Hölder 连续的。

`S01_Holder.lean` 只证了「每个 `x₀ ∈ U` 有一个球」的局部形式
（`lipschitzOn_ball_of_length_eq`、`exists_lipschitzOn_ball_of_length_lt`、
`exists_holderOn_ball_of_length_lt`）：那里的常数 `C` 依赖球心 `x₀` 与半径 `r`。
本文件补上笔记最后一步遗漏的**紧集拼接**，得到与笔记逐字对应的陈述：常数只依赖紧集
`K`（以及 `u` 在 `K` 附近的数据），不依赖点。

## 与笔记的步骤对应

| 步 | 内容 | Lean |
|---|---|---|
| — | `K = ∅` 平凡 | 分支 `Set.eq_empty_or_nonempty` |
| A | 取 `δ > 0` 使 `K` 的 `δ`-闭加厚落在 `U` 内（`U` 开、`K` 紧） | `IsCompact.exists_cthickening_subset_open` |
| B | 笔记第 228 行的 `M`：各方向导数在紧加厚上的一致界 | `IsCompact.exists_bound_of_continuousOn` |
| C | 距离 `< δ` 的两点落在以其中一点为心、半径 `δ` 的球内 | `Metric.mem_thickening_iff`、`convex_ball` + 中值不等式 |
| D | 距离 `≥ δ` 的两点用 `D^βu` 在紧集上的有界性 | `abs_sub_le` |

笔记的原文只在「每点一个凸球」这一层展开（第 225–244 行），紧集上的统一常数是它
第 248 行一句带过的推断；本文件把这一步按 `§2.5.5` 的要求补成完整论证。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

set_option maxHeartbeats 1600000

namespace LeanProject.PDE

variable {n : ℕ}

/-- **`|β| < k` 的导数在任意紧子集上 Lipschitz**（LaTeX: `section-01.tex:248`）。

设 `U` 开、`u ∈ C^k(Ū)`、`|α| = k` 的 `D^αu` 都 `γ` 阶 Hölder（`γ > 0`），
`|β| < k`，`K ⊆ U` 紧。则存在只依赖 `K` 的常数 `C ≥ 0` 使
`|D^βu(x) - D^βu(y)| ≤ C‖x - y‖` 对一切 `x, y ∈ K` 成立。

笔记原文（第 248 行）：

> 因此，从 `j = k-1` 出发，一路递推下去，可知所有 `|\beta| < k` 的导数 `D^{\beta}u` 在 `U` 的
> 任意紧子集上都是 Lipschitz 连续的，从而也是 `\gamma` 阶 H\"older 连续的。

假设对应：
  - 笔记「`u \in C^k(\overline U)`」        ↔ `hu : MemCkClosure k U u`
  - 笔记「`|\alpha| = k` 的 `D^\alpha u` 是 `\gamma` 阶 H\"older」 ↔ `hholder`
  - 笔记「`0 < \gamma`」                     ↔ `hγ0 : 0 < γ`
  - 笔记「`U` 为开集」                        ↔ `hU : IsOpen U`
  - 笔记「`|\beta| < k`」                     ↔ `hβ : β.length < k`
  - 笔记「`U` 的任意紧子集」                  ↔ `hK : IsCompact K`、`hKU : K ⊆ U`
结论对应：
  - 笔记「`D^\beta u` 在紧子集上 Lipschitz」 ↔ `∃ C ≥ 0, ∀ x y ∈ K, |D^βu(x) - D^βu(y)| ≤ C‖x - y‖`
量词顺序：笔记的「任意紧子集 `K`，存在常数 `C`」 ↔ Lean 的 `∀ K, IsCompact K → K ⊆ U → ∃ C`（未交换）
常数：笔记的 `C` 只依赖 `K`（与 `u` 在该紧集邻域上的界） ↔ Lean 的 `C` 不出现 `x`、`y`

证明即笔记第 248 行的推断：`K` 有正距离于 `U` 的补集（`U` 开、`K` 紧），在该加厚上
各方向导数一致有界（笔记第 228 行的 `M` 统一化）；`K` 内距离小于加厚半径的两点落在
同一个凸球里，用 `lipschitzOn_ball_of_length_eq` 的同一套中值估计；距离不小于该半径的
两点用 `D^βu` 在 `K` 上的有界性。 -/
theorem exists_lipschitzOn_compact_of_length_lt {k : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    {U : Set (Euclid n)} (hU : IsOpen U) {u : Euclid n → ℝ} (hu : MemCkClosure k U u)
    (hholder : ∀ α : MultiIndex n, α.length = k → HolderOn U γ (iterDeriv u α))
    {β : MultiIndex n} (hβ : β.length < k) {K : Set (Euclid n)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K,
      |iterDeriv u β x - iterDeriv u β y| ≤ C * ‖x - y‖ := by
  classical
  -- ── `K = ∅` 平凡
  rcases Set.eq_empty_or_nonempty K with rfl | hKne
  · exact ⟨0, le_rfl, by simp⟩
  -- ── 步骤 A：`K` 的 `δ`-闭加厚落在 `U` 内
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hKA : K ⊆ Metric.cthickening δ K :=
    subset_closure.trans (Metric.closure_subset_cthickening δ K)
  obtain ⟨x₀, hx₀K⟩ := hKne
  have hx₀A : x₀ ∈ Metric.cthickening δ K := hKA hx₀K
  have hAcomp : IsCompact (Metric.cthickening δ K) := hK.cthickening
  -- ── 各阶导数的连续性（来自 `C^k(Ū)` 假设，笔记第 227 行）
  have hcont : ∀ is : MultiIndex n, is.length ≤ k → ContinuousOn (iterDeriv u is) U :=
    fun is his => (contDiffOn_iterDeriv hU hu.1 is his).continuousOn
  -- ── 步骤 B：笔记第 228 行的 `M`，统一到整块紧加厚上
  have hbound : ∀ i : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.cthickening δ K,
      |iterDeriv u (i :: β) z| ≤ M := by
    intro i
    have hlen : (i :: β).length ≤ k := by
      simp only [List.length_cons]
      omega
    obtain ⟨M, hM⟩ := hAcomp.exists_bound_of_continuousOn ((hcont (i :: β) hlen).mono hδU)
    refine ⟨M, le_trans (norm_nonneg _) (hM x₀ hx₀A), fun z hz => ?_⟩
    rw [← Real.norm_eq_abs]
    exact hM z hz
  choose M hM using hbound
  -- ── `D^βu` 在 `K` 上的界（步骤 D 用）
  obtain ⟨Mβ, hMβ⟩ := hAcomp.exists_bound_of_continuousOn ((hcont β (le_of_lt hβ)).mono hδU)
  have hMβ0 : 0 ≤ Mβ := le_trans (norm_nonneg _) (hMβ x₀ hx₀A)
  have hDβ : ∀ z ∈ Metric.cthickening δ K, |iterDeriv u β z| ≤ Mβ := by
    intro z hz
    rw [← Real.norm_eq_abs]
    exact hMβ z hz
  refine ⟨max (∑ i : Fin n, M i) (2 * Mβ / δ),
    le_max_of_le_left (Finset.sum_nonneg fun i _ => (hM i).1), ?_⟩
  intro x hx y hy
  have hxA : x ∈ Metric.cthickening δ K := hKA hx
  have hyA : y ∈ Metric.cthickening δ K := hKA hy
  rcases lt_or_ge ‖x - y‖ δ with hlt | hge
  · -- ── 步骤 C：距离 `< δ`，两点同在以 `x` 为心、半径 `δ` 的凸球内
    have hballA : ∀ z ∈ Metric.ball x δ, z ∈ Metric.cthickening δ K := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      exact Metric.thickening_subset_cthickening δ K
        (Metric.mem_thickening_iff.mpr ⟨x, hx, hz⟩)
    have hfderiv : ∀ z ∈ Metric.ball x δ,
        ‖fderiv ℝ (iterDeriv u β) z‖ ≤ ∑ i : Fin n, M i :=
      fun z hz => norm_fderiv_iterDeriv_le u β z M (fun i => (hM i).2 z (hballA z hz))
    have hdiff : ∀ z ∈ Metric.ball x δ, DifferentiableAt ℝ (iterDeriv u β) z := by
      intro z hz
      have hcd := contDiffOn_iterDeriv hU hu.1 β (le_of_lt hβ)
      have hne : (((k - β.length : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
        have hk0 : k - β.length ≠ 0 := by omega
        intro h
        exact hk0 (by exact_mod_cast h)
      exact (hcd.differentiableOn hne).differentiableAt
        (hU.mem_nhds (hδU (hballA z hz)))
    have hmvt : ‖iterDeriv u β y - iterDeriv u β x‖ ≤ (∑ i : Fin n, M i) * ‖y - x‖ :=
      (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le
        (f := iterDeriv u β) hdiff hfderiv (Metric.mem_ball_self hδ)
        (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hlt)
    have hmvt' : ‖iterDeriv u β x - iterDeriv u β y‖ ≤ (∑ i : Fin n, M i) * ‖x - y‖ := by
      rw [norm_sub_rev (iterDeriv u β x) (iterDeriv u β y), norm_sub_rev x y]
      exact hmvt
    rw [← Real.norm_eq_abs]
    exact hmvt'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · -- ── 步骤 D：距离 `≥ δ`，用 `D^βu` 在紧加厚上的有界性
    have h1 : |iterDeriv u β x - iterDeriv u β y| ≤ 2 * Mβ := by
      calc |iterDeriv u β x - iterDeriv u β y|
          = |iterDeriv u β x + -iterDeriv u β y| := by rw [sub_eq_add_neg]
        _ ≤ |iterDeriv u β x| + |-iterDeriv u β y| := abs_add_le _ _
        _ = |iterDeriv u β x| + |iterDeriv u β y| := by rw [abs_neg]
        _ ≤ Mβ + Mβ := add_le_add (hDβ x hxA) (hDβ y hyA)
        _ = 2 * Mβ := by ring
    have h2 : 2 * Mβ = (2 * Mβ / δ) * δ :=
      (div_mul_cancel₀ _ (ne_of_gt hδ)).symm
    have h3 : (2 * Mβ / δ) * δ ≤ (2 * Mβ / δ) * ‖x - y‖ := by
      refine mul_le_mul_of_nonneg_left hge ?_
      have : (0 : ℝ) < δ := hδ
      positivity
    calc |iterDeriv u β x - iterDeriv u β y| ≤ 2 * Mβ := h1
      _ = (2 * Mβ / δ) * δ := h2
      _ ≤ (2 * Mβ / δ) * ‖x - y‖ := h3
      _ ≤ max (∑ i : Fin n, M i) (2 * Mβ / δ) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- **`|β| < k` 的导数在任意紧子集上 `γ` 阶 Hölder**（LaTeX: `section-01.tex:248`
「从而也是 `γ` 阶 Hölder 连续的」）。

由上一引理的 Lipschitz 界：`‖x - y‖ ≤ 1` 时 `‖x - y‖ ≤ ‖x - y‖ ^ γ`（`0 < γ ≤ 1`），
`‖x - y‖ > 1` 时用 `D^βu` 在紧集上的有界性 `‖x - y‖ ^ γ ≥ 1` 吸收。 -/
theorem exists_holderOn_compact_of_length_lt {k : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {U : Set (Euclid n)} (hU : IsOpen U) {u : Euclid n → ℝ} (hu : MemCkClosure k U u)
    (hholder : ∀ α : MultiIndex n, α.length = k → HolderOn U γ (iterDeriv u α))
    {β : MultiIndex n} (hβ : β.length < k) {K : Set (Euclid n)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    HolderOn K γ (iterDeriv u β) := by
  classical
  rcases Set.eq_empty_or_nonempty K with rfl | hKne
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨x₀, hx₀K⟩ := hKne
  obtain ⟨C, hC0, hLip⟩ :=
    exists_lipschitzOn_compact_of_length_lt hγ0 hU hu hholder hβ hK hKU
  -- ── `D^βu` 在 `K` 上的界
  have hcontβ : ContinuousOn (iterDeriv u β) U :=
    (contDiffOn_iterDeriv hU hu.1 β (le_of_lt hβ)).continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hcontβ.mono hKU)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM x₀ hx₀K)
  have hMb : ∀ x ∈ K, |iterDeriv u β x| ≤ M := by
    intro x hx
    rw [← Real.norm_eq_abs]
    exact hM x hx
  refine ⟨max C (2 * M), le_max_of_le_left hC0, fun x hx y hy => ?_⟩
  rcases le_total ‖x - y‖ 1 with h1 | h1
  · -- ── 距离 `≤ 1`：`‖x - y‖ ≤ ‖x - y‖ ^ γ`
    have hγ : ‖x - y‖ ≤ ‖x - y‖ ^ γ := by
      rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (ne_of_gt hγ0)]
      · calc ‖x - y‖ = ‖x - y‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ‖x - y‖ ^ γ := Real.rpow_le_rpow_of_exponent_ge hpos h1 hγ1
    calc |iterDeriv u β x - iterDeriv u β y| ≤ C * ‖x - y‖ := hLip x hx y hy
      _ ≤ C * ‖x - y‖ ^ γ := mul_le_mul_of_nonneg_left hγ hC0
      _ ≤ max C (2 * M) * ‖x - y‖ ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) γ)
  · -- ── 距离 `> 1`：`‖x - y‖ ^ γ ≥ 1`，用有界性
    have h2 : |iterDeriv u β x - iterDeriv u β y| ≤ 2 * M := by
      calc |iterDeriv u β x - iterDeriv u β y|
          = |iterDeriv u β x + -iterDeriv u β y| := by rw [sub_eq_add_neg]
        _ ≤ |iterDeriv u β x| + |-iterDeriv u β y| := abs_add_le _ _
        _ = |iterDeriv u β x| + |iterDeriv u β y| := by rw [abs_neg]
        _ ≤ M + M := add_le_add (hMb x hx) (hMb y hy)
        _ = 2 * M := by ring
    have hone : 1 ≤ ‖x - y‖ ^ γ := Real.one_le_rpow h1 hγ0.le
    calc |iterDeriv u β x - iterDeriv u β y| ≤ 2 * M := h2
      _ ≤ 2 * M * ‖x - y‖ ^ γ := le_mul_of_one_le_right (by linarith) hone
      _ ≤ max C (2 * M) * ‖x - y‖ ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) γ)

end LeanProject.PDE
