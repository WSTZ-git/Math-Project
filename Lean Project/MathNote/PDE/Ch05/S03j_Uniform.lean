import MathNote.PDE.Ch05.S03i_BoundaryApprox2

/-!
# 第 5 章 §3 `theorem:ch05-直到边界光滑的函数整体逼近定理`：结论 (1)(2) 的合取

对应 LaTeX：`section-03.tex` 第 1107–1117 行（定理陈述）与第 1582–1791 行（`Step 7`）。

笔记的定理有两个结论：

* (1) 对任意 `ε > 0` 存在 `v ∈ C_c^∞(ℝⁿ)` 使 `‖v - u‖_{W^{k,p}(U)} < ε`
  （`S03d_BoundaryDensity.lean` 的 `memWkpOn_exists_contDiffOn_approx`，只给 (1)）；
* (2) 若还有 `u ∈ C(Ū)`，则**同一** `v` 还可选得使 `sup_{x∈Ū}|v(x) - u(x)| ≤ δ'`。

本文件把两者合成**同一个** `v`（`memWkpOn_exists_contDiffOn_approx_uniform`），
按笔记 `Step 7` 分步：

| 笔记 | 行号 | 内容 | 本文件 |
|---|---|---|---|
| `Step 7` 开头 | 1584–1594 | `ū` 紧 ⟹ `u` 一致连续，取模 `ρ_δ` | `exists_uniform_modulus` |
| `Step 7` (i) | 1596–1627 | 边界片：磨光半径按 `(λ_i+1)ε_i < ρ_δ` 重取 | `hpiece` 的 `some` 分支（`ρ' = ‖c‖ + ρ ≤ ρ_δ`） |
| `Step 7` (ii) | 1629–1675 | 边界片的一致误差 `≤ δ/2` | `hpiece` 的 `some` 分支（调 `trace_localApprox_of_shift_locJet_uniform`） |
| `Step 7` (iii) | 1677–1719 | 内部片的一致误差 `≤ δ/2` | `hpiece` 的 `none` 分支 |
| `Step 7` (iv) | 1721–1740 | 按 `Step 6` 拼 `v^{(δ)} = Σ g_i`，范数估计 | 与 `S03d` 的组装相同 |
| `Step 7` (v) | 1742–1773 | `|v(x) - u(x)| ≤ Σ_i ζ_i(x)δ/2 = δ/2` | 主定理最后一段 |

## 与 `S03d` 的两处差别（都是 `Step 7` 相对 `Step 5` 的收紧）

1. **磨光球半径与一致连续半径分离**：`Step 5` 只要求 `x + c ∈ V`（`V` 是 `θ ≡ 1` 的开集），
   `Step 7` (ii) 的积分估计则要求整个磨光球 `B(x + c, ρ) ⊆ V`。但 `V ⊆ U`，
   而沿内法向平移 `c` 后，`U` 在 `x + c` 附近能容纳的球半径必然小于 `‖c‖`
   （`x ∈ ∂U` 时 `dist(x + c, ∂U) ≤ ‖c‖`）。故笔记里**两个半径不同**：
   球半径 `ε_i`、`u` 的一致连续半径 `(λ_i+1)ε_i`。`S03i` 的
   `trace_localApprox_of_shift_locJet_uniform` 已按此改为 `ρ`（球）与 `ρ'`（一致连续）两个参数。
2. **每片的 `θ ≡ 1` 开集取在一个加厚集上**：由 `Step 1` 得 `E₁ + c ⊆ U`，`E₁ + c` 紧、
   `U` 开，故存在 `ρ₂ > 0` 使 `cthickening ρ₂ (E₁ + c) ⊆ U`（`hK.exists_cthickening_subset_open`）；
   取 `ρ ≤ ρ₂` 后令 `V₀` 是 `cthickening ρ (E₁ + c)` 的截断函数等于 `1` 的开邻域，
   `hballV` 即由 `cthickening` 的单调性得到。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

/-! ## 1. `Step 7` 的两个前置 -/

/-- **`Step 7` 开头的第一句**（`section-03.tex` 第 1584–1589 行）：

「由于 `Ū` 紧, `u` 在 `Ū` 上一致连续. 因此存在 `ρ_δ > 0`, 使得对任意 `x,y ∈ Ū`,
`|x-y| < ρ_δ ⟹ |u(x)-u(y)| < δ/2`.」

Lean 侧：`s` 紧、`u` 在 `s` 上连续，则对任意 `δ > 0` 存在 `ρ > 0`，使
`x, y ∈ s`、`‖y - x‖ ≤ ρ` 时 `|u y - u x| ≤ δ`（用 `IsCompact.uniformContinuousOn_of_continuous`
与 `Metric.uniformContinuousOn_iff_le`）。 -/
theorem exists_uniform_modulus {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsCompact s)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ s, ∀ y ∈ s, ‖y - x‖ ≤ ρ → |u y - u x| ≤ δ := by
  have huc : UniformContinuousOn u s := hs.uniformContinuousOn_of_continuous hu
  obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff_le.mp huc δ hδ
  refine ⟨ρ, hρ, fun x hx y hy hxy => ?_⟩
  have hd : dist x y ≤ ρ := by rwa [dist_eq_norm, norm_sub_rev]
  have := h x hx y hy hd
  rwa [Real.dist_eq, abs_sub_comm] at this

/-! ## 2. 主定理：结论 (1)(2) 的合取 -/

/-- **`theorem:ch05-直到边界光滑的函数整体逼近定理`（合取形式）**。

LaTeX 原文（`section-03.tex` 第 1107–1117 行）：

```text
设 U ⊆ ℝⁿ 是有界开集, ∂U 为 C¹, 且 u ∈ W^{k,p}(U), 其中 k ∈ ℕ, 1 ≤ p < ∞. 则存在函数列
u_m ∈ C^∞(Ū), 使得 lim_{m→∞}‖u_m - u‖_{W^{k,p}(U)} = 0.
若还满足 u ∈ C(Ū), 则上述函数列可以选得同时满足
lim_{m→∞} sup_{x∈Ū}|u_m(x) - u(x)| = 0, 即此时 u_m 在 Ū 上一致收敛到 u.
```

假设对应：
  - 笔记「`U` 有界开」 ↔ `hUo : IsOpen U`、`hUb : Bornology.IsBounded U`
  - 笔记「`∂U` 为 `C¹`」 ↔ `hC1 : traceIsC1Boundary U`
  - 笔记「`k ∈ ℕ`、`1 ≤ p < ∞`」 ↔ `k : ℕ`、`hp1 : 1 ≤ p`、`hp : p ≠ ⊤`
  - 笔记「`u ∈ W^{k,p}(U)`」 ↔ `hu : extMemWkpOnLoc p k U u`
  - 笔记「`u ∈ C(Ū)`」 ↔ `hcontu : ContinuousOn u (closure U)`
结论对应：
  - (1)「`u_m ∈ C^∞(Ū)`、`‖u_m - u‖_{W^{k,p}(U)} → 0`」 ↔ `ContDiff ℝ ⊤ v`、`HasCompactSupport v`、
    `ContDiffOn ℝ k v U`、`extMemWkpOnLoc p k U v` 与
    `Σ_{|α|≤k} ‖D^αv - D^αu‖_{L^p(U)} < ε`（`ε`-形式，与「存在趋于 `0` 的列」等价）
  - (2)「同一列在 `Ū` 上一致收敛」 ↔ 同一个 `v` 满足 `∀ x ∈ closure U, |v x - u x| ≤ δ'`
    （对任意 `δ' > 0`）；量词顺序 `∀ε>0 ∀δ'>0 ∃v`，取 `ε = δ' = 1/m` 即得笔记的列
量词顺序：笔记「∃ 列 `u_m`，使两个极限都成立」 ↔ Lean「`∀ ε δ' > 0, ∃ v`（同一个 `v` 满足两条）」
常数：不出现依赖 `u` 的常数（`C` 只依赖 `U`、`k`、`p` 与单位分解，见 `S03d`）
-/
theorem memWkpOn_exists_contDiffOn_approx_uniform [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k U u)
    (hcontu : ContinuousOn u (closure U))
    {ε : ℝ} (hε : 0 < ε) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) v ∧ HasCompactSupport v ∧
      ContDiffOn ℝ (k : ℕ∞) v U ∧ extMemWkpOnLoc p k U v ∧
      (∑ α ∈ listsUpTo (n := n) k,
        eLpNorm (fun x => iterDeriv v α x - (extWkpJetOf hu).jet α x) p
          (volume.restrict U)) < ENNReal.ofReal ε ∧
      (∀ x ∈ closure U, |v x - u x| ≤ δ') := by
  classical
  -- ══ Step 1（原文 1120–1226）：每个边界点配一个内法向平移 ══
  have hsel : ∀ x : ↥(frontier U), ∃ (a : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      0 < r ∧ ‖a‖ = 1 ∧ ∀ y ∈ closure U, ‖y - (x : EuclideanSpace ℝ (Fin n))‖ ≤ r / 2 →
        ∀ t : ℝ, 0 < t → t ≤ r / 4 → y + t • a ∈ U :=
    fun x => traceIsC1Boundary.exists_inward_shift (n := n) hC1 x.2
  choose a r hr using hsel
  -- ══ Step 4（原文 1384–1429）：有限覆盖、内部片与光滑单位分解 ══
  have hcompU : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  have hcompF : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hUb.closure.subset frontier_subset_closure)
  have hcoverF : frontier U ⊆ ⋃ x : ↥(frontier U),
      Metric.ball (x : EuclideanSpace ℝ (Fin n)) (r x / 2) := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    rw [Metric.mem_ball, dist_self]
    linarith [(hr ⟨y, hy⟩).1]
  obtain ⟨t, ht⟩ := hcompF.elim_finite_subcover
    (fun x : ↥(frontier U) => Metric.ball (x : EuclideanSpace ℝ (Fin n)) (r x / 2))
    (fun _ => Metric.isOpen_ball) hcoverF
  let K₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    closure U \ ⋃ x ∈ t, Metric.ball (x : EuclideanSpace ℝ (Fin n)) (r x / 2)
  have hK₀c : IsCompact K₀ :=
    hcompU.diff (isOpen_biUnion (fun x _ => Metric.isOpen_ball))
  have hK₀U : K₀ ⊆ U := by
    intro y hy
    by_contra hyU
    have hyF : y ∈ frontier U := ⟨hy.1, by rw [hUo.interior_eq]; exact hyU⟩
    exact hy.2 (ht hyF)
  obtain ⟨δ₀, hδ₀, hδ₀U⟩ := hK₀c.exists_cthickening_subset_open hUo hK₀U
  let O : Option ↥t → Set (EuclideanSpace ℝ (Fin n)) :=
    fun o => match o with
      | none => Metric.thickening δ₀ K₀
      | some x => Metric.ball (x.1 : EuclideanSpace ℝ (Fin n)) (r x.1 / 2)
  have hOo : ∀ o : Option ↥t, IsOpen (O o) := by
    intro o
    match o with
    | none => exact Metric.isOpen_thickening
    | some x => exact Metric.isOpen_ball
  have hcov : closure U ⊆ ⋃ o : Option ↥t, O o := by
    intro y hy
    by_cases hmem : y ∈ ⋃ x ∈ t, Metric.ball (x : EuclideanSpace ℝ (Fin n)) (r x / 2)
    · obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.mem_iUnion.mpr ⟨some ⟨x, hx⟩, hxy⟩
    · exact Set.mem_iUnion.mpr ⟨none, Metric.self_subset_thickening hδ₀ K₀ ⟨hy, hmem⟩⟩
  obtain ⟨ζ, hζcd, hζc, hζts, hζnonneg, hζle1, hζsum⟩ :=
    exists_smoothPartitionOfUnity_finite' (K := closure U) hcompU O hOo hcov
  -- ══ Step 7 开头（原文 1584–1589）：`u` 在 `Ū` 上的一致连续模 ══
  obtain ⟨ρu, hρupos, hρu⟩ := exists_uniform_modulus hcompU hcontu hδ'
  -- ══ Step 6 的常数（原文 1563–1571）：`C_o`、`C = Σ_o C_o`、`δ = ε/(C·N+1)` ══
  have hCex : ∀ o : Option ↥t, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ t, AEStronglyMeasurable (V t) (volume.restrict (U ∩ O o))) →
        ∀ (is : MultiIndex n), is.length ≤ k →
          eLpNorm (leib (ζ o) V is) p (volume.restrict (U ∩ O o)) ≤
            C * ∑ t ∈ listsUpTo (n := n) k,
              eLpNorm (V t) p (volume.restrict (U ∩ O o)) :=
    fun o => exists_eLpNorm_leib_le (n := n) hp1 k (hζcd o) (hζc o)
  choose C hC using hCex
  have hCt : (∑ o : Option ↥t, C o) < ⊤ :=
    ENNReal.sum_lt_top.mpr (fun o _ => (hC o).1)
  let N : ℕ := (listsUpTo (n := n) k).card
  have hNpos : 0 < N :=
    Finset.card_pos.mpr ⟨[], mem_listsUpTo.mpr (Nat.zero_le k)⟩
  have hNne : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hNpos
    linarith
  let Creal : ℝ := (∑ o : Option ↥t, C o).toReal
  have hCreal0 : 0 ≤ Creal := ENNReal.toReal_nonneg
  let δ : ℝ := ε / (Creal * (N : ℝ) + 1)
  have hden : 0 < Creal * (N : ℝ) + 1 := by positivity
  have hδpos : 0 < δ := div_pos hε hden
  have hδNpos : 0 < δ / N := by
    refine div_pos hδpos ?_
    have : (0 : ℝ) < N := by exact_mod_cast hNpos
    linarith
  have hnum : (N : ℝ) * (Creal * δ) < ε := by
    have h1 : (N : ℝ) * (Creal * δ)
        = (Creal * (N : ℝ)) * ε / (Creal * (N : ℝ) + 1) := by
      rw [show δ = ε / (Creal * (N : ℝ) + 1) from rfl]
      ring
    rw [h1, div_lt_iff₀ hden]
    have h2 : (0 : ℝ) ≤ Creal * (N : ℝ) := by positivity
    nlinarith [hε]
  -- ══ Step 7 (i)(ii)(iii)（原文 1596–1719）：逐片构造，同时给出 `L^p` 与一致误差 ══
  -- 每片的一致误差载体：`E₁ o = Ū ∩ closure (O o)`（笔记的 `K_i = Ū ∩ Ō_i`）
  let E₁ : Option ↥t → Set (EuclideanSpace ℝ (Fin n)) := fun o => closure U ∩ closure (O o)
  have hpiece : ∀ o : Option ↥t, ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) v ∧ HasCompactSupport v ∧
      (∀ is : MultiIndex n, is.length ≤ k →
        eLpNorm (fun x => iterDeriv v is x - (extWkpJetOf hu).jet is x) p
          (volume.restrict (U ∩ O o)) < ENNReal.ofReal (δ / N)) ∧
      (∀ x ∈ E₁ o, |v x - u x| ≤ δ') := by
    intro o
    -- 平移误差的界（原文 Step 3 的 `ω_α`）
    obtain ⟨η, hηpos, hηbd⟩ :=
      exists_translation_small_locJet (n := n) hp1 hp hUo.measurableSet hu hδNpos
    match o with
    | none =>
        -- ══ Step 7 (iii)（原文 1677–1719）：内部片，`c = 0` ══
        have hE₁sub : E₁ none ⊆ Metric.cthickening δ₀ K₀ :=
          Set.inter_subset_right.trans (Metric.closure_thickening_subset_cthickening δ₀ K₀)
        have hE₁U : E₁ none ⊆ U := hE₁sub.trans hδ₀U
        have hE₁comp : IsCompact (E₁ none) := hcompU.inter_right isClosed_closure
        -- `ρ₂`：`cthickening ρ₂ E₁ ⊆ U`（`E₁` 紧、`U` 开）
        obtain ⟨ρ₂, hρ₂pos, hρ₂U⟩ := hE₁comp.exists_cthickening_subset_open hUo hE₁U
        set ρ : ℝ := min ρ₂ ρu with hρdef
        have hρpos : 0 < ρ := lt_min hρ₂pos hρupos
        have hρle₂ : ρ ≤ ρ₂ := min_le_left _ _
        have hρleu : ρ ≤ ρu := min_le_right _ _
        -- `V₀`：`θ ≡ 1` 于 `cthickening ρ E₁` 的开邻域，`tsupport θ ⊆ U`
        have hKsub : Metric.cthickening ρ (E₁ none) ⊆ U :=
          (Metric.cthickening_mono hρle₂ _).trans hρ₂U
        have hKcomp : IsCompact (Metric.cthickening ρ (E₁ none)) :=
          hE₁comp.cthickening (r := ρ)
        obtain ⟨V₀, hV₀o, hKV₀, hV₀U, θ, hθcd, hθc, hθts, -, -, hθone⟩ :=
          exists_smoothPartitionOfUnity_compact hUo hKcomp hKsub
        have hE₀V : ∀ y ∈ U ∩ O none, y + (0 : EuclideanSpace ℝ (Fin n)) ∈ V₀ := by
          intro y hy
          have hyE : y ∈ E₁ none := ⟨subset_closure hy.1, subset_closure hy.2⟩
          have : y + (0 : EuclideanSpace ℝ (Fin n)) = y := by simp
          rw [this]
          exact hKV₀ (Metric.self_subset_cthickening (E₁ none) hyE)
        have hballV : ∀ x ∈ E₁ none, ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ ρ →
            x + (0 : EuclideanSpace ℝ (Fin n)) - z ∈ V₀ := by
          intro x hx z hz
          have h1 : x + (0 : EuclideanSpace ℝ (Fin n)) - z = x - z := by simp
          rw [h1]
          exact hKV₀ (Metric.mem_cthickening_of_dist_le (x - z) x ρ (E₁ none) hx (by
            rwa [dist_eq_norm, show x - z - x = -z from by abel, norm_neg]))
        have huc : ∀ x ∈ E₁ none, ∀ y ∈ V₀, ‖y - x‖ ≤ ρ → |u y - u x| ≤ δ' := by
          intro x hx y hy hxy
          have hxU : x ∈ closure U := hx.1
          have hyU : y ∈ closure U := subset_closure (hV₀U (subset_closure hy))
          have hxy' : ‖y - x‖ ≤ ρu := hxy.trans hρleu
          exact hρu x hxU y hyU hxy'
        have hC0 : ∀ is : MultiIndex n, is.length ≤ k →
            eLpNorm (fun x => U.indicator ((extWkpJetOf hu).jet is)
                (x + (0 : EuclideanSpace ℝ (Fin n))) - U.indicator ((extWkpJetOf hu).jet is) x)
              p volume < ENNReal.ofReal ((δ / N) / 4) := by
          intro is _
          have hz : (fun x : EuclideanSpace ℝ (Fin n) =>
              U.indicator ((extWkpJetOf hu).jet is) (x + (0 : EuclideanSpace ℝ (Fin n)))
                - U.indicator ((extWkpJetOf hu).jet is) x) = fun _ => (0 : ℝ) := by
            funext x
            simp
          rw [hz]
          have hz0 : (fun x : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) = 0 := rfl
          rw [hz0, eLpNorm_zero]
          exact ENNReal.ofReal_pos.mpr (by linarith [hδNpos])
        exact trace_localApprox_of_shift_locJet_uniform (n := n) hUo hp1 hp hu hV₀o hθcd hθc
          hθts hθone (hUo.measurableSet.inter (hOo none).measurableSet) Set.inter_subset_left
          (0 : EuclideanSpace ℝ (Fin n)) hE₀V hρpos (ρ' := ρ) (by simp) hballV hcontu hδ' huc
          hδNpos hC0
    | some x =>
        -- ══ Step 7 (i)(ii)（原文 1596–1675）：边界片，`c = s₀ • a x` ══
        have hrx : 0 < r x.1 := (hr x.1).1
        have hax : ‖a x.1‖ = 1 := (hr x.1).2.1
        have hsh : ∀ y ∈ closure U, ‖y - (x.1 : EuclideanSpace ℝ (Fin n))‖ ≤ r x.1 / 2 →
            ∀ s : ℝ, 0 < s → s ≤ r x.1 / 4 → y + s • a x.1 ∈ U := (hr x.1).2.2
        -- 原文 `ε_i ≤ t_δ/(2(λ_i+1))`：这里要求 `‖c‖ ≤ ρ_δ/2`
        set s₀ : ℝ := min (r x.1 / 8) (min (η / 2) (ρu / 2)) with hs₀def
        have hs₀pos : 0 < s₀ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
        have hs₀le : s₀ ≤ r x.1 / 4 := by
          have h1 : s₀ ≤ r x.1 / 8 := min_le_left _ _
          linarith
        have hs₀η : s₀ < η := by
          have h1 : s₀ ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith
        have hs₀u : s₀ ≤ ρu / 2 := (min_le_right _ _).trans (min_le_right _ _)
        set c : EuclideanSpace ℝ (Fin n) := s₀ • a x.1 with hcdef
        have hcnorm : ‖c‖ = s₀ := by
          rw [hcdef, norm_smul, hax, mul_one, Real.norm_eq_abs, abs_of_pos hs₀pos]
        have hcη : ‖c‖ < η := by rw [hcnorm]; exact hs₀η
        -- 每片的一致误差载体：`E₁ = Ū ∩ closure (O (some x))`
        have hE₁sub : E₁ (some x) ⊆ Metric.closedBall (x.1 : EuclideanSpace ℝ (Fin n))
            (r x.1 / 2) :=
          Set.inter_subset_right.trans
            (closure_minimal (fun w (hw : w ∈ O (some x)) => Metric.ball_subset_closedBall hw)
              Metric.isClosed_closedBall)
        -- 内法向平移把 `E₁` 推进 `U`（原文 Step 1 的 `eq:ch05-内移小球包含于U`，`section-03.tex` 第 1185–1188 行）
        have hE₁U : ∀ y ∈ E₁ (some x), y + c ∈ U := by
          intro y hy
          have hyU : y ∈ closure U := hy.1
          have hyn : ‖y - (x.1 : EuclideanSpace ℝ (Fin n))‖ ≤ r x.1 / 2 := by
            have := hE₁sub hy
            rwa [Metric.mem_closedBall, dist_eq_norm] at this
          have := hsh y hyU hyn s₀ hs₀pos hs₀le
          rwa [hcdef]
        have hE₁comp : IsCompact (E₁ (some x)) := hcompU.inter_right isClosed_closure
        have hKcomp : IsCompact ((fun y => y + c) '' E₁ (some x)) :=
          hE₁comp.image (by fun_prop)
        have hKsub : (fun y => y + c) '' E₁ (some x) ⊆ U := by
          rintro z ⟨y, hy, rfl⟩
          exact hE₁U y hy
        -- `ρ₂`：`cthickening ρ₂ (E₁ + c) ⊆ U`
        obtain ⟨ρ₂, hρ₂pos, hρ₂U⟩ := hKcomp.exists_cthickening_subset_open hUo hKsub
        -- 球半径 `ρ := min ρ₂ (ρ_δ/2)`；一致连续半径 `ρ' := ‖c‖ + ρ ≤ ρ_δ`
        set ρ : ℝ := min ρ₂ (ρu / 2) with hρdef
        have hρpos : 0 < ρ := lt_min hρ₂pos (by linarith)
        have hρle₂ : ρ ≤ ρ₂ := min_le_left _ _
        have hρleu : ρ ≤ ρu / 2 := min_le_right _ _
        have hK'sub : Metric.cthickening ρ ((fun y => y + c) '' E₁ (some x)) ⊆ U :=
          (Metric.cthickening_mono hρle₂ _).trans hρ₂U
        have hK'comp : IsCompact (Metric.cthickening ρ ((fun y => y + c) '' E₁ (some x))) :=
          hKcomp.cthickening (r := ρ)
        obtain ⟨V₀, hV₀o, hKV₀, hV₀U, θ, hθcd, hθc, hθts, -, -, hθone⟩ :=
          exists_smoothPartitionOfUnity_compact hUo hK'comp hK'sub
        have hballV : ∀ y ∈ E₁ (some x), ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ ρ →
            y + c - z ∈ V₀ := by
          intro y hy z hz
          exact hKV₀ (Metric.mem_cthickening_of_dist_le (y + c - z) (y + c) ρ _ ⟨y, hy, rfl⟩ (by
            rwa [dist_eq_norm, show y + c - z - (y + c) = -z from by abel, norm_neg]))
        have hE₀V : ∀ y ∈ U ∩ O (some x), y + c ∈ V₀ := by
          intro y hy
          have hyE : y ∈ E₁ (some x) := ⟨subset_closure hy.1, subset_closure hy.2⟩
          exact hKV₀ (Metric.self_subset_cthickening _ ⟨y, hyE, rfl⟩)
        have huc : ∀ y ∈ E₁ (some x), ∀ w ∈ V₀, ‖w - y‖ ≤ ‖c‖ + ρ → |u w - u y| ≤ δ' := by
          intro y hy w hw hwy
          have hyU : y ∈ closure U := hy.1
          have hwU : w ∈ closure U := subset_closure (hV₀U (subset_closure hw))
          have hwy' : ‖w - y‖ ≤ ρu := by
            refine hwy.trans ?_
            rw [hcnorm]
            linarith
          exact hρu y hyU w hwU hwy'
        exact trace_localApprox_of_shift_locJet_uniform (n := n) hUo hp1 hp hu hV₀o hθcd hθc
          hθts hθone (hUo.measurableSet.inter (hOo (some x)).measurableSet) Set.inter_subset_left
          c hE₀V hρpos (ρ' := ‖c‖ + ρ) le_rfl hballV hcontu hδ' huc hδNpos
          (fun is his => hηbd c hcη is his)
  choose v hv using hpiece
  -- ══ Step 6 / Step 7 (iv)（原文 1483–1571、1721–1740）：拼接 `v = Σ_o ζ_o v_o` ══
  let vsum : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ o : Option ↥t, ζ o x * v o x
  have hvsum_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) vsum :=
    ContDiff.sum (fun o _ => (hζcd o).mul ((hv o).1))
  have hvsum_c : HasCompactSupport vsum := by
    have h := HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Option ↥t)))
      (f := fun o x => ζ o x * v o x) (fun o _ => (hζc o).mul_right)
    have hfun : (∑ o ∈ (Finset.univ : Finset (Option ↥t)), fun x => ζ o x * v o x) = vsum := by
      funext x
      simp only [vsum, Finset.sum_apply]
    rwa [hfun] at h
  refine ⟨vsum, hvsum_cd, hvsum_c, hvsum_cd.contDiffOn.of_le (by simp), ?_, ?_, ?_⟩
  · intro is his
    exact ⟨iterDeriv vsum is,
      extHasWeakDerivMultiOn.of_hasWeakDerivMulti (hasWeakDerivMulti_iterDeriv hvsum_cd is),
      (Continuous.memLp_of_hasCompactSupport (contDiff_iterDeriv hvsum_cd is).continuous
        (hasCompactSupport_iterDeriv hvsum_c is)).mono_measure Measure.restrict_le_self⟩
  · -- ══ `Step 6` 的 `W^{k,p}` 估计（与 `S03d` 相同） ══
    have hJmem : ∀ t : MultiIndex n,
        MemLp ((extWkpJetOf hu).jet t) p (volume.restrict U) := by
      intro t
      by_cases ht : t.length ≤ k
      · exact (extWkpJetOf hu).memLp t ht
      · have h0 : (extWkpJetOf hu).jet t = (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
          rw [show (extWkpJetOf hu).jet t
              = (if h : t.length ≤ k then Classical.choose (hu t h) else 0) from rfl,
            dite_eq_right ht]
        rw [h0]
        exact MemLp.zero
    -- 逐点恒等式（在 `U` 上）：`D^α(v−u) = Σ_o leib ζ_o (D^·v_o − D^·u)`
    have hpt : ∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ U,
        (∑ o : Option ↥t, leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α x)
          = iterDeriv vsum α x - (extWkpJetOf hu).jet α x := by
      intro α hα x hx
      have h1 : iterDeriv vsum α x
          = ∑ o : Option ↥t, leib (ζ o) (fun t => iterDeriv (v o) t) α x := by
        have hsum := ms_iterDeriv_finset_sum (s := (Finset.univ : Finset (Option ↥t)))
          (f := fun o y => ζ o y * v o y) (fun o _ => (hζcd o).mul ((hv o).1)) α
        have h2 : iterDeriv vsum α x
            = ∑ o : Option ↥t, iterDeriv (fun y => ζ o y * v o y) α x := by
          simpa [vsum] using congrFun hsum x
        rw [h2]
        refine Finset.sum_congr rfl (fun o _ => ?_)
        exact congrFun (ext_iterDeriv_mul_eq_leib (hζcd o) ((hv o).1) α) x
      have h2 : (∑ o : Option ↥t, leib (ζ o) (extWkpJetOf hu).jet α x)
          = (extWkpJetOf hu).jet α x := by
        rw [← ext_leib_finset_sum_apply (s := (Finset.univ : Finset (Option ↥t)))
          (W := ζ) (fun o _ => hζcd o) (V := (extWkpJetOf hu).jet) (is := α) (x := x)]
        exact leib_eq_jet_of_eqOn_one hUo
          (fun y hy => hζsum y (subset_closure hy)) _ α x hx
      calc (∑ o : Option ↥t, leib (ζ o)
              (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α x)
          = ∑ o : Option ↥t, (leib (ζ o) (fun t => iterDeriv (v o) t) α x
              - leib (ζ o) (extWkpJetOf hu).jet α x) := by
            refine Finset.sum_congr rfl (fun o _ => ?_)
            exact ext_leib_sub_apply (ζ o) (fun t => iterDeriv (v o) t)
              (fun t => (extWkpJetOf hu).jet t) α x
        _ = (∑ o : Option ↥t, leib (ζ o) (fun t => iterDeriv (v o) t) α x)
              - ∑ o : Option ↥t, leib (ζ o) (extWkpJetOf hu).jet α x := by
            rw [Finset.sum_sub_distrib]
        _ = iterDeriv vsum α x - (extWkpJetOf hu).jet α x := by rw [h1, h2]
    -- 支撑含于 `O o`
    have hsupp : ∀ (o : Option ↥t) (α : MultiIndex n),
        Function.support (leib (ζ o)
          (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α) ⊆ O o := by
      intro o α y hy
      by_contra hyO
      apply hy
      rw [leib_apply_eq_sum]
      refine Finset.sum_eq_zero (fun σ _ => ?_)
      have hnot : y ∉ tsupport (ζ o) := fun h => hyO (hζts o h)
      have h0 : iterDeriv (ζ o) (subIdx α σ) y = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun h => hnot ((tsupport_iterDeriv_subset (f := ζ o) (subIdx α σ)) h))
      simp [h0]
    have haeeq : ∀ α ∈ listsUpTo (n := n) k,
        (fun x => iterDeriv vsum α x - (extWkpJetOf hu).jet α x)
          =ᵐ[volume.restrict U]
        (fun x => ∑ o : Option ↥t, leib (ζ o)
          (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α x) := by
      intro α hαmem
      rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
      filter_upwards with x hx
      exact (hpt α (mem_listsUpTo.mp hαmem) x hx).symm
    have hkey : ∀ α ∈ listsUpTo (n := n) k,
        eLpNorm (fun x => iterDeriv vsum α x - (extWkpJetOf hu).jet α x) p
          (volume.restrict U) ≤ ENNReal.ofReal (Creal * δ) := by
      intro α hαmem
      have hα : α.length ≤ k := mem_listsUpTo.mp hαmem
      have hstep1 : eLpNorm (fun x => ∑ o : Option ↥t, leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α x) p
            (volume.restrict U)
          ≤ ∑ o : Option ↥t, eLpNorm (leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α) p
            (volume.restrict U) := by
        have h := eLpNorm_sum_le (p := p) (μ := volume.restrict U) hp1
          (f := fun o : Option ↥t => leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α)
          (s := Finset.univ)
        have hfun : (∑ o : Option ↥t, leib (ζ o)
              (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α)
            = fun x => ∑ o : Option ↥t, leib (ζ o)
              (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α x := by
          funext x
          rw [Finset.sum_apply]
        rw [hfun] at h
        exact h
      have hstep2 : (∑ o : Option ↥t, eLpNorm (leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α) p
            (volume.restrict U))
          = ∑ o : Option ↥t, eLpNorm (leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α) p
            (volume.restrict (U ∩ O o)) := by
        refine Finset.sum_congr rfl (fun o _ => ?_)
        exact ext_eLpNorm_restrict_eq_of_support_subset hUo.measurableSet
          (hOo o).measurableSet p (hsupp o α)
      have hstep3 : (∑ o : Option ↥t, eLpNorm (leib (ζ o)
            (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α) p
            (volume.restrict (U ∩ O o)))
          ≤ ∑ o : Option ↥t, C o * ∑ t ∈ listsUpTo (n := n) k,
              eLpNorm (fun x => iterDeriv (v o) t x - (extWkpJetOf hu).jet t x) p
                (volume.restrict (U ∩ O o)) := by
        refine Finset.sum_le_sum (fun o _ => ?_)
        exact (hC o).2 _ (fun t => ((contDiff_iterDeriv ((hv o).1) t).continuous
          |>.aestronglyMeasurable).sub
          ((hJmem t).mono_measure
            (Measure.restrict_mono Set.inter_subset_left le_rfl)).aestronglyMeasurable)
          α hα
      have hstep4 : (∑ o : Option ↥t, C o * ∑ t ∈ listsUpTo (n := n) k,
              eLpNorm (fun x => iterDeriv (v o) t x - (extWkpJetOf hu).jet t x) p
                (volume.restrict (U ∩ O o)))
          ≤ ∑ o : Option ↥t, C o * ENNReal.ofReal δ := by
        refine Finset.sum_le_sum (fun o _ => ?_)
        have hδo : (∑ t ∈ listsUpTo (n := n) k,
            eLpNorm (fun x => iterDeriv (v o) t x - (extWkpJetOf hu).jet t x) p
              (volume.restrict (U ∩ O o))) ≤ ENNReal.ofReal δ := by
          have h1 : (∑ t ∈ listsUpTo (n := n) k,
                eLpNorm (fun x => iterDeriv (v o) t x - (extWkpJetOf hu).jet t x) p
                  (volume.restrict (U ∩ O o)))
              ≤ ∑ t ∈ listsUpTo (n := n) k, ENNReal.ofReal (δ / N) :=
            Finset.sum_le_sum (fun t ht' =>
              le_of_lt ((hv o).2.2.1 t (mem_listsUpTo.mp ht')))
          have h2 : (∑ t ∈ listsUpTo (n := n) k, ENNReal.ofReal (δ / N))
              = ENNReal.ofReal δ := by
            have hreal : (∑ t ∈ listsUpTo (n := n) k, δ / N) = δ := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard : (((listsUpTo (n := n) k).card : ℕ) : ℝ) = (N : ℝ) := rfl
              rw [hcard]
              field_simp
            rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => by positivity), hreal]
          exact h1.trans_eq h2
        exact mul_le_mul_right hδo (C o)
      have hstep5 : (∑ o : Option ↥t, C o * ENNReal.ofReal δ)
          = ENNReal.ofReal (Creal * δ) := by
        have hcoe : (∑ o : Option ↥t, C o) = ENNReal.ofReal Creal := by
          rw [show Creal = (∑ o : Option ↥t, C o).toReal from rfl,
            ENNReal.ofReal_toReal (ne_of_lt hCt)]
        rw [← Finset.sum_mul, hcoe, ENNReal.ofReal_mul hCreal0]
      have heq : eLpNorm (fun x => iterDeriv vsum α x - (extWkpJetOf hu).jet α x) p
            (volume.restrict U)
          = eLpNorm (fun x => ∑ o : Option ↥t, leib (ζ o)
              (fun t => iterDeriv (v o) t - (extWkpJetOf hu).jet t) α x) p
            (volume.restrict U) :=
        eLpNorm_congr_ae (haeeq α hαmem)
      rw [heq]
      exact hstep1.trans (hstep2.trans_le (hstep3.trans (hstep4.trans_eq hstep5)))
    have hsumN : (∑ α ∈ listsUpTo (n := n) k,
          eLpNorm (fun x => iterDeriv vsum α x - (extWkpJetOf hu).jet α x) p
            (volume.restrict U))
        ≤ ENNReal.ofReal ((N : ℝ) * (Creal * δ)) := by
      have h1 : (∑ α ∈ listsUpTo (n := n) k,
            eLpNorm (fun x => iterDeriv vsum α x - (extWkpJetOf hu).jet α x) p
              (volume.restrict U))
          ≤ ∑ α ∈ listsUpTo (n := n) k, ENNReal.ofReal (Creal * δ) :=
        Finset.sum_le_sum hkey
      have h2 : (∑ α ∈ listsUpTo (n := n) k, ENNReal.ofReal (Creal * δ))
          = ENNReal.ofReal ((N : ℝ) * (Creal * δ)) := by
        have hreal : (∑ α ∈ listsUpTo (n := n) k, Creal * δ) = (N : ℝ) * (Creal * δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ => by positivity), hreal]
      exact h1.trans_eq h2
    refine lt_of_le_of_lt hsumN ?_
    rw [ENNReal.ofReal_lt_ofReal_iff hε]
    exact hnum
  · -- ══ Step 7 (v)（原文 1742–1773）：整体一致误差 ══
    intro x hx
    have hterm : ∀ o : Option ↥t, |ζ o x * v o x - ζ o x * u x| ≤ δ' * ζ o x := by
      intro o
      by_cases hxo : x ∈ O o
      · have hb : |v o x - u x| ≤ δ' := (hv o).2.2.2 x ⟨hx, subset_closure hxo⟩
        have h0 : 0 ≤ ζ o x := hζnonneg o x
        calc |ζ o x * v o x - ζ o x * u x| = ζ o x * |v o x - u x| := by
              rw [← mul_sub, abs_mul, abs_of_nonneg h0]
          _ ≤ ζ o x * δ' := by gcongr
          _ = δ' * ζ o x := by ring
      · have hz : ζ o x = 0 := by
          by_contra hne
          exact hxo (hζts o (subset_tsupport (ζ o) (Function.mem_support.mpr hne)))
        rw [hz]
        simp
    have hsplit : vsum x - u x = ∑ o : Option ↥t, (ζ o x * v o x - ζ o x * u x) := by
      simp only [vsum]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hζsum x hx, one_mul]
    have hsumδ : (∑ o : Option ↥t, δ' * ζ o x) = δ' := by
      rw [← Finset.mul_sum, hζsum x hx, mul_one]
    rw [hsplit, abs_le]
    constructor
    · calc -(δ') = ∑ o : Option ↥t, -(δ' * ζ o x) := by
            rw [Finset.sum_neg_distrib, hsumδ]
        _ ≤ ∑ o : Option ↥t, (ζ o x * v o x - ζ o x * u x) :=
            Finset.sum_le_sum (fun o _ => neg_le_of_abs_le (hterm o))
    · calc (∑ o : Option ↥t, (ζ o x * v o x - ζ o x * u x))
          ≤ ∑ o : Option ↥t, δ' * ζ o x :=
            Finset.sum_le_sum (fun o _ => le_of_abs_le (hterm o))
        _ = δ' := hsumδ

end LeanProject.PDE
