import MathNote.PDE.Ch05.S06c_GenSobolev

/-!
# §5.6 `theorem:ch05-Winfty光滑性` (1)：端点 `n = 1 ∧ p = 1`

对应 LaTeX：`contents/Chapter-05/section-06.tex` 第 1423–1434 行（陈述）、
第 1436–1449 行（(1) 的证明）。

## 笔记说了什么

`theorem:ch05-Winfty光滑性` (1)：`U ⊆ ℝⁿ` 非空开、`1 ≤ p ≤ ∞`、`u ∈ W^{∞,p}(U)`
⟹ `u` 的等价类有 `C^∞(U)` 的代表。

笔记 (1) 的证明（L1436–1449）：取内球 `B = B(x₀,r) ⊂⊂ U`，固定 `m ≥ 0`，取整数 `k` 使

  `k > n/p`、`k - [n/p] - 1 ≥ m`，

由**一般 Sobolev 不等式** `theorem:ch05-一般Sobolev不等式` (ii) 得
`u|_B ∈ C^{k-[n/p]-1,γ}(B̄) ⊆ C^m(B̄)`，故 `u ∈ C^m(B)`；`m`、`x₀` 任意。

## 缺口在哪一侧

`n = 1`、`p = 1` 时 `n/p = 1`，取 `k ≥ m + 2` 就有 `k > n/p`，所以笔记对 (ii) 的引用
**在端点仍然合法**：这一支的数学内容没有缺口。

缺口在 Lean 侧：`s06c_general_sobolev_gt_int`（`n/p` 为整数、`k > n/p` 那一支）
带着 `2 ≤ n` 的假设，`n = 1`、`p = 1` 不在其中；`s06c_general_sobolev_gt_ni`
（`n/p` 非整数）也不适用（`n/p = 1` 是整数）。于是
`s06e_exists_memCinftyClosure` 原先只能用 `hnp : 2 ≤ n ∨ p ≠ 1` 把这个端点排除。
本文件补的就是这一支，补完后 `hnp` 可以删除。

## 证明路线（与笔记步骤划分的差别，按 §2.5.3 登记）

笔记直接引用 (ii) 的边界情形（`n/p` 为整数、`k > n/p`）。Lean 侧没有可用的
`n = 1` 整数分支，故沿用库内既有的整体嵌入路线（与
`si_exists_memCkClosure_of_one_dim` 同一条）：

1. **延拓**（`s06c_exists_ext_compact`）：`IsCkBoundary U (m+2)` 给出紧支撑
   `u₁ ∈ W^{m+2,1}(ℝ)`，`u₁ = u` 于 `U`（逐点），并有范数界；
2. **升指数**（`si_one_dim_memWkp_two`）：一维端点 `W^{1,1}(ℝ) ⊆ L^∞(ℝ)` 逐层把
   `W^{m+2,1}(ℝ)` 升成 `W^{m+1,2}(ℝ)`；此时 `n/p = 1/2` 非整数、`2 > 1 = n`；
3. **非整数分支的整体 Sobolev 嵌入**（`si_gsob_gt_global`）：得连续 jet `H`，
   `H [] =ᵐ u₁`，`regularityOrder 1 (m+1) 2 = m`，各阶 `|α| ≤ m` 有 `1/2`-Hölder 估计；
4. **组装**：`H []` 在 `U` 上 `C^m`（`si_contDiffOn_of_truncJet`），各阶导数在 `U` 的
   有界片上一致连续（Hölder，`holderOn_uniformContinuousOnBddSucc`），故
   `MemCkClosure m U (H [])`；再由第 1 步的逐点相等得 `H [] =ᵐ[volume.restrict U] u`。

第 2、3 步合起来就是经典证明里「`W^{k,1}(I) ⊆ C^{k-2}(Ī)`」的升阶论证，只是先把指数
`p = 1` 升到 `p = 2` 再走 `p > n` 的嵌入；与笔记引用的 (ii) 边界情形是同一件事。

## 为什么不需要「`IsCkBoundary` ⟹ 只有有限个区间分支」这一条

`MemCkClosure k U v` 要求 `∀ α, |α| ≤ k → UniformContinuousOnBdd U (D^α v)`，即在 `U` 的
每个有界片上一致连续。1 维时若 `U` 有无穷多个分支且相邻分支可以任意接近（例如
`U = ⋃_{k≥1} (1/(k+1), 1/k)`），则逐分支取常数的函数（相邻分支取不同的常数）满足
`W^{∞,1}(U)`（各阶弱导数在 `U` 上几乎处处为 `0`，因为试验函数的支撑含于 `U`），
却没有 `C^0(U)` 代表元：它在 `1/(k+1)` 两侧取值不同，而两侧的点可以任意接近，
故任何与它几乎处处相等的连续函数都不可能存在。所以这一族 `U` 上结论在
`MemCkClosure` 层确实为假。

但这族 `U` 满足不了本定理的假设。设 `c ∈ ∂U`，取 `IsCkBoundary` 所给的 `V ∋ c` 与
拉平同胚 `Ψ`。由 `Ψ '' (U ∩ V) = {y ∈ Ψ.target : 0 < y (lastCoord)}`、
`frontier U ∩ U = ∅`（`U` 开）与 `frontier U ⊆ closure U` 得 `(Ψ c) (lastCoord) = 0`：
若 `> 0` 则 `c ∈ U`，若 `< 0` 则 `Ψ c` 在 `Ψ.target` 内有邻域整个落在
`{y : y (lastCoord) < 0}` 中，该邻域的原像不接触 `U`，与 `c ∈ closure U` 矛盾。
`n = 1` 时 `lastCoord = 0` 且 `{y : y 0 = 0} = {0}` 是单点，故 `∂U ∩ V ⊆ {Ψ.symm 0}`
至多一点；上面那族的 `0 ∈ ∂U` 是 `∂U` 的聚点，与此冲突。于是 `∂U` 离散；`U` 有界时
`∂U ⊆ closure U` 紧，故 `∂U` 有限，`U` 只有有限个分支。

本文件的路线不单独形式化「分支有限」这一步：分支信息全部由延拓算子
`s06c_exists_ext_compact`（其内部使用 `IsCkBoundary`）承担，得到的 `H []` 是
**整体** `C^m` 的，其在有界片上的一致连续性随之自动成立。
-/

open MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

set_option maxHeartbeats 4000000 in
/-- **`theorem:ch05-Winfty光滑性` (1) 的 `n = 1`、`p = 1` 端点**。

LaTeX：`section-06.tex` 第 1423–1434 行（陈述）、1436–1449 行（(1) 的证明）。

笔记原文（L1423–1426）：

> 设 `U ⊆ ℝⁿ` 为非空开集，`1 ≤ p ≤ ∞`。(1) `W^{∞,p}(U)` 的每个等价类都有
> `C^∞(U)` 的代表（即 `W^{∞,p}(U) ⊆ C^∞(U)`，模代表元选取）。

本引理是它在 `n = 1`、`p = 1` 时的逐阶版本（与 `s06e_exists_memCinftyClosure` 的
逐阶目标同形：**存在与 `u` 在 `U` 上几乎处处相等的 `C^m(Ū)` 型代表元**）。

假设对应：
- 笔记「`U` 开」            ↔ `hUo : IsOpen U`；
- 笔记「`u ∈ W^{∞,p}(U)`」  ↔ 只取到 `m+2` 阶的 `hu : extMemWkpOnLoc (ofReal 1) (m+2) U u`
  （`W^{∞,1}` 的定义就是「对一切 `k` 有 `W^{k,1}`」，故 `k := m+2` 是它的特例）；
- 笔记 (1) 没有边界假设；本引理带 `hUb`、`hCk`，因为它们属于本库对 (1) 的**既有编码**
  （`MemCinftyClosure` 是 `C^∞(Ū)` 型载体，比笔记的 `C^∞(U)` 强，见文件头说明与
  `s06e_exists_memCinftyClosure` 的 docstring），不是本端点的额外限制。

结论对应：
- 笔记「存在 `C^m` 代表元」 ↔ `∃ v, v =ᵐ[volume.restrict U] u ∧ MemCkClosure m U v`。

量词顺序：`∀ u` 在前、`∃ v` 在后（与笔记一致，不交换）。
常数：无（纯存在性陈述，与笔记一致）。

步骤（对应笔记 L1436–1449 的 `k ≥ m+2` 那一支）：
- Step 1（L1445 的「`u|_B ∈ W^{k,p}(B)`」）：延拓到 `ℝ` 上的紧支撑 `W^{m+2,1}` 函数；
- Step 2（L1441–1444 选 `k`）：把 `p = 1` 升成 `p = 2` 并把阶数降到 `m+1`；
- Step 3（L1445–1448 引一般 Sobolev 不等式）：`si_gsob_gt_global` 给连续 jet 与 Hölder 估计；
- Step 4（L1449「`u ∈ C^m(B)`，`m` 任意」）：组装 `MemCkClosure`。 -/
theorem s06l_exists_memCkClosure_one_dim {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hCk : IsCkBoundary U (m + 2))
    {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu : extMemWkpOnLoc (ENNReal.ofReal 1) (m + 2) U u) :
    ∃ v, v =ᵐ[volume.restrict U] u ∧ MemCkClosure m U v := by
  classical
  -- ── Step 1（LaTeX: L1445「`u|_B ∈ W^{k,p}(B)`」的对应物）：紧支撑延拓
  -- 本支只需要「存在性与逐点相等」，不用 `s06c_exists_ext_compact` 的定量范数界
  obtain ⟨_, _, hext⟩ :=
    s06c_exists_ext_compact (n := 1) hUo hUb (k := m + 2) (by omega) hCk
      (p := ENNReal.ofReal (1 : ℝ)) (by simp) ENNReal.ofReal_ne_top
  obtain ⟨u₁, hu₁, hagree, hc₁, -⟩ := hext u hu
  -- ── Step 2（LaTeX: L1441–1444 选 `k`）：`p = 1` 升成 `p = 2`
  have hmem2 : MemWkpOn 2 (m + 1) Set.univ u₁ :=
    si_one_dim_memWkp_two (K := m + 1) (by simpa using hu₁) hc₁
  have hfl2 : Nat.floor ((1 : ℝ) / 2) = 0 := by rw [Nat.floor_eq_zero]; norm_num
  have hni12 : sobolevIneq.IsNonInteger 1 (2 : ℝ) := by
    simp only [sobolevIneq.IsNonInteger, Nat.cast_one]
    rw [hfl2]; norm_num
  have hk12 : ((1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) * 2 := by
    push_cast
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hreg : sobolevIneq.regularityOrder 1 (m + 1) 2 = m := by
    rw [sobolevIneq.regularityOrder]
    simp only [Nat.cast_one]
    rw [hfl2]; omega
  have hγ : sobolevIneq.gammaIndex 1 (2 : ℝ) = 1 / 2 := by
    rw [sobolevIneq.gammaIndex]
    simp only [Nat.cast_one]
    rw [hfl2]; norm_num
  -- ── Step 3（LaTeX: L1445–1448 引一般 Sobolev 不等式）：整体 Sobolev 嵌入
  obtain ⟨Cg, hCg, hglob⟩ :=
    si_gsob_gt_global (n := 1) (k := m + 1) (p := 2) (by norm_num) hk12 hni12
  obtain ⟨H, hcont, hder, hae, -, hhold⟩ := hglob u₁ hmem2 hc₁
  rw [hreg] at hcont hder hhold
  rw [hγ] at hhold
  -- `u₁`、`u` 的 `L¹` 归属（用于逐点相等 ⟹ a.e. 相等）
  have hMemu₁ : MemLp u₁ (ENNReal.ofReal 1) volume := by
    obtain ⟨g, hg, hgm⟩ := hu₁ [] (by simp)
    rw [show g = u₁ from hg, Measure.restrict_univ] at hgm
    exact hgm
  have hMemu : MemLp u (ENNReal.ofReal 1) (volume.restrict U) := by
    obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
    rw [show g = u from hg] at hgm
    exact hgm
  -- ── Step 4（LaTeX: L1449「`u ∈ C^m(B)`」+`m` 任意）：组装
  refine ⟨H [], ?_, ?_⟩
  · -- `H []` 与 `u` 在 `U` 上几乎处处相等：经 `u₁` 中转（逐点相等 + 都 `L¹`）
    have h1 : H [] =ᵐ[volume.restrict U] u₁ := ae_mono Measure.restrict_le_self hae
    have h2 : u₁ =ᵐ[volume.restrict U] u :=
      ae_eq_restrict_of_forall_mem hMemu₁.aestronglyMeasurable.restrict
        hMemu.aestronglyMeasurable (fun x hx => hagree hx)
    exact h1.trans h2
  · refine ⟨?_, ?_⟩
    · -- `ContDiffOn ℝ m (H []) U`
      exact si_contDiffOn_of_truncJet (m := m) hder hcont hUo
    · -- `|α| ≤ m` 阶导数在 `U` 的有界片上一致连续（`1/2`-Hölder）
      intro α hα
      rw [si_iterDeriv_eq_of_truncJet (m := m) hder hcont α hα]
      exact holderOn_uniformContinuousOnBddSucc (by norm_num : (0 : ℝ) < 1 / 2)
        ⟨Cg * (wkpENorm 2 (m + 1) Set.univ u₁ hmem2).toReal,
          mul_nonneg hCg ENNReal.toReal_nonneg, fun x _ y _ => hhold α hα x y⟩

end LeanProject.PDE
