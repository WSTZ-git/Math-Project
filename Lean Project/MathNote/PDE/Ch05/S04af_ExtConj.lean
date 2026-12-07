import MathNote.PDE.Ch05.S04w_LinOp
import MathNote.PDE.Ch05.S04aa_PInfExt
import MathNote.PDE.Ch05.S04i_ExtGenK
import MathNote.PDE.Ch05.S04p_Bridge
import MathNote.PDE.Approximation.Approximation

/-!
# §5.4 `theorem:ch05-扩张定理`：单一合取声明

对应 LaTeX：`Chapter-05/section-04.tex` 第 2749–2760 行（陈述），
证明 L2761–2918（`\textbf{Step 1}` 边界拉直覆盖 L2525–2550、
`\textbf{Step 3}` 单位分解、`\textbf{Step 5}` 逐片估计与组装 L2788–2916）。

## 笔记原文（L2749–2760，逐字抄录）

> `\begin{theorem}[扩张定理]\label{theorem:ch05-扩张定理}`
> 设 `k ≥ 1`，`1 ≤ p ≤ ∞`，`U ⊆ ℝⁿ` 是有界开集，`∂U` 为 `C^k`，
> 并取有界开集 `V` 使 `U ⊂⊂ V`。则存在有界线性算子
> `E_k : W^{k,p}(U) → W^{k,p}(ℝⁿ)`，使得对每个 `u ∈ W^{k,p}(U)` 满足
> (i) `E_k u = u` a.e. 于 `U`；
> (ii) `spt E_k u ⊂⊂ V`；
> (iii) `‖E_k u‖_{W^{k,p}(ℝⁿ)} ≤ C‖u‖_{W^{k,p}(U)}`，其中常数 `C` 只依赖于
> `n,k,p,U,V`。

## 为什么需要这一条

本工程此前把该定理拆成两组声明：

* 「存在性 + 范数」组：`extension_exists_norm_all`（`S04aa:593`，`1 ≤ p ≤ ∞` 统一）；
* 「线性算子 + 支撑」组：`extOp_memWkpOn`（`S04w:1203`，`p < ∞`）、
  `extOp_memWkpOn_top`（`S04aa:481`，`p = ∞`）、`extOp_eqOn`（`S04w:1312`）、
  `extOp_tsupport_subset`（`S04aa:130`）、`extOp_add`／`extOp_smul`（`S04w:310,317`）。

两组各说了一半，**没有一条声明把它们合成笔记要求的合取**（§2.5.2 禁止
「一个环境拆成多个后不声明它们的合取关系」）。本文件补上这个合取。

## 与笔记的对应

| 笔记要求 | Lean 合取项 |
|---|---|
| `E_k` 线性 | 第 1 项（加法）、第 2 项（数乘） |
| (i) `E_k u = u` a.e. 于 `U` | `Set.EqOn (E u) u U`（**逐点**，强于 a.e.） |
| (ii) `spt E_k u ⊂⊂ V` | `CompactContainedIn (tsupport (E u)) V` |
| (iii) 范数估计 | `wkpENormLoc p k univ (E u) ≤ ofReal C * wkpENormLoc p k U u` |

假设对应：

| 笔记 | Lean |
|---|---|
| `U` 有界开 | `hUo : IsOpen U`、`hUb : Bornology.IsBounded U` |
| `k ≥ 1` | `hk : 1 ≤ k` |
| `∂U` 为 `C^k` | `hCk : IsCkBoundary U k` |
| `V` 有界开、`U ⊂⊂ V` | `_hVb : Bornology.IsBounded V`、`hVo : IsOpen V`、`hUV : CompactContainedIn U V` |
| `1 ≤ p ≤ ∞` | `hp1 : 1 ≤ p`（`p : ℝ≥0∞`，含 `p = ⊤`） |

量词顺序：笔记「存在 `E_k`，使对每个 `u` …」↔ `∃ E, (线性) ∧ ∃ C, ∀ u, …`
（`C` 与 `u` 无关，**不交换**）。

常数：`C` 只依赖固定数据（`n,k,U`、覆盖与单位分解、截断 `ζ`）与 `V`（通过 `ζ`），
**不含** `u`。

## 编码选择（一处，需要说明）

笔记的 `⊂⊂` 用本工程的 `CompactContainedIn A B := IsCompact (closure A) ∧ closure A ⊆ B`
（`S02_WeakDeriv.lean:62`，其 `definition` 与 LaTeX L10–21 逐字对应）。
`tsupport` 是闭集（`isClosed_tsupport`），故 `closure (tsupport _) = tsupport _`，
两种写法在这个位置等价；Lean 侧仍用 `CompactContainedIn` 保持与笔记 `⊂⊂` 同一编码。

## 证明结构（按笔记 Step）

| Lean 步骤 | 笔记对应 |
|---|---|
| `extOpData_exists` 取固定数据 `D` | Step 1–3（L2525–2757）：拉直覆盖、单位分解、截断 |
| `exists_smoothPartitionOfUnity_compact` 取 `ζ`：`tsupport ζ ⊆ V`、`ζ = 1` 于 `closure U` 的邻域 | 笔记的 `V` 与 `U ⊂⊂ V`（L2749）在算子层的落地 |
| `E u := ζ · D.op u` | 笔记「把 `E_k u` 截断到 `V` 内」的显式公式 |
| `extOp_eqOn` + `ζ = 1` | (i)（笔记 L2900–2916） |
| `tsupport_mul_subset_left` + `tsupport ζ ⊆ V` | (ii) |
| `extOp_memWkpOn`（`p < ∞`）／`extOp_memWkpOn_top`（`p = ∞`）+ 内部片估计 `ext_exists_interior_piece_k`（乘 `ζ`） | (iii)（笔记 L2788–2900 的逐片链） |
-/

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 2000000 in
/-- **`theorem:ch05-扩张定理`**（`section-04.tex` L2749–2760）：单一合取声明。

设 `U` 有界开、`∂U` 为 `C^k`（`k ≥ 1`）、`V` 有界开且 `U ⊂⊂ V`、`1 ≤ p ≤ ∞`。
则存在函数层线性算子 `E`，以及常数 `C > 0`，使对每个 `u ∈ W^{k,p}(U)`：
`E u ∈ W^{k,p}(ℝⁿ)`、`E u = u` 于 `U`、`spt (E u) ⊂⊂ V`、
`‖E u‖_{W^{k,p}(ℝⁿ)} ≤ C‖u‖_{W^{k,p}(U)}`。陈述对照见文件头。 -/
theorem theorem_ch05_extension_conj [NeZero n]
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (_hVb : Bornology.IsBounded V) (hVo : IsOpen V)
    (hUV : CompactContainedIn U V) {k : ℕ} (hk : 1 ≤ k) (hCk : IsCkBoundary U k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    ∃ E : (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ u v, E (u + v) = E u + E v) ∧
      (∀ (a : ℝ) (u), E (a • u) = a • E u) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
          (hu : extMemWkpOnLoc p k U u),
        ∃ hEu : extMemWkpOnLoc p k Set.univ (E u),
          Set.EqOn (E u) u U ∧
          CompactContainedIn (tsupport (E u)) V ∧
          wkpENormLoc p k Set.univ (E u) hEu
            ≤ ENNReal.ofReal C * wkpENormLoc p k U u hu := by
  classical
  -- ── Step 1–3（笔记 L2525–2757）：取固定在 `ExtOpData` 层的数据 `D` ──
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨D, hDU⟩ := extOpData_exists (n := n) hUo hUb (m := m) hCk
  cases hDU
  -- ── 笔记的 `V`（`U ⊂⊂ V`）在算子层的落地：取截断 `ζ`，
  --    `tsupport ζ ⊆ V`、`ζ = 1` 于 `closure U` 的邻域 ──
  have hKc : IsCompact (closure D.U) := hUb.isCompact_closure
  obtain ⟨V', hV'o, hKV', -, ζ, hζcd, hζc, hζs, -, -, hζone⟩ :=
    exists_smoothPartitionOfUnity_compact (n := n) hVo hKc hUV.2
  -- ── 乘 `ζ` 的内部片估计（作用在整体函数 `D.op u` 上，区域取 `ℝⁿ`）──
  obtain ⟨Cζ, hCζ0, hCζ⟩ :=
    ext_exists_interior_piece_k (n := n) (p := p) hp1 (k := m + 1) (U := Set.univ)
      isOpen_univ hζcd hζc (Set.subset_univ (tsupport ζ))
  -- ── (iii) 的算子层界：`p = ∞` 与 `p < ∞` 两支 ──
  have hbound : ∃ Cext : ℝ, 0 < Cext ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc p (m + 1) D.U u),
      ∃ h : MemWkpOn p (m + 1) Set.univ (D.op u),
        wkpENorm p (m + 1) Set.univ (D.op u) h
          ≤ ENNReal.ofReal Cext * wkpENormLoc p (m + 1) D.U u hu := by
    by_cases hp : p = ⊤
    · subst hp
      exact extOp_memWkpOn_top (n := n) D
    · exact extOp_memWkpOn (n := n) (p := p) hp1 hp D hUb
        (isC1Boundary_to_traceIsC1Boundary hUo (hCk.mono hk))
  obtain ⟨Cext, hCext0, hCext⟩ := hbound
  refine ⟨fun u x => ζ x * D.op u x, ?lin_add, ?lin_smul, (Cζ + 1) * Cext,
    by positivity, ?main⟩
  -- ── 线性性（加法）──
  · intro u v
    funext x
    simp only []
    rw [extOp_add]
    simp only [Pi.add_apply]
    ring
  -- ── 线性性（数乘）──
  · intro a u
    funext x
    simp only []
    rw [extOp_smul]
    simp only [Pi.smul_apply]
    ring
  -- ── (i)(ii)(iii) ──
  · intro u hu
    obtain ⟨hD, hDle⟩ := hCext u hu
    obtain ⟨hE, hEle⟩ := hCζ (D.op u) (extMemWkpOnLoc.of_memWkpOn hD)
    refine ⟨extMemWkpOnLoc.of_memWkpOn hE, ?eqOn, ?support, ?norm⟩
    -- (i)（笔记 L2900–2916）：`E u = u` 于 `U`
    · intro x hxU
      change ζ x * D.op u x = u x
      rw [hζone x (hKV' (subset_closure hxU)), one_mul]
      exact extOp_eqOn D u hxU
    -- (ii)：`spt (E u) ⊆ tsupport ζ` 紧、且含于 `V`
    · have hsupp : tsupport (fun x => ζ x * D.op u x) ⊆ tsupport ζ :=
        tsupport_mul_subset_left
      have hcl : closure (tsupport (fun x => ζ x * D.op u x))
          = tsupport (fun x => ζ x * D.op u x) :=
        (isClosed_tsupport (fun x => ζ x * D.op u x)).closure_eq
      refine ⟨?_, ?_⟩
      · rw [hcl]
        exact (hζc.isCompact).of_isClosed_subset
          (isClosed_tsupport (fun x => ζ x * D.op u x)) hsupp
      · rw [hcl]
        exact hsupp.trans hζs
    -- (iii)：`‖E u‖ ≤ C‖u‖`
    · set A : ℝ≥0∞ := wkpENormLoc p (m + 1) D.U u hu with hA
      have hDle' : wkpENormLoc p (m + 1) Set.univ (D.op u)
          (extMemWkpOnLoc.of_memWkpOn hD) ≤ ENNReal.ofReal Cext * A := by
        rw [ext_wkpENormLoc_eq_wkpENorm hp1 isOpen_univ _ hD]
        exact hDle
      have hEle' : wkpENormLoc p (m + 1) Set.univ (fun x => ζ x * D.op u x)
          (extMemWkpOnLoc.of_memWkpOn hE)
          ≤ ENNReal.ofReal Cζ * (ENNReal.ofReal Cext * A) := by
        rw [ext_wkpENormLoc_eq_wkpENorm hp1 isOpen_univ _ hE]
        exact hEle.trans (mul_le_mul' le_rfl hDle')
      refine hEle'.trans ?_
      have hmul : ENNReal.ofReal Cζ * (ENNReal.ofReal Cext * A)
          = ENNReal.ofReal (Cζ * Cext) * A := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCζ0]
      rw [hmul]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      nlinarith [hCζ0, hCext0.le]

end LeanProject.PDE
