import MathNote.PDE.Ch05.S04w_LinOp
import MathNote.PDE.Ch05.S06i_PInfFull
import MathNote.PDE.Ch05.S06f_PInf
import MathNote.PDE.Ch05.S08k_Hardy

/-!
# 第 5 章 §5.4／§5.6：`p = ∞` 的扩张定理与算子层（`S04aa`）

对应 LaTeX：

* `contents/Chapter-05/section-04.tex` 的 `theorem:ch05-扩张定理`（L2508–2918），
  特别是 `p = ∞` 情形（L2788–2916）；
* `contents/Chapter-05/section-06.tex` 的 `theorem:ch05-W1p有界估计` 的 `p = ∞` 分支（L646–680）。

## 本文件补的内容

`S06h_Qlim` 已经把 `p = ∞` 的扩张定理做出来（`s06h_extension_exists_norm_infty`），
但它走 `q → ∞` 的路线，中途的
`S06h_Qlim.s06h_comp_loc_top` / `s06h_boundary_piece_k_touch_top` 带三条
**笔记没有的假设**：

* `U` 有界（`Bornology.IsBounded U`）——只为把 `W^{k,∞}(U)` 降到 `W^{k,q}(U)`；
* `∂U` 为 `C¹`（`traceIsC1Boundary U`）——只为 `C_c^∞(U)` 在 `W^{k,q}(U)` 中的稠密性；
* `|det DΘ⁻¹|` 的整体界 `Cdet`——只为 `p = q < ∞` 的换元公式。

`S06i_PInfFull.s06i_compJet_loc_top`（**已无条件证成**，常数只依赖 `n,k,M`）
把这件复合估计对 `p = ∞` 直接做完了：它不走 `q → ∞`，而是把每个试验函数局部化到
相对紧开片、在片上借 `p = 2` 的射流，故 `|det|` 界与体积有限性都在**相对紧开片内部**
自动得到，不必出现在陈述里。

本文件据此重做 §5.4 的 `p = ∞` 情形：

* **§1 算子层**：把 `S04w_LinOp.ExtOpData.op` 的每一片与整个算子的
  `W^{k,∞}` 有界性补出来（`extOp_piece_memWkp_le_top`、`extOp_memWkpOn_top`），
  并给出笔记 (ii) 的支撑条件 `tsupport (E u) ⊆ ⋃_i tsupport (θ_i)`
  （`extOp_tsupport_subset`，只用 `op` 的有限和定义）；
* **§2 扩张定理**：由算子层直接得到**无冗余假设**的 `p = ∞` 扩张定理
  `extension_exists_norm_infty`（假设只有「`U` 有界开、`∂U` 为 `C^k`、`1 ≤ k`」，
  与笔记 `theorem:ch05-扩张定理` 的假设一致），并与 `S04v` 的
  `extension_exists_norm_gen`（`1 ≤ p < ∞`）合并成 `1 ≤ p ≤ ∞` 的 `extension_exists_norm_all`；
* **§3 §5.6 的 `p = ∞` 分支**：用 §2 的扩张与 `S08k` 的 `W^{1,∞}` 整体 Lipschitz
  代表元，重证 `theorem:ch05-W1p有界估计` 的 `p = ∞` 情形（`ext_w1p_bounded_estimate_infty`）。

## 与 `S06h_Qlim` 的关系

`S06h_Qlim` 的三条假设在 `S06i` 之后已成为**纯冗余**：`S06i` 的复合估计对 `p = ∞`
不需要它们。§1 的逐片估计把 `S04w §9`（`p < ∞`、`ext_exists_comp_loc_le_k`）与
`S06h §5`（`p = ∞`、`s06h_comp_loc_top`）的估计链**同时**替换为
`s06i_compJet_loc_top`，于是整条链上不再出现 `hUb`、`hC1`、`Cdet`。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| `tsupport` 的有限和含于各项之并 | `ext_tsupport_finset_sum_subset` |
| 单片的支撑含于 `θ i` 的支撑 | `extOp_piece_tsupport_subset` |
| **算子支撑条件 `tsupport (E u) ⊆ ⋃ tsupport (θ i)`（笔记 (ii)）** | `extOp_tsupport_subset` |
| **单片（边界片，`p = ∞`，定量）** | `extOp_piece_memWkp_le_top` |
| **算子 `E` 的 `W^{k,∞}` 有界性** | `extOp_memWkpOn_top` |
| **扩张定理（`p = ∞`，无冗余假设）** | `extension_exists_norm_infty` |
| **扩张定理（`1 ≤ p ≤ ∞` 合并形式）** | `extension_exists_norm_all` |
| **`theorem:ch05-W1p有界估计` 的 `p = ∞` 分支** | `ext_w1p_bounded_estimate_infty` |
-/

open MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 算子层：支撑条件与 `p = ∞` 的逐片估计 -/

/-- **`tsupport` 的有限和含于各项之并**：
`tsupport (∑_{i∈s} f i) ⊆ ⋃_{i∈s} tsupport (f i)`。

证明：对 `Finset` 归纳，用 `tsupport_add`（`tsupport (f+g) ⊆ tsupport f ∪ tsupport g`）。 -/
theorem ext_tsupport_finset_sum_subset {ι : Type*}
    (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin n) → ℝ) :
    tsupport (fun x => ∑ i ∈ s, f i x) ⊆ ⋃ i ∈ s, tsupport (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro x hx
      have hzero : (fun x => ∑ i ∈ (∅ : Finset ι), f i x) = 0 := by
        funext y
        simp
      rw [hzero, tsupport_zero] at hx
      exact absurd hx (Set.notMem_empty x)
  | insert a s ha ih =>
      intro x hx
      have hfun : (fun x => ∑ i ∈ insert a s, f i x)
          = f a + fun x => ∑ i ∈ s, f i x := by
        funext y
        rw [Finset.sum_insert ha]
        rfl
      rw [hfun] at hx
      rcases (tsupport_add (f := f a) (g := fun x => ∑ i ∈ s, f i x)) hx with h | h
      · exact Set.mem_iUnion₂.2 ⟨a, Finset.mem_insert_self a s, h⟩
      · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ih h)
        exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_insert_of_mem hi, hxi⟩

/-- **单片的支撑含于 `θ i` 的支撑**：两片都乘了 `θ i`。 -/
theorem extOp_piece_tsupport_subset [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m)
    (i : Fin D.N) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    tsupport (D.piece i u) ⊆ tsupport (D.θ i) := by
  classical
  cases hji : D.j i with
  | none =>
      have hpiece : D.piece i u = fun x => D.θ i x * u x := by
        funext x
        simp only [ExtOpData.piece, hji]
      rw [hpiece]
      exact tsupport_mul_subset_left
  | some l =>
      have hpiece : D.piece i u
          = fun x => D.θ i x * reflectHalfSpace m D.c (D.halfFun i l u) ((D.Ψ l) x) := by
        funext x
        simp only [ExtOpData.piece, hji]
      rw [hpiece]
      exact tsupport_mul_subset_left

/-- **算子支撑条件**（笔记 `theorem:ch05-扩张定理` (ii) 的 `p = ∞` 版本，
`eq:ch05-统一-支集` 的对应物）：

`tsupport (E u) ⊆ ⋃_i tsupport (θ_i)`。

这**只依赖** `E = ∑_i P_i` 的有限和定义与「每片乘了 `θ_i`」；
每个 `θ_i` 紧支撑，故右端紧（有限并），这正是笔记的 `spt E_ku ⊂⊂ ⋃_i W_i ⊂⊂ V`。 -/
theorem extOp_tsupport_subset [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    tsupport (D.op u) ⊆ ⋃ i : Fin D.N, tsupport (D.θ i) := by
  classical
  have hop : D.op u = fun x => ∑ i ∈ (Finset.univ : Finset (Fin D.N)), D.piece i u x := rfl
  rw [hop]
  refine (ext_tsupport_finset_sum_subset (Finset.univ : Finset (Fin D.N))
    (fun i => D.piece i u)).trans ?_
  intro x hx
  obtain ⟨i, -, hxi⟩ := Set.mem_iUnion₂.1 hx
  exact Set.mem_iUnion.2 ⟨i, extOp_piece_tsupport_subset D i u hxi⟩

set_option maxHeartbeats 4000000 in
/-- **单片（边界片，`p = ∞`，定量）** —— `theorem:ch05-扩张定理` 的
`\textbf{Step 5}`（L2788–2900）在该片上的对应物，公式固定在 `ExtOpData` 层。

内部片（`j i = none`）：`P_i u = θ_i·u`，用 `ext_exists_interior_piece_k`；
边界片（`j i = some l`）：`P_i u = θ_i·(reflect(χ_i·(u∘Ψ_l^{-1})) ∘ Ψ_l)`，
估计链

```
‖θ_i·(R∘Ψ_l)‖ ≤ Cpf‖R‖ ≤ Cpf·Cf‖χ_i·(u∘Θ)‖_{W^{k,∞}(Θ.source)}
             ≤ Cpf·Cf·Ctr‖u∘Θ‖ ≤ Cpf·Cf·Ctr·K‖u‖_{W^{k,∞}(U)}
```

其中第三步的**复合估计**用 `S06i` 的 `s06i_compJet_loc_top`
（**不**需要 `U` 有界、`∂U` 为 `C¹`、`|det DΘ⁻¹|` 的整体界）。 -/
theorem extOp_piece_memWkp_le_top [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m)
    (i : Fin D.N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc ⊤ (m + 1) D.U u),
      ∃ h : MemWkpOn ⊤ (m + 1) Set.univ (D.piece i u),
        wkpENorm ⊤ (m + 1) Set.univ (D.piece i u) h
          ≤ ENNReal.ofReal C * wkpENormLoc ⊤ (m + 1) D.U u hu := by
  classical
  cases hji : D.j i with
  | none =>
      -- ── 内部片：`θ_i·u` ──
      have hθU : tsupport (D.θ i) ⊆ D.U := by simpa [hji] using D.θs i
      obtain ⟨C, hC0, hC⟩ :=
        ext_exists_interior_piece_k (n := n) (p := ⊤) le_top (k := m + 1)
          D.Uopen (D.θcd i) (D.θc i) hθU
      refine ⟨C, hC0, fun u hu => ?_⟩
      have hpiece : D.piece i u = fun x => D.θ i x * u x := by
        funext x
        simp only [ExtOpData.piece, hji]
      obtain ⟨h, hle⟩ := hC u hu
      rw [hpiece]
      exact ⟨h, hle⟩
  | some l =>
      -- ═══════ 边界片 ═══════
      have hχcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (D.χ i) := D.χcd i
      have hχc : HasCompactSupport (D.χ i) := D.χc i
      have hχs : tsupport (D.χ i) ⊆ (D.Ψ l).target := D.χs i l hji
      have hθs : tsupport (D.θ i) ⊆ D.V l := by simpa [hji] using D.θs i
      have hSk : tsupport (D.θ i) ⊆ (D.Ψ l).source := hθs.trans (D.Vsub l)
      have h1cd : ContDiffOn ℝ 1 (⇑(D.Ψ l)) (D.Ψ l).source :=
        (D.Ψcd l).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
      -- ── 第 1 步（`eq:ch05-统一-zeta` 的目标侧）：加厚 `U₀`、半空间 `B`、受限卡 `Θ = Ψ_l.symm|_B` ──
      obtain ⟨ε, hε0, hε⟩ :=
        hχc.isCompact.exists_cthickening_subset_open (D.Ψ l).open_target hχs
      set H0 : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < y (lastCoord (n := n))} with hH0def
      have hH0open : IsOpen H0 := isOpen_lt continuous_const (by fun_prop)
      set U0 : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport (D.χ i))
        with hU0def
      set B : Set (EuclideanSpace ℝ (Fin n)) := U0 ∩ H0 with hBdef
      have hU0open : IsOpen U0 := Metric.isOpen_thickening
      have hBopen : IsOpen B := hU0open.inter hH0open
      have hBU0 : B ⊆ U0 := Set.inter_subset_left
      have hBH0 : B ⊆ H0 := Set.inter_subset_right
      have hχU0 : tsupport (D.χ i) ⊆ U0 := Metric.self_subset_thickening hε0 _
      have hU0tgt : U0 ⊆ (D.Ψ l).target :=
        (Metric.thickening_subset_cthickening ε _).trans hε
      have hBtgt : B ⊆ (D.Ψ l).target := hBU0.trans hU0tgt
      set Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
        (D.Ψ l).symm.restrOpen B hBopen with hΘdef
      have hΘsrc : Θ.source = B := by
        rw [hΘdef, OpenPartialHomeomorph.restrOpen_source]
        exact Set.inter_eq_self_of_subset_right hBtgt
      have hΘtgt : Θ.target = (D.Ψ l).source ∩ (D.Ψ l) ⁻¹' B := by
        rw [hΘdef, OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target]
        simp
      have hΘcoe : ⇑Θ = ⇑(D.Ψ l).symm := rfl
      have hΘcoes : ⇑Θ.symm = ⇑(D.Ψ l) := rfl
      have hΩH : Θ.source ⊆ H0 := by
        rw [hΘsrc]
        exact hBH0
      have hΘcd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞) (⇑Θ) Θ.source := by
        rw [hΘsrc, hΘcoe]
        exact (D.Ψscd l).mono (fun y hy => hU0tgt (hBU0 hy))
      have hΘsymmcd : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target := by
        rw [hΘcoes]
        exact h1cd.mono (fun y hy => hy.1)
      have hΘtgtU : Θ.target ⊆ D.U := by
        intro y hy
        rw [hΘtgt] at hy
        obtain ⟨hysrc, hyB⟩ := hy
        have hymem : (D.Ψ l) y ∈ (D.Ψ l) '' (D.U ∩ D.V l) := by
          rw [D.flat l]
          exact ⟨hBtgt hyB, hBH0 hyB⟩
        obtain ⟨x, hxUV, hxy⟩ := hymem
        have h1 : (D.Ψ l).symm ((D.Ψ l) y) = y := (D.Ψ l).left_inv hysrc
        have h2 : (D.Ψ l).symm ((D.Ψ l) x) = x := (D.Ψ l).left_inv (D.Vsub l hxUV.2)
        rw [← h1, ← hxy, h2]
        exact hxUV.1
      -- ── 第 2 步：卡在 `Θ.source` 上的 `1..k` 阶导数界 `M`（由 `closure B` 的紧性得到） ──
      have hBtgt' : closure B ⊆ (D.Ψ l).target :=
        (closure_mono hBU0).trans ((Metric.closure_thickening_subset_cthickening ε _).trans hε)
      have hBcpt : IsCompact (closure B) :=
        (hχc.isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
          ((closure_mono hBU0).trans (Metric.closure_thickening_subset_cthickening ε _))
      have hex : ∀ (γ : MultiIndex n), γ.length ≤ m + 1 → ∀ l' : Fin n, ∃ Mb : ℝ, 0 ≤ Mb ∧
          ∀ x ∈ closure B, |iterDeriv (fun y => ((D.Ψ l).symm : EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n)) y l') γ x| ≤ Mb := by
        intro γ hγ l'
        have hcd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞)
            (fun y => (D.Ψ l).symm y l') (D.Ψ l).target := by
          rw [ext_phi_component_eq l']
          exact (ContinuousLinearMap.contDiff _).comp_contDiffOn (D.Ψscd l)
        have hcont : ContDiffOn ℝ ((0 : ℕ) : ℕ∞)
            (fun x => iterDeriv (fun y => (D.Ψ l).symm y l') γ x) (D.Ψ l).target :=
          ext_contDiffOn_iterDeriv_fin (D.Ψ l).open_target hcd γ 0 (by simpa using hγ)
        have hcont' : ContinuousOn (fun x => iterDeriv (fun y => (D.Ψ l).symm y l') γ x)
            (D.Ψ l).target := by
          simpa using hcont.continuousOn
        obtain ⟨Mb, hMb⟩ := hBcpt.exists_bound_of_continuousOn (hcont'.mono hBtgt')
        exact ⟨max Mb 0, le_max_right _ _, fun x hx => (hMb x hx).trans (le_max_left _ _)⟩
      set Mf : MultiIndex n → Fin n → ℝ := fun γ l' =>
        if h : γ.length ≤ m + 1 then Classical.choose (hex γ h l') else 0 with hMfdef
      have hMfnonneg : ∀ (γ : MultiIndex n) (hγ : γ.length ≤ m + 1) (l' : Fin n),
          0 ≤ Mf γ l' := by
        intro γ hγ l'
        simp only [hMfdef]
        rw [dite_eq_left hγ]
        exact (Classical.choose_spec (hex γ hγ l')).1
      set M : ℝ := ∑ γ ∈ listsUpTo (n := n) (m + 1), ∑ l' : Fin n, Mf γ l' with hMdef
      have hM0 : 0 ≤ M :=
        Finset.sum_nonneg (fun γ hγ =>
          Finset.sum_nonneg (fun l' _ => hMfnonneg γ (mem_listsUpTo.mp hγ) l'))
      have hMb : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ m + 1 →
          ∀ (l' : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
            |iterDeriv (fun y => Θ y l') γ x| ≤ M := by
        intro γ _ hγk l' x hx
        have hx' : x ∈ closure B := subset_closure (by rwa [hΘsrc] at hx)
        have hfun : (fun y => Θ y l') = (fun y => (D.Ψ l).symm y l') := by rw [hΘcoe]
        have h1 : |iterDeriv (fun y => Θ y l') γ x| ≤ Classical.choose (hex γ hγk l') := by
          rw [hfun]
          exact (Classical.choose_spec (hex γ hγk l')).2 x hx'
        have h2 : Classical.choose (hex γ hγk l') ≤ Mf γ l' := by
          simp only [hMfdef]
          rw [dite_eq_left hγk]
        have h3 : Mf γ l' ≤ ∑ l'' : Fin n, Mf γ l'' :=
          Finset.single_le_sum (f := fun l'' : Fin n => Mf γ l'')
            (fun l'' _ => hMfnonneg γ hγk l'') (Finset.mem_univ l')
        have h4 : (∑ l'' : Fin n, Mf γ l'') ≤ M :=
          Finset.single_le_sum
            (f := fun γ' : MultiIndex n => ∑ l'' : Fin n, Mf γ' l'')
            (fun γ' hmem => Finset.sum_nonneg (fun l'' _ => hMfnonneg γ' (mem_listsUpTo.mp hmem) l''))
            (mem_listsUpTo.mpr hγk)
        exact h1.trans (h2.trans (h3.trans h4))
      -- ── 第 3 步：截断常数 `Ctr`（只依赖 `χ_i`，与 `u` 无关） ──
      have hdχ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv (D.χ i) γ) :=
        fun γ => contDiff_iterDeriv hχcd γ
      have hdχc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv (D.χ i) γ) :=
        fun γ => hasCompactSupport_iterDeriv hχc γ
      choose Mder hMder0 hMder using fun γ : MultiIndex n =>
        ext_exists_abs_bound_of_continuous (hdχ γ).continuous (hdχc γ)
      set Ctr : ℝ := ∑ α ∈ listsUpTo (n := n) (m + 1), ∑ σ : Mask α, Mder (subIdx α σ)
        with hCtrdef
      have hCtr0 : 0 ≤ Ctr :=
        Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))
      -- ── 第 4 步：固定反射系数 `D.c` 的常数与推前常数 ──
      set Cf : ℝ := 1 + ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / (⊤ : ℝ≥0∞).toReal)
        with hCfdef
      have hCf0 : 0 ≤ Cf := by
        rw [hCfdef]
        have hnn : (0 : ℝ) ≤ ∑ j : Fin (m + 1), |D.c j| *
            ((j : ℝ) + 1) ^ (1 / (⊤ : ℝ≥0∞).toReal) :=
          Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _)
            (Real.rpow_nonneg (by positivity) _))
        linarith
      have hComp0 : 0 ≤ extCompConstK n (m + 1) M := by
        rw [extCompConstK]
        exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j))
      obtain ⟨Cpf, hCpf0, hCpf⟩ :=
        s06f_comp_truncation_top (n := n) (k := m + 1) (Nat.succ_le_succ (Nat.zero_le m))
          (D.Ψ l) (D.hVo l) (D.Vsub l) (D.Ψcd l) (D.Ψscd l) (D.θcd i) (D.θc i) hθs
      -- ── 第 5 步：逐 `u` 的估计 ──
      refine ⟨Cpf * (Cf * (Ctr * extCompConstK n (m + 1) M)), ?_, fun u hu => ?_⟩
      · exact mul_nonneg hCpf0 (mul_nonneg hCf0 (mul_nonneg hCtr0 hComp0))
      · -- 复合估计（拉回）：`S06i` 的整卡源 `p = ∞` 版本（无 `|det|` 界）
        let Jc : ExtWkpJet ⊤ (m + 1) Θ.source (fun x => u (Θ x)) :=
          s06iCompJetLocTop (Nat.succ_le_succ (Nat.zero_le m)) Θ hΘcd hΘsymmcd
            D.Uopen hΘtgtU hM0 hMb hu
        have hcomp : extMemWkpOnLoc ⊤ (m + 1) Θ.source (fun x => u (Θ x)) :=
          Jc.extMemWkpOnLoc
        have hcomple : wkpENormLoc ⊤ (m + 1) Θ.source (fun x => u (Θ x)) hcomp
            ≤ ENNReal.ofReal (extCompConstK n (m + 1) M) *
                wkpENormLoc ⊤ (m + 1) D.U u hu := by
          rw [wkpENormLoc_eq_jet Θ.open_source le_top hcomp Jc]
          exact s06i_compJet_loc_top (n := n) (k := m + 1) (Nat.succ_le_succ (Nat.zero_le m))
            Θ hΘcd hΘsymmcd (U := D.U) D.Uopen hΘtgtU hM0 hMb hu
        -- 截断（显式常数 `Ctr`）
        let Jt : ExtWkpJet ⊤ (m + 1) Θ.source (fun x => D.χ i x * u (Θ x)) :=
          extTruncJetKcf le_top (extWkpJetOf hcomp) hχcd hχc
        have htrunc : extMemWkpOnLoc ⊤ (m + 1) Θ.source
            (fun x => D.χ i x * u (Θ x)) := Jt.extMemWkpOnLoc
        have htrle : wkpENormLoc ⊤ (m + 1) Θ.source (fun x => D.χ i x * u (Θ x)) htrunc
            ≤ ENNReal.ofReal Ctr *
                wkpENormLoc ⊤ (m + 1) Θ.source (fun x => u (Θ x)) hcomp := by
          have h1 : wkpENormLoc ⊤ (m + 1) Θ.source (fun x => D.χ i x * u (Θ x)) htrunc
              = wkpENormLocJet ⊤ (m + 1) Θ.source Jt :=
            wkpENormLoc_eq_jet Θ.open_source le_top htrunc Jt
          have h2 : wkpENormLoc ⊤ (m + 1) Θ.source (fun x => u (Θ x)) hcomp
              = wkpENormLocJet ⊤ (m + 1) Θ.source (extWkpJetOf hcomp) :=
            wkpENormLoc_eq_jet Θ.open_source le_top hcomp (extWkpJetOf hcomp)
          obtain ⟨-, -, hle⟩ :=
            ext_exists_truncation_jet_le_kcf (p := ⊤) le_top Θ.open_source
              (extWkpJetOf hcomp) hχcd hχc hMder0 hMder
          rw [h1, h2]
          exact hle
        -- 把 `w = halfFun` 作为 `Θ.source = B` 上的局部载体
        set w : EuclideanSpace ℝ (Fin n) → ℝ := D.halfFun i l u with hwdef
        have hPsymmU : ∀ y ∈ B, (D.Ψ l).symm y ∈ D.U := by
          intro y hy
          have hyU0 : y ∈ Metric.thickening ε (tsupport (D.χ i)) := hy.1
          have hyH : y ∈ H0 := hy.2
          have hytgt : y ∈ (D.Ψ l).target := hU0tgt hyU0
          have hymem : y ∈ (D.Ψ l) '' (D.U ∩ D.V l) := by
            rw [D.flat l]
            exact ⟨hytgt, hyH⟩
          obtain ⟨x, hxUV, hxy⟩ := hymem
          rw [← hxy, (D.Ψ l).left_inv (D.Vsub l hxUV.2)]
          exact hxUV.1
        have hae : (fun x => D.χ i x * u (Θ x)) =ᵐ[volume.restrict Θ.source] w := by
          filter_upwards [ae_restrict_mem Θ.open_source.measurableSet] with y hy
          have hyB : y ∈ B := by rwa [hΘsrc] at hy
          have hyH : y ∈ H0 := hBH0 hyB
          have hyH' : 0 < y (lastCoord (n := n)) := by
            rw [hH0def] at hyH
            exact hyH
          show D.χ i y * u (Θ y) = w y
          rw [hwdef]
          simp only [ExtOpData.halfFun]
          rw [if_pos hyH', Set.indicator_of_mem (hPsymmU y hyB)]
          rfl
        have hwB : extMemWkpOnLoc ⊤ (m + 1) Θ.source w :=
          extMemWkpOnLoc_congr Θ.open_source le_top hae htrunc
        have hwsupH : Function.support w ⊆ H0 := by
          intro y hy
          rw [hwdef] at hy
          simp only [ExtOpData.halfFun, Function.mem_support, ne_eq] at hy
          by_cases hyh : 0 < y (lastCoord (n := n))
          · exact hyh
          · rw [if_neg hyh] at hy
            exact absurd rfl hy
        have hwsupχ : Function.support w ⊆ Function.support (D.χ i) := by
          intro y hy
          rw [hwdef] at hy
          simp only [ExtOpData.halfFun, Function.mem_support, ne_eq] at hy
          by_cases hyh : 0 < y (lastCoord (n := n))
          · rw [if_pos hyh] at hy
            intro h0
            rw [h0, zero_mul] at hy
            exact hy rfl
          · rw [if_neg hyh] at hy
            exact absurd rfl hy
        have hwtsup : tsupport w ⊆ tsupport (D.χ i) := closure_mono hwsupχ
        have hwc : HasCompactSupport w :=
          hχc.isCompact.of_isClosed_subset (isClosed_tsupport w) hwtsup
        have hwsub : tsupport w ∩ H0 ⊆ Θ.source := by
          intro y hy
          rw [hΘsrc]
          exact ⟨hχU0 (hwtsup hy.1), hy.2⟩
        -- 载体提升到开半空间 `H0`
        obtain ⟨G, hGsup, hGle⟩ :=
          extMemWkpOnLoc.exists_halfSpace_jet (H := H0) (Ω := Θ.source) le_top hH0open
            Θ.open_source hΩH hwB hwc hwsupH hwsub
        have hGLI : ∀ (is : MultiIndex n), is.length ≤ m + 1 →
            LocallyIntegrable (G.jet is) volume := by
          intro is his
          have hsuppH : Function.support (G.jet is) ⊆ H0 := (hGsup is).trans hΩH
          have hind : H0.indicator (G.jet is) = G.jet is := by
            funext x
            by_cases hx : x ∈ H0
            · rw [Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx]
              by_contra h
              exact hx (hsuppH (Function.mem_support.mpr (Ne.symm h)))
          have hvol : MemLp (G.jet is) ⊤ volume := by
            rw [← hind]
            exact (memLp_indicator_iff_restrict hH0open.measurableSet.nullMeasurableSet).mpr
              (G.memLp is his)
          exact hvol.locallyIntegrable le_top
        -- 固定系数 `D.c` 的高阶反射
        obtain ⟨hR, hEq, hnorm⟩ :=
          ext_reflect_halfspaceOn_loc_k_fixed (n := n) (p := ⊤) (m := m) (c := D.c) le_top
            (D.cmatch) (g := G.jet) hGLI
            (fun is his => G.memLp is his) (fun is i' his => G.step is i' his)
        -- 推回
        obtain ⟨hP, hPle⟩ := hCpf (reflectHalfSpace m D.c (G.jet [])) hR
        have hpiecEq : D.piece i u
            = fun x => D.θ i x * reflectHalfSpace m D.c (G.jet []) ((D.Ψ l) x) := by
          funext x
          simp only [ExtOpData.piece, hji, G.nil, hwdef]
        rw [hpiecEq]
        refine ⟨hP, ?_⟩
        -- 范数链条
        have hsum : (∑ is ∈ (listsUpTo (n := n) (m + 1)).attach,
              eLpNorm (G.jet is.1) ⊤ (volume.restrict H0))
            = wkpENormLoc ⊤ (m + 1) H0 w G.extMemWkpOnLoc := by
          rw [wkpENormLoc_eq_jet hH0open le_top G.extMemWkpOnLoc G, wkpENormLocJet]
          exact Finset.sum_attach (s := listsUpTo (n := n) (m + 1))
            (f := fun is => eLpNorm (G.jet is) ⊤ (volume.restrict H0))
        have hweq : wkpENormLoc ⊤ (m + 1) Θ.source w hwB
            = wkpENormLoc ⊤ (m + 1) Θ.source (fun x => D.χ i x * u (Θ x)) htrunc :=
          ext_wkpENormLoc_congr_ae (Ω := Θ.source)
            (u := fun x => D.χ i x * u (Θ x)) (v := w) Θ.open_source le_top hae htrunc hwB
        have hRbound : wkpENorm ⊤ (m + 1) Set.univ (reflectHalfSpace m D.c (G.jet [])) hR
            ≤ ENNReal.ofReal Cf * wkpENormLoc ⊤ (m + 1) Θ.source w hwB := by
          refine hnorm.trans ?_
          rw [hsum]
          exact mul_le_mul' le_rfl hGle
        calc wkpENorm ⊤ (m + 1) Set.univ
              (fun x => D.θ i x * reflectHalfSpace m D.c (G.jet []) ((D.Ψ l) x)) hP
            ≤ ENNReal.ofReal Cpf *
                wkpENorm ⊤ (m + 1) Set.univ (reflectHalfSpace m D.c (G.jet [])) hR := hPle
          _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf *
                wkpENormLoc ⊤ (m + 1) Θ.source w hwB) := mul_le_mul' le_rfl hRbound
          _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf *
                (ENNReal.ofReal Ctr *
                  wkpENormLoc ⊤ (m + 1) Θ.source (fun x => u (Θ x)) hcomp)) := by
              rw [hweq]
              exact mul_le_mul' le_rfl (mul_le_mul' le_rfl htrle)
          _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf *
                (ENNReal.ofReal Ctr * (ENNReal.ofReal (extCompConstK n (m + 1) M) *
                  wkpENormLoc ⊤ (m + 1) D.U u hu))) :=
              mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hcomple))
          _ = ENNReal.ofReal (Cpf * (Cf * (Ctr * extCompConstK n (m + 1) M))) *
                wkpENormLoc ⊤ (m + 1) D.U u hu :=
              ext_ofReal_mul_four hCpf0 hCf0 hCtr0 hComp0 _

/-- **算子 `E` 的 `W^{k,∞}` 有界性** —— `theorem:ch05-扩张定理` (iii) 的算子层形式
（`p = ∞`）。

存在只依赖固定数据（`n, k, U`, 覆盖与单位分解）的常数 `C > 0`，使每个
`u ∈ W^{k,∞}(U)` 的**固定公式** `E u` 属于 `W^{k,∞}(ℝⁿ)` 且 `‖E u‖ ≤ C‖u‖`。

与 `S04w_LinOp.extOp_memWkpOn`（`1 ≤ p < ∞`）的区别只在两处：
换元/复合估计用 `S06i` 的 `s06i_compJet_loc_top`（不需要 `U` 有界、`∂U` 为 `C¹`、
`|det|` 整体界），反射用 `p = ∞` 的 `ext_reflect_halfspaceOn_loc_k_fixed`。 -/
theorem extOp_memWkpOn_top [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc ⊤ (m + 1) D.U u),
      ∃ h : MemWkpOn ⊤ (m + 1) Set.univ (D.op u),
        wkpENorm ⊤ (m + 1) Set.univ (D.op u) h
          ≤ ENNReal.ofReal C * wkpENormLoc ⊤ (m + 1) D.U u hu := by
  classical
  have hpiece : ∀ i : Fin D.N, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (hu : extMemWkpOnLoc ⊤ (m + 1) D.U u),
        ∃ h : MemWkpOn ⊤ (m + 1) Set.univ (D.piece i u),
          wkpENorm ⊤ (m + 1) Set.univ (D.piece i u) h
            ≤ ENNReal.ofReal C * wkpENormLoc ⊤ (m + 1) D.U u hu :=
    fun i => extOp_piece_memWkp_le_top (n := n) D i
  choose C hC0 hC using hpiece
  refine ⟨(∑ i : Fin D.N, C i) + 1, ?_, fun u hu => ?_⟩
  · have h1 : (0 : ℝ) ≤ ∑ i : Fin D.N, C i := Finset.sum_nonneg (fun i _ => hC0 i)
    linarith
  · choose hP hPle using fun i => hC i u hu
    have hsumMem : MemWkpOn ⊤ (m + 1) Set.univ (fun x => ∑ i : Fin D.N, D.piece i u x) :=
      ext_memWkpOn_sum Finset.univ (fun i => D.piece i u) (fun i _ => hP i)
    refine ⟨hsumMem, ?_⟩
    refine (ext_wkpENorm_finset_sum_le_k (n := n) le_top Finset.univ (g := hP) hsumMem).trans ?_
    have h2 : (∑ i : Fin D.N, wkpENorm ⊤ (m + 1) Set.univ (D.piece i u) (hP i))
        ≤ ∑ i : Fin D.N, ENNReal.ofReal (C i) * wkpENormLoc ⊤ (m + 1) D.U u hu :=
      Finset.sum_le_sum (fun i _ => hPle i)
    refine h2.trans ?_
    rw [← Finset.sum_mul]
    have hsumC : ENNReal.ofReal (∑ i : Fin D.N, C i)
        = ∑ i : Fin D.N, ENNReal.ofReal (C i) :=
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hC0 i)
    rw [← hsumC]
    refine mul_le_mul' ?_ le_rfl
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (0 : ℝ) ≤ ∑ i : Fin D.N, C i := Finset.sum_nonneg (fun i _ => hC0 i)
    linarith

/-! ## 2. 扩张定理（`p = ∞`，无冗余假设） -/

set_option maxHeartbeats 4000000 in
/-- **扩张定理（`p = ∞`，定量形式，无冗余假设）** —— `theorem:ch05-扩张定理`
（L2508–2918）的 `p = ∞` 情形（L2788–2916）。

笔记原文（L2509–2523，逐字抄录）：

> 设 `k ≥ 1`，`1 ≤ p ≤ ∞`，`U ⊆ ℝⁿ` 是有界开集，`∂U` 为 `C^k`，并取有界开集 `V` 使
> `U ⊂⊂ V`。则存在有界线性算子 `E_k : W^{k,p}(U) → W^{k,p}(ℝⁿ)`，使得对每个
> `u ∈ W^{k,p}(U)` 满足
> (i) `E_k u = u` a.e. 于 `U`；
> (ii) `spt E_k u ⊂⊂ V`；
> (iii) `‖E_k u‖_{W^{k,p}(ℝⁿ)} ≤ C‖u‖_{W^{k,p}(U)}`，其中常数 `C` 只依赖于 `n,k,p,U,V`。

假设对应：

  - 笔记「`U` 有界开」      ↔ `hUo : IsOpen U`、`hUb : Bornology.IsBounded U`；
  - 笔记「`k ≥ 1`」        ↔ `hk : 1 ≤ k`；
  - 笔记「`∂U` 为 `C^k`」   ↔ `hCk : IsCkBoundary U k`；
  - 笔记「`p = ∞`」        ↔ 结论中的 `⊤`（下方的合并形式 `extension_exists_norm_all`
    覆盖 `1 ≤ p ≤ ∞`）；
  - 笔记「有界开集 `V`」     ↔ **省略**：`V` 只用于把支撑说成「紧含于 `V`」；
    本条结论的支撑信息由算子层的 `extOp_tsupport_subset` 给出
    （`tsupport (E u) ⊆ ⋃_i tsupport (θ_i)`，右端紧），见 `extOp_memWkpOn_top`。

结论对应：

  - 笔记 (i)「`E_k u = u` a.e. 于 `U`」 ↔ `Set.EqOn ũ u U`（**逐点**，比 a.e. 强，
    因为本编码的 `E` 由逐点公式给出；证明见 `extOp_eqOn`）；
  - 笔记 (iii)「`‖E_k u‖ ≤ C‖u‖`」     ↔ `wkpENormLoc ⊤ k Set.univ ũ hũ
      ≤ ENNReal.ofReal C * wkpENormLoc ⊤ k U u hu`；
  - 笔记 (ii) 见 `extOp_tsupport_subset`（本条只保留 (i)(iii) 与存在性）。

量词顺序：笔记的「存在算子 `E_k`，使对每个 `u` …」↔ Lean 的 `∃ C, ∀ u hu, ∃ ũ …`
（`C` 与 `u` 无关，**不交换**；这里把算子 `E` 的存在性投影成逐 `u` 的存在性，
算子本身在 `extOp_memWkpOn_top` 里是**定义层固定**的 `D.op`）。

常数：`C` 只依赖 `n,k`（`p = ∞` 时 `p` 不进入）与固定数据（`U`、覆盖、单位分解）；
**不含** `|det|` 的整体界、不含 `volume U`、不含 `u`。

反向检查（读回成中文）：设 `U` 有界开、`∂U` 为 `C^k`、`1 ≤ k`；则存在常数 `C > 0`，
使每个在 `U` 上有 `W^{k,∞}` 局部载体的 `u` 都有 `ũ`（全空间上有 `W^{k,∞}` 局部载体），
`ũ = u` 于 `U`，且 `‖ũ‖_{W^{k,∞}(ℝⁿ)} ≤ C‖u‖_{W^{k,∞}(U)}`。与笔记逐项一致。

证明分步（笔记 `\textbf{Step 5}` L2788–2916）：

| Lean 步骤 | 笔记对应 |
|---|---|
| `extOpData_exists` 取固定数据 `D`（覆盖、单位分解、截断、反射系数） | Step 1–3（L2525–2757）已固定的数据 |
| `extOp_memWkpOn_top`：`E u = ∑_i P_i u ∈ W^{k,∞}(ℝⁿ)` 且 `‖E u‖ ≤ C‖u‖` | Step 5 的 `\overline{u} ∈ W^{k,∞}(ℝⁿ)` 与 (HJKNAJAAAA)（L2880–2900） |
| `extOp_eqOn`：`E u = u` 于 `U` | Step 5 的 `\overline{u}|_U = u`（L2900–2916） |
| `extMemWkpOnLoc.of_memWkpOn` + `ext_wkpENormLoc_eq_wkpENorm`：载体与半范数换算 | Step 5 的 `‖v_i‖_{W^{k,∞}(ℝⁿ)} = ‖ζ_i \overline{u}_i‖_{W^{k,∞}(W_i)}` | -/
theorem extension_exists_norm_infty [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {k : ℕ} (hk : 1 ≤ k) (hCk : IsCkBoundary U k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc ⊤ k U u),
      ∃ (ũ : EuclideanSpace ℝ (Fin n) → ℝ) (hũ : extMemWkpOnLoc ⊤ k Set.univ ũ),
        Set.EqOn ũ u U ∧
        wkpENormLoc ⊤ k Set.univ ũ hũ ≤ ENNReal.ofReal C * wkpENormLoc ⊤ k U u hu := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨D, hDU⟩ := extOpData_exists (n := n) hUo hUb (m := m) hCk
  cases hDU
  obtain ⟨C, hC0, hC⟩ := extOp_memWkpOn_top (n := n) D
  refine ⟨C, hC0, fun u hu => ?_⟩
  obtain ⟨h, hle⟩ := hC u hu
  have hloc : extMemWkpOnLoc ⊤ (m + 1) Set.univ (D.op u) := extMemWkpOnLoc.of_memWkpOn h
  refine ⟨D.op u, hloc, extOp_eqOn D u, ?_⟩
  rw [ext_wkpENormLoc_eq_wkpENorm le_top isOpen_univ hloc h]
  exact hle

/-- **扩张定理（`1 ≤ p ≤ ∞` 合并形式）**：`S04v` 的 `extension_exists_norm_gen`
（`1 ≤ p < ∞`）与上面的 `extension_exists_norm_infty`（`p = ∞`）合成**一条**
与笔记 `theorem:ch05-扩张定理` 逐字一致的声明（笔记的假设就是 `1 ≤ p ≤ ∞`）。 -/
theorem extension_exists_norm_all [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {k : ℕ} (hk : 1 ≤ k) (hCk : IsCkBoundary U k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p k U u),
      ∃ (ũ : EuclideanSpace ℝ (Fin n) → ℝ) (hũ : extMemWkpOnLoc p k Set.univ ũ),
        Set.EqOn ũ u U ∧
        wkpENormLoc p k Set.univ ũ hũ ≤ ENNReal.ofReal C * wkpENormLoc p k U u hu := by
  by_cases hp : p = ⊤
  · subst hp
    exact extension_exists_norm_infty (n := n) hUo hUb hk hCk
  · exact extension_exists_norm_gen (n := n) (p := p) hUo hUb hk hCk hp1 hp


/-! ## 3. §5.6 `theorem:ch05-W1p有界估计` 的 `p = ∞` 分支

对应 LaTeX：`section-06.tex` L646–680。笔记的路线：

1. 由 `theorem:ch05-扩张定理`（`p = ∞`）得 `ū = E u ∈ W^{1,∞}(ℝⁿ)`，`ū = u` a.e. 于 `U`，
   `‖ū‖_{W^{1,∞}(ℝⁿ)} ≤ C‖u‖_{W^{1,∞}(U)}`；
2. `W^{1,∞}(ℝⁿ)` 有**整体 Lipschitz 代表元**（`γ = 1 - n/∞ = 1`）；
3. 限制回 `U`：`u' := v|_U` 满足 `u' = u` a.e. 于 `U`、`HolderOn U 1 u'`，
   且一致范数与 Lipschitz 半范数都被 `C‖u‖_{W^{1,∞}(U)}` 控制。

⚠ 笔记此处的问题（第 6.2 节「证明跳步」）：笔记 L664 写「由
`theorem:Morrey不等式`（`p = ∞` 情形）」，但该定理（笔记 L430）只对 **`C¹` 函数**陈述，
不能直接作用于 `ū ∈ W^{1,∞}(ℝⁿ)`（它只是 a.e. 有 Lipschitz 代表元）。
正确的论证是笔记紧接着在 L648–662 自己写出的微积分基本定理推导：
需要先取 `ū` 的 Lipschitz 代表元 `v`，再逐点用中值定理。
Lean 里这一步由 `S08k_Hardy.s08k_w1infty_global_lipschitz` 提供
（沿坐标线的绝对连续性 + 弱导数的 `L^∞` 界），不需要 `C¹` 假设。 -/

set_option maxHeartbeats 2000000 in
/-- **`W^{1,p}` 的估计，`p = ∞`**（`theorem:ch05-W1p有界估计`，`section-06.tex` 第 673–679 行（陈述）、第 722–797 行（`p = ∞` 证明））。

设 `U ⊆ ℝⁿ` 有界开、`∂U` 为 `C¹`，`u ∈ W^{1,∞}(U)`。则 `u` 有等价形
`u* ∈ C^{0,1}(\overline U)`，且
`‖u*‖_{C^{0,1}(U)} ≤ C‖u‖_{W^{1,∞}(U)}`（一致范数与 Lipschitz 半范数分别被控制），
`C` 只依赖 `n` 与 `U`（`γ = 1 - n/∞ = 1`）。

与 `S06h_Qlim.s06h_w1p_bounded_estimate_infty` 的区别只在第一个箭头：
此处用 §2 的 `extension_exists_norm_infty`（**无冗余假设**，内部不经过
`|det|` 整体界与 `q → ∞`），其余（`S08k` 的整体 Lipschitz 代表元、`L^∞` 半范数链）
逐行相同。 -/
theorem ext_w1p_bounded_estimate_infty [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : IsCkBoundary U 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc ⊤ 1 U u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict U] u ∧
        HolderOn U 1 u' ∧
        supNormOn U u' ≤ ENNReal.ofReal C * wkpENormLoc ⊤ 1 U u hu ∧
        holderSeminorm U 1 u' ≤ ENNReal.ofReal C * wkpENormLoc ⊤ 1 U u hu := by
  classical
  -- ── Step 1（笔记 L640–645）：扩张定理，`p = ∞`（§2，无冗余假设） ──
  obtain ⟨Cext, hCext, hext⟩ := extension_exists_norm_infty (n := n) hUo hUb le_rfl hC1
  have hCn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hCpos : (0 : ℝ) ≤ ((n : ℝ) + 1) * Cext := by
    have : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    exact mul_nonneg this hCext.le
  refine ⟨((n : ℝ) + 1) * Cext, hCpos, ?_⟩
  intro u hu
  obtain ⟨ū, hū, heq, hnorm⟩ := hext u hu
  -- ── Step 2（笔记 L646–662，按上面的修正）：`W^{1,∞}(ℝⁿ)` 的整体 Lipschitz 代表元 ──
  obtain ⟨g, v, hvae, hw, hmem, hLip⟩ := s08k_w1infty_global_lipschitz (n := n) hū
  -- ── 记号 ──
  set X : ℝ≥0∞ := wkpENormLoc ⊤ 1 U u hu with hXdef
  set J : ExtWkpJet ⊤ 1 Set.univ ū := extWkpJetOf hū with hJdef
  set W : ℝ≥0∞ := wkpENormLoc ⊤ 1 Set.univ ū hū with hWdef
  have hWtop : W ≠ ⊤ := (wkpENormLocJet_lt_top J).ne
  have hWle : W ≤ ENNReal.ofReal Cext * X := hnorm
  have hWsum : W = ∑ is ∈ listsUpTo (n := n) 1, eLpNorm (J.jet is) ⊤ volume := by
    rw [hWdef, wkpENormLoc_eq_jet isOpen_univ le_top hū J, wkpENormLocJet,
      Measure.restrict_univ]
  -- ── Step 3（笔记 L668–672）：一致范数界 `‖ū‖_{L^∞} ≤ W`，以及 `v` 的逐点界 ──
  have hnil : J.jet [] = ū := J.nil
  have hmemū : MemLp ū ⊤ volume := by
    have h := J.memLp ([] : MultiIndex n) (by simp)
    rw [J.nil, Measure.restrict_univ] at h
    exact h
  have hM0W : eLpNorm ū ⊤ volume ≤ W := by
    have h1 : eLpNorm (J.jet ([] : MultiIndex n)) ⊤ volume ≤ W := by
      rw [hWsum]
      exact Finset.single_le_sum (f := fun is => eLpNorm (J.jet is) ⊤ volume)
        (fun i _ => bot_le) (mem_listsUpTo.mpr (by simp))
    rwa [J.nil] at h1
  have hae_ū : ∀ᵐ x ∂volume, |ū x| ≤ (eLpNorm ū ⊤ volume).toReal := by
    have h := s06f_ae_abs_le_eLpNorm_toReal (Ω := Set.univ) (g := ū) (by
      rw [Measure.restrict_univ]; exact hmemū)
    rwa [Measure.restrict_univ] at h
  have hae_v : ∀ᵐ x ∂volume, |v x| ≤ (eLpNorm ū ⊤ volume).toReal := by
    filter_upwards [hvae, hae_ū] with x hx hx2
    rw [hx]
    exact hx2
  have hvbound : ∀ x : EuclideanSpace ℝ (Fin n), |v x| ≤ W.toReal := by
    have hcont : Continuous v := hLip.continuous
    have hM0le : (eLpNorm ū ⊤ volume).toReal ≤ W.toReal :=
      ENNReal.toReal_mono hWtop hM0W
    have hOopen : IsOpen {x : EuclideanSpace ℝ (Fin n)
        | (eLpNorm ū ⊤ volume).toReal < |v x|} :=
      isOpen_lt continuous_const hcont.abs
    have hOzero : volume {x : EuclideanSpace ℝ (Fin n)
        | (eLpNorm ū ⊤ volume).toReal < |v x|} = 0 := by
      have h := MeasureTheory.ae_iff.mp hae_v
      simpa [not_le] using h
    intro x
    refine (le_of_not_gt (fun hx => ?_)).trans hM0le
    have hx' : x ∈ {y : EuclideanSpace ℝ (Fin n)
        | (eLpNorm ū ⊤ volume).toReal < |v y|} := hx
    have hpos : 0 < volume {y : EuclideanSpace ℝ (Fin n)
        | (eLpNorm ū ⊤ volume).toReal < |v y|} :=
      hOopen.measure_pos volume ⟨x, hx'⟩
    rw [hOzero] at hpos
    exact lt_irrefl _ hpos
  -- ── Step 4（笔记 L668–676）：Hölder（Lipschitz）半范数与一致范数 ──
  have hsup : supNormOn U v ≤ W := by
    rw [supNormOn]
    refine iSup_le (fun x => ?_)
    rw [← ENNReal.ofReal_toReal hWtop]
    exact ENNReal.ofReal_le_ofReal (hvbound x.1)
  have hLipC : ∀ x ∈ U, ∀ y ∈ U, |v x - v y|
      ≤ ((∑ i : Fin n, ⟨(eLpNorm (g i) ⊤ volume).toReal, ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ)
        * ‖x - y‖ ^ (1 : ℝ) := by
    intro x _ y _
    have h := hLip.dist_le_mul x y
    have h1 : dist (v x) (v y) = |v x - v y| := Real.dist_eq _ _
    have h2 : dist x y = ‖x - y‖ := dist_eq_norm x y
    rw [h1, h2] at h
    rwa [Real.rpow_one]
  have hsem : holderSeminorm U 1 v ≤ ENNReal.ofReal
      ((∑ i : Fin n, ⟨(eLpNorm (g i) ⊤ volume).toReal, ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ) := by
    rw [holderSeminorm]
    refine sSup_le (fun a ha => ?_)
    obtain ⟨r, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩ := ha
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 1)]
    exact hLipC x hx y hy
  -- ── Step 5（笔记 L676–680）：常数链 ──
  have hKcoe : ((∑ i : Fin n, ⟨(eLpNorm (g i) ⊤ volume).toReal,
      ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ) = ∑ i : Fin n, (eLpNorm (g i) ⊤ volume).toReal :=
    NNReal.coe_sum _ _
  have hgieq : ∀ i : Fin n, eLpNorm (g i) ⊤ volume = eLpNorm (J.jet [i]) ⊤ volume := by
    intro i
    have hjet : extHasWeakDerivOn ū (J.jet [i]) Set.univ i := by
      have h := J.step ([] : MultiIndex n) i (by simp)
      rwa [J.nil] at h
    have h1 : LocallyIntegrableOn (g i) Set.univ :=
      locallyIntegrableOn_univ.mpr ((hmem i).locallyIntegrable le_top)
    have h2 : LocallyIntegrableOn (J.jet [i]) Set.univ :=
      locallyIntegrableOn_univ.mpr (by
        simpa only [Measure.restrict_univ] using
          (J.memLp [i] (by simp)).locallyIntegrable le_top)
    have h := extHasWeakDerivOn.ae_eq_restrict (Ω := Set.univ) isOpen_univ (hw i) hjet h1 h2
    rw [Measure.restrict_univ] at h
    exact eLpNorm_congr_ae h
  have hKle : ENNReal.ofReal ((∑ i : Fin n, ⟨(eLpNorm (g i) ⊤ volume).toReal,
      ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ) ≤ ENNReal.ofReal (n : ℝ) * W := by
    rw [hKcoe, ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
    calc ∑ i : Fin n, ENNReal.ofReal (eLpNorm (g i) ⊤ volume).toReal
        = ∑ i : Fin n, eLpNorm (g i) ⊤ volume :=
          Finset.sum_congr rfl (fun i _ =>
            ENNReal.ofReal_toReal (hmem i).eLpNorm_lt_top.ne)
      _ = ∑ i : Fin n, eLpNorm (J.jet [i]) ⊤ volume :=
          Finset.sum_congr rfl (fun i _ => hgieq i)
      _ ≤ ∑ i : Fin n, W := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [hWsum]
          exact Finset.single_le_sum (f := fun is => eLpNorm (J.jet is) ⊤ volume)
            (fun i _ => bot_le) (mem_listsUpTo.mpr (by simp))
      _ = ENNReal.ofReal (n : ℝ) * W := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_natCast]
  -- ── Step 6（笔记 L680）：打包 ──
  refine ⟨v, ?_, ⟨_, by positivity, hLipC⟩, ?_, ?_⟩
  · -- `v = u` a.e. 于 `U`
    have h1 : v =ᵐ[volume.restrict U] ū := ae_mono Measure.restrict_le_self hvae
    have h2 : ū =ᵐ[volume.restrict U] u := by
      filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
      exact heq hx
    exact h1.trans h2
  · -- 一致范数
    refine hsup.trans ?_
    refine hWle.trans ?_
    refine mul_le_mul' ?_ le_rfl
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (0 : ℝ) ≤ Cext := hCext.le
    nlinarith
  · -- Hölder 半范数
    refine hsem.trans ?_
    refine hKle.trans ?_
    calc ENNReal.ofReal (n : ℝ) * W
        ≤ ENNReal.ofReal (n : ℝ) * (ENNReal.ofReal Cext * X) :=
          mul_le_mul' le_rfl hWle
      _ = ENNReal.ofReal ((n : ℝ) * Cext) * X := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCn0]
      _ ≤ ENNReal.ofReal (((n : ℝ) + 1) * Cext) * X := by
          refine mul_le_mul' ?_ le_rfl
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith

end LeanProject.PDE
