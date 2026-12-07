import MathNote.PDE.Ch05.S09y_OpFull

/-!
# 第 5 章 §9 定理 4：整条 `E` 的算子层（第 3 条的最后组装）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`
（L349–431），`\textbf{Step 1}`（L366–379）。

## 一、这一节补的是什么

`S09y_OpFull.lean` 文件头 §四 的第 3 条（边界片的「反射层 + 外层复合 + 乘 `θ_i`」）
在那里只完成了前两块砖（`extHalfFunJet`、`extBndChart`／`extOutChart`），组装本身记为
「未交付」。本文件按 `S09y` §12.2 的四步把它做完：

```text
1. `extReflJetK`（`S09w`，取 `m := k`、`c := D.c`、`hsupp := extHalfFunJet_support`）
   作用在 `G := extHalfFunJet …` 上，得到全空间射流 `RJ`；
2. 外层有界卡 `Φ := extBndOut D i l h`（`tsupport (θ i)` 的加厚集上的 `Ψ_l`），
   `extCompJetKck_formula` 给出 `RJ` 的复合射流，其各阶分量是**公式**
   `compWkpJet RJ.jet ⇑Φ α`（这是 `extCompJetKck` 的 a.e. 传递，
   `extCompJetKck_jet_ae_eq_compWkpJet`）；
3. 乘 `θ_i` 并用 `ext_truncJet_univ` 零延拓到全空间；
4. `extOpJet_of_pieces_jet_eq_clm` 收尾，得到整条 `E` 的算子层。
```

`k = 0` 的情形单列：`extCompJetKck` 要求 `1 ≤ k`，此时外层复合只剩 `[]` 阶分量，
其 `L²` 归属由换元公式 `ext_eLpNorm_comp_le` 直接给出（不需要 `C^k` 结构）。

## 二、陈述对照（§2.5.2）

笔记 L370 的断言（原文）：

```text
鉴于该节的估计，每个 t 有 ‖ū(t)‖_{H²(V)} ≤ C‖u(t)‖_{H²(U)}，且右端常数与 t 无关；
又 E 在 H² 尺度上连续，把强可测的 t↦u(t) 送成强可测的 t↦ū(t)，故 ū ∈ L²(0,T;H²(V))。
```

本文件交付的是这句话中**算子层**的全部内容（强可测性本身属缺口 A，见 `S09v` §五）：

* 笔记「`E` 在 `H²` 尺度上连续」 ↔ 存在 `T : JetFam n →L[ℝ] (ℝⁿ → ℝ)`，
  使得对一切 `u` 与 `u` 的任何射流 `J`，`Eu` 的 `γ` 阶射流分量 `= T J.jet`；
* 笔记「常数与 `t` 无关」 ↔ `T` 的量词在 `∀ u J` 之外（`T` 只依赖 `D`、`γ`）；
* 笔记 `γ` 的阶数范围 `|γ| ≤ m+1` ↔ `hγ : γ.length ≤ k`（`k = m+1`，`D : ExtOpData k`）。

**量词顺序**：`∃ T, ∀ u J, jet γ = T J.jet`（`T` 在前；**不得交换**）。

**反向检查**：把结论读回中文 ——「存在一个只依赖固定数据 `D` 与重指标 `γ` 的连续线性算子
`T`，使得对任何 `u : ℝⁿ → ℝ` 和它在 `U` 上的任何 `W^{k,2}` 射流 `J`，扩张 `Eu` 的 `γ` 阶
弱导数代表元都等于 `T` 作用在输入射流族 `J.jet` 上」——与笔记 L370 的「`E` 在 `H²` 尺度上
连续」逐句一致；且本文件只断言「射流分量是固定连续线性像」，不断言强可测，没有把结论搬进假设。

## 三、记号

沿用 `S09v`：`JetFam n := MultiIndex n → ℝⁿ → ℝ`，值域取逐点收敛拓扑。
`extHpos n = {x | 0 < x (lastCoord n)}`（`S09i`）。`D.halfFun`、`D.piece` 见 `S04w`。
-/

set_option maxHeartbeats 4000000

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

/-! ## 1. 外层有界卡：`tsupport (θ i)` 的加厚集上的 `Ψ_l`

第 3 步的复合层要在 `θ_i` 的支撑附近的外层卡上做：`tsupport (θ i) ⊆ V l ⊆ (Ψ l).source`，
`tsupport (θ i)` 紧，故有 `ε > 0` 使 `cthickening ε (tsupport (θ i)) ⊆ (Ψ l).source`；
取 `V' := thickening ε (tsupport (θ i))`，则 `V'` 开、`closure V' ⊆ (Ψ l).source` 紧，
且 `tsupport (θ i) ⊆ V'`。 -/

/-- **外层卡加厚半径的存在性**。 -/
theorem ext_bndOut_eps_exists [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.cthickening ε (tsupport (D.θ i)) ⊆ (D.Ψ l).source := by
  have hV : tsupport (D.θ i) ⊆ D.V l := by
    simpa [h] using D.θs i
  exact (D.θc i).isCompact.exists_cthickening_subset_open (D.Ψ l).open_source
    (hV.trans (D.Vsub l))

/-- 外层卡所用的加厚半径（存在性见 `ext_bndOut_eps_exists`）。 -/
noncomputable def extBndOutEps [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l) : ℝ :=
  Classical.choose (ext_bndOut_eps_exists D i l h)

theorem extBndOutEps_pos [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l) : 0 < extBndOutEps D i l h :=
  (Classical.choose_spec (ext_bndOut_eps_exists D i l h)).1

theorem extBndOutEps_subset [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l) :
    Metric.cthickening (extBndOutEps D i l h) (tsupport (D.θ i)) ⊆ (D.Ψ l).source :=
  (Classical.choose_spec (ext_bndOut_eps_exists D i l h)).2

/-- **外层有界卡**：源 `V' := thickening ε (tsupport (θ i))`、靶 `(Ψ l) '' V'`、映射 `⇑(Ψ l)`。 -/
noncomputable def extBndOut [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  extOutChart (D.Ψ l) Metric.isOpen_thickening
    ((Metric.thickening_subset_cthickening _ _).trans (extBndOutEps_subset D i l h))

theorem extBndOut_source [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l) :
    (extBndOut D i l h).source
      = Metric.thickening (extBndOutEps D i l h) (tsupport (D.θ i)) := rfl

theorem extBndOut_target [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l) :
    (extBndOut D i l h).target
      = (D.Ψ l) '' Metric.thickening (extBndOutEps D i l h) (tsupport (D.θ i)) := rfl

/-- `extBndOut` 的映射就是 `⇑(Ψ l)`（复合层用）。 -/
theorem extBndOut_apply [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l)
    (x : EuclideanSpace ℝ (Fin n)) :
    extBndOut D i l h x = (D.Ψ l) x := rfl

theorem extBndOut_closure_subset [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l) :
    closure (extBndOut D i l h).source ⊆ (D.Ψ l).source := by
  rw [extBndOut_source]
  exact (Metric.closure_thickening_subset_cthickening _ _).trans (extBndOutEps_subset D i l h)

theorem extBndOut_closure_compact [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l) :
    IsCompact (closure (extBndOut D i l h).source) := by
  rw [extBndOut_source]
  exact ((D.θc i).isCompact.cthickening (r := extBndOutEps D i l h)).of_isClosed_subset
    isClosed_closure (Metric.closure_thickening_subset_cthickening _ _)

theorem extBndOut_source_subset [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l) :
    (extBndOut D i l h).source ⊆ (D.Ψ l).source := by
  rw [extBndOut_source]
  exact (Metric.thickening_subset_cthickening _ _).trans (extBndOutEps_subset D i l h)

/-- `θ_i` 的支撑含于外层卡的源（第 3 步 `ext_truncJet_univ` 的 `hθs`）。 -/
theorem extBndOut_theta_subset [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l) :
    tsupport (D.θ i) ⊆ (extBndOut D i l h).source := by
  rw [extBndOut_source]
  exact Metric.self_subset_thickening (extBndOutEps_pos D i l h) _

/-- **外层有界卡的定量常数**（`S09y` §7 的 `ext_outerChart_data` 在 `extBndOut` 上的实例）。 -/
theorem extBndOut_chartData [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l) :
    ∃ (C : ℝ≥0∞) (_ : C ≠ ⊤) (M : ℝ) (_ : 0 ≤ M),
      (∀ y ∈ (extBndOut D i l h).symm.source,
          ENNReal.ofReal |(fderiv ℝ (⇑(extBndOut D i l h).symm) y).det| ≤ C) ∧
      (volume (extBndOut D i l h).target ≠ ⊤) ∧
      (∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
        ∀ (c : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ (extBndOut D i l h).source →
          |iterDeriv (fun y => (extBndOut D i l h) y c) γ x| ≤ M) :=
  ext_outerChart_data (D.Ψ l) (D.Ψcd l) (D.Ψscd l)
    (extBndOut_closure_subset D i l h) (extBndOut_closure_compact D i l h)

/-! ## 2. 外层复合的公式射流

`extCompJetKck`（`S04k`）的 `α` 阶分量是 `compWkpJet (wkpRep hu) ⇑Φ α`，其中
`wkpRep hu` 是 `Classical.choose` 取出的弱导数代表。本节的
`extCompJetKck_formula` 把射流**定义**为显式公式 `compWkpJet RJ.jet ⇑Φ α`：
`RJ.jet` 是输入射流（`ExtWkpJet` 的全空间射流），故这是输入射流的固定连续线性像
（`extCompCLM`）。

* `k ≥ 1`：`extCompJetKck` 给出结构与 `L^p` 归属，`extCompJetKck_jet_ae_eq_compWkpJet`
  把 `wkpRep` 换成公式，a.e. 相等传递 `memLp` 与 `step`；
* `k = 0`：只有 `[]` 阶，`L²` 归属由换元公式 `ext_eLpNorm_comp_le` 给出，
  `step` 字段空（`(i :: is).length ≤ 0` 不可能）。 -/

/-- **外层复合的公式射流**：`Φ` 是 `C^k` 卡（逆映射 `C¹`）、`Jw` 是 `w` 的**全空间**
射流时，`fun x => w (Φ x)` 在 `Φ.source` 上有射流，`α` 阶分量**就是**
`compWkpJet Jw.jet ⇑Φ α`（不再含 `wkpRep`）。 -/
noncomputable def extCompJetKck_formula [NeZero n] {k : ℕ}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (Jw : ExtWkpJet (2 : ℝ≥0∞) k Set.univ w)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M) :
    ExtWkpJet (2 : ℝ≥0∞) k Φ.source (fun x => w (Φ x)) where
  jet α := compWkpJet Jw.jet (⇑Φ) α
  nil := by
    rw [ext_compWkpJet_nil]
    funext x
    show Jw.jet [] (Φ x) = w (Φ x)
    rw [Jw.nil]
  memLp is his := by
    by_cases hk : 1 ≤ k
    · -- 一般情形：把 `extCompJetKck` 的 `wkpRep` 换成公式（a.e. 传递）
      have hbase := (extCompJetKck hk Φ hΦ hΦsymm hC hCtop hfinT
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (memWkpOn_of_extWkpJet_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2) Jw Φ.target)
        hM0 hM).memLp is his
      have hae := extCompJetKck_jet_ae_eq_compWkpJet hk Φ hΦ hΦsymm hC hCtop hfinT
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) Jw hM0 hM his
      rw [memLp_iff] at hbase ⊢
      calc eLpNorm (compWkpJet Jw.jet (⇑Φ) is) 2 (volume.restrict Φ.source)
          = eLpNorm ((extCompJetKck hk Φ hΦ hΦsymm hC hCtop hfinT
              (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
              (memWkpOn_of_extWkpJet_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2) Jw Φ.target)
              hM0 hM).jet is) 2 (volume.restrict Φ.source) := (eLpNorm_congr_ae hae).symm
        _ < ⊤ := hbase
    · -- `k = 0`：只有 `[]` 阶，用换元公式
      have hk0 : k = 0 := by omega
      subst hk0
      have his0 : is = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp his)
      subst his0
      rw [ext_compWkpJet_nil, Jw.nil, memLp_iff]
      have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
      have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
      have hF0 : MemLp w 2 (volume.restrict Set.univ) := by
        rw [← Jw.nil]
        exact Jw.memLp [] le_rfl
      have hF0' : MemLp w 2 volume := by simpa using hF0
      have hFmem : MemLp w 2 (volume.restrict Φ.target) :=
        hF0'.mono_measure Measure.restrict_le_self
      have hcomp := ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        hFmem.aestronglyMeasurable
      exact lt_of_le_of_lt hcomp
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hCtop) hFmem)
  step is i his := by
    by_cases hk : 1 ≤ k
    · have hlen : is.length ≤ k := Nat.le_of_succ_le his
      have hbase := (extCompJetKck hk Φ hΦ hΦsymm hC hCtop hfinT
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (memWkpOn_of_extWkpJet_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2) Jw Φ.target)
        hM0 hM).step is i his
      have hae1 := extCompJetKck_jet_ae_eq_compWkpJet hk Φ hΦ hΦsymm hC hCtop hfinT
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) Jw hM0 hM hlen
      have hae2 := extCompJetKck_jet_ae_eq_compWkpJet hk Φ hΦ hΦsymm hC hCtop hfinT
        (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) Jw hM0 hM his
      exact extHasWeakDerivOn.congr_restrict hae1 hae2 hbase
    · exfalso
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.length_cons] at his
      omega

/-! ## 3. 边界片的射流与它的固定算子 -/

/-- **边界片的射流**（`j i = some l`）：第 3 条的组装（第 1–3 步）。

* `G := extHalfFunJet …`（`S09y` §9）是 `halfFun i l u` 在 `H⁰` 上的射流；
* `RJ := extReflJetK …`（`S09w`，取 `m := k`、`c := D.c`、`hsupp := extHalfFunJet_support`）
  把它送到全空间上的射流，函数为 `reflectHalfSpace k D.c (halfFun i l u)`；
* 外层有界卡 `Φ := extBndOut D i l h`（`tsupport (θ i)` 的加厚集上的 `Ψ_l`）上的复合射流
  由 `extCompJetKck_formula` 给出，`α` 阶分量**定义上**就是 `compWkpJet RJ.jet ⇑Φ α`；
* 最后乘 `θ_i` 并用 `ext_truncJet_univ` 零延拓到全空间，得 `θ_i · (R ∘ Ψ_l)` 在 `ℝⁿ` 上的射流。

`D.piece i u` 在该分支上正是 `x ↦ θ_i x · R ((Ψ l) x)`（`h : D.j i = some l`），
故 `nil` 字段按此改写。 -/
noncomputable def extPieceJetSome [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u) :
    ExtWkpJet (2 : ℝ≥0∞) k Set.univ (D.piece i u) := by
  classical
  choose C hCtop M hM0 hrest using extBndOut_chartData D i l h
  have hC := hrest.1
  have hfinT := hrest.2.1
  have hM := hrest.2.2
  -- 外层卡是 `C^k`，逆映射 `C¹`
  have hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑(extBndOut D i l h)) (extBndOut D i l h).source :=
    ((D.Ψcd l).mono (extBndOut_source_subset D i l h)).of_le (by exact_mod_cast Nat.le_succ k)
  have hΦsymm : ContDiffOn ℝ 1 (⇑(extBndOut D i l h).symm) (extBndOut D i l h).target :=
    ((D.Ψscd l).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).mono
      (by
        rintro y ⟨x, hx, rfl⟩
        exact (D.Ψ l).map_source (extBndOut_source_subset D i l h hx))
  -- 第 1 步：内层射流 + 反射层
  let G := extHalfFunJet D i l h hUb hC1 J
  let RJ := extReflJetK (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (m := k) (c := D.c) D.cmatch G
    (extHalfFunJet_support D i l h hUb hC1 J)
  -- 第 2 步：外层复合（公式射流）
  let Vf : ExtWkpJet (2 : ℝ≥0∞) k (extBndOut D i l h).source
      (fun x => reflectHalfSpace k D.c (D.halfFun i l u) ((extBndOut D i l h) x)) :=
    extCompJetKck_formula (extBndOut D i l h) hΦ hΦsymm hC hCtop hfinT RJ hM0 hM
  -- 第 3 步：乘 `θ_i` 并零延拓
  let W := ext_truncJet_univ (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (extBndOut D i l h).open_source
    Vf (D.θcd i) (D.θc i) (extBndOut_theta_subset D i l h)
  have hVfnil : Vf.jet ([] : MultiIndex n)
      = fun x => reflectHalfSpace k D.c (D.halfFun i l u) ((extBndOut D i l h) x) := by
    show compWkpJet RJ.jet (⇑(extBndOut D i l h)) [] = _
    rw [ext_compWkpJet_nil]
    funext x
    rw [RJ.nil]
  refine { jet := W.jet, nil := ?_, memLp := W.memLp, step := W.step }
  rw [show W.jet ([] : MultiIndex n) = leib (D.θ i) Vf.jet [] from rfl, leib_nil, hVfnil]
  funext x
  simp only [ExtOpData.piece, h, extBndOut_apply]

/-- **边界片的射流分量有显式公式**：`γ` 阶分量是 `θ_i` 的 Leibniz 层作用在

```text
α ↦ compWkpJet RJ.jet ⇑Φ α        （RJ 的输入是 extHalfFunJet，Φ 是外层有界卡）
```

上的结果。这是第 4 步接 `extOpJet_of_pieces_jet_eq_clm` 所需的「固定公式」性质。 -/
theorem extPieceJetSome_jet [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u)
    (γ : MultiIndex n) :
    (extPieceJetSome D i l h hUb hC1 J).jet γ
      = leib (D.θ i)
          (fun α => compWkpJet
            (extReflJetK (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (m := k) (c := D.c) D.cmatch
              (extHalfFunJet D i l h hUb hC1 J)
              (extHalfFunJet_support D i l h hUb hC1 J)).jet
            (⇑(extBndOut D i l h)) α) γ := rfl

/-- **边界片的固定算子**：`JetFam n →L[ℝ] (ℝⁿ → ℝ)`，是五层族算子的复合

```text
Leibniz(θ_i) ∘ 复合(Φ) ∘ 反射(k, D.c) ∘ 指示(H⁰) ∘ Leibniz(χ_i) ∘ 复合(Ψ_l^{-1})
```

它只依赖 `D`、`i`、`l`、`γ`，**与输入函数 `u`、输入射流 `J` 都无关**。 -/
noncomputable def extPieceCLMSome [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l) (γ : MultiIndex n) :
    JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ) :=
  (extLeibCLM (D.θ i) γ).comp
    ((extJetCompFamCLM (⇑(extBndOut D i l h))).comp
      ((extReflFamCLM k D.c).comp
        ((extIndicFamCLM (extHpos n)).comp
          ((extLeibFamCLM (D.χ i)).comp
            (extJetCompFamCLM (⇑(D.Ψ l).symm))))))

/-- **边界片的射流分量 = 固定算子的像**（第 4 步的关键等式）：
`(extPieceJetSome …).jet γ = extPieceCLMSome … γ J.jet`，右端的算子与 `u`、`J` 无关。 -/
theorem extPieceJetSome_jet_eq_clm [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (i : Fin D.N) (l : Fin D.L) (h : D.j i = some l)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    (γ : MultiIndex n) (hγ : γ.length ≤ k) :
    ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u),
      (extPieceJetSome D i l h hUb hC1 J).jet γ = extPieceCLMSome D i l h γ J.jet := by
  intro u J
  rw [extPieceJetSome_jet]
  -- 反射层的射流是输入射流（`extHalfFunJet`）的 `extReflFamily` 公式
  have hRJ : (extReflJetK (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (m := k) (c := D.c) D.cmatch
      (extHalfFunJet D i l h hUb hC1 J) (extHalfFunJet_support D i l h hUb hC1 J)).jet
      = extReflFamCLM k D.c (extHalfFunJet D i l h hUb hC1 J).jet := by
    funext β
    rw [extReflJetK_apply, extReflFamCLM_apply]
  rw [hRJ]
  -- 反射层的输入是 `extHalfFunJet` 的显式公式（`S09y` §9）
  have hG : (extHalfFunJet D i l h hUb hC1 J).jet
      = extIndicFamCLM (extHpos n)
          (extLeibFamCLM (D.χ i)
            (extJetCompFamCLM (⇑(D.Ψ l).symm) J.jet)) := by
    funext δ
    rw [extHalfFunJet_jet, extIndicFamCLM_apply, extLeibFamCLM_apply, extJetCompFamCLM_apply]
  rw [hG]
  -- 两边都展开成 `leib (θ i) (…公式…) γ`
  simp only [extPieceCLMSome, ContinuousLinearMap.comp_apply, extLeibCLM_apply,
    extJetCompFamCLM_apply, extReflFamCLM_apply, extIndicFamCLM_apply, extLeibFamCLM_apply]

/-! ## 4. 按 `D.j i` 分派与主定理

内部片（`D.j i = none`）用 `S09v.extPieceJetFix`，边界片用上节的 `extPieceJetSome`。
两个分支都用同一个 `Option` 消去（`o : Option (Fin D.L)` 与方程 `h : D.j i = o` 显式传入），
故分支的算子与射流可以逐分支对齐。 -/

/-- **每片的射流**：内部片 `extPieceJetFix`，边界片 `extPieceJetSome`。 -/
noncomputable def extPieceJetAux [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    (i : Fin D.N) (o : Option (Fin D.L)) (h : D.j i = o)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u) :
    ExtWkpJet (2 : ℝ≥0∞) k Set.univ (D.piece i u) :=
  match o with
  | none => extPieceJetFix D i h J
  | some l => extPieceJetSome D i l h hUb hC1 J

/-- **每片的固定算子**：内部片 `extLeibCLM (θ i) γ`，边界片 `extPieceCLMSome`。 -/
noncomputable def extPieceCLMAux [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (_hUb : Bornology.IsBounded D.U) (_hC1 : traceIsC1Boundary D.U)
    (i : Fin D.N) (o : Option (Fin D.L)) (h : D.j i = o) (γ : MultiIndex n) :
    JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ) :=
  match o with
  | none => extLeibCLM (D.θ i) γ
  | some l => extPieceCLMSome D i l h γ

/-- **逐片对齐**：每片的 `γ` 阶射流分量都是 `extPieceCLMAux` 作用在输入射流上。 -/
theorem extPieceJetAux_jet_eq_clm [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    (i : Fin D.N) (o : Option (Fin D.L)) (h : D.j i = o)
    (γ : MultiIndex n) (hγ : γ.length ≤ k) :
    ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u),
      (extPieceJetAux D hUb hC1 i o h J).jet γ
        = extPieceCLMAux D hUb hC1 i o h γ J.jet := by
  cases o with
  | none =>
      intro u J
      change (extPieceJetFix D i h J).jet γ = extLeibCLM (D.θ i) γ J.jet
      rw [extPieceJetFix_jet_eq_clm, extLeibCLM_extClampJet_eq J (D.θ i) hγ]
  | some l =>
      intro u J
      change (extPieceJetSome D i l h hUb hC1 J).jet γ = extPieceCLMSome D i l h γ J.jet
      exact extPieceJetSome_jet_eq_clm D i l h hUb hC1 γ hγ u J

/-- **主定理（整条 `E` 的算子层，无条件）**：对每个 `|γ| ≤ k`，扩张 `Eu` 的 `γ` 阶
射流分量是输入射流族 `J.jet` 的一个**固定**连续线性像：

```text
∃ T : JetFam n →L[ℝ] (ℝⁿ → ℝ), ∀ u J, (E u 的 γ 阶射流) = T J.jet 。
```

`T` 只依赖固定数据 `D`（以及边界片的外层卡选择）与 `γ`，**与输入函数 `u`、输入射流 `J`
无关**；这就是笔记 L370「`E` 在 `H²` 尺度上连续」的逐阶算子形式。

证明按 `S09y` §12.2 的四步：第 1–3 步是 `extPieceJetAux` 的两个分支
（内部片 `S09v.extPieceJetFix`，边界片 `extPieceJetSome`），第 4 步是
`extOpJet_of_pieces_jet_eq_clm` 把各片加起来。 -/
theorem extOpJet_eq_clm_full [NeZero n] {k : ℕ} (D : ExtOpData (n := n) k)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    (γ : MultiIndex n) (hγ : γ.length ≤ k) :
    ∃ T : JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ),
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u),
        (extOpJet_of_pieces D
          (fun i => extPieceJetAux D hUb hC1 i (D.j i) rfl J)).jet γ = T J.jet := by
  obtain ⟨T', hT'⟩ := extOpJet_of_pieces_jet_eq_clm D γ
    (fun i => extPieceCLMAux D hUb hC1 i (D.j i) rfl γ)
  exact ⟨T', fun u J =>
    hT' u (fun i => extPieceJetAux D hUb hC1 i (D.j i) rfl J) J.jet
      (fun i => extPieceJetAux_jet_eq_clm D hUb hC1 i (D.j i) rfl γ hγ u J)⟩

/-- **主定理与 `hdW` 的合并形式**：同时给出

（a）`γ` 阶射流是输入射流的固定连续线性像（`hWtime` 一侧的算子层）；
（b）`γ` 阶射流就是 `E u` 的弱导数（`hdW` 一侧的逐时刻部分）。 -/
theorem extOpJet_eq_clm_full_and_hasWeakDerivMulti [NeZero n] {k : ℕ}
    (D : ExtOpData (n := n) k) (hUb : Bornology.IsBounded D.U)
    (hC1 : traceIsC1Boundary D.U) (γ : MultiIndex n) (hγ : γ.length ≤ k) :
    (∃ T : JetFam n →L[ℝ] (EuclideanSpace ℝ (Fin n) → ℝ),
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u),
        (extOpJet_of_pieces D
          (fun i => extPieceJetAux D hUb hC1 i (D.j i) rfl J)).jet γ = T J.jet) ∧
    (∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (J : ExtWkpJet (2 : ℝ≥0∞) k D.U u),
      HasWeakDerivMulti (D.op u) γ
        ((extOpJet_of_pieces D
          (fun i => extPieceJetAux D hUb hC1 i (D.j i) rfl J)).jet γ)) :=
  ⟨extOpJet_eq_clm_full D hUb hC1 γ hγ, fun u J =>
    extWkpJet_hasWeakDerivMulti_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (extOpJet_of_pieces D (fun i => extPieceJetAux D hUb hC1 i (D.j i) rfl J)) γ hγ⟩

end ch05s09

end LeanProject.PDE
