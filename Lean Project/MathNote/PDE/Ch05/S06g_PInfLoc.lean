import MathNote.PDE.Ch05.S06f_PInf
import MathNote.PDE.Ch05.S06b_SobolevEmbedding
import MathNote.PDE.Ch05.S08i_PoincareHardy

/-!
# 第 5 章 §5.4／§5.6 收尾：`p = ∞` 的局部载体复合估计与扩张定理

对应 LaTeX：`contents/Chapter-05/section-03.tex` 的
`proposition:ch05-复合Wkp` 的 `\textbf{Step 7}`（L1973–1981）、
`section-04.tex` 的 `theorem:ch05-扩张定理` 的 `p = ∞` 情形（L2788–2916），
以及 `section-06.tex` 的 `theorem:ch05-W1p有界估计` 的 `p = ∞` 分支（L646–680）。

## 本文件补的内容

`S06f` 只把 `p = ∞` 的复合做到了**全空间载体** `MemWkpOn`（`s06f_compJetKck_top`），
而边界片与主定理需要**局部载体**（Evans 的 `W^{k,p}(U)`，`extMemWkpOnLoc`）上的复合。

按笔记 `\textbf{Step 7}` 的路线（`u ∈ W^{k,∞}(B) ⊆ W^{k,2}(B)`、用 `p = 2` 的显式公式
读出 `L^∞` 界），先在**相对紧开集**上用紧支撑截断过渡到全空间载体（§1），
再把截断推回局部载体（§2）。这样射流始终是 `S06f` 的显式 Faà di Bruno 射流，
`(eq:ch05-复合逐点)` 的 `L^∞` 界可以直接读出。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| **复合＋截断（`p = ∞`，全空间载体）** | `s06g_comp_trunc_univ_top` |
| **局部载体复合估计（`p = ∞`，紧支撑截断）** | `s06g_comp_trunc_loc_top` |

## 后续文件关闭的缺口

`s06g_comp_trunc_loc_top` 要求截断 `χ` 的支撑含于卡源 `Θ.source`，不覆盖边界片的形状
（边界片的截断需在界面 `∂U` 附近取 1）。这条缺口由 `S06i_PInfFull.lean` 的
`s06i_compJet_loc_top` 关闭：它把每个试验函数局部化到相对紧开片，在片上借 `p = 2` 的射流，
故 `|det DΨ|` 的界与 `volume` 有限性都在片内自动得到，陈述不带额外假设。
`p = ∞` 的扩张定理与 `theorem:ch05-W1p有界估计` 的 `p = ∞` 分支由
`S04aa_PInfExt.lean` 的 `extension_exists_norm_infty`、`ext_w1p_bounded_estimate_infty` 给出
（`S06h_Qlim` 的 `q → ∞` 路线带三条冗余假设，见 `S04aa` 文件头）。状态见
`Ch05/ENV_AUDIT.md` §6 #12、#20。
-/

open MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 复合＋截断（`p = ∞`，全空间载体）

这是 `S04l` 的 `ext_exists_comp_truncation_le_k` 的 `p = ∞` 版本：把其中的
复合估计 `ext_exists_wkpENormLoc_comp_le_kck`（要求 `p ≠ ⊤`）换成
`s06f_compJetKck_top`（已证），其余（相对紧化、截断、载体桥）逐字保留。

相对紧化：把卡限制到 `V = thickening ε (tsupport χ)`，于是
`|det DΦ.symm|` 在 `Φ '' closure V` 上有界、`volume Φ.target < ⊤`，
这两个正是 `s06f_compJetKck_top` 的前提。 -/

set_option maxHeartbeats 4000000 in
/-- **复合＋截断（`p = ∞`，全空间载体）**：`v ∈ W^{k,∞}(ℝⁿ)`（全空间载体）、`Φ` 双向
`C^k` 的卡、`χ ∈ C_c^∞(Φ.source)` 时，`χ·(v∘Φ) ∈ W^{k,∞}(ℝⁿ)`，且存在 `C ≥ 0`
（只依赖 `n, k, χ, Φ`）使
`‖χ·(v∘Φ)‖_{W^{k,∞}(ℝⁿ)} ≤ C·(1+M+⋯+M^k)·‖v‖_{W^{k,∞}(ℝⁿ)}`，
其中 `M` 控制 `Φ` 的 `1..k` 阶导数。

（`p < ∞` 时同一个常数还要乘 `C_det^{1/p}`；`p = ∞` 时该因子退化为 `1`。） -/
theorem s06g_comp_trunc_univ_top [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => (⇑Φ y).ofLp l) γ x| ≤ M)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχcd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Φ.source) :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ)
      (hv : MemWkpOn ⊤ k Set.univ v),
      ∃ h : MemWkpOn ⊤ k Set.univ (fun x => χ x * v (⇑Φ x)),
        wkpENorm ⊤ k Set.univ (fun x => χ x * v (⇑Φ x)) h
          ≤ ENNReal.ofReal (Cχ * extCompConstK n k M) * wkpENorm ⊤ k Set.univ v hv := by
  classical
  -- ═══ 几何准备：`V = thickening ε (tsupport χ)` 相对紧于 `Φ.source` ═══
  obtain ⟨ε, hε0, hε⟩ := hχc.isCompact.exists_cthickening_subset_open Φ.open_source hχs
  set V : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport χ) with hVdef
  have hVopen : IsOpen V := Metric.isOpen_thickening
  have hχV : tsupport χ ⊆ V := Metric.self_subset_thickening hε0 _
  have hclV : closure V ⊆ Φ.source :=
    (Metric.closure_thickening_subset_cthickening ε _).trans hε
  have hclVcpt : IsCompact (closure V) :=
    (hχc.isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening ε _)
  set Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    Φ.restrOpen V hVopen with hΨdef
  have hΨcoe : ⇑Ψ = ⇑Φ := rfl
  have hΨcoes : ⇑Ψ.symm = ⇑Φ.symm := rfl
  have hΨsrc : Ψ.source = Φ.source ∩ V := by
    rw [hΨdef, OpenPartialHomeomorph.restrOpen_source]
  have hΨsrc_sub : Ψ.source ⊆ Φ.source := hΨsrc ▸ Set.inter_subset_left
  have hVΨ : V ⊆ Ψ.source := by
    rw [hΨsrc]
    exact Set.subset_inter (fun x hx => hclV (subset_closure hx)) (fun x hx => hx)
  have hχΨs : tsupport χ ⊆ Ψ.source := hχV.trans hVΨ
  have hΨtgt : Ψ.target = Φ.target ∩ ⇑Φ.symm ⁻¹' V := by
    rw [hΨdef, OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target]
    rfl
  -- ═══ 目标侧的紧集、行列式界、体积有限 ═══
  set Kd : Set (EuclideanSpace ℝ (Fin n)) := ⇑Φ '' closure V with hKddef
  have hKdcpt : IsCompact Kd := hclVcpt.image_of_continuousOn (hΦ.continuousOn.mono hclV)
  have hKdT : Kd ⊆ Φ.target := by
    rw [hKddef, ← OpenPartialHomeomorph.image_source_eq_target]
    exact Set.image_mono hclV
  have hΨtgtK : Ψ.target ⊆ Kd := by
    intro y hy
    rw [hΨtgt] at hy
    obtain ⟨hytgt, hyV⟩ := hy
    exact ⟨Φ.symm y, subset_closure hyV, Φ.right_inv hytgt⟩
  have hfinΨ : volume Ψ.target ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hΨtgtK) hKdcpt.measure_lt_top)
  obtain ⟨Cdet, hCdet0, hCdet⟩ :=
    ext_exists_det_fderiv_bound Φ.open_target hΦsymm hKdcpt hKdT
  have hCfun : ∀ y ∈ Ψ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Ψ.symm) y).det| ≤ ENNReal.ofReal Cdet := by
    intro y hy
    have hy' : y ∈ Ψ.target := by rwa [OpenPartialHomeomorph.symm_source] at hy
    rw [hΨcoes]
    exact ENNReal.ofReal_le_ofReal (hCdet y (hΨtgtK hy'))
  -- ═══ 卡的 `C^k` / `C¹` 与 `M` 界 ═══
  have hΨcd : ContDiffOn ℝ (k : ℕ∞) (⇑Ψ) Ψ.source := by
    rw [hΨcoe]
    exact hΦ.mono hΨsrc_sub
  have hΨsymmcd : ContDiffOn ℝ 1 (⇑Ψ.symm) Ψ.target := by
    rw [hΨcoes]
    refine hΦsymm.mono ?_
    intro y hy
    rw [hΨtgt] at hy
    exact hy.1
  have hMΨ : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source →
        |iterDeriv (fun y => (⇑Ψ y).ofLp l) γ x| ≤ M := by
    intro γ hγ1 hγk l x hx
    have hfun : (fun y => (⇑Ψ y).ofLp l) = (fun y => (⇑Φ y).ofLp l) := by rw [hΨcoe]
    rw [hfun]
    exact hM γ hγ1 hγk l x (hΨsrc_sub hx)
  -- ═══ 截断常数 ═══
  have hdχ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv χ γ) :=
    fun γ => contDiff_iterDeriv hχcd γ
  have hdχc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv χ γ) :=
    fun γ => hasCompactSupport_iterDeriv hχc γ
  choose Mder hMder0 hMder using fun γ : MultiIndex n =>
    ext_exists_abs_bound_of_continuous (hdχ γ).continuous (hdχc γ)
  set Ctr : ℝ := ∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ) with hCtrdef
  have hCtr0 : 0 ≤ Ctr :=
    Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))
  refine ⟨Ctr, hCtr0, ?_⟩
  intro v hv
  -- ═══ 复合（`p = ∞`） ═══
  have hv' : MemWkpOn ⊤ k Ψ.target v := hv.mono_set (Set.subset_univ Ψ.target)
  obtain ⟨J3, hJ3⟩ :=
    s06f_compJetKck_top (k := k) hk Ψ hΨcd hΨsymmcd hCfun ENNReal.ofReal_ne_top hfinΨ
      hv' hM0 hMΨ
  -- ═══ 截断 ═══
  obtain ⟨hJsupp, hJc, hJle⟩ :=
    ext_exists_truncation_jet_le_kcf (p := ⊤) le_top Ψ.open_source J3 hχcd hχc hMder0 hMder
  -- ═══ 升到全空间载体 ═══
  have hφc : HasCompactSupport (fun x => χ x * v (⇑Ψ x)) := hχc.mul_right
  have hφs : tsupport (fun x => χ x * v (⇑Ψ x)) ⊆ Ψ.source :=
    (ext_tsupport_mul_subset_left (A := fun x => v (⇑Ψ x)) (ψ := χ)).trans hχΨs
  obtain ⟨hglob, hglobeq⟩ :=
    ext_exists_memWkpOn_univ_norm_of_jet_k (p := ⊤) le_top Ψ.open_source hφc hφs
      (extTruncJetKcf le_top J3 hχcd hχc)
      (fun is his => (hJsupp is his).trans hχΨs) hJc
  -- ═══ 范数链条 ═══
  have hmono : wkpENorm ⊤ k Ψ.target v hv' ≤ wkpENorm ⊤ k Set.univ v hv :=
    ext_wkpENorm_mono_set (Set.subset_univ Ψ.target) hv hv'
  have hfun : (fun x => χ x * v (⇑Ψ x)) = (fun x => χ x * v (⇑Φ x)) := by rw [hΨcoe]
  have hglob' : MemWkpOn ⊤ k Set.univ (fun x => χ x * v (⇑Φ x)) :=
    memWkpOn_congr_ae (Filter.EventuallyEq.of_eq hfun) hglob
  refine ⟨hglob', ?_⟩
  rw [wkpENorm_congr_ae hglob' hglob (Filter.EventuallyEq.of_eq hfun.symm)]
  rw [hglobeq]
  calc wkpENormLocJet ⊤ k Ψ.source (extTruncJetKcf le_top J3 hχcd hχc)
      ≤ ENNReal.ofReal Ctr * wkpENormLocJet ⊤ k Ψ.source J3 := hJle
    _ ≤ ENNReal.ofReal Ctr *
          (ENNReal.ofReal (extCompConstK n k M) * wkpENorm ⊤ k Ψ.target v hv') :=
        mul_le_mul' le_rfl hJ3
    _ ≤ ENNReal.ofReal Ctr *
          (ENNReal.ofReal (extCompConstK n k M) * wkpENorm ⊤ k Set.univ v hv) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hmono)
    _ = ENNReal.ofReal (Ctr * extCompConstK n k M) * wkpENorm ⊤ k Set.univ v hv := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCtr0]

/-! ## 2. 局部载体复合估计（`p = ∞`）

把 §1 的结果推回**局部载体** `extMemWkpOnLoc`（Evans 的 `W^{k,p}(U)`）：
先把 `u` 用 `ρ ∈ C_c^∞(U)`（`ρ ≡ 1` 于 `Θ '' tsupport χ` 的邻域）截断成全空间载体
（`s06f_truncation_univ`），再用 §1 复合，最后把 `χ·(ρu)∘Θ` 与 `χ·(u∘Θ)` 逐点对齐。
局部性是必要的：`u` 只在 `U` 上有定义，而 `ρu` 才有全空间弱导数。 -/

set_option maxHeartbeats 4000000 in
/-- **局部载体上的复合估计（`p = ∞`）**：`u ∈ W^{k,∞}(U)`（笔记载体）、`Θ` 双向
`C^k` 的卡、`Θ.target ⊆ U`、`χ ∈ C_c^∞(Θ.source)` 时，
`χ·(u∘Θ) ∈ W^{k,∞}(Θ.source)`，且存在 `C ≥ 0`（只依赖 `n, k, χ, Θ, U`）使
`‖χ·(u∘Θ)‖_{W^{k,∞}(Θ.source)} ≤ C·(1+M+⋯+M^k)·‖u‖_{W^{k,∞}(U)}`。 -/
theorem s06g_comp_trunc_loc_top [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχcd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Θ.source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc ⊤ k U u),
      ∃ hcomp : extMemWkpOnLoc ⊤ k Θ.source (fun x => χ x * u (⇑Θ x)),
        wkpENormLoc ⊤ k Θ.source (fun x => χ x * u (⇑Θ x)) hcomp
          ≤ ENNReal.ofReal (C * extCompConstK n k M) * wkpENormLoc ⊤ k U u hu := by
  classical
  -- ═══ 相对紧化：`V ⊇ tsupport χ`、`closure V ⊆ Θ.source` ═══
  obtain ⟨ε, hε0, hε⟩ := hχc.isCompact.exists_cthickening_subset_open Θ.open_source hχs
  set Vset : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport χ) with hVsetdef
  have hVopen : IsOpen Vset := Metric.isOpen_thickening
  have hχV : tsupport χ ⊆ Vset := Metric.self_subset_thickening hε0 _
  have hclV : closure Vset ⊆ Θ.source :=
    (Metric.closure_thickening_subset_cthickening ε _).trans hε
  have hclVcpt : IsCompact (closure Vset) :=
    (hχc.isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening ε _)
  set Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    Θ.restrOpen Vset hVopen with hΨdef
  have hΨcoe : ⇑Ψ = ⇑Θ := rfl
  have hΨcoes : ⇑Ψ.symm = ⇑Θ.symm := rfl
  have hΨsrc : Ψ.source = Θ.source ∩ Vset := by
    rw [hΨdef, OpenPartialHomeomorph.restrOpen_source]
  have hΨsrc_sub : Ψ.source ⊆ Θ.source := hΨsrc ▸ Set.inter_subset_left
  have hVΨ : Vset ⊆ Ψ.source := by
    rw [hΨsrc]
    exact Set.subset_inter (fun x hx => hclV (subset_closure hx)) (fun x hx => hx)
  have hχΨs : tsupport χ ⊆ Ψ.source := hχV.trans hVΨ
  have hΨtgt : Ψ.target = Θ.target ∩ ⇑Θ.symm ⁻¹' Vset := by
    rw [hΨdef, OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target]
    rfl
  have hΨtgtK : Ψ.target ⊆ ⇑Θ '' closure Vset := by
    intro y hy
    rw [hΨtgt] at hy
    obtain ⟨hytgt, hyV⟩ := hy
    exact ⟨Θ.symm y, subset_closure hyV, Θ.right_inv hytgt⟩
  have hΨcd : ContDiffOn ℝ (k : ℕ∞) (⇑Ψ) Ψ.source := by
    rw [hΨcoe]; exact hΘ.mono hΨsrc_sub
  have hΨsymmcd : ContDiffOn ℝ 1 (⇑Ψ.symm) Ψ.target := by
    rw [hΨcoes]
    refine hΘsymm.mono ?_
    intro y hy
    rw [hΨtgt] at hy
    exact hy.1
  have hMΨ : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source →
        |iterDeriv (fun y => (⇑Ψ y).ofLp l) γ x| ≤ M := by
    intro γ hγ1 hγk l x hx
    have hfun : (fun y => (⇑Ψ y).ofLp l) = (fun y => (⇑Θ y).ofLp l) := by rw [hΨcoe]
    rw [hfun]
    exact hM γ hγ1 hγk l x (hΨsrc_sub hx)
  -- ═══ §1：复合＋截断（`p = ∞`） ═══
  obtain ⟨Cχ, hCχ0, hcomp⟩ :=
    s06g_comp_trunc_univ_top (n := n) (k := k) hk Ψ hΨcd hΨsymmcd hM0 hMΨ
      hχcd hχc hχΨs
  -- ═══ 截断函数 `ρ ∈ C_c^∞(U)`，`ρ ≡ 1` 于 `Θ '' tsupport χ` 的邻域 ═══
  have hKcpt : IsCompact (⇑Θ '' tsupport χ) :=
    hχc.isCompact.image_of_continuousOn (hΘ.continuousOn.mono hχs)
  have hKU : ⇑Θ '' tsupport χ ⊆ U := by
    rintro y ⟨x, hx, rfl⟩
    exact hTU (Θ.map_source (hχs hx))
  obtain ⟨Wρ, hWρo, hKWρ, -, ρ, hρcd, hρc, hρsU, -, -, hρW⟩ :=
    exists_smoothPartitionOfUnity_compact hUo hKcpt hKU
  obtain ⟨Cρ, hCρ0, hρ⟩ := s06f_truncation_univ (n := n) (k := k) hUo hρcd hρc hρsU
  refine ⟨Cχ * Cρ, mul_nonneg hCχ0 hCρ0, ?_⟩
  intro u hu
  obtain ⟨hρu, hρule⟩ := hρ u hu
  obtain ⟨hglob, hgloble⟩ := hcomp (fun x => ρ x * u x) hρu
  -- ═══ `χ·(ρu)∘Θ` 与 `χ·(u∘Θ)` 逐点相等（`tsupport χ` 上 `ρ = 1`）═══
  have hpt : ∀ x, χ x * (fun y => ρ y * u y) (⇑Ψ x) = χ x * u (⇑Θ x) := by
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hxV : x ∈ Vset := hχV hx
      have hxsrc : x ∈ Θ.source := hclV (subset_closure hxV)
      have hΘx : ⇑Ψ x = ⇑Θ x := by rw [hΨcoe]
      have hρ1 : ρ (⇑Θ x) = 1 := hρW _ (hKWρ ⟨x, hx, rfl⟩)
      show χ x * (ρ (⇑Ψ x) * u (⇑Ψ x)) = χ x * u (⇑Θ x)
      rw [hΘx, hρ1, one_mul]
    · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      show χ x * (ρ (⇑Ψ x) * u (⇑Ψ x)) = χ x * u (⇑Θ x)
      rw [hχ0, zero_mul, zero_mul]
  have hfun : (fun x => χ x * (fun y => ρ y * u y) (⇑Ψ x)) = (fun x => χ x * u (⇑Θ x)) :=
    funext hpt
  have hglob' : MemWkpOn ⊤ k Set.univ (fun x => χ x * u (⇑Θ x)) :=
    memWkpOn_congr_ae (Filter.EventuallyEq.of_eq hfun) hglob
  -- ═══ 推到局部载体 ═══
  have hsub : MemWkpOn ⊤ k Θ.source (fun x => χ x * u (⇑Θ x)) :=
    hglob'.mono_set (Set.subset_univ Θ.source)
  have hloc : extMemWkpOnLoc ⊤ k Θ.source (fun x => χ x * u (⇑Θ x)) :=
    (extMemWkpOnLoc.of_memWkpOn hglob').mono le_rfl (Set.subset_univ Θ.source)
  refine ⟨hloc, ?_⟩
  have h1 : wkpENormLoc ⊤ k Θ.source (fun x => χ x * u (⇑Θ x)) hloc
      = wkpENorm ⊤ k Θ.source (fun x => χ x * u (⇑Θ x)) hsub :=
    ext_wkpENormLoc_eq_wkpENorm le_top Θ.open_source hloc hsub
  have h2 : wkpENorm ⊤ k Θ.source (fun x => χ x * u (⇑Θ x)) hsub
      ≤ wkpENorm ⊤ k Set.univ (fun x => χ x * u (⇑Θ x)) hglob' :=
    ext_wkpENorm_mono_set (Set.subset_univ Θ.source) hglob' hsub
  have h3 : wkpENorm ⊤ k Set.univ (fun x => χ x * u (⇑Θ x)) hglob'
      = wkpENorm ⊤ k Set.univ (fun x => χ x * (fun y => ρ y * u y) (⇑Ψ x)) hglob :=
    wkpENorm_congr_ae hglob' hglob (Filter.EventuallyEq.of_eq hfun.symm)
  calc wkpENormLoc ⊤ k Θ.source (fun x => χ x * u (⇑Θ x)) hloc
      = wkpENorm ⊤ k Θ.source (fun x => χ x * u (⇑Θ x)) hsub := h1
    _ ≤ wkpENorm ⊤ k Set.univ (fun x => χ x * u (⇑Θ x)) hglob' := h2
    _ = wkpENorm ⊤ k Set.univ (fun x => χ x * (fun y => ρ y * u y) (⇑Ψ x)) hglob := h3
    _ ≤ ENNReal.ofReal (Cχ * extCompConstK n k M) *
          wkpENorm ⊤ k Set.univ (fun x => ρ x * u x) hρu := hgloble
    _ ≤ ENNReal.ofReal (Cχ * extCompConstK n k M) *
          (ENNReal.ofReal Cρ * wkpENormLoc ⊤ k U u hu) := mul_le_mul' le_rfl hρule
    _ = ENNReal.ofReal (Cχ * Cρ * extCompConstK n k M) * wkpENormLoc ⊤ k U u hu := by
        have hK0 : 0 ≤ extCompConstK n k M := by
          rw [extCompConstK]
          exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j))
        have hcomb : ENNReal.ofReal (Cχ * extCompConstK n k M) * ENNReal.ofReal Cρ
            = ENNReal.ofReal (Cχ * Cρ * extCompConstK n k M) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hCχ0 hK0)]
          congr 1
          ring
        rw [← mul_assoc, hcomb]

end LeanProject.PDE
