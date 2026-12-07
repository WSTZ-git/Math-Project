import MathNote.PDE.Ch05.S04k_CkComp
import MathNote.PDE.Ch05.S04j_ExtBnd
import MathNote.PDE.Ch05.S04i_ExtGenK

/-!
# 第 5 章 §4 一般 `k` 的定量扩张定理：收尾（`S04l`）

对应 LaTeX：`contents/Chapter-05/section-04.tex`，`theorem:ch05-扩张定理`（L2508–2918）。

`S04k_CkComp.lean` 文末 §8 列出剩余三项：

* §8.2 局部载体上的 `k` 阶推前与拉回；
* §8.3 一般 `k` 的扩张定理组装；
* §8.4 固定有界线性算子层。

本文件处理 §8.2 与 §8.3，已交付的是两块分析砖：

* §1 **拉回**（目标侧）： ∈ W^{k,p}(ℝⁿ)、θ ∈ C_c^∞(ℝⁿ)、	support θ ⊆ V ⊆ Ψ.source
  ⇙ θ·(v∘Ψ) ∈ W^{k,p}(ℝⁿ)，‖θ·(v∘Ψ)‖ ≤ C‖v‖。这是 S04e 的
  ext_exists_comp_truncation_le（缺口 B）的 k 阶版本，原料是 S04k 的复合估计
  ext_exists_wkpENormLoc_comp_le_kck（卡只须 C^k）+ S04i 的截断与载体桥。
* §2 **推前（紧支撑）**：u ∈ W^{k,p}(Φ.source)、紧支撑且 	support u ⊆ Φ.source
  ⇙ u∘Φ^{-1} ∈ W^{k,p}(Φ.target)，‖u∘Φ^{-1}‖ ≤ C‖u‖。走载体桥 + 复合估计。
* §3 **剩余缺口**（不含代码）：逐条说明为何 extension_exists_norm_gen
  不能在本文件内组装、缺什么砖、估计多少行。根因是局部载体
  extMemWkpOnLoc 的**黏合**（§3.1）与「达到边界的反射」（§3.2）。

## 环境清单

| 内容 | Lean 声明 | 状态 |
|---|---|---|
| 拉回（缺口 B 的 k 阶版） | ext_exists_comp_truncation_le_k | ✅ |
| 推前（紧支撑情形） | ext_exists_comp_inv_loc_k | ✅ |
| 常数合并 | ext_ofReal_three_mul | ✅ |
| 边界片（k 阶） | — | ❌ §3.1–3.3 |
| 一般 k 的定量扩张定理 | — | ❌ §3.3 |
| p = ∞ | — | ❌ §3.4 |
| 固定有界线性算子层 | — | ❌ §3.5 |
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 0. 常数合并工具 -/

/-- 三个非负实常数的 ofReal 乘积合并：
ofReal a * (ofReal b * (ofReal c * X)) = ofReal (a * (b * c)) * X。 -/
theorem ext_ofReal_three_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c)
    (X : ℝ≥0∞) :
    ENNReal.ofReal a * (ENNReal.ofReal b * (ENNReal.ofReal c * X))
      = ENNReal.ofReal (a * (b * c)) * X := by
  rw [← mul_assoc (ENNReal.ofReal b) (ENNReal.ofReal c) X, ← ENNReal.ofReal_mul hb,
    ← mul_assoc (ENNReal.ofReal a) (ENNReal.ofReal (b * c)) X, ← ENNReal.ofReal_mul ha]


/-! ## 1. 拉回（缺口 B 的 `k` 阶版）

`S04e` 的 `ext_exists_comp_truncation_le` 只处理 `k = 1`。一般 `k` 需要同一条链：
把卡限制到 `V' = thickening ε (tsupport θ)`（使 `|det DΨ.symm|` 在目标侧有界、
`volume` 有限），用 `S04k` 的复合估计得 `v∘Ψ ∈ W^{k,p}(V')`（局部载体），
再用 `S04i` 的截断（`ext_exists_truncation_jet_le_kcf`，乘子不要求支撑含于截断区域）
与载体桥（`ext_exists_memWkpOn_univ_norm_of_jet_k`）升到 `W^{k,p}(ℝⁿ)`。

常数是 `C(θ) · (#项数) · (1+M+⋯+M^k) · C_det^{1/p}` 的乘积，与 `v` 无关。 -/

set_option maxHeartbeats 4000000 in
/-- **拉回（缺口 B，一般 `k`）**：`v ∈ W^{k,p}(ℝⁿ)`（全空间载体）、`Ψ` 双向 `C^k` 的卡、
`V` 开且 `V ⊆ Ψ.source`、`θ ∈ C_c^∞(ℝⁿ)`、`tsupport θ ⊆ V` 时，
`θ·(v∘Ψ) ∈ W^{k,p}(ℝⁿ)`（全空间载体），且存在 `C ≥ 0`（只依赖 `n, k, p, θ, Ψ, V`）
使 `‖θ·(v∘Ψ)‖_{W^{k,p}(ℝⁿ)} ≤ C‖v‖_{W^{k,p}(ℝⁿ)}`。 -/
theorem ext_exists_comp_truncation_le_k [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k)
    (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hVsub : V ⊆ Ψ.source)
    (hΨ : ContDiffOn ℝ (k : ℕ∞) (⇑Ψ) Ψ.source)
    (hΨs : ContDiffOn ℝ (k : ℕ∞) (⇑Ψ.symm) Ψ.target)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (hv : MemWkpOn p k Set.univ v),
      ∃ h : MemWkpOn p k Set.univ (fun x => θ x * v (Ψ x)),
        wkpENorm p k Set.univ (fun x => θ x * v (Ψ x)) h
          ≤ ENNReal.ofReal C * wkpENorm p k Set.univ v hv := by
  classical
  have hΨs1 : ContDiffOn ℝ 1 (⇑Ψ.symm) Ψ.target := by
    refine hΨs.of_le ?_
    exact_mod_cast hk
  -- ═══ 几何准备：把卡限制到 `V' = thickening ε (tsupport θ)` ═══
  obtain ⟨ε, hε0, hε⟩ := hθc.isCompact.exists_cthickening_subset_open hVo hθs
  set V' : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport θ) with hV'def
  have hV'open : IsOpen V' := Metric.isOpen_thickening
  have hV'V : V' ⊆ V := (Metric.thickening_subset_cthickening ε _).trans hε
  have hV'sub : V' ⊆ Ψ.source := hV'V.trans hVsub
  have hθV' : tsupport θ ⊆ V' := Metric.self_subset_thickening hε0 _
  have hKcpt : IsCompact (closure V') :=
    (hθc.isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening ε _)
  have hKO : closure V' ⊆ Ψ.source :=
    (Metric.closure_thickening_subset_cthickening ε _).trans (hε.trans hVsub)
  set Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    Ψ.restr V' with hΦdef
  have hΦcoe : ⇑Φ = ⇑Ψ := by rw [hΦdef]; simp [OpenPartialHomeomorph.restr]
  have hΦcoes : ⇑Φ.symm = ⇑Ψ.symm := by rw [hΦdef]; simp [OpenPartialHomeomorph.restr]
  have hΦsrc : Φ.source = Ψ.source ∩ V' := by
    rw [hΦdef, OpenPartialHomeomorph.restr_source' Ψ V' hV'open]
  have hΦtgt : Φ.target = Ψ.target ∩ Ψ.symm ⁻¹' V' := by
    rw [hΦdef, OpenPartialHomeomorph.restr_toPartialEquiv' Ψ V' hV'open,
      PartialEquiv.restr_target]
    rfl
  have hΦtgtK : Φ.target ⊆ Ψ '' closure V' := by
    intro y hy
    rw [hΦtgt] at hy
    exact ⟨Ψ.symm y, subset_closure hy.2, Ψ.right_inv hy.1⟩
  -- ═══ 行列式界（在 `Ψ '' closure V'` 上）与体积有限 ═══
  set Kd : Set (EuclideanSpace ℝ (Fin n)) := ⇑Ψ '' closure V' with hKddef
  have hKdcpt : IsCompact Kd := hKcpt.image_of_continuousOn (hΨ.continuousOn.mono hKO)
  have hKdT : Kd ⊆ Ψ.target := by
    rw [hKddef, ← OpenPartialHomeomorph.image_source_eq_target]
    exact Set.image_mono hKO
  obtain ⟨Cdet, hCdet0, hCdet⟩ :=
    ext_exists_det_fderiv_bound Ψ.open_target hΨs1 hKdcpt hKdT
  have hCfun : ∀ y ∈ Φ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ ENNReal.ofReal Cdet := by
    intro y hy
    have hy' : y ∈ Φ.target := by rwa [OpenPartialHomeomorph.symm_source] at hy
    rw [hΦcoes]
    exact ENNReal.ofReal_le_ofReal (hCdet y (hΦtgtK hy'))
  have hfinT : volume Φ.target ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hΦtgtK) hKdcpt.measure_lt_top)
  -- ═══ 卡与逆卡的 `C^k` / `C¹` ═══
  have hΦcd : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source := by
    rw [hΦcoe, hΦsrc]
    exact hΨ.mono Set.inter_subset_left
  have hΦsymmcd : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target := by
    rw [hΦcoes, hΦtgt]
    exact hΨs1.mono Set.inter_subset_left
  -- ═══ 卡的 `k` 阶导数界 `M`（在紧集 `closure V'` 上取） ═══
  have hex : ∀ (γ : MultiIndex n), γ.length ≤ k → ∀ l : Fin n, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ closure V', |iterDeriv (fun y => Ψ y l) γ x| ≤ M := by
    intro γ hγ l
    have hcd : ContDiffOn ℝ ((k : ℕ∞)) (fun y => Ψ y l) Ψ.source := by
      rw [ext_phi_component_eq l]
      exact (ContinuousLinearMap.contDiff _).comp_contDiffOn hΨ
    have hcont : ContDiffOn ℝ (((0 : ℕ)) : ℕ∞) (fun x => iterDeriv (fun y => Ψ y l) γ x)
        Ψ.source := ext_contDiffOn_iterDeriv_fin Ψ.open_source hcd γ 0 (by simpa using hγ)
    have hcont' : ContinuousOn (fun x => iterDeriv (fun y => Ψ y l) γ x) Ψ.source := by
      simpa using hcont.continuousOn
    obtain ⟨M, hM⟩ := hKcpt.exists_bound_of_continuousOn (hcont'.mono hKO)
    exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
  set Mf : MultiIndex n → Fin n → ℝ := fun γ l =>
    if h : γ.length ≤ k then Classical.choose (hex γ h l) else 0 with hMfdef
  have hMfnonneg : ∀ (γ : MultiIndex n) (hγ : γ.length ≤ k) (l : Fin n), 0 ≤ Mf γ l := by
    intro γ hγ l
    simp only [hMfdef]
    rw [dite_eq_left hγ]
    exact (Classical.choose_spec (hex γ hγ l)).1
  set M : ℝ := ∑ γ ∈ listsUpTo (n := n) k, ∑ l : Fin n, Mf γ l with hMdef
  have hM0 : 0 ≤ M :=
    Finset.sum_nonneg (fun γ hγ =>
      Finset.sum_nonneg (fun l _ => hMfnonneg γ (mem_listsUpTo.mp hγ) l))
  have hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M := by
    intro γ _ hγk l x hx
    have hxV' : x ∈ closure V' := by
      rw [hΦsrc] at hx
      exact subset_closure hx.2
    have h1 : |iterDeriv (fun y => Φ y l) γ x|
        ≤ Classical.choose (hex γ hγk l) := by
      have hfun : (fun y => Φ y l) = (fun y => Ψ y l) := by
        simp only [hΦcoe]
      rw [hfun]
      exact (Classical.choose_spec (hex γ hγk l)).2 x hxV'
    have h2 : Classical.choose (hex γ hγk l) ≤ Mf γ l := by
      simp only [hMfdef]
      rw [dite_eq_left hγk]
    have h3 : Mf γ l ≤ ∑ l' : Fin n, Mf γ l' :=
      Finset.single_le_sum (f := fun l' : Fin n => Mf γ l') (fun l' _ => hMfnonneg γ hγk l')
        (Finset.mem_univ l)
    have h4 : (∑ l' : Fin n, Mf γ l') ≤ M :=
      Finset.single_le_sum (f := fun γ' : MultiIndex n => ∑ l' : Fin n, Mf γ' l')
        (fun γ' hmem => Finset.sum_nonneg (fun l' _ => hMfnonneg γ' (mem_listsUpTo.mp hmem) l'))
        (mem_listsUpTo.mpr hγk)
    exact h1.trans (h2.trans (h3.trans h4))
  -- ═══ 常数：截断常数 × 复合常数 ═══
  have hdθ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv θ γ) :=
    fun γ => contDiff_iterDeriv hθ γ
  have hdθc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv θ γ) :=
    fun γ => hasCompactSupport_iterDeriv hθc γ
  choose Mder hMder0 hMder using fun γ : MultiIndex n =>
    ext_exists_abs_bound_of_continuous (hdθ γ).continuous (hdθc γ)
  set Ctr : ℝ := ∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ) with hCtrdef
  have hCtr0 : 0 ≤ Ctr :=
    Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))
  have hA0 : 0 ≤ extCompConstK n k M := by
    rw [extCompConstK]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j))
  have hD0 : 0 ≤ Cdet ^ (1 / p.toReal) := Real.rpow_nonneg hCdet0 _
  refine ⟨Ctr * (extCompConstK n k M * Cdet ^ (1 / p.toReal)),
    mul_nonneg hCtr0 (mul_nonneg hA0 hD0), ?_⟩
  intro v hv
  have hv' : MemWkpOn p k Φ.target v := hv.mono_set (Set.subset_univ Φ.target)
  -- ═══ 复合估计（缺口 A 的 `k` 阶版） ═══
  obtain ⟨hcomp, hcomp_le⟩ :=
    ext_exists_wkpENormLoc_comp_le_kck (n := n) hk Φ hΦcd hΦsymmcd hCfun
      ENNReal.ofReal_ne_top hfinT hp1 hp hv' (M := M) hM0 hM
  -- ═══ 截断（`eq:ch05-统一-zeta` 的 `k` 阶形式） ═══
  have hθΦsrc : tsupport θ ⊆ Φ.source := by
    rw [hΦsrc]
    exact fun a ha => ⟨hθs.trans hVsub ha, hθV' ha⟩
  obtain ⟨hJsupp, hJc, hJle⟩ :=
    ext_exists_truncation_jet_le_kcf hp1 Φ.open_source (extWkpJetOf hcomp) hθ hθc hMder0 hMder
  -- ═══ 升到全空间载体，半范数用同一个射流 ═══
  have hφc : HasCompactSupport (fun x => θ x * v (Φ x)) := hθc.mul_right
  have hφs : tsupport (fun x => θ x * v (Φ x)) ⊆ Φ.source :=
    (ext_tsupport_mul_subset_left (A := fun x => v (Φ x)) (ψ := θ)).trans hθΦsrc
  obtain ⟨hglob, hglobeq⟩ :=
    ext_exists_memWkpOn_univ_norm_of_jet_k hp1 Φ.open_source hφc hφs
      (extTruncJetKcf hp1 (extWkpJetOf hcomp) hθ hθc)
      (fun is his => (hJsupp is his).trans hθΦsrc) hJc
  -- ═══ 范数链条 ═══
  have hmono : wkpENorm p k Φ.target v hv'
      ≤ wkpENorm p k Set.univ v hv :=
    ext_wkpENorm_mono_set (Set.subset_univ Φ.target) hv hv'
  have hpow : ENNReal.ofReal (Cdet ^ (1 / p.toReal))
      = ENNReal.ofReal Cdet ^ (1 / p.toReal) :=
    (ENNReal.ofReal_rpow_of_nonneg (x := Cdet) (p := 1 / p.toReal) hCdet0
      (by positivity : (0:ℝ) ≤ 1 / p.toReal)).symm
  have hcomp_le' : wkpENormLoc p k Φ.source (fun x => v (Φ x)) hcomp
      ≤ ENNReal.ofReal (extCompConstK n k M)
          * (ENNReal.ofReal (Cdet ^ (1 / p.toReal))
            * wkpENorm p k Φ.target v hv') := by
    rw [hpow]
    exact hcomp_le
  refine ⟨hglob, ?_⟩
  have hge : wkpENorm p k Set.univ (fun x => θ x * v (Ψ x)) hglob
      = wkpENormLocJet p k Φ.source (extTruncJetKcf hp1 (extWkpJetOf hcomp) hθ hθc) := hglobeq
  rw [hge]
  calc wkpENormLocJet p k Φ.source (extTruncJetKcf hp1 (extWkpJetOf hcomp) hθ hθc)
      ≤ ENNReal.ofReal Ctr * wkpENormLoc p k Φ.source (fun x => v (Φ x)) hcomp := hJle
    _ ≤ ENNReal.ofReal Ctr
          * (ENNReal.ofReal (extCompConstK n k M)
            * (ENNReal.ofReal (Cdet ^ (1 / p.toReal))
              * wkpENorm p k Set.univ v hv)) := by
        refine mul_le_mul' le_rfl ?_
        exact hcomp_le'.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hmono))
    _ = ENNReal.ofReal (Ctr * (extCompConstK n k M * Cdet ^ (1 / p.toReal)))
          * wkpENorm p k Set.univ v hv :=
        ext_ofReal_three_mul hCtr0 hA0 hD0 _

/-! ## 2. 推前（紧支撑情形）

S04k §8.3 的「任务 2 推前」：u ↦ u∘Φ^{-1}。紧支撑时可直接走载体桥
（S00_Carrier 的 extMemWkpOnLoc.memWkpOn_of_hasCompactSupport）把 u 升到
全空间载体 MemWkpOn p k Φ.source，再对卡 Φ.symm 用 S04k 的复合估计
ext_exists_wkpENormLoc_comp_le_kck，最后用 ext_wkpENormLoc_eq_wkpENorm 换回局部半范数。

一般情形（u 的支撑触及 ∂Φ.source，这正是逐片组装所需的形状）不能这样走：
MemWkpOn 要求全空间积分恒等式，对只在 U 上给定弱导数的 u 不成立。
它归结为 extMemWkpOnLoc 的**局部化（黏合）**：见文末 §3。 -/

set_option maxHeartbeats 2000000 in
/-- **推前（紧支撑情形）**：u ∈ W^{k,p}(Φ.source)（笔记载体）、u 紧支撑且
	support u ⊆ Φ.source、Φ 双向 C^k 的卡、|det DΦ| ≤ C 于 Φ.source、
olume Φ.source < ⊤、1 ≤ p < ∞ 时，
u∘Φ^{-1} ∈ W^{k,p}(Φ.target)（笔记载体），且
‖u∘Φ^{-1}‖_{W^{k,p}(Φ.target)} ≤ (#项数)·(1+M+⋯+M^k)·C^{1/p}·‖u‖_{W^{k,p}(Φ.source)}，
常数与 u 无关。 -/
theorem ext_exists_comp_inv_loc_k [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ (k : ℕ∞) (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ (k : ℕ∞) (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ x ∈ Φ.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ) x).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinS : volume Φ.source ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k Φ.source u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ Φ.source)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (y : EuclideanSpace ℝ (Fin n)), y ∈ Φ.target →
        |iterDeriv (fun z => Φ.symm z l) γ y| ≤ M) :
    ∃ hcomp : extMemWkpOnLoc p k Φ.target (fun y => u (Φ.symm y)),
      wkpENormLoc p k Φ.target (fun y => u (Φ.symm y)) hcomp
        ≤ ENNReal.ofReal (extCompConstK n k M)
            * (C ^ (1 / p.toReal) * wkpENormLoc p k Φ.source u hu) := by
  classical
  -- ═══ 载体桥：紧支撑的 u 升到全空间载体 ═══
  have hglob : MemWkpOn p k Set.univ u :=
    extMemWkpOnLoc.memWkpOn_of_hasCompactSupport Φ.open_source hp1 hu hc hs
  have hglob' : MemWkpOn p k Φ.source u := MemWkpOn.mono_set (Set.subset_univ Φ.source) hglob
  -- ═══ 卡取 Φ.symm：源 = Φ.target、靶 = Φ.source ═══
  have hΦ1 : ContDiffOn ℝ 1 (⇑Φ) Φ.source := by
    refine hΦ.of_le ?_
    exact_mod_cast hk
  obtain ⟨hcomp, hle⟩ :=
    ext_exists_wkpENormLoc_comp_le_kck (n := n) hk Φ.symm hΦsymm hΦ1 hC hCtop hfinS hp1 hp
      hglob' (M := M) hM0 hM
  refine ⟨hcomp, ?_⟩
  rw [ext_wkpENormLoc_eq_wkpENorm hp1 Φ.open_source hu hglob']
  exact hle

/-! ## 3. 剩余缺口（extension_exists_norm_gen 的组装）

本节只作说明，不含代码。

### 3.0 已交付

* §1 **拉回** ext_exists_comp_truncation_le_k： ∈ W^{k,p}(ℝⁿ)、θ ∈ C_c^∞ℝⁿ、
  	support θ ⊆ V ⊆ Ψ.source ⇙ θ·(v∘Ψ) ∈ W^{k,p}(ℝⁿ) 且范数被 C‖v‖ 控制。
  这是 S04e 的 ext_exists_comp_truncation_le（缺口 B）的 k 阶版。
* §2 **推前（紧支撑）** ext_exists_comp_inv_loc_k：u ∈ W^{k,p}(Φ.source) 紧支撑、
  	support u ⊆ Φ.source ⇙ u∘Φ^{-1} ∈ W^{k,p}(Φ.target) 且范数被 C‖u‖ 控制。

### 3.1 缺 1：extMemWkpOnLoc 的局部化（黏合）——其余一切的前置

逐片组装的边界片形如 P = θ·(R∘Ψ)，其中 R 是拉平后目标侧开半空间
Ω = Ψ.target ∩ {0 < y_n} 上 w = (θ·u)∘Ψ^{-1} 的反射延拓。需要 R = w 于
Ψ''(U ∩ tsupport θ)，而它在 Ω 中**不是相对紧的**：它逼近 {y_n = 0}
（∂U 在拉平坐标下的像）。逐片 θ 的支撑必含边界点，故 	support θ ⊄ U，
u 在 	support θ ∩ ∂U 上没有任何弱导数信息，于是 §1、§2 都用不上
（二者分别要求 u 为全空间载体、或 	support u ⊆ U）。
S04k §8.2/§8.3 写的路线「θ·u 紧支撑于 U ∩ Φ.source」在组装中不可得。

可行的替代：对每个 θ' ∈ C_c^∞(U)，用 §2 得 w_{θ'} = (θ'·u)∘Ψ^{-1} 在
Ω 上；w_{θ'} = w 于开集 Ψ''(interior{θ' = 1} ∩ U)，这些开集覆盖 Ω。
U ∩ tsupport θ 可逼近 ∂U，故**没有有限**个 θ' 能覆盖它；必须用可数局部有限的
单位分解把一族 w_{θ'} 的弱导数粘成 Ω 上的一族。所需新砖：



证明不需要 Leibniz：取从属于 {Ω i} 的局部有限 ζ_i（∑_i ζ_i = 1 于 Ω），
候选导数 g_α := ∑_i ζ_i·J_i.jet α；对 φ ∈ C_c^∞(Ω)，
∫ w D^αφ = ∑_i ∫ w D^α(ζ_iφ) = (-1)^{|α|} ∑_i ∫ (ζ_i J_i.jet α)φ。
关键原料 S03b_LocallyFinitePoU.exists_smoothPartitionOfUnity_locallyFinite 已交付
（含「每个紧集只与有限多个 spt ζ_i 相交」）；仍需把任意开覆盖细化为 V_i ⊂⊂ Ω 的
ℕ-覆盖（对每个 i 用有限子覆盖把 ζ_i 拆开）。估计 **300–450 行**。

### 3.2 缺 2：达到边界的反射

S04j 的 ext_exists_reflect_local_piece_k 只给 Set.EqOn R w K（K 紧、K ⊆ Ω），
不足以覆盖 Ψ''(U ∩ tsupport θ)（3.1：不相对紧）。

S04i §7 的注给出的**平移绕法**可以给出「R = w 于整个 H⁰ = {0 < y_n}」：
w 紧支撑（support ⊆ Ψ''(tsupport θ)）⇒ w(·-δ e_n) 紧支撑于 {y_n > δ} ⇒
载体桥升到 MemWkpOn p k ℝⁿ ⇒ ext_exists_reflectHalfSpace_memWkp_norm ⇒
平移回来。等式范围：{y_n ≥ -δ} ⊇ H⁰，故 R = w 于 H⁰，正是所需。
所需的平移不变性 MemWkpOn.add_right、ext_wkpENorm_add_right（S04j §2）**已交付**。
估计 **150–200 行**。

### 3.3 缺 3：边界片与组装

由 3.1 得 w ∈ extMemWkpOnLoc p k Ω w（Ω = Ψ.target ∩ {0 < y_n}），
由 3.2 得 R ∈ MemWkpOn p k ℝⁿ、R = w 于 H⁰ ⊇ Ψ''(U ∩ tsupport θ)，
再由 §1 拉回得 P = θ·(R∘Ψ)；P = θ·u 于 U 用 hflat（Ψ''(U ∩ V) = target ∩ H⁺）
与 θ' ≡ 1 于 U ∩ tsupport θ 的取法。估计 **250–300 行**（含常数打包）。
组装本体是 S04i 的 ext_assembly_from_pieces 的直接实例，估计 **120–150 行**。

### 3.4 缺 4：p = ∞

S04k 主定理与本节 §1、§2 都带 hp : p ≠ ⊤（来源：exists_contDiffOn_approx_memWkp
只对 p ≠ ⊤ 成立）。缺 1–3 完成后，p = ∞ 仍缺：
(i) MemWkpOn ⊤ k Ω u → MemWkpOn 2 k Ω u（olume Ω < ⊤，逐阶 L^∞ ⇒ L²）；
(ii) 把 p = 2 的显式公式 (eq:ch05-复合显式) 搬运到 p = ∞ 的逐点估计 (eq:ch05-复合逐点)；
(iii) 常数中 C^{1/p} 在 p = ∞ 时为 1（p.toReal = 0）。
估计 **300–400 行**。

### 3.5 缺 5：固定有界线性算子层（S04k §8.4）

须把逐片构造从「∃ P」改成「u 的**显式**线性公式 + 线性性证明」：
S04i 的 ext_assembly_from_pieces 的 hpiece 只给存在性，须同时加强为
「存在对 u 线性的 P」；S04j 的反射内部用 Classical.choose 取 ρ，也要改成
固定选取（exists_smoothPartitionOfUnity_compact 的 ρ 依赖紧集 K 而非 u，
这一点已经足够，但 S04j 内部还用了 Classical.choose 取 Mder）。
k = 1 的 S04e 与一般 k 都需重写组装骨架。估计 **400–600 行**。

**合计 1500–2100 行**；缺 1 是缺 2–5 中除缺 4(i) 外的全部前置。 -/

end LeanProject.PDE
