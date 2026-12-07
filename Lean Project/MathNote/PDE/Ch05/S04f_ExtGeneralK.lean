import MathNote.PDE.Ch05.S04e_ExtTheorem
import MathNote.PDE.Ch05.S03e_CompWkp

/-!
# 第 5 章 §4 定量扩张定理（一般 `k`）与固定有界线性算子层

对应 LaTeX：`contents/Chapter-05/section-04.tex`

* `theorem:ch05-扩张定理`：L2508–2918
* `\textbf{Step 2}` 局部高阶反射与复合：L2551–2626（`eq:ch05-统一-反射估计`、`eqnhjNHJNJZZZ`）
* `\textbf{Step 3}` 单位分解与整体估计：L2627–2757（`eq:ch05-统一-zeta`、`eq:ch05-统一-smooth估计`）

本文件把 `S04e_ExtTheorem.lean` 的 `k = 1` 组装推到一般 `k`，并给出**固定有界线性算子**形式，
供 §5.9 定理 4 直接写 `u̅' = E(u')`。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 一般 `k` 的复合范数估计（`eq:ch05-复合估计`） | `extCompJetK`、`extCompJetK_le`、`ext_exists_wkpENormLoc_comp_le_k` |
| 一般 `k` 的截断（Leibniz 范数版，`eq:ch05-统一-zeta`） | `extTruncJetK`、`ext_exists_truncation_jet_le_k` |
| 一般 `k` 的射流升级到全空间载体 | `ext_exists_memWkpOn_univ_norm_of_jet_k` |
| 内部片（`i = 0`） | `ext_exists_interior_piece_k` |
| 边界片（推前 + 截断 + 反射 + 拉回） | `ext_chart_piece_norm_k` |
| 主定理的定量形式 | `extension_exists_norm_k` |
| 固定线性算子层 | `extLinOp`、`extLinOp_add`、`ext_exists_linear_ext_op` |
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 一般 `k` 的复合范数估计（`proposition:ch05-复合Wkp` 的定量形式）

`‖u∘Φ‖_{W^{k,p}(W)} ≤ C‖u‖_{W^{k,p}(B)}`，`C` 只依赖 `n, k, p` 与 `Φ` 的导数界。
按笔记的证明（第 1793–2003 行）：

1. 逐项用显式公式 `(eq:ch05-复合显式)`：`D^α(u∘Φ) = ∑_t D^{β_t}u(Φx)·∏_r D^{γ_r}Φ(x)`；
2. 逐项 `L^p` 估计：`∏_r D^{γ_r}Φ` 有界 `M^{|β_t|}`，换元给出 `‖D^β u∘Φ‖ ≤ C^{1/p}‖D^β u‖`；
3. 系数上界求和：项数只依赖 `n, k`，故常数 `= (#项数)·(1+M+⋯+M^k)·C^{1/p}`。 -/

/-- **有界因子不增 `Lᵖ` 范数**（`eLpNorm` 形式）。 -/
theorem ext_eLpNorm_mul_le_of_bound {p : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f ψ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : AEStronglyMeasurable f μ) (hψ : AEStronglyMeasurable ψ μ)
    (h : ∀ᵐ x ∂μ, |ψ x| ≤ M) :
    eLpNorm (fun x => ψ x * f x) p μ ≤ ENNReal.ofReal M * eLpNorm f p μ := by
  have h1 : eLpNorm (fun x => ψ x * f x) p μ ≤ eLpNorm (fun x => M * f x) p μ := by
    refine eLpNorm_mono_ae (hψ.mul hf) ?_
    filter_upwards [h] with x hx
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h2 : eLpNorm (fun x => M * f x) p μ = ENNReal.ofReal M * eLpNorm f p μ := by
    have hsmul : (fun x => M * f x) = M • f := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM]
  rw [← h2]
  exact h1

/-- **单项的 `Lᵖ` 估计**（笔记的逐项换元）：
`‖D^{β}u(Φ·)·∏_r D^{γ_r}Φ‖_{Lᵖ(W)} ≤ M^{|γ|}·C^{1/p}·‖D^β u‖_{Lᵖ(B)}`。 -/
theorem ext_eLpNorm_weakEval_le
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑Φ))
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {k : ℕ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLp : ∀ β : MultiIndex n, β.length ≤ k → MemLp (g β) p (volume.restrict Φ.target))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    {t : CompTermK n} (ht : TermOK k t) :
    eLpNorm (weakEval g (⇑Φ) t) p (volume.restrict Φ.source)
      ≤ ENNReal.ofReal (M ^ t.gammas.length)
          * (C ^ (1 / p.toReal) * eLpNorm (g t.beta) p (volume.restrict Φ.target)) := by
  classical
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Φ.source with hμdef
  have hcomp : MemLp (fun x => g t.beta (Φ x)) p μ := by
    refine lt_of_le_of_lt
      (ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp
        (hgLp t.beta ht.1).aestronglyMeasurable) ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop)
      (hgLp t.beta ht.1).eLpNorm_lt_top
  have hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => CompTermK.phiProd Φ t.gammas x) :=
    CompTermK.contDiff_phiProd hΦ t.gammas
  have hbound : ∀ᵐ x ∂μ, |CompTermK.phiProd Φ t.gammas x| ≤ M ^ t.gammas.length := by
    filter_upwards [ae_restrict_mem Φ.open_source.measurableSet] with x hx
    exact abs_phiProd_le hM0 (fun q hq => hM q.1 (ht.2 q hq).1 (ht.2 q hq).2 q.2 x hx)
  have h1 : eLpNorm (weakEval g (⇑Φ) t) p μ
      = eLpNorm (fun x => CompTermK.phiProd Φ t.gammas x * g t.beta (Φ x)) p μ := by
    refine eLpNorm_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [weakEval, mul_comm]
  rw [h1]
  refine (ext_eLpNorm_mul_le_of_bound (pow_nonneg hM0 _) hcomp.aestronglyMeasurable
    hφcd.continuous.aestronglyMeasurable hbound).trans ?_
  refine mul_le_mul' le_rfl ?_
  exact ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop hp0 hp
    (hgLp t.beta ht.1).aestronglyMeasurable

/-- **复合范数估计的常数**：`(#项数) · (1 + M + ⋯ + M^k)`，只依赖 `n, k, M`。 -/
noncomputable def extCompConstK (n k : ℕ) (M : ℝ) : ℝ :=
  ((∑ α ∈ listsUpTo (n := n) k, (CompTermK.iterTerm α).length : ℕ) : ℝ) *
    (∑ j ∈ Finset.range (k + 1), M ^ j)

/-- **一般 `k` 的复合射流**：`α` 阶取 `(eq:ch05-复合显式)` 的右端
（`D^β u` 取弱导数代表 `wkpRep hu β`）。 -/
noncomputable def extCompJetK
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑Φ))
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Φ.target u)
    {M Mop : ℝ} (hM0 : 0 ≤ M) (hMop0 : 0 ≤ Mop)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    (hMop : ∀ x ∈ Φ.source, ∀ j : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single j 1)‖ ≤ Mop) :
    ExtWkpJet p k Φ.source (fun x => u (Φ x)) where
  jet α := compWkpJet (wkpRep hu) (⇑Φ) α
  nil := by
    funext x
    have hnil : wkpRep hu ([] : MultiIndex n) = u := (wkpRep_spec hu (l := []) (by simp)).1
    simp [compWkpJet, CompTermK.iterTerm, weakEval, hnil]
  memLp α hα := by
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
    have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
    have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
    exact memLp_compWkpJet Φ hΦ hqmp hdet hC hCtop hp0 hp
      (fun β hβ => (wkpRep_spec hu hβ).2) hM0 hM hα
  step is i his :=
    extHasWeakDerivOn_compWkpJet_step Φ hΦ hΦsymm hC hCtop hfinT hp1 hp
      (k := k) (m := is.length) (g := wkpRep hu)
      (fun β hβ => (wkpRep_spec hu hβ).2)
      (fun β hβ l => wkpRep_chain hu β [l] (by simpa using hβ))
      hM0 hMop0 hM hMop (CompTermK.iterTerm is)
      (fun t ht => iterTerm_termOK ht) (by simp only [List.length_cons] at his; omega) i

set_option maxHeartbeats 4000000 in
/-- **一般 `k` 的复合范数估计**（`eq:ch05-复合估计` 的 `k` 阶形式）：
`‖u∘Φ‖_{W^{k,p}(Φ.source)} ≤ (#项数)·(1+M+⋯+M^k)·C^{1/p}·‖u‖_{W^{k,p}(Φ.target)}`，
常数只依赖 `n, k, p, M, C`（与 `u` 无关）。 -/
theorem extCompJetK_le
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑Φ))
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Φ.target u)
    {M Mop : ℝ} (hM0 : 0 ≤ M) (hMop0 : 0 ≤ Mop)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    (hMop : ∀ x ∈ Φ.source, ∀ j : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single j 1)‖ ≤ Mop) :
    wkpENormLocJet p k Φ.source
        (extCompJetK Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hMop0 hM hMop)
      ≤ ENNReal.ofReal (extCompConstK n k M)
          * (C ^ (1 / p.toReal) * wkpENorm p k Φ.target u hu) := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ hΦsymm
  have hqmp := ext_quasiMeasurePreserving_chart Φ hdet
  -- ── 缩写
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Φ.source with hμdef
  set S : ℝ≥0∞ := ∑ β ∈ listsUpTo (n := n) k, eLpNorm (wkpRep hu β) p (volume.restrict Φ.target)
    with hSdef
  set Mk : ℝ := ∑ j ∈ Finset.range (k + 1), M ^ j with hMkdef
  set K : ℝ≥0∞ := ENNReal.ofReal Mk * (C ^ (1 / p.toReal) * S) with hKdef
  have hMk0 : 0 ≤ Mk := Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j)
  have hMkle : ∀ j : ℕ, j ≤ k → M ^ j ≤ Mk := by
    intro j hj
    exact Finset.single_le_sum (f := fun i => M ^ i) (fun i _ => pow_nonneg hM0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  -- 每个 `β` 的 `Lᵖ` 范数都 ≤ `S`
  have hbeta_le : ∀ (β : MultiIndex n), β.length ≤ k →
      eLpNorm (wkpRep hu β) p (volume.restrict Φ.target) ≤ S := by
    intro β hβ
    exact Finset.single_le_sum
      (f := fun l => eLpNorm (wkpRep hu l) p (volume.restrict Φ.target))
      (fun l _ => bot_le) (mem_listsUpTo.mpr hβ)
  -- ── 逐项估计
  have hterm : ∀ (α : MultiIndex n) (t : CompTermK n), α.length ≤ k →
      t ∈ CompTermK.iterTerm α → eLpNorm (weakEval (wkpRep hu) (⇑Φ) t) p μ ≤ K := by
    intro α t hα ht
    have hOK : TermOK k t := (iterTerm_termOK ht).mono hα
    have hlen : t.gammas.length ≤ k := by
      rw [CompTermK.iterTerm_gammas_length ht]
      exact hOK.1
    refine (ext_eLpNorm_weakEval_le Φ hΦ hqmp hdet hC hCtop hp0 hp
      (fun β hβ => (wkpRep_spec hu hβ).2) hM0 hM hOK).trans ?_
    rw [hKdef]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hMkle _ hlen))
      (mul_le_mul' le_rfl (hbeta_le _ hOK.1))
  -- ── 列表和（即 `compWkpJet`）的界
  have hgen : ∀ (L : List (CompTermK n)),
      (∀ t ∈ L, eLpNorm (weakEval (wkpRep hu) (⇑Φ) t) p μ ≤ K) →
      eLpNorm (fun x => (L.map (fun t => weakEval (wkpRep hu) (⇑Φ) t x)).sum) p μ
        ≤ (L.length : ℝ≥0∞) * K := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a as ih =>
        intro h
        have hfun : (fun x => ((a :: as).map
            (fun t => weakEval (wkpRep hu) (⇑Φ) t x)).sum)
            = (weakEval (wkpRep hu) (⇑Φ) a
                + fun x => (as.map (fun t => weakEval (wkpRep hu) (⇑Φ) t x)).sum) := by
          funext x
          simp [List.sum_cons]
        rw [hfun]
        refine (eLpNorm_add_le (p := p) (μ := μ) hp1).trans ?_
        have hlen : ((a :: as).length : ℝ≥0∞) = 1 + (as.length : ℝ≥0∞) := by
          rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
        rw [hlen, add_mul, one_mul]
        exact add_le_add (h a List.mem_cons_self)
          (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))
  -- ── 逐 `α` 的界
  have hα : ∀ (α : MultiIndex n), α.length ≤ k →
      eLpNorm (compWkpJet (wkpRep hu) (⇑Φ) α) p μ
        ≤ ((CompTermK.iterTerm α).length : ℝ≥0∞) * K := by
    intro α hαk
    exact hgen (CompTermK.iterTerm α) (fun t ht => hterm α t hαk ht)
  -- ── 求和
  have hJ : wkpENormLocJet p k Φ.source
      (extCompJetK Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hMop0 hM hMop)
      = ∑ α ∈ listsUpTo (n := n) k, eLpNorm (compWkpJet (wkpRep hu) (⇑Φ) α) p μ := rfl
  rw [hJ]
  calc ∑ α ∈ listsUpTo (n := n) k, eLpNorm (compWkpJet (wkpRep hu) (⇑Φ) α) p μ
      ≤ ∑ α ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm α).length : ℝ≥0∞) * K :=
        Finset.sum_le_sum (fun α hmem => hα α (mem_listsUpTo.mp hmem))
    _ = (∑ α ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm α).length : ℝ≥0∞)) * K := by
        rw [Finset.sum_mul]
    _ = ENNReal.ofReal (extCompConstK n k M) * (C ^ (1 / p.toReal) * S) := by
        have hN : (∑ α ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm α).length : ℝ≥0∞))
            = ENNReal.ofReal ((∑ α ∈ listsUpTo (n := n) k,
                (CompTermK.iterTerm α).length : ℕ) : ℝ) := by
          rw [ENNReal.ofReal_natCast, Nat.cast_sum]
        have hMkC : ENNReal.ofReal (extCompConstK n k M)
            = ENNReal.ofReal ((∑ α ∈ listsUpTo (n := n) k,
                (CompTermK.iterTerm α).length : ℕ) : ℝ) * ENNReal.ofReal Mk := by
          simp only [extCompConstK]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        rw [hN, hKdef, hMkC, ← mul_assoc]
    _ = ENNReal.ofReal (extCompConstK n k M)
          * (C ^ (1 / p.toReal) * wkpENorm p k Φ.target u hu) := by
        have hSeq : wkpENorm p k Φ.target u hu = S := by
          rw [hSdef, wkpENorm_eq_sum_rep hu]
        rw [hSeq]

set_option maxHeartbeats 4000000 in
/-- **`proposition:ch05-复合Wkp` 的定量形式（一般 `k`）**：`u ∈ W^{k,p}(B)`（全空间载体）、
`Φ` 整体 `C^∞`、`Φ^{-1}` 在 `Φ.target` 上 `C¹`、`|det DΦ^{-1}| ≤ C`、`volume B < ⊤` 时，
`u∘Φ ∈ W^{k,p}(W)`（笔记载体），且
`‖u∘Φ‖_{W^{k,p}(W)} ≤ (#项数)·(1+M+⋯+M^k)·C^{1/p}·‖u‖_{W^{k,p}(B)}`，
常数与 `u` 无关。 -/
theorem ext_exists_wkpENormLoc_comp_le_k
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑Φ))
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞} (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Φ.target u)
    {M Mop : ℝ} (hM0 : 0 ≤ M) (hMop0 : 0 ≤ Mop)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Φ.source →
        |iterDeriv (fun y => Φ y l) γ x| ≤ M)
    (hMop : ∀ x ∈ Φ.source, ∀ j : Fin n,
      ‖(fderiv ℝ (⇑Φ) x) (EuclideanSpace.single j 1)‖ ≤ Mop) :
    ∃ hcomp : extMemWkpOnLoc p k Φ.source (fun x => u (Φ x)),
      wkpENormLoc p k Φ.source (fun x => u (Φ x)) hcomp
        ≤ ENNReal.ofReal (extCompConstK n k M)
            * (C ^ (1 / p.toReal) * wkpENorm p k Φ.target u hu) := by
  classical
  refine ⟨(extCompJetK Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hMop0 hM hMop).extMemWkpOnLoc, ?_⟩
  rw [wkpENormLoc_eq_jet Φ.open_source hp1 _
    (extCompJetK Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hMop0 hM hMop)]
  exact extCompJetK_le Φ hΦ hΦsymm hC hCtop hfinT hp1 hp hu hM0 hMop0 hM hMop

/-! ## 2. 一般 `k` 的截断（Leibniz 范数版，`eq:ch05-统一-zeta`）

笔记 L2678–2697：`v_i := ζ_i \overline{u}_i`，Leibniz 公式给出
`D^α v_i = ∑_{β≤α} C(α,β) D^βζ_i · D^{α-β}\overline{u}_i`，
于是 `‖v_i‖_{W^{k,p}} ≤ M_i' ‖\overline{u}_i‖_{W^{k,p}}`，`M_i'` 只依赖 `ζ_i, n, k`。
本节的 `leib θ V α` 就是笔记的和式（`Approximation.lean` 的掩码写法）。 -/

/-- `leib` 的支撑含于截断函数的支撑：每项都带因子 `D^σ θ`。 -/
theorem ext_tsupport_leib_subset {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n) :
    tsupport (leib θ V is) ⊆ tsupport θ := by
  have hsupp : Function.support (leib θ V is) ⊆ tsupport θ := by
    intro x hx
    by_contra hxc
    apply hx
    simp only [leib]
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    have h1 : iterDeriv θ (subIdx is σ) x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun hmem => hxc (tsupport_iterDeriv_subset (subIdx is σ) hmem))
    rw [h1, zero_mul]
  calc tsupport (leib θ V is) = closure (Function.support (leib θ V is)) := rfl
    _ ⊆ tsupport θ := closure_minimal hsupp (isClosed_tsupport θ)

/-- **钳位射流**：`|t| > k` 处置零，使 Leibniz 和所需的整族射流都有 `Lᵖ` 归属。 -/
noncomputable def extClampJet {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω u) :
    MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ :=
  fun t => if t.length ≤ k then J.jet t else 0

/-- 钳位射流在 `|t| ≤ k` 处就是原射流。 -/
theorem extClampJet_of_le {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω u)
    {t : MultiIndex n} (ht : t.length ≤ k) : extClampJet J t = J.jet t := by
  have : extClampJet J t = (if t.length ≤ k then J.jet t else 0) := rfl
  rw [this]
  exact if_pos ht

/-- 钳位射流在 `|t| > k` 处为零。 -/
theorem extClampJet_eq_zero {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω u)
    {t : MultiIndex n} (ht : ¬ t.length ≤ k) : extClampJet J t = 0 := by
  have : extClampJet J t = (if t.length ≤ k then J.jet t else 0) := rfl
  rw [this]
  exact if_neg ht

/-- **一般 `k` 的截断射流**：`α` 阶取 Leibniz 公式 `leib θ (钳位射流) α`。 -/
noncomputable def extTruncJetK {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ω) :
    ExtWkpJet p k Ω (fun x => θ x * u x) where
  jet α := leib θ (extClampJet J) α
  nil := by
    funext x
    rw [leib_nil]
    show θ x * extClampJet J [] x = θ x * u x
    rw [extClampJet_of_le (t := ([] : MultiIndex n)) J (Nat.zero_le k), J.nil]
  memLp α hα :=
    memLp_leib hΩ.measurableSet hθ hθc hθs (fun t => by
      by_cases ht : t.length ≤ k
      · rw [extClampJet_of_le J ht]
        exact J.memLp t ht
      · rw [extClampJet_eq_zero J ht]
        exact MemLp.zero) α
  step is i his := by
    refine extHasWeakDerivOn_leib_step (U := Ω) (k := k) hθ hθs (fun t => ?_)
      (fun t i ht => ?_) i ?_
    · by_cases ht : t.length ≤ k
      · rw [extClampJet_of_le J ht]
        exact J.locallyIntegrableOn hp1 ht
      · rw [extClampJet_eq_zero J ht]
        exact locallyIntegrableOn_zero
    · have ht' : t.length ≤ k := by
        have h2 := ht
        simp only [List.length_cons] at h2
        omega
      rw [extClampJet_of_le J ht', extClampJet_of_le J ht]
      exact J.step t i ht
    · simpa only [List.length_cons] using his

set_option maxHeartbeats 2000000 in
/-- **截断的定量估计（一般 `k`，`eq:ch05-统一-zeta`）**：`θ ∈ C_c^∞(Ω)`、`u ∈ W^{k,p}(Ω)`
（笔记载体）时 `θ·u` 的射流各阶支撑含于 `tsupport θ`，且
`‖θ·u‖_{W^{k,p}(Ω)} ≤ C‖u‖_{W^{k,p}(Ω)}`，`C` 只依赖 `n, k, θ`（与 `u` 无关）。 -/
theorem ext_exists_truncation_jet_le_k {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k Ω u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ω) :
    ∃ (C : ℝ), 0 ≤ C ∧
      (∀ is : MultiIndex n, is.length ≤ k →
        tsupport (leib θ (extClampJet (extWkpJetOf hu)) is) ⊆ tsupport θ) ∧
      wkpENormLocJet p k Ω
          (extTruncJetK hp1 hΩ (extWkpJetOf hu) hθ hθc hθs)
        ≤ ENNReal.ofReal C * wkpENormLoc p k Ω u hu := by
  classical
  set J₀ : ExtWkpJet p k Ω u := extWkpJetOf hu with hJ0
  set V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := extClampJet J₀ with hVdef
  have hdθ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv θ γ) :=
    fun γ => contDiff_iterDeriv hθ γ
  have hdθc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv θ γ) :=
    fun γ => hasCompactSupport_iterDeriv hθc γ
  choose Mder hMder0 hMder using fun γ : MultiIndex n =>
    ext_exists_abs_bound_of_continuous (hdθ γ).continuous (hdθc γ)
  set Ctot : ℝ := ∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ) with hCtotdef
  have hCtot0 : 0 ≤ Ctot :=
    Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))
  have hS : wkpENormLoc p k Ω u hu
      = ∑ is ∈ listsUpTo (n := n) k, eLpNorm (J₀.jet is) p (volume.restrict Ω) := rfl
  have hVle : ∀ t : MultiIndex n, t.length ≤ k →
      eLpNorm (V t) p (volume.restrict Ω) ≤ wkpENormLoc p k Ω u hu := by
    intro t ht
    have h1 : V t = J₀.jet t := by
      rw [hVdef]
      exact extClampJet_of_le J₀ ht
    rw [h1, hS]
    exact Finset.single_le_sum
      (f := fun is => eLpNorm (J₀.jet is) p (volume.restrict Ω))
      (fun is _ => bot_le) (mem_listsUpTo.mpr ht)
  have hterm : ∀ (α : MultiIndex n) (σ : Mask α), α.length ≤ k →
      eLpNorm (fun x => iterDeriv θ (subIdx α σ) x * V (subIdx α (cmask σ)) x)
          p (volume.restrict Ω)
        ≤ ENNReal.ofReal (Mder (subIdx α σ)) * wkpENormLoc p k Ω u hu := by
    intro α σ hα
    have hlen : (subIdx α (cmask σ)).length ≤ k := (subIdx_length_le α _).trans hα
    have hmem : MemLp (V (subIdx α (cmask σ))) p (volume.restrict Ω) := by
      have h1 : V (subIdx α (cmask σ)) = J₀.jet (subIdx α (cmask σ)) := by
        rw [hVdef]
        exact extClampJet_of_le J₀ hlen
      rw [h1]
      exact J₀.memLp _ hlen
    calc eLpNorm (fun x => iterDeriv θ (subIdx α σ) x * V (subIdx α (cmask σ)) x)
          p (volume.restrict Ω)
        ≤ ENNReal.ofReal (Mder (subIdx α σ))
            * eLpNorm (V (subIdx α (cmask σ))) p (volume.restrict Ω) :=
          ext_eLpNorm_mul_le_of_bound (hMder0 _) hmem.aestronglyMeasurable
            (hdθ _).continuous.aestronglyMeasurable.restrict
            (Filter.Eventually.of_forall (hMder _))
      _ ≤ ENNReal.ofReal (Mder (subIdx α σ)) * wkpENormLoc p k Ω u hu :=
          mul_le_mul' le_rfl (hVle _ hlen)
  have hα : ∀ α : MultiIndex n, α.length ≤ k →
      eLpNorm (leib θ V α) p (volume.restrict Ω)
        ≤ ENNReal.ofReal (∑ σ : Mask α, Mder (subIdx α σ)) * wkpENormLoc p k Ω u hu := by
    intro α hα
    have hfun : leib θ V α
        = ∑ σ : Mask α, fun x => iterDeriv θ (subIdx α σ) x * V (subIdx α (cmask σ)) x := by
      funext x
      rw [Finset.sum_apply]
      rfl
    rw [hfun]
    refine (eLpNorm_sum_le (p := p) (μ := volume.restrict Ω)
      (f := fun σ x => iterDeriv θ (subIdx α σ) x * V (subIdx α (cmask σ)) x)
      (s := Finset.univ) hp1).trans ?_
    calc ∑ σ : Mask α, eLpNorm
          (fun x => iterDeriv θ (subIdx α σ) x * V (subIdx α (cmask σ)) x)
          p (volume.restrict Ω)
        ≤ ∑ σ : Mask α, ENNReal.ofReal (Mder (subIdx α σ)) * wkpENormLoc p k Ω u hu :=
          Finset.sum_le_sum (fun σ _ => hterm α σ hα)
      _ = (∑ σ : Mask α, ENNReal.ofReal (Mder (subIdx α σ))) * wkpENormLoc p k Ω u hu :=
          (Finset.sum_mul ..).symm
      _ = ENNReal.ofReal (∑ σ : Mask α, Mder (subIdx α σ)) * wkpENormLoc p k Ω u hu := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ => hMder0 _)]
  refine ⟨Ctot, hCtot0, ?_, ?_⟩
  · intro is _
    exact ext_tsupport_leib_subset _ is
  · have hJ : wkpENormLocJet p k Ω (extTruncJetK hp1 hΩ J₀ hθ hθc hθs)
        = ∑ α ∈ listsUpTo (n := n) k, eLpNorm (leib θ V α) p (volume.restrict Ω) := rfl
    rw [hJ]
    calc ∑ α ∈ listsUpTo (n := n) k, eLpNorm (leib θ V α) p (volume.restrict Ω)
        ≤ ∑ α ∈ listsUpTo (n := n) k,
            ENNReal.ofReal (∑ σ : Mask α, Mder (subIdx α σ)) * wkpENormLoc p k Ω u hu :=
          Finset.sum_le_sum (fun α hmem => hα α (mem_listsUpTo.mp hmem))
      _ = (∑ α ∈ listsUpTo (n := n) k, ENNReal.ofReal (∑ σ : Mask α, Mder (subIdx α σ)))
            * wkpENormLoc p k Ω u hu := (Finset.sum_mul ..).symm
      _ = ENNReal.ofReal Ctot * wkpENormLoc p k Ω u hu := by
          rw [hCtotdef,
            ENNReal.ofReal_sum_of_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))]

end LeanProject.PDE
