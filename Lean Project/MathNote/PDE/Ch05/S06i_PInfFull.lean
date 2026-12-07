import MathNote.PDE.Ch05.S06g_PInfLoc

/-!
# 第 5 章 §5.3／§5.4：`p = ∞` 的**整卡源**局部载体复合（`S06i`）

对应 LaTeX：`contents/Chapter-05/section-03.tex` 的
`proposition:ch05-复合Wkp`（L1792–1830）的 `\textbf{Step 7}`（L1973–1981）、
`section-04.tex` 的 `theorem:ch05-扩张定理`（L2508–2918）的 `p = ∞` 情形（L2788–2916）。

## 本文件补的缺口

`S06f` 把 `p = ∞` 的复合做到了**全空间载体**（`s06f_compJetKck_top`），
`S06g` 把带**截断**的局部载体版（`s06g_comp_trunc_loc_top`）做完，
`S06h` 用 `q → ∞` 取极限绕过了截断，但其陈述带有笔记没有的假设
（`U` 有界、`∂U` 为 `C¹`、`|det DΘ⁻¹|` 的**整体**界 `Cdet`），常数也因此含
`Cdet` 与 `volume U`。

本文件给出**不带截断、不加额外假设**的整卡源版本：只要 `u` 在 `U` 上有局部载体
（`extMemWkpOnLoc ⊤ k U u`）、`Θ` 是双向 `C^k` 的卡、`Θ.target ⊆ U`，
就有 `u∘Θ ∈ W^{k,∞}(Θ.source)`，且

`‖u∘Θ‖_{W^{k,∞}(Θ.source)} ≤ C(n,k,M)·‖u‖_{W^{k,∞}(U)}`，

其中 `C(n,k,M) = extCompConstK n k M`（**不**含 `Cdet`、不含 `volume U`）。

## 与笔记的假设对照

笔记假设「`W, B` 有界开」「`M` 同时控制 `D^αΦ` 与 `D^αΨ`（`1 ≤ |α| ≤ k`）」。
这两条在 Step 7 里只通过两件事起作用：

* `volume B < ⊤`（把 `W^{k,∞}` 降到 `W^{k,2}` 用）；
* `|det DΨ|` 有界（`p = 2` 的换元公式用）。

本文件的证明把这两件事**在证明内部**从「相对紧的开片」得到（每个试验函数的支撑
可以加厚成一个相对紧开集 `V`，`closure V ⊆ Θ.source`，于是 `Θ '' closure V` 紧、
`volume Ψ.target < ⊤`、`|det DΨ|` 在其上有界），所以它们不必出现在陈述里；
陈述因此比笔记强（假设更少），常数与笔记一致（只依赖 `n,k,M`）。

## 路线（`S06f` 文件头给出的三步）

1. **§1**：逐点界 `(eq:ch05-复合逐点)`（`s06f_compWkpJet_abs_le`）作用在显式射流
   `compWkpJet g Θ α` 上得 `L^∞` 界；把 `|D^β u| ≤ ‖D^β u‖_{L^∞}` 从 `U` 搬到
   `Θ.source` 用**拟测度保持**（`ext_quasiMeasurePreserving_chart`），
   即 `NOTES_ISSUES.md` 第 44 条的「`Φ⁻¹` 把零测集映为零测集」。
2. **§2**：对每个试验函数把问题**局部化**到相对紧开片 `Ψ = Θ|_{V}`，
   在 `Ψ` 上用 `p = 2` 的射流（`extCompJetKck`）与弱导数 a.e. 唯一性
   （`ExtWkpJet.eq_jet_of_ae_eq`）把显式公式与 `p = 2` 射流对齐，
   从而得到显式射流的单步弱导数恒等式。
3. **§3**：把 §1、§2 组装成 `ExtWkpJet ⊤ k Θ.source (u∘Θ)` 并估计半范数。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 射流限制到更小的开集 | `s06i_restrict_jet` |
| 测度单调时的 a.e. 传递 | `s06i_ae_of_ae_of_le` |
| 代表族逐点相同时复合射流相同 | `s06i_compWkpJet_congr_point` |
| 复合射流的强可测性 | `s06i_aestronglyMeasurable_compWkpJet` |
| 系数和 `∑_α C_α ≤ extCompConstK` | `s06i_coef_sum_le` |
| **显式复合射流的 `L^∞` 界** | `s06i_compWkpJet_memLp_top` |
| **显式复合射流的单步弱导数** | `s06i_compWkpJet_step_loc_top` |
| **局部载体复合射流（整卡源，`p = ∞`）** | `s06iCompJetLocTop` |
| **局部载体复合估计（整卡源，`p = ∞`，定量）** | `s06i_compJet_loc_top`、`s06i_comp_loc_top` |
-/

open MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 0. 工具 -/

/-- **射流限制到更小的开集**：分量不变，`L^p` 归属与弱导数恒等式都沿包含关系收缩。 -/
noncomputable def s06i_restrict_jet {p : ℝ≥0∞} {k : ℕ}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (J : ExtWkpJet p k Ω u) (h : Ω' ⊆ Ω) : ExtWkpJet p k Ω' u where
  jet := J.jet
  nil := J.nil
  memLp is his := (J.memLp is his).mono_measure (Measure.restrict_mono h le_rfl)
  step is i his := (J.step is i his).mono h

/-- **测度单调时的 a.e. 传递**：`μ ≤ ν` 且 `p` 在 `ν` 上 a.e. 成立，则 `p` 在 `μ` 上 a.e. 成立。 -/
theorem s06i_ae_of_ae_of_le {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (h : μ ≤ ν)
    {p : EuclideanSpace ℝ (Fin n) → Prop} (hp : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂μ, p x :=
  Filter.Eventually.filter_mono (MeasureTheory.ae_mono h) hp

/-- **代表族逐点相同时复合射流的值相同**：若 `g₁ β` 与 `g₂ β` 在 `Θ x` 处对一切
`|β| ≤ k` 取同值，则 `compWkpJet g₁ Θ α x = compWkpJet g₂ Θ α x`（`|α| ≤ k`）。

这是 `(eq:ch05-复合显式)` 右端的「逐点只依赖各阶导数值」性质：
`compWkpJet` 是有限和，每一项含因子 `g β (Θ x)` 且 `|β| ≤ |α| ≤ k`。 -/
theorem s06i_compWkpJet_congr_point {k : ℕ}
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {g₁ g₂ : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {α : MultiIndex n}
    (hα : α.length ≤ k) {x : EuclideanSpace ℝ (Fin n)}
    (h : ∀ β : MultiIndex n, β.length ≤ k → g₁ β (⇑Θ x) = g₂ β (⇑Θ x)) :
    compWkpJet g₁ (⇑Θ) α x = compWkpJet g₂ (⇑Θ) α x := by
  classical
  -- 差射流的每一项都含一个在 `Θ x` 处取零的 `u`-因子
  have hzero : compWkpJet (fun β y => g₁ β y - g₂ β y) (⇑Θ) α x = 0 := by
    have hz : ∀ t ∈ CompTermK.iterTerm α,
        weakEval (fun β y => g₁ β y - g₂ β y) (⇑Θ) t x = 0 := by
      intro t ht
      have hOK : TermOK k t := (iterTerm_termOK ht).mono hα
      have hb : t.beta.length ≤ k := hOK.1
      show (g₁ t.beta (⇑Θ x) - g₂ t.beta (⇑Θ x))
        * CompTermK.phiProd (⇑Θ) t.gammas x = 0
      rw [h t.beta hb, sub_self, zero_mul]
    show ((CompTermK.iterTerm α).map
      (fun t => weakEval (fun β y => g₁ β y - g₂ β y) (⇑Θ) t x)).sum = 0
    rw [List.map_congr_left hz]
    simp
  have hsub := congrFun (ext_compWkpJet_sub g₁ g₂ (⇑Θ) α) x
  linarith [hsub, hzero]

/-! ## 1. 显式复合射流的强可测性与 `L^∞` 界

`(eq:ch05-复合逐点)`（`s06f_compWkpJet_abs_le`）是**逐点**不等式；要把它变成
`L^∞` 界，需要把 `|D^β u(y)| ≤ ‖D^β u‖_{L^∞}`（在 `U` 上 a.e.）搬到 `Θ.source` 上。
这正是 `NOTES_ISSUES.md` 第 44 条：必须知道 `Θ⁻¹` 把零测集映为零测集，
即 `ext_quasiMeasurePreserving_chart` 给出的拟测度保持性。 -/

/-- **复合射流的强可测性**：`g β` 在 `Θ.target` 上强可测、`Θ` 拟测度保持时，
`compWkpJet g Θ α` 在 `Θ.source` 上强可测（`|α| ≤ k`）。 -/
theorem s06i_aestronglyMeasurable_compWkpJet {k : ℕ}
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hqmp : QuasiMeasurePreserving (⇑Θ) (volume.restrict Θ.source) (volume.restrict Θ.target))
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ β : MultiIndex n, β.length ≤ k →
      AEStronglyMeasurable (g β) (volume.restrict Θ.target))
    {α : MultiIndex n} (hα : α.length ≤ k) :
    AEStronglyMeasurable (compWkpJet g (⇑Θ) α) (volume.restrict Θ.source) := by
  classical
  -- 各阶代表在源侧强可测
  have hgmeas : ∀ β : MultiIndex n, β.length ≤ k →
      AEStronglyMeasurable (fun x => g β (⇑Θ x)) (volume.restrict Θ.source) :=
    fun β hβ => (hg β hβ).comp_quasiMeasurePreserving hqmp
  -- `Φ`-因子乘积在源侧强可测（连续）
  have hphimeas : ∀ (gs : List (MultiIndex n × Fin n)), (∀ p ∈ gs, p.1.length ≤ k) →
      AEStronglyMeasurable (fun x => CompTermK.phiProd (⇑Θ) gs x) (volume.restrict Θ.source) := by
    intro gs hgs
    have h1 : ContDiffOn ℝ (((0 : ℕ)) : ℕ∞) (fun x => CompTermK.phiProd (⇑Θ) gs x) Θ.source :=
      ext_contDiffOn_phiProd Θ.open_source hΘ gs 0 (fun p hp => by simpa using hgs p hp)
    exact h1.continuousOn.aestronglyMeasurable Θ.open_source.measurableSet
  -- 单项强可测
  have hterm : ∀ t ∈ CompTermK.iterTerm α,
      AEStronglyMeasurable (weakEval g (⇑Θ) t) (volume.restrict Θ.source) := by
    intro t ht
    have hOK : TermOK k t := (iterTerm_termOK ht).mono hα
    exact (hgmeas t.beta hOK.1).mul
      (hphimeas t.gammas (fun p hp => (hOK.2 p hp).2))
  -- 项表上的和强可测
  have hsum : ∀ (L : List (CompTermK n)), (∀ t ∈ L,
      AEStronglyMeasurable (weakEval g (⇑Θ) t) (volume.restrict Θ.source)) →
      AEStronglyMeasurable (fun x => (L.map (fun t => weakEval g (⇑Θ) t x)).sum)
        (volume.restrict Θ.source) := by
    intro L
    induction L with
    | nil =>
        intro _
        simpa using aestronglyMeasurable_const (μ := volume.restrict Θ.source) (b := (0 : ℝ))
    | cons t L ih =>
        intro hL
        have h1 : AEStronglyMeasurable (weakEval g (⇑Θ) t) (volume.restrict Θ.source) :=
          hL t List.mem_cons_self
        have h2 := ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))
        have hfun : (fun x => ((t :: L).map (fun s => weakEval g (⇑Θ) s x)).sum)
            = (weakEval g (⇑Θ) t + fun x => (L.map (fun s => weakEval g (⇑Θ) s x)).sum) := by
          funext x
          simp only [List.map_cons, List.sum_cons, Pi.add_apply]
        rw [hfun]
        exact h1.add h2
  exact hsum (CompTermK.iterTerm α) hterm

/-- **系数和**：`∑_{|α| ≤ k} C_α ≤ extCompConstK n k M`，其中
`C_α = s06f_coef M α = ∑_{t ∈ iterTerm α} M^{|γ¹|+⋯|γ^{|β|}|}`。

（与 `S06f` 的 `s06f_compJetKck_top` 内的同名局部估计逐行相同，这里提为独立引理，
供本文件与后续使用。） -/
theorem s06i_coef_sum_le {M : ℝ} (hM0 : 0 ≤ M) {k : ℕ} :
    (∑ α ∈ listsUpTo (n := n) k, s06f_coef M α) ≤ extCompConstK n k M := by
  classical
  set Mk : ℝ := ∑ j ∈ Finset.range (k + 1), M ^ j with hMkdef
  have hMkle : ∀ j : ℕ, j ≤ k → M ^ j ≤ Mk := by
    intro j hj
    rw [hMkdef]
    exact Finset.single_le_sum (f := fun i => M ^ i) (fun i _ => pow_nonneg hM0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hcoef : ∀ (α : MultiIndex n), α.length ≤ k →
      s06f_coef M α ≤ ((CompTermK.iterTerm α).length : ℝ) * Mk := by
    intro α hα
    rw [s06f_coef]
    calc ((CompTermK.iterTerm α).map (fun t => M ^ t.gammas.length)).sum
        ≤ ((CompTermK.iterTerm α).map (fun _ => Mk)).sum := by
          refine List.sum_le_sum (fun t ht => ?_)
          have h1 : t.gammas.length = t.beta.length := CompTermK.iterTerm_gammas_length ht
          have h2 : t.beta.length ≤ α.length := CompTermK.iterTerm_beta_length ht
          rw [h1]
          exact hMkle t.beta.length (le_trans h2 hα)
      _ = ((CompTermK.iterTerm α).length : ℝ) * Mk := s06f_list_sum_const _ _
  calc (∑ α ∈ listsUpTo (n := n) k, s06f_coef M α)
      ≤ ∑ α ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm α).length : ℝ) * Mk :=
        Finset.sum_le_sum (fun α hα => hcoef α (mem_listsUpTo.mp hα))
    _ = (∑ α ∈ listsUpTo (n := n) k, ((CompTermK.iterTerm α).length : ℝ)) * Mk := by
        rw [Finset.sum_mul]
    _ = ((∑ α ∈ listsUpTo (n := n) k, (CompTermK.iterTerm α).length : ℕ) : ℝ) * Mk := by
        rw [Nat.cast_sum]
    _ = extCompConstK n k M := by
        rw [extCompConstK, hMkdef]

set_option maxHeartbeats 2000000 in
/-- **显式复合射流的 `L^∞` 界**（`(eq:ch05-复合逐点)` 的 `L^∞` 形式）：

设 `g β` 在 `U` 上 `L^∞`（`U ⊇ Θ.target`）、`Θ` 是双向 `C¹` 的卡、`Θ` 的 `1..k` 阶导数
被 `M` 控制。则对 `|α| ≤ k`，`compWkpJet g Θ α ∈ L^∞(Θ.source)` 且

`‖compWkpJet g Θ α‖_{L^∞(Θ.source)} ≤ C_α · ∑_{|β| ≤ k} ‖g β‖_{L^∞(U)}`。

证明分步与笔记 `\textbf{Step 7}` 第二段（L1979–1991）的对应：

| Lean 步骤 | 笔记对应 |
|---|---|
| `hgmeas`、`hphimeas`、`hterm`、`hsum`（强可测性） | 笔记未单列（`u∘Φ` 的弱导数可测性由 `L^∞` 归属隐含）；此处由「`g β` 的强可测性沿拟测度保持拉回」与 `phiProd` 的连续性给出 |
| `haeβ`（`|g β (Θx)| ≤ ‖g β‖_{L^∞(U)}` a.e.） | L1979–1985：正是第 44 条的修正（`N_β` 零测、`N := ⋃_β Φ^{-1}(N_β)` 零测） |
| `hsumBound` + `hbdd`（把 `(eq:ch05-复合逐点)` 用于显式公式） | L1986–1991：「于是由 `eq:ch05-复合逐点` 式，得 `|D^α(u∘Φ)(x)| ≤ C_α ∑ ‖D^βu‖_{L^∞(B)}`，a.e. `x ∈ W`」 |
| `memLp_top_of_bound`、`eLpNormEssSup_le_of_ae_eNorm_bound` | L1991：「于是 `u∘Φ ∈ W^{k,∞}(W)`」（各阶在 `L^∞` 中） | -/
theorem s06i_compWkpJet_memLp_top {k : ℕ}
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ β : MultiIndex n, β.length ≤ k → MemLp (g β) ⊤ (volume.restrict U))
    {α : MultiIndex n} (hα : α.length ≤ k) :
    MemLp (compWkpJet g (⇑Θ) α) ⊤ (volume.restrict Θ.source) ∧
      eLpNorm (compWkpJet g (⇑Θ) α) ⊤ (volume.restrict Θ.source)
        ≤ ENNReal.ofReal (s06f_coef M α)
            * ∑ β ∈ listsUpTo (n := n) k, eLpNorm (g β) ⊤ (volume.restrict U) := by
  classical
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Θ hΘsymm
  have hqmp := ext_quasiMeasurePreserving_chart Θ hdet
  set S : ℝ≥0∞ := ∑ β ∈ listsUpTo (n := n) k, eLpNorm (g β) ⊤ (volume.restrict U) with hSdef
  have hStop : S ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr (fun β hβ => (hg β (mem_listsUpTo.mp hβ)).eLpNorm_lt_top)).ne
  have hcoef0 : 0 ≤ s06f_coef M α := s06f_coef_nonneg hM0 α
  -- ── 强可测性：`g β` 先收缩到 `Θ.target`，再沿拟测度保持拉回 ──
  have hmeas : AEStronglyMeasurable (compWkpJet g (⇑Θ) α) (volume.restrict Θ.source) :=
    s06i_aestronglyMeasurable_compWkpJet Θ hΘ hqmp
      (fun β hβ =>
        (MemLp.mono_measure (Measure.restrict_mono hTU le_rfl) (hg β hβ)).aestronglyMeasurable)
      hα
  -- ── 各阶代表的 `L^∞` 界搬到 `Θ.source`（第 44 条） ──
  have haeβ : ∀ β ∈ listsUpTo (n := n) k, ∀ᵐ x ∂(volume.restrict Θ.source),
      |g β (⇑Θ x)| ≤ (eLpNorm (g β) ⊤ (volume.restrict U)).toReal := by
    intro β hβ
    have h2 : ∀ᵐ y ∂(volume.restrict Θ.target),
        |g β y| ≤ (eLpNorm (g β) ⊤ (volume.restrict U)).toReal :=
      s06i_ae_of_ae_of_le (Measure.restrict_mono hTU le_rfl)
        (s06f_ae_abs_le_eLpNorm_toReal (hg β (mem_listsUpTo.mp hβ)))
    exact hqmp.ae h2
  have hsumBound : ∀ᵐ x ∂(volume.restrict Θ.source),
      (∑ β ∈ listsUpTo (n := n) k, |g β (⇑Θ x)|) ≤ S.toReal := by
    filter_upwards [(Finset.eventually_all (listsUpTo (n := n) k)).mpr haeβ] with x hx
    have h1 : (∑ β ∈ listsUpTo (n := n) k, |g β (⇑Θ x)|)
        ≤ ∑ β ∈ listsUpTo (n := n) k,
            (eLpNorm (g β) ⊤ (volume.restrict U)).toReal :=
      Finset.sum_le_sum (fun β hβ => hx β hβ)
    have h2 : S.toReal = ∑ β ∈ listsUpTo (n := n) k,
        (eLpNorm (g β) ⊤ (volume.restrict U)).toReal := by
      rw [hSdef]
      exact ENNReal.toReal_sum (fun β hβ => (hg β (mem_listsUpTo.mp hβ)).eLpNorm_lt_top.ne)
    rw [h2]
    exact h1
  -- ── 逐点界 + 求和界 ──
  have hbdd : ∀ᵐ x ∂(volume.restrict Θ.source),
      ‖compWkpJet g (⇑Θ) α x‖ ≤ s06f_coef M α * S.toReal := by
    filter_upwards [hsumBound, ae_restrict_mem Θ.open_source.measurableSet] with x hxs hx
    have h1 := s06f_compWkpJet_abs_le (k := k) (g := g) Θ hM0 hM hα hx
    rw [Real.norm_eq_abs]
    calc |compWkpJet g (⇑Θ) α x|
        ≤ s06f_coef M α * (∑ β ∈ listsUpTo (n := n) k, |g β (⇑Θ x)|) := h1
      _ ≤ s06f_coef M α * S.toReal := mul_le_mul_of_nonneg_left hxs hcoef0
  refine ⟨memLp_top_of_bound hmeas _ hbdd, ?_⟩
  rw [eLpNorm_exponent_top hmeas]
  calc eLpNormEssSup (compWkpJet g (⇑Θ) α) (volume.restrict Θ.source)
      ≤ ENNReal.ofReal (s06f_coef M α * S.toReal) :=
        eLpNormEssSup_le_of_ae_eNorm_bound (by
          filter_upwards [hbdd] with x hx
          have hx' : |compWkpJet g (⇑Θ) α x| ≤ s06f_coef M α * S.toReal := by
            rwa [Real.norm_eq_abs] at hx
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal hx')
    _ = ENNReal.ofReal (s06f_coef M α) * S := by
        rw [ENNReal.ofReal_mul hcoef0, ENNReal.ofReal_toReal hStop]

/-! ## 2. 显式复合射流的单步弱导数（整卡源，`p = ∞`）

笔记 `\textbf{Step 7}` 的第二段（`section-03.tex` L1973–1981）：`p = ∞` 的弱导数
关系本身与 `p` 无关，故可以**从** `p = 2` 的射流「借」过来。具体做法：

给定试验函数 `φ`（`tsupport φ` 紧、含于 `Θ.source`），把问题**局部化**到
`V := thickening ε (tsupport φ)`（`closure V ⊆ Θ.source` 相对紧）。在受限卡
`Ψ := Θ|_V` 上：

* `Ψ.target ⊆ Θ '' closure V` 相对紧，故 `volume Ψ.target < ⊤`、`|det DΨ| ≤ Cdet`；
* 取 `ρ ∈ C_c^∞(U)` 在 `Θ '' closure V` 的一个邻域上 `≡ 1`，则 `ρ·u` 有全空间载体
  （`s06f_truncation_univ`），在 `Ψ.target` 上有 `W^{k,2}` 载体；
* `p = 2` 的射流 `extCompJetKck` 给出 `extHasWeakDerivOn (compWkpJet wkpRep is)
  (compWkpJet wkpRep (i::is)) Ψ.source i`；
* 由于在 `Ψ.target` 上 `ρ·u = u`，两个射流的代表逐阶 a.e. 相等
  （`ExtWkpJet.eq_jet_of_ae_eq`），沿拟测度保持拉回 `Ψ.source`（第 44 条），
  再用 `extHasWeakDerivOn.congr_restrict` 换成显式公式 `compWkpJet g Θ ·`；
* `tsupport φ ⊆ Ψ.source`，故恒等式对 `φ` 成立。

`φ` 任意，故结论在整卡源 `Θ.source` 上成立。 -/

set_option maxHeartbeats 4000000 in
/-- **显式复合射流的单步弱导数**（整卡源，`p = ∞`）：`u` 在 `U` 上有局部载体
（`Θ.target ⊆ U`）、`Θ` 双向 `C^k`、`1 ≤ k` 时，显式公式的各阶代表沿 `Θ.source`
构成弱导数链：

`D_i(compWkpJet g Θ is) = compWkpJet g Θ (i :: is)`（在 `Θ.source` 上，`g` 取
`u` 的局部射流代表，`|i :: is| ≤ k`）。

证明分步与笔记 `\textbf{Step 7}`（L1973–1981）的对应：

| Lean 步骤 | 笔记对应 |
|---|---|
| `A` 局部化到相对紧开片 `V`、`Ψ = Θ|_{V}` | Lean 编码：笔记在全 `W` 上做；此处须把局部载体换成全空间载体，故局部化（不改结论） |
| `B` 紧集 `Θ '' closure V`、`det` 界、`volume Ψ.target < ⊤` | 笔记的「`B` 有界」「`M` 控制 `D^αΨ`」（此处由相对紧性在内部给出） |
| `C` 截断 `ρ ∈ C_c^∞(U)`，`ρ ≡ 1` 于 `Θ '' closure V` 邻域 | Lean 编码（同上） |
| `D` `ρ·u` 的全空间载体 → `Ψ.target` 上的 `W^{k,2}` 载体 | L1973–1974「设 `u ∈ W^{k,∞}(B)`，则 `u ∈ W^{k,2}(B)`」 |
| `E` `p = 2` 的复合射流 `extCompJetKck` | L1974–1976「由 Step 5–6（取 `p=2`），`u∘Φ ∈ W^{k,2}(W)`」 |
| `F` `ExtWkpJet.eq_jet_of_ae_eq`：两个射流逐阶 a.e. 相等 | L1976–1977「`D^α(u∘Φ)` 与 `eq:ch05-复合显式` 的右端 `g_α` 几乎处处相等」 |
| `G` 沿拟测度保持拉回（`hqmpΨ.ae`） | L1979–1985（`NOTES_ISSUES.md` 第 44 条）：取 `g = 1_{N_β}` 代入换元公式，得 `Φ⁻¹` 把零测集映为零测集 |
| `H` `congr_restrict` 换成显式公式 | L1975–1976「弱导数关系与 `p` 无关」 |

笔记没有单独写出「两个射流的代表 a.e. 相等」这一步（它直接对 `u` 用 Step 5–6）；
Lean 里 `u` 只有局部载体，故用截断 `ρ·u` 造 `p = 2` 射流，再在 `ρ ≡ 1` 的开片上用
a.e. 唯一性（`ExtWkpJet.eq_jet_of_ae_eq`）对齐——这是编码层面的差异，不是笔记的问题。 -/
theorem s06i_compWkpJet_step_loc_top {k : ℕ} (hk : 1 ≤ k)
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ k U u)
    {is : MultiIndex n} (his1 : is.length + 1 ≤ k) (i : Fin n) :
    extHasWeakDerivOn (compWkpJet ((extWkpJetOf hu).jet) (⇑Θ) is)
      (compWkpJet ((extWkpJetOf hu).jet) (⇑Θ) (i :: is)) Θ.source i := by
  classical
  set g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := (extWkpJetOf hu).jet with hgdef
  intro φ hφcd hφc hφsub
  -- ═══ A. 局部化：`V = thickening ε (tsupport φ)` 相对紧于 `Θ.source` ═══
  obtain ⟨ε, hε0, hε⟩ := hφc.isCompact.exists_cthickening_subset_open Θ.open_source hφsub
  set V : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport φ) with hVdef
  have hVopen : IsOpen V := Metric.isOpen_thickening
  have hKsubV : tsupport φ ⊆ V := Metric.self_subset_thickening hε0 _
  have hclV : closure V ⊆ Θ.source :=
    (Metric.closure_thickening_subset_cthickening ε _).trans hε
  have hclVcpt : IsCompact (closure V) :=
    (hφc.isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening ε _)
  set Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    Θ.restrOpen V hVopen with hΨdef
  have hΨcoe : ⇑Ψ = ⇑Θ := rfl
  have hΨsrc : Ψ.source = Θ.source ∩ V := by
    rw [hΨdef, OpenPartialHomeomorph.restrOpen_source]
  have hφΨ : tsupport φ ⊆ Ψ.source := by
    rw [hΨsrc]
    exact fun x hx => ⟨hφsub hx, hKsubV hx⟩
  have hΨtgt : Ψ.target = Θ.target ∩ ⇑Θ.symm ⁻¹' V := by
    rw [hΨdef, OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target]
    rfl
  have hΨtgtK : Ψ.target ⊆ ⇑Θ '' closure V := by
    intro y hy
    rw [hΨtgt] at hy
    exact ⟨Θ.symm y, subset_closure hy.2, Θ.right_inv hy.1⟩
  -- ═══ B. 目标侧：紧集、行列式界、体积有限、`C^k` / `C¹` ═══
  set Kd : Set (EuclideanSpace ℝ (Fin n)) := ⇑Θ '' closure V with hKddef
  have hKdcpt : IsCompact Kd := hclVcpt.image_of_continuousOn (hΘ.continuousOn.mono hclV)
  have hKdT : Kd ⊆ Θ.target := by
    rw [hKddef, ← OpenPartialHomeomorph.image_source_eq_target]
    exact Set.image_mono hclV
  obtain ⟨Cdet, hCdet0, hCdet⟩ :=
    ext_exists_det_fderiv_bound Θ.open_target hΘsymm hKdcpt hKdT
  have hCfun : ∀ y ∈ Ψ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Ψ.symm) y).det| ≤ ENNReal.ofReal Cdet := by
    intro y hy
    have hy' : y ∈ Ψ.target := by rwa [OpenPartialHomeomorph.symm_source] at hy
    have hs : ⇑Ψ.symm = ⇑Θ.symm := rfl
    rw [hs]
    exact ENNReal.ofReal_le_ofReal (hCdet y (hΨtgtK hy'))
  have hfinΨ : volume Ψ.target ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hΨtgtK) hKdcpt.measure_lt_top)
  have hΨcd : ContDiffOn ℝ (k : ℕ∞) (⇑Ψ) Ψ.source := by
    rw [hΨcoe]
    exact hΘ.mono (by rw [hΨsrc]; exact Set.inter_subset_left)
  have hΨsymmcd : ContDiffOn ℝ 1 (⇑Ψ.symm) Ψ.target := by
    have hs : ⇑Ψ.symm = ⇑Θ.symm := rfl
    rw [hs]
    exact hΘsymm.mono (by rw [hΨtgt]; exact Set.inter_subset_left)
  have hMΨ : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source →
        |iterDeriv (fun y => (⇑Ψ y).ofLp l) γ x| ≤ M := by
    intro γ hγ1 hγk l x hx
    rw [hΨsrc] at hx
    exact hM γ hγ1 hγk l x hx.1
  have hTUΨ : Ψ.target ⊆ U := hΨtgtK.trans (fun y hy => hTU (hKdT hy))
  -- ═══ C. 截断 `ρ ∈ C_c^∞(U)`，`ρ ≡ 1` 于 `Θ '' closure V` 的邻域 ═══
  obtain ⟨Wρ, -, hKWρ, -, ρ, hρcd, hρc, hρsU, -, -, hρone⟩ :=
    exists_smoothPartitionOfUnity_compact hUo hKdcpt (fun y hy => hTU (hKdT hy))
  have hρΨtgt : ∀ y ∈ Ψ.target, ρ y = 1 := fun y hy => hρone y (hKWρ (hΨtgtK hy))
  -- ═══ D. `ρ·u` 的全空间载体 → `Ψ.target` 上的 `W^{k,2}` 载体 ═══
  obtain ⟨Cρ, hCρ0, hρu⟩ :=
    ext_exists_interior_piece_k (p := ⊤) le_top hUo hρcd hρc hρsU
  obtain ⟨hρu_univ, -⟩ := hρu u hu
  have hρu2 : MemWkpOn (ENNReal.ofReal 2) k Ψ.target (fun x => ρ x * u x) :=
    s06f_memWkpOn_finite_of_top (q := 2) (by norm_num) hfinΨ
      (hρu_univ.mono_set (Set.subset_univ _))
  -- ═══ E. `p = 2` 的复合射流 ═══
  have hp2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hp2top : ENNReal.ofReal 2 ≠ ⊤ := ENNReal.ofReal_ne_top
  let J2 : ExtWkpJet (ENNReal.ofReal 2) k Ψ.source (fun x => (fun y => ρ y * u y) (⇑Ψ x)) :=
    extCompJetKck hk Ψ hΨcd hΨsymmcd hCfun ENNReal.ofReal_ne_top hfinΨ hp2 hp2top hρu2 hM0 hMΨ
  -- ═══ F. 代表对齐：在 `Ψ.target` 上 `ρ·u = u`，故两个射流逐阶 a.e. 相等 ═══
  have hρuae : (fun x => ρ x * u x) =ᵐ[volume.restrict Ψ.target] u := by
    filter_upwards [ae_restrict_mem Ψ.open_target.measurableSet] with y hy
    show ρ y * u y = u y
    rw [hρΨtgt y hy, one_mul]
  have hrep : ∀ β : MultiIndex n, β.length ≤ k →
      wkpRep hρu2 β =ᵐ[volume.restrict Ψ.target] g β := by
    intro β hβ
    have h := ExtWkpJet.eq_jet_of_ae_eq Ψ.open_target hp2 le_top hρuae
      (extWkpJetOfMemWkp hρu2) (s06i_restrict_jet (extWkpJetOf hu) hTUΨ) β hβ
    simpa only [s06i_restrict_jet, extWkpJetOfMemWkp, wkpRep, hgdef] using h
  -- ═══ G. 沿拟测度保持拉回 `Ψ.source`（第 44 条）═══
  have hdetΨ := ext_hasFDerivAt_symm_of_contDiffOn Ψ hΨsymmcd
  have hqmpΨ := ext_quasiMeasurePreserving_chart Ψ hdetΨ
  have hjetae : ∀ (α : MultiIndex n), α.length ≤ k →
      compWkpJet (wkpRep hρu2) (⇑Ψ) α =ᵐ[volume.restrict Ψ.source] compWkpJet g (⇑Ψ) α := by
    intro α hα
    have hpull : ∀ᵐ x ∂(volume.restrict Ψ.source),
        ∀ β ∈ listsUpTo (n := n) k, wkpRep hρu2 β (⇑Ψ x) = g β (⇑Ψ x) :=
      (Finset.eventually_all (listsUpTo (n := n) k)).mpr
        (fun β hβ => hqmpΨ.ae (hrep β (mem_listsUpTo.mp hβ)))
    filter_upwards [hpull] with x hx
    exact s06i_compWkpJet_congr_point Ψ hα (fun β hβ => hx β (mem_listsUpTo.mpr hβ))
  -- ═══ H. 把 `p = 2` 射流的单步弱导数换成显式公式 ═══
  have hα : (i :: is).length ≤ k := by
    simp only [List.length_cons]
    omega
  have his : is.length ≤ k := by omega
  have hstepΨ : extHasWeakDerivOn (compWkpJet g (⇑Ψ) is)
      (compWkpJet g (⇑Ψ) (i :: is)) Ψ.source i :=
    (J2.step is i (by simpa only [List.length_cons] using his1)).congr_restrict
      (hjetae is his) (hjetae (i :: is) hα)
  exact hstepΨ φ hφcd hφc hφΨ

/-! ## 3. 复合射流与半范数估计（整卡源，`p = ∞`） -/

/-- **局部载体复合射流（整卡源，`p = ∞`）**：`u ∈ W^{k,∞}(U)`（笔记载体）、
`Θ : Θ.source → Θ.target` 是双向 `C^k` 的卡、`Θ.target ⊆ U` 时，
`α ↦ compWkpJet (D^·u 的局部代表) Θ α` 是 `u∘Θ` 在 `Θ.source` 上的射流。

各阶正是 `(eq:ch05-复合显式)` 的右端；`[]` 阶是 `u∘Θ`；
`L^∞` 归属见 `s06i_compWkpJet_memLp_top`，
单步弱导数见 `s06i_compWkpJet_step_loc_top`。 -/
noncomputable def s06iCompJetLocTop {k : ℕ} (hk : 1 ≤ k)
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ k U u) :
    ExtWkpJet ⊤ k Θ.source (fun x => u (⇑Θ x)) where
  jet α := compWkpJet ((extWkpJetOf hu).jet) (⇑Θ) α
  nil := by
    funext x
    have hnil : (extWkpJetOf hu).jet ([] : MultiIndex n) = u := (extWkpJetOf hu).nil
    simp [compWkpJet, CompTermK.iterTerm, weakEval, hnil]
  memLp α hα :=
    (s06i_compWkpJet_memLp_top Θ hΘ hΘsymm hTU hM0 hM
      (fun β hβ => (extWkpJetOf hu).memLp β hβ) hα).1
  step is i his :=
    s06i_compWkpJet_step_loc_top hk Θ hΘ hΘsymm hUo hTU hM0 hM hu
      (by simpa only [List.length_cons] using his) i

set_option maxHeartbeats 4000000 in
/-- **局部载体复合估计（整卡源，`p = ∞`，定量）** —— `proposition:ch05-复合Wkp`
`\textbf{Step 7}` 的局部载体形式（`eq:ch05-复合估计` 在 `p = ∞`）：

`‖u∘Θ‖_{W^{k,∞}(Θ.source)} ≤ extCompConstK n k M · ‖u‖_{W^{k,∞}(U)}`。

证明：把 `s06i_compWkpJet_memLp_top` 的逐阶估计
`‖compWkpJet g Θ α‖_{L^∞} ≤ C_α · ‖u‖_{W^{k,∞}(U)}` 对 `|α| ≤ k` 求和，
再用 `∑_α C_α ≤ extCompConstK n k M`（`s06i_coef_sum_le`）。 -/
theorem s06i_compJet_loc_top {k : ℕ} (hk : 1 ≤ k)
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ k U u) :
    wkpENormLocJet ⊤ k Θ.source (s06iCompJetLocTop hk Θ hΘ hΘsymm hUo hTU hM0 hM hu)
      ≤ ENNReal.ofReal (extCompConstK n k M) * wkpENormLoc ⊤ k U u hu := by
  classical
  have hU : wkpENormLoc ⊤ k U u hu
      = ∑ β ∈ listsUpTo (n := n) k, eLpNorm ((extWkpJetOf hu).jet β) ⊤ (volume.restrict U) :=
    rfl
  rw [hU]
  have hterm : ∀ α ∈ listsUpTo (n := n) k,
      eLpNorm ((s06iCompJetLocTop hk Θ hΘ hΘsymm hUo hTU hM0 hM hu).jet α) ⊤
          (volume.restrict Θ.source)
        ≤ ENNReal.ofReal (s06f_coef M α)
            * ∑ β ∈ listsUpTo (n := n) k,
                eLpNorm ((extWkpJetOf hu).jet β) ⊤ (volume.restrict U) :=
    fun α hα =>
      (s06i_compWkpJet_memLp_top Θ hΘ hΘsymm hTU hM0 hM
        (fun β hβ => (extWkpJetOf hu).memLp β hβ) (mem_listsUpTo.mp hα)).2
  have hsum : wkpENormLocJet ⊤ k Θ.source (s06iCompJetLocTop hk Θ hΘ hΘsymm hUo hTU hM0 hM hu)
      = ∑ α ∈ listsUpTo (n := n) k,
          eLpNorm ((s06iCompJetLocTop hk Θ hΘ hΘsymm hUo hTU hM0 hM hu).jet α) ⊤
            (volume.restrict Θ.source) := rfl
  rw [hsum]
  calc ∑ α ∈ listsUpTo (n := n) k,
          eLpNorm ((s06iCompJetLocTop hk Θ hΘ hΘsymm hUo hTU hM0 hM hu).jet α) ⊤
            (volume.restrict Θ.source)
      ≤ ∑ α ∈ listsUpTo (n := n) k, ENNReal.ofReal (s06f_coef M α)
          * ∑ β ∈ listsUpTo (n := n) k, eLpNorm ((extWkpJetOf hu).jet β) ⊤
              (volume.restrict U) :=
        Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ α ∈ listsUpTo (n := n) k, s06f_coef M α)
          * ∑ β ∈ listsUpTo (n := n) k, eLpNorm ((extWkpJetOf hu).jet β) ⊤
              (volume.restrict U) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun α _ => s06f_coef_nonneg hM0 α),
          Finset.sum_mul]
    _ ≤ ENNReal.ofReal (extCompConstK n k M)
          * ∑ β ∈ listsUpTo (n := n) k, eLpNorm ((extWkpJetOf hu).jet β) ⊤
              (volume.restrict U) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (s06i_coef_sum_le hM0)) le_rfl

/-- **局部载体复合射流的存在形式**（整卡源，`p = ∞`）：
把 `s06iCompJetLocTop` 与它的半范数估计打包，便于逐片组装时直接引用。 -/
theorem s06i_exists_compJet_loc_top {k : ℕ} (hk : 1 ≤ k)
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ k U u) :
    ∃ J : ExtWkpJet ⊤ k Θ.source (fun x => u (⇑Θ x)),
      wkpENormLocJet ⊤ k Θ.source J
        ≤ ENNReal.ofReal (extCompConstK n k M) * wkpENormLoc ⊤ k U u hu :=
  ⟨s06iCompJetLocTop hk Θ hΘ hΘsymm hUo hTU hM0 hM hu,
    s06i_compJet_loc_top hk Θ hΘ hΘsymm hUo hTU hM0 hM hu⟩

set_option maxHeartbeats 2000000 in
/-- **`proposition:ch05-复合Wkp` 的 `p = ∞` 情形（整卡源、局部载体、定量）**

LaTeX：`proposition:ch05-复合Wkp`（`section-03.tex` L1792–1830），
`\textbf{Step 7}`（L1973–1981）；被 `theorem:ch05-扩张定理`（`section-04.tex` L2788–2916）
与 `theorem:ch05-W1p有界估计` 的 `p = ∞` 分支使用。

笔记原文（L1793–1800，取 `p = ∞`）：
> 设 `W, B ⊆ ℝⁿ` 为有界开集，`k ≥ 1`，`Φ : W → B` 为 `C^k` 微分同胚，`Ψ = Φ⁻¹ : B → W`
> 也为 `C^k` 微分同胚，且
> `M := max{‖D^αΦ‖_{L^∞(W)}, ‖D^αΨ‖_{L^∞(B)} : 1 ≤ |α| ≤ k} < ∞`。
> 设 `1 ≤ p ≤ ∞`，`u ∈ W^{k,p}(B)`。则 `u∘Φ ∈ W^{k,p}(W)`，且存在只依赖于 `n, k, p, M`
> 的常数 `C`，使得 `‖u∘Φ‖_{W^{k,p}(W)} ≤ C‖u‖_{W^{k,p}(B)}`。

假设对应：
  - 笔记「`W` 开」            ↔ `Θ.open_source`（`Θ.source` 即笔记的 `W`；开性由
    `OpenPartialHomeomorph` 自带，无需另设假设）
  - 笔记「`B` 开」            ↔ `Θ.open_target`（`Θ.target` 即笔记的 `B`）
  - 笔记「`k ≥ 1`」           ↔ `hk : 1 ≤ k`
  - 笔记「`Φ` 为 `C^k`」      ↔ `hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source`
  - 笔记「`Ψ = Φ⁻¹` 为 `C^k`」↔ `hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target`（只用到 `C¹`）
  - 笔记「`‖D^αΦ‖_{L^∞} ≤ M`」↔ `hM`（`1 ≤ |γ| ≤ k`、`x ∈ Θ.source`、分量 `l`）
  - 笔记「`u ∈ W^{k,p}(B)`」  ↔ `hUo : IsOpen U`、`hTU : Θ.target ⊆ U`、
    `hu : extMemWkpOnLoc ⊤ k U u`
    （本项目自 `WeakDerivOn.lean` 起的载体约定：`u` 给在**开集 `U ⊇ B`** 上、带局部载体，
    而不是只给在 `B` 上；`u` 在 `B` 上的行为由 `Θ.target ⊆ U` 传递）
结论对应：
  - 笔记「`u∘Φ ∈ W^{k,p}(W)`」↔ `∃ hcomp : extMemWkpOnLoc ⊤ k Θ.source (fun x => u (⇑Θ x))`
  - 笔记「`‖u∘Φ‖ ≤ C‖u‖`」   ↔ `wkpENormLoc ⊤ k Θ.source (u∘Θ) hcomp
      ≤ ENNReal.ofReal C * wkpENormLoc ⊤ k U u hu`
量词顺序：笔记的 `∃C ∀u`（`C` 与 `u` 无关）↔ Lean 的 `∃ C, 0 ≤ C ∧ ∀ u hu, ...`（**不交换**）；
常数：`C = extCompConstK n k M`，只依赖 `n, k, M`（与笔记的 `C = C(n,k,p,M)` 在 `p = ∞` 时一致）。

⚠ 与笔记不一致（陈述层，**加强**）：见文件头「与笔记的假设对照」。两条笔记假设被省略：
  * 「`B` 有界」（即 `volume B < ⊤`）：`p = 2` 那一步需要，但每个相对紧开片自动满足；
  * 「`M` 也控制 `D^αΨ`」（即 `|det DΨ|` 有界）：同上。
  两者都只用于**证明内部**把 `W^{k,∞}` 降到 `W^{k,2}` 与换元公式，不影响结论的形式与常数，
  故不作为假设出现；另「`Ψ` 为 `C^k`」只用 `C¹`（换元公式与拟测度保持所需）。

反向检查（读回成中文）：设 `1 ≤ k`，`Θ` 是双向 `C^k`（逆映射 `C¹`）的卡，`U` 是含 `Θ.target`
的开集，`M ≥ 0` 控制 `Θ` 的 `1..k` 阶导数；则对每个在 `U` 上有 `W^{k,∞}` 局部载体的 `u`，
`u∘Θ` 在 `Θ.source` 上有 `W^{k,∞}` 局部载体，且其 `W^{k,∞}` 半范数不超过
`extCompConstK n k M` 乘 `u` 在 `U` 上的半范数。与笔记原文逐项一致（除上面 ⚠ 的两条加强）。 -/
theorem s06i_comp_loc_top {k : ℕ} (hk : 1 ≤ k)
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc ⊤ k U u),
      ∃ hcomp : extMemWkpOnLoc ⊤ k Θ.source (fun x => u (⇑Θ x)),
        wkpENormLoc ⊤ k Θ.source (fun x => u (⇑Θ x)) hcomp
          ≤ ENNReal.ofReal C * wkpENormLoc ⊤ k U u hu := by
  refine ⟨extCompConstK n k M, ?_, fun u hu => ?_⟩
  · rw [extCompConstK]
    exact mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j))
  · refine ⟨(s06iCompJetLocTop hk Θ hΘ hΘsymm hUo hTU hM0 hM hu).extMemWkpOnLoc, ?_⟩
    rw [wkpENormLoc_eq_jet Θ.open_source le_top _
      (s06iCompJetLocTop hk Θ hΘ hΘsymm hUo hTU hM0 hM hu)]
    exact s06i_compJet_loc_top hk Θ hΘ hΘsymm hUo hTU hM0 hM hu

set_option maxHeartbeats 1000000 in
/-- **`ext_exists_comp_loc_le_k` 的 `p = ∞` 对照版（同一接口）**：

`S04s` 的 `ext_exists_comp_loc_le_k` 处理 `1 ≤ p < ∞`，其假设含
`|det DΘ⁻¹| ≤ C`、`U` 有界、`∂U` 为 `C¹`（后两条只用于 `p < ∞` 的稠密性逼近）。
`p = ∞` 时这三条**都不需要**；为便于把 `S04v`／`S06h` 中该引理的调用原地换成
`p = ∞` 版本，这里保留同一组假设（不用），结论取该引理在 `p = ⊤` 时的形状
（注意 `C ^ (1 / (⊤ : ℝ≥0∞).toReal) = C ^ 0 = 1`，故右端的 `C` 因子消失）。 -/
theorem s06i_comp_loc_le_k_top {k : ℕ} (hk : 1 ≤ k)
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    {C : ℝ≥0∞} (_hC : ∀ y ∈ Θ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det| ≤ C)
    (_hCtop : C ≠ ⊤)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (_hUb : Bornology.IsBounded U)
    (_hC1 : traceIsC1Boundary U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ k U u) (hTU : Θ.target ⊆ U)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M) :
    ∃ hcomp : extMemWkpOnLoc ⊤ k Θ.source (fun x => u (⇑Θ x)),
      wkpENormLoc ⊤ k Θ.source (fun x => u (⇑Θ x)) hcomp
        ≤ ENNReal.ofReal (extCompConstK n k M) * wkpENormLoc ⊤ k U u hu :=
  ⟨(s06iCompJetLocTop hk Θ hΘ hΘsymm hUo hTU hM0 hM hu).extMemWkpOnLoc,
    (by
      rw [wkpENormLoc_eq_jet Θ.open_source le_top _
        (s06iCompJetLocTop hk Θ hΘ hΘsymm hUo hTU hM0 hM hu)]
      exact s06i_compJet_loc_top hk Θ hΘ hΘsymm hUo hTU hM0 hM hu)⟩

end LeanProject.PDE
