import MathNote.PDE.Ch05.S04f_ExtGeneralK
import MathNote.PDE.Approximation.PartitionOfUnityFinite

/-!
# 第 5 章 §4 定量扩张定理（一般 `k`）：组装（`S04i`）

对应 LaTeX：`contents/Chapter-05/section-04.tex`

* `theorem:ch05-扩张定理`：L2508–2918
* `\textbf{Step 1}` 边界拉直覆盖：L2525–2550
* `\textbf{Step 2}` 局部高阶反射与复合：L2551–2626
* `\textbf{Step 3}` 单位分解与整体估计：L2627–2757

本文件把 `S04e_ExtTheorem.lean` 的 `k = 1` 组装推到一般 `k`。逐片估计换成 `k` 阶，
使用 `S04f_ExtGeneralK.lean` 的复合范数估计与 `k` 阶截断估计、`S04_Extension.lean`
的高阶反射定量估计（`ext_exists_reflectHalfSpace_memWkp_norm`）以及
`S00_Carrier.lean` 的载体桥。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 无支撑条件的 `k` 阶截断射流（乘子只须光滑紧支撑） | `extTruncJetKcf`、`ext_exists_truncation_jet_le_kcf` |
| 局部载体上的 `k` 阶截断（无支撑条件） | `ext_exists_wkpENormLoc_truncation_le_kcf` |
| `k` 阶射流升级为全空间载体并保持半范数 | `ext_exists_memWkpOn_univ_norm_of_jet_k` |
| `k` 阶内部片（`i = 0`），`1 ≤ p ≤ ∞` 统一 | `ext_exists_interior_piece_k` |
| `C^k` 边界拉直覆盖（`k` 阶 Step 1） | `ext_exists_boundaryFlatteningCover_data_k` |

末尾的「剩余缺口」一节逐条列出一般 `k`（与 `p = ∞`）主定理所缺的分析砖。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 无支撑条件的 `k` 阶截断

`S04f` 的 `ext_exists_truncation_jet_le_k` 要求 `tsupport θ ⊆ Ω`。逐片组装时目标侧的
截断 `χ` 必然跨界面（`tsupport χ ∩ H ⊆ Ω` 而 `tsupport χ ⊄ Ω`），故需要去掉该条件。
去掉之后乘子的各阶导数只须**全局有界**（`C_c^∞` 自动满足），乘积的弱导数恒等式在 `Ω`
上照旧成立：对试验函数 `φ ∈ C_c^∞(Ω)`，`χφ ∈ C_c^∞(Ω)`，Leibniz 公式逐点成立。 -/

/-- **`k` 阶截断射流（乘子只须光滑紧支撑）**：`u` 在开集 `Ω` 上有射流 `J`、
`θ ∈ C_c^∞(ℝⁿ)`（**不要求** `tsupport θ ⊆ Ω`）时，`θ·u` 在 `Ω` 上有射流
`α ↦ leib θ (钳位射流) α`。

与 `extTruncJetK` 的差别只在弱导数与 `Lᵖ` 归属用的是
`extHasWeakDerivOn_leib_step_of_hasCompactSupport` / `memLp_leib_of_hasCompactSupport`
（乘子有界版），它们不要求 `tsupport θ ⊆ Ω`。 -/
noncomputable def extTruncJetKcf {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) :
    ExtWkpJet p k Ω (fun x => θ x * u x) where
  jet α := leib θ (extClampJet J) α
  nil := by
    funext x
    rw [leib_nil]
    show θ x * extClampJet J [] x = θ x * u x
    rw [extClampJet_of_le (t := ([] : MultiIndex n)) J (Nat.zero_le k), J.nil]
  memLp α hα :=
    memLp_leib_of_hasCompactSupport hθ hθc (fun t => by
      by_cases ht : t.length ≤ k
      · rw [extClampJet_of_le J ht]
        exact J.memLp t ht
      · rw [extClampJet_eq_zero J ht]
        exact MemLp.zero) α
  step is i his := by
    refine extHasWeakDerivOn_leib_step_of_hasCompactSupport (k := k) hθ hθc hp1
      (fun t => ?_) (fun t i ht => ?_) i ?_
    · by_cases ht : t.length ≤ k
      · rw [extClampJet_of_le J ht]
        exact J.memLp t ht
      · rw [extClampJet_eq_zero J ht]
        exact MemLp.zero
    · have ht' : t.length ≤ k := by
        have h2 := ht
        simp only [List.length_cons] at h2
        omega
      rw [extClampJet_of_le J ht', extClampJet_of_le J ht]
      exact J.step t i ht
    · simpa only [List.length_cons] using his

set_option maxHeartbeats 2000000 in
/-- **截断的定量估计（一般 `k`，无支撑条件）**：`θ ∈ C_c^∞(ℝⁿ)`、`J` 是 `u` 在开集
`Ω` 上的射流、`Mder γ` 是 `|D^γθ|` 的界时，`θ·u` 的截断射流各阶支撑含于 `tsupport θ`、
紧支撑，且
```
‖θ·u‖_{W^{k,p}(Ω)} ≤ C‖u‖_{W^{k,p}(Ω)},   C = ∑_{|α|≤k} ∑_{σ∈Mask α} Mder (α-σ),
```
`C` 只依赖 `n, k, θ`（与 `u`、`Ω` 无关）。 -/
theorem ext_exists_truncation_jet_le_kcf {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (_hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (J : ExtWkpJet p k Ω u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ)
    {Mder : MultiIndex n → ℝ} (hMder0 : ∀ γ, 0 ≤ Mder γ)
    (hMder : ∀ (γ : MultiIndex n) (x : EuclideanSpace ℝ (Fin n)), |iterDeriv θ γ x| ≤ Mder γ) :
    (∀ is : MultiIndex n, is.length ≤ k →
        tsupport (leib θ (extClampJet J) is) ⊆ tsupport θ) ∧
      (∀ is : MultiIndex n, is.length ≤ k →
        HasCompactSupport (leib θ (extClampJet J) is)) ∧
      wkpENormLocJet p k Ω (extTruncJetKcf hp1 J hθ hθc)
        ≤ ENNReal.ofReal (∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ))
            * wkpENormLocJet p k Ω J := by
  classical
  set V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := extClampJet J with hVdef
  set Ctot : ℝ := ∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ) with hCtotdef
  have hCtot0 : 0 ≤ Ctot :=
    Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))
  have hJle : ∀ t : MultiIndex n, t.length ≤ k →
      eLpNorm (V t) p (volume.restrict Ω) ≤ wkpENormLocJet p k Ω J := by
    intro t ht
    have h1 : V t = J.jet t := by
      rw [hVdef]
      exact extClampJet_of_le J ht
    rw [h1, wkpENormLocJet]
    exact Finset.single_le_sum
      (f := fun is => eLpNorm (J.jet is) p (volume.restrict Ω))
      (fun is _ => bot_le) (mem_listsUpTo.mpr ht)
  have hterm : ∀ (α : MultiIndex n) (σ : Mask α), α.length ≤ k →
      eLpNorm (fun x => iterDeriv θ (subIdx α σ) x * V (subIdx α (cmask σ)) x)
          p (volume.restrict Ω)
        ≤ ENNReal.ofReal (Mder (subIdx α σ)) * wkpENormLocJet p k Ω J := by
    intro α σ hα
    have hlen : (subIdx α (cmask σ)).length ≤ k := (subIdx_length_le α _).trans hα
    have hmem : MemLp (V (subIdx α (cmask σ))) p (volume.restrict Ω) := by
      have h1 : V (subIdx α (cmask σ)) = J.jet (subIdx α (cmask σ)) := by
        rw [hVdef]
        exact extClampJet_of_le J hlen
      rw [h1]
      exact J.memLp _ hlen
    calc eLpNorm (fun x => iterDeriv θ (subIdx α σ) x * V (subIdx α (cmask σ)) x)
          p (volume.restrict Ω)
        ≤ ENNReal.ofReal (Mder (subIdx α σ))
            * eLpNorm (V (subIdx α (cmask σ))) p (volume.restrict Ω) :=
          ext_eLpNorm_mul_le_of_bound (hMder0 _) hmem.aestronglyMeasurable
            (contDiff_iterDeriv hθ _).continuous.aestronglyMeasurable.restrict
            (Filter.Eventually.of_forall (hMder _))
      _ ≤ ENNReal.ofReal (Mder (subIdx α σ)) * wkpENormLocJet p k Ω J :=
          mul_le_mul' le_rfl (hJle _ hlen)
  have hα : ∀ α : MultiIndex n, α.length ≤ k →
      eLpNorm (leib θ V α) p (volume.restrict Ω)
        ≤ ENNReal.ofReal (∑ σ : Mask α, Mder (subIdx α σ)) * wkpENormLocJet p k Ω J := by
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
        ≤ ∑ σ : Mask α, ENNReal.ofReal (Mder (subIdx α σ)) * wkpENormLocJet p k Ω J :=
          Finset.sum_le_sum (fun σ _ => hterm α σ hα)
      _ = (∑ σ : Mask α, ENNReal.ofReal (Mder (subIdx α σ))) * wkpENormLocJet p k Ω J :=
          (Finset.sum_mul ..).symm
      _ = ENNReal.ofReal (∑ σ : Mask α, Mder (subIdx α σ)) * wkpENormLocJet p k Ω J := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ => hMder0 _)]
  refine ⟨?_, ?_, ?_⟩
  · intro is _
    exact ext_tsupport_leib_subset _ is
  · intro is _
    exact hθc.isCompact.of_isClosed_subset (isClosed_tsupport _) (ext_tsupport_leib_subset _ is)
  · have hJ : wkpENormLocJet p k Ω (extTruncJetKcf hp1 J hθ hθc)
        = ∑ α ∈ listsUpTo (n := n) k, eLpNorm (leib θ V α) p (volume.restrict Ω) := rfl
    rw [hJ]
    calc ∑ α ∈ listsUpTo (n := n) k, eLpNorm (leib θ V α) p (volume.restrict Ω)
        ≤ ∑ α ∈ listsUpTo (n := n) k,
            ENNReal.ofReal (∑ σ : Mask α, Mder (subIdx α σ)) * wkpENormLocJet p k Ω J := by
          refine Finset.sum_le_sum (fun α hmem => ?_)
          exact hα α (mem_listsUpTo.mp hmem)
      _ = (∑ α ∈ listsUpTo (n := n) k, ENNReal.ofReal (∑ σ : Mask α, Mder (subIdx α σ)))
            * wkpENormLocJet p k Ω J := (Finset.sum_mul ..).symm
      _ = ENNReal.ofReal Ctot * wkpENormLocJet p k Ω J := by
          rw [hCtotdef,
            ENNReal.ofReal_sum_of_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))]

set_option maxHeartbeats 2000000 in
/-- **截断的定量估计（局部载体版，无支撑条件）**：`u ∈ W^{k,p}(Ω)`（笔记载体）时
`θ·u ∈ W^{k,p}(Ω)` 且范数被 `C(θ)‖u‖` 控制，`C` 与 `u` 无关。 -/
theorem ext_exists_wkpENormLoc_truncation_le_kcf {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k Ω u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) :
    ∃ (C : ℝ) (h : extMemWkpOnLoc p k Ω (fun x => θ x * u x)), 0 ≤ C ∧
      wkpENormLoc p k Ω (fun x => θ x * u x) h
        ≤ ENNReal.ofReal C * wkpENormLoc p k Ω u hu := by
  classical
  have hdθ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv θ γ) :=
    fun γ => contDiff_iterDeriv hθ γ
  have hdθc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv θ γ) :=
    fun γ => hasCompactSupport_iterDeriv hθc γ
  choose Mder hMder0 hMder using fun γ : MultiIndex n =>
    ext_exists_abs_bound_of_continuous (hdθ γ).continuous (hdθc γ)
  obtain ⟨-, -, hC⟩ :=
    ext_exists_truncation_jet_le_kcf hp1 hΩ (extWkpJetOf hu) hθ hθc hMder0 hMder
  refine ⟨∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ),
    (extTruncJetKcf hp1 (extWkpJetOf hu) hθ hθc).extMemWkpOnLoc,
    Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _)), ?_⟩
  rw [wkpENormLoc_eq_jet hΩ hp1 _ (extTruncJetKcf hp1 (extWkpJetOf hu) hθ hθc)]
  rw [wkpENormLoc_eq_jet hΩ hp1 hu (extWkpJetOf hu)]
  exact hC

/-! ## 2. `k` 阶射流升级为全空间载体并保持半范数

`S04e` 的 `ext_exists_memWkpOn_univ_norm_of_jet` 只处理 `k = 1`。逐片组装在一般 `k`
下需要同一结论：若 `φ ∈ W^{k,p}(Ω)`（笔记载体，由射流 `J` 给出）紧支撑且
`tsupport φ ⊆ Ω`、射流各阶也紧支撑且支撑含于 `Ω`，则 `φ ∈ W^{k,p}(ℝⁿ)`（全空间载体），
且两个半范数相等（都用 `J` 计算）。 -/

/-- **`k` 阶射流升级为全空间载体**（`k` 阶版 `ext_exists_memWkpOn_univ_norm_of_jet`）。
由 `extHasWeakDerivOn.of_tsupport_subset` 把 `Ω` 上的逐向恒等式逐阶升级到全空间，
再用 `extJetENorm_congr_of_tsupport_subset` 把射流半范数收缩回 `Ω`。 -/
theorem ext_exists_memWkpOn_univ_norm_of_jet_k {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω)
    (J : ExtWkpJet p k Ω φ)
    (hJsupp : ∀ is : MultiIndex n, is.length ≤ k → tsupport (J.jet is) ⊆ Ω)
    (hJc : ∀ is : MultiIndex n, is.length ≤ k → HasCompactSupport (J.jet is)) :
    ∃ h : MemWkpOn p k Set.univ φ, wkpENorm p k Set.univ φ h = wkpENormLocJet p k Ω J := by
  classical
  have hglob : MemWkpOn p k Set.univ φ :=
    J.extMemWkpOnLoc.memWkpOn_of_hasCompactSupport hΩ hp1 hφc hφs
  -- ── 逐阶的全局弱导数（用支撑引理把开集上的恒等式搬到全空间）
  have hG : ∀ is : MultiIndex n, is.length ≤ k → HasWeakDerivMulti φ is (J.jet is) := by
    intro is his
    induction is with
    | nil => simpa [J.nil] using hasWeakDerivMulti_nil φ
    | cons i is ih =>
        have his' : is.length ≤ k := by
          simp only [List.length_cons] at his
          omega
        have hloc : extHasWeakDerivOn (J.jet is) (J.jet (i :: is)) Ω i :=
          J.step is i (by simpa only [List.length_cons] using his)
        have huniv : extHasWeakDerivOn (J.jet is) (J.jet (i :: is)) Set.univ i := by
          refine extHasWeakDerivOn.of_tsupport_subset hΩ (hJc is his') (hJc (i :: is) his)
            (hJsupp is his') (hJsupp (i :: is) his) ?_
          simpa using hloc
        have hLI1 : LocallyIntegrable (J.jet is) volume :=
          ext_locallyIntegrable_of_memLp_restrict_of_tsupport_subset hp1 hΩ.measurableSet
            (hJsupp is his') (J.memLp is his')
        have hLI2 : LocallyIntegrable (J.jet (i :: is)) volume :=
          ext_locallyIntegrable_of_memLp_restrict_of_tsupport_subset hp1 hΩ.measurableSet
            (hJsupp (i :: is) his) (J.memLp (i :: is) his)
        exact ⟨J.jet is, ih his', (extHasWeakDerivOn_iff_hasWeakDeriv hLI1 hLI2).mp huniv⟩
  refine ⟨hglob, ?_⟩
  rw [extJetENorm_eq_wkpENorm hG hglob]
  rw [← extJetENorm_congr_of_tsupport_subset hΩ.measurableSet MeasurableSet.univ
    (Set.subset_univ Ω) hJsupp]
  rw [extJetENorm, wkpENormLocJet]
  exact Finset.sum_attach (s := listsUpTo (n := n) k)
    (f := fun is => eLpNorm (J.jet is) p (volume.restrict Ω))

/-! ## 3. 一般 `k` 的内部片（`i = 0`）

笔记 L2621–2625：`\overline u_0 = u`，`ζ_0 ∈ C_c^∞(W_0)`、`W_0 ⊂⊂ U`，
`‖ζ_0 u‖_{W^{k,p}(ℝⁿ)} ≤ C‖u‖_{W^{k,p}(U)}`（L2695 的 `i = 0` 项）。
走桥 `S00_Carrier` + `k` 阶截断。对 `1 ≤ p ≤ ∞` 统一。 -/

set_option maxHeartbeats 2000000 in
/-- **内部片的定量估计（一般 `k`）**：`θ ∈ C_c^∞(U)`、`u ∈ W^{k,p}(U)`（笔记载体）时，
`θ·u`（零延拓）属于 `W^{k,p}(ℝⁿ)`，且 `‖θ·u‖ ≤ C(θ)‖u‖`，`C(θ)` 只依赖 `n, k, θ`
（与 `u` 无关；对 `1 ≤ p ≤ ∞` 统一）。 -/
theorem ext_exists_interior_piece_k {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p k U u),
      ∃ h : MemWkpOn p k Set.univ (fun x => θ x * u x),
        wkpENorm p k Set.univ (fun x => θ x * u x) h
          ≤ ENNReal.ofReal C * wkpENormLoc p k U u hu := by
  classical
  have hdθ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv θ γ) :=
    fun γ => contDiff_iterDeriv hθ γ
  have hdθc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv θ γ) :=
    fun γ => hasCompactSupport_iterDeriv hθc γ
  choose Mder hMder0 hMder using fun γ : MultiIndex n =>
    ext_exists_abs_bound_of_continuous (hdθ γ).continuous (hdθc γ)
  refine ⟨∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ),
    Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _)), ?_⟩
  intro u hu
  obtain ⟨hsupp, hc, hle⟩ :=
    ext_exists_truncation_jet_le_kcf hp1 hUo (extWkpJetOf hu) hθ hθc hMder0 hMder
  have hφc : HasCompactSupport (fun x => θ x * u x) := by
    rw [← (extTruncJetKcf hp1 (extWkpJetOf hu) hθ hθc).nil]
    exact hc [] (Nat.zero_le k)
  have hφs : tsupport (fun x => θ x * u x) ⊆ U := by
    rw [← (extTruncJetKcf hp1 (extWkpJetOf hu) hθ hθc).nil]
    exact (hsupp [] (Nat.zero_le k)).trans hθs
  obtain ⟨h, heq⟩ :=
    ext_exists_memWkpOn_univ_norm_of_jet_k hp1 hUo hφc hφs
      (extTruncJetKcf hp1 (extWkpJetOf hu) hθ hθc)
      (fun is his => (hsupp is his).trans hθs) (fun is his => hc is his)
  refine ⟨h, ?_⟩
  rw [heq, wkpENormLoc_eq_jet hUo hp1 hu (extWkpJetOf hu)]
  exact hle

/-! ## 4. `C^k` 边界的拉直覆盖（`k` 阶 Step 1）

笔记 L2525–2550 的 Step 1 给出 `C^k` 微分同胚 `Φ_i`（因 `∂U` 为 `C^k`）。库中的
`ext_exists_boundaryFlatteningCover_data` 只处理 `C¹`。一般 `k` 的逐片估计需要
`Ψ_i` 直到 `k` 阶的导数有界，故此处把覆盖升级到 `IsCkBoundary U k`。 -/

/-- **带拉平数据的边界覆盖（`k` 阶）**：`U` 有界开、`∂U` 为 `C^k` 时，存在有限族
`V i`（开、覆盖 `frontier U`）与双向 `C^k` 的拉平卡 `Ψ i`，使
`V i ⊆ (Ψ i).source` 且 `Ψ i '' (U ∩ V i) = (Ψ i).target ∩ {0 < y_t}`。 -/
theorem ext_exists_boundaryFlatteningCover_data_k [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (_hUo : IsOpen U) (hUb : Bornology.IsBounded U) {k : ℕ} (hCk : IsCkBoundary U k) :
    ∃ (m : ℕ) (Ψ : Fin m → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) (V : Fin m → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, IsOpen (V i)) ∧ frontier U ⊆ ⋃ i, V i ∧
      (∀ i, V i ⊆ (Ψ i).source) ∧
      (∀ i, ContDiffOn ℝ (k : ℕ∞) (Ψ i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (Ψ i).source) ∧
      (∀ i, ContDiffOn ℝ (k : ℕ∞) (Ψ i).symm
        (Ψ i).target) ∧
      (∀ i, Ψ i '' (U ∩ V i) = {y | y ∈ (Ψ i).target ∧ 0 < y (lastCoord (n := n))}) := by
  classical
  have hbdd : Bornology.IsBounded (frontier U) := hUb.closure.subset frontier_subset_closure
  have hcomp : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier hbdd
  have hsel : ∀ x : frontier U,
      ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
        (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
        IsOpen V ∧ (x : EuclideanSpace ℝ (Fin n)) ∈ V ∧ V ⊆ Ψ.source ∧
        ContDiffOn ℝ (k : ℕ∞) (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          Ψ.source ∧
        ContDiffOn ℝ (k : ℕ∞) (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          Ψ.target ∧
        Ψ '' (U ∩ V) = {y | y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))} := by
    intro x
    obtain ⟨V, hVo, hxV, Ψ, hsub, hΨ, hΨs, hflat⟩ := hCk x x.2
    exact ⟨V, Ψ, hVo, hxV, hsub, hΨ, hΨs, hflat⟩
  choose Vf Ψf hVfo hxV hVsub hΨcd hΨscd hflat using hsel
  have hcov : frontier U ⊆ ⋃ x : frontier U, Vf x :=
    fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun x : frontier U => Vf x) (fun x => hVfo x) hcov
  refine ⟨Fintype.card ↥t, fun i => Ψf ↑((Fintype.equivFin ↥t).symm i),
    fun i => Vf ↑((Fintype.equivFin ↥t).symm i), fun i => hVfo _, ?_, fun i => hVsub _,
    fun i => hΨcd _, fun i => hΨscd _, fun i => hflat _⟩
  intro x hx
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
  refine Set.mem_iUnion.2 ⟨(Fintype.equivFin ↥t) ⟨y, hyt⟩, ?_⟩
  show x ∈ Vf ↑((Fintype.equivFin ↥t).symm ((Fintype.equivFin ↥t) ⟨y, hyt⟩))
  simpa using hxy


/-! ## 5. 求和步（笔记 L2698–2707 的 `k` 阶形式）

`S04b` 的 `ext_wkpENorm_finset_sum_le` 只处理 `k = 1`。逐片组装在一般 `k` 下需要
`‖∑_i P_i‖_{W^{k,p}} ≤ ∑_i ‖P_i‖_{W^{k,p}}`。证明与 `k = 1` 版逐行相同
（射流层 `extJetENorm_sum_le` 本来就是任意 `k`）。 -/

set_option maxHeartbeats 4000000 in
/-- **`W^{k,p}(ℝⁿ)` 半范数的有限次可加性（一般 `k`）**。 -/
theorem ext_wkpENorm_finset_sum_le_k {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ} {ι : Type*}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (g : ∀ i, MemWkpOn p k Set.univ (f i))
    (hsum : MemWkpOn p k Set.univ (fun x => ∑ i ∈ s, f i x)) :
    wkpENorm p k Set.univ (fun x => ∑ i ∈ s, f i x) hsum
      ≤ ∑ i ∈ s, wkpENorm p k Set.univ (f i) (g i) := by
  classical
  set G : ι → MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun i => wkpRep (g i) with hGdef
  have hGspec : ∀ (i : ι) (is : MultiIndex n), is.length ≤ k →
      HasWeakDerivMulti (f i) is (G i is) :=
    fun i is his => (wkpRep_spec (g i) his).1
  have hsum_coh : ∀ is : MultiIndex n, is.length ≤ k → ∀ t : Finset ι,
      HasWeakDerivMulti (fun x => ∑ i ∈ t, f i x) is (fun x => ∑ i ∈ t, G i is x) := by
    intro is his t
    induction t using Finset.induction_on with
    | empty =>
        have h0 : (fun x : EuclideanSpace ℝ (Fin n) => ∑ i ∈ (∅ : Finset ι), f i x)
            = (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by funext x; simp
        rw [h0]
        exact hasWeakDerivMulti_zero is
    | insert a t ha ih =>
        have h1 : HasWeakDerivMulti (f a) is (G a is) := hGspec a is his
        have h2 : HasWeakDerivMulti (fun x => ∑ i ∈ t, f i x) is
            (fun x => ∑ i ∈ t, G i is x) := ih
        have hgoal : HasWeakDerivMulti (fun x => f a x + ∑ i ∈ t, f i x) is
            (fun x => G a is x + ∑ i ∈ t, G i is x) := h1.add h2
        simpa only [Finset.sum_insert ha] using hgoal
  calc wkpENorm p k Set.univ (fun x => ∑ i ∈ s, f i x) hsum
      = extJetENorm p k Set.univ (fun is x => ∑ i ∈ s, G i is x) :=
        extJetENorm_eq_wkpENorm (fun is his => hsum_coh is his s) hsum
    _ ≤ ∑ i ∈ s, extJetENorm p k Set.univ (G i) :=
        extJetENorm_sum_le (k := k) hp1 s (fun is => by
          funext x
          simp only [Finset.sum_apply])
    _ = ∑ i ∈ s, wkpENorm p k Set.univ (f i) (g i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (extJetENorm_eq_wkpENorm (fun is his => hGspec i is his) (g i)).symm

/-! ## 6. 组装步（笔记 Step 3 结尾 + L2698–2707 的常数打包）

把「逐片估计」汇成整体估计：若每片 `P_i ∈ W^{k,p}(ℝⁿ)`、`P_i = θ_i·u` 于 `U`
且 `‖P_i‖ ≤ C_i‖u‖`，则 `ũ := ∑_i P_i` 满足
`ũ ∈ W^{k,p}(ℝⁿ)`、`ũ = u` 于 `U`、`‖ũ‖ ≤ (∑_i C_i + 1)‖u‖`。

这一步与「片如何构造」无关（内部片 / 边界片都只是它的输入），故它是
`theorem:ch05-扩张定理` 组装的公共骨架。 -/

set_option maxHeartbeats 4000000 in
/-- **由逐片估计组装整体延拓**（笔记 Step 3 结尾与 L2698–2707 的常数打包）。

`{θ_i}` 在 `closure U` 上求和为 `1`；对每个 `i` 与每个 `u ∈ W^{k,p}(U)`（笔记载体）
存在 `P_i ∈ W^{k,p}(ℝⁿ)`，使 `P_i = θ_i·u` 于 `U` 且 `‖P_i‖ ≤ C_i‖u‖`。则存在
`C > 0`（`= ∑_i C_i + 1`），使每个 `u` 都有延拓 `ũ ∈ W^{k,p}(ℝⁿ)`、`ũ = u` 于 `U`、
`‖ũ‖ ≤ C‖u‖`。 -/
theorem ext_assembly_from_pieces {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {N : ℕ} {θ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    (hθsum : ∀ x ∈ closure U, ∑ i : Fin N, θ i x = 1)
    (Ck : Fin N → ℝ) (hCk0 : ∀ i, 0 ≤ Ck i)
    (hpiece : ∀ i : Fin N, ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (hu : extMemWkpOnLoc p k U u),
      ∃ (P : EuclideanSpace ℝ (Fin n) → ℝ) (hP : MemWkpOn p k Set.univ P),
        (∀ x ∈ U, P x = θ i x * u x) ∧
        wkpENorm p k Set.univ P hP ≤ ENNReal.ofReal (Ck i) * wkpENormLoc p k U u hu) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p k U u),
      ∃ (ũ : EuclideanSpace ℝ (Fin n) → ℝ) (hũ : MemWkpOn p k Set.univ ũ),
        Set.EqOn ũ u U ∧
        wkpENorm p k Set.univ ũ hũ ≤ ENNReal.ofReal C * wkpENormLoc p k U u hu := by
  classical
  set Ctot : ℝ := (∑ i : Fin N, Ck i) + 1 with hCtotdef
  have hCtot0 : 0 < Ctot := by
    rw [hCtotdef]
    have h1 : (0 : ℝ) ≤ ∑ i : Fin N, Ck i := Finset.sum_nonneg (fun i _ => hCk0 i)
    linarith
  refine ⟨Ctot, hCtot0, ?_⟩
  intro u hu
  choose P hP rest using fun i : Fin N => hpiece i u hu
  have hPeq : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin n)), x ∈ U → P i x = θ i x * u x :=
    fun i x hx => (rest i).1 x hx
  have hPle : ∀ i : Fin N, wkpENorm p k Set.univ (P i) (hP i)
      ≤ ENNReal.ofReal (Ck i) * wkpENormLoc p k U u hu := fun i => (rest i).2
  have hsumMem : MemWkpOn p k Set.univ (fun x => ∑ i : Fin N, P i x) :=
    ext_memWkpOn_sum Finset.univ P (fun i _ => hP i)
  refine ⟨fun x => ∑ i : Fin N, P i x, hsumMem, ?_, ?_⟩
  · intro x hxU
    have hxcl : x ∈ closure U := subset_closure hxU
    calc ∑ i : Fin N, P i x = ∑ i : Fin N, θ i x * u x :=
          Finset.sum_congr rfl (fun i _ => hPeq i x hxU)
      _ = (∑ i : Fin N, θ i x) * u x := (Finset.sum_mul ..).symm
      _ = 1 * u x := by rw [hθsum x hxcl]
      _ = u x := one_mul _
  · refine (ext_wkpENorm_finset_sum_le_k hp1 Finset.univ (g := hP) hsumMem).trans ?_
    have h2 : (∑ i : Fin N, wkpENorm p k Set.univ (P i) (hP i))
        ≤ ∑ i : Fin N, ENNReal.ofReal (Ck i) * wkpENormLoc p k U u hu :=
      Finset.sum_le_sum (fun i _ => hPle i)
    refine h2.trans ?_
    rw [← Finset.sum_mul]
    have hsumC : ENNReal.ofReal (∑ i : Fin N, Ck i)
        = ∑ i : Fin N, ENNReal.ofReal (Ck i) :=
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hCk0 i)
    rw [← hsumC]
    refine mul_le_mul' ?_ le_rfl
    have hle : (∑ i : Fin N, Ck i) ≤ Ctot := by
      rw [hCtotdef]
      linarith
    exact ENNReal.ofReal_le_ofReal hle


/-! ## 7. 剩余缺口（一般 `k` 与 `p = ∞` 的主定理）

把 `S04e` 的五步组装推到一般 `k` 时，本文件已交付：

* Step 1 的 `C^k` 版本（§4）；
* Step 3 的逐片估计：内部片（§3）、求和（§5）、常数打包与组装骨架（§6）；
* 截断（§1）与载体桥（§2）——`k` 阶、且乘子不要求支撑含于截断区域，
  这正是跨界面截断 `χ` 所需的形状。

仍然缺的**分析砖**（按依赖序）：

1. **`C^k` 复合估计**。`S04f` 的 `ext_exists_wkpENormLoc_comp_le_k` 要求
   `ContDiff ℝ ⊤ ⇑Φ`（**全局 `C^∞` 卡**），而扩张定理的拉平卡只到 `C^k`
   （`∂U ∈ C^k`），且卡是局部定义的 `OpenPartialHomeomorph`；笔记的
   `proposition:ch05-复合Wkp` 只需要 `Φ ∈ C^k`。故须把 `CompTermK` 一层
   （`memLp_compWkpJet`、`extHasWeakDerivOn_compWkpJet_step`、
   `extHasWeakDerivMultiOn_compWkp` 等）的假设从 `ContDiff ℝ ⊤` 降到
   `ContDiffOn ℝ k`。
2. **局部载体上的 `k` 阶推前**。`S04f` 的复合估计输入是 `MemWkpOn p k Φ.target u`
   （全空间弱导数），而笔记载体是 `extMemWkpOnLoc p k U u`：`u` 在 `U` 外的取值无意义。
   `k = 1` 有局部版（`S04d` 的 `ext_exists_chart_target_jet_le` 与
   `ext_hasWeakDerivOn_comp_of_memWkpLoc`）；一般 `k` 须按同一路线重做
   （每条链只用 `k = 1` 的局部链式法则，外加 `compWkpJet` 的项式簿记）。
3. **局部载体上的 `k` 阶高阶反射**。`S04_Extension.lean` 的
   `ext_exists_reflectHalfSpace_memWkp_norm` 输入是 `MemWkpOn p k H u`
   （闭半空间上的**全空间**弱导数）；而逐片组装的输入只是开半空间 `H⁰` 上的
   `extMemWkpOnLoc p k H⁰`。跨界面截断 `χ·w` 的 `tsupport` 不可能含于 `H⁰`
   （`χ` 必须在界面附近取 `1`），故不能用 `ext_exists_reflectHalfSpace_loc_norm`
   的支撑条件；也不能把 `χ·w` 零延拓到界面另一侧（法向弱导数含边界测度）。
   笔记对应的 `lemma:ch05-高阶反射` 是**球**版本、经 `lemma:ch05-片状Wkp` 拼接；
   `S04g`/`S04h` 已备好拼接的技术砖（一维换元、法向伸缩、边界层相消），
   但 `lemma:ch05-片状Wkp` 本身尚未组装。

   **注（这条缺口可以绕开 `片状Wkp`）**：对 `δ > 0` 令 `V_δ := V(· - δ eₙ)`、
   `J_δ(α) := J(α)(· - δ eₙ)`。则 `tsupport V_δ ⊆ Ω + δ eₙ ⊆ {yₙ > δ}`（开半空间内），
   且对 `tsupport φ ⊆ {yₙ > δ}` 的试验函数，`ψ(z) := φ(z + δ eₙ)` 的支撑含于开半空间
   `H⁰`，故 `V` 在 `H⁰` 上的局部弱导数恒等式直接给出 `V_δ` 在 `{yₙ > δ}` 上的同类恒等式。
   于是：`extMemWkpOnLoc.memWkpOn_of_hasCompactSupport`（`S00_Carrier` 的载体桥）把 `V_δ` 升到
   `MemWkpOn p k ℝⁿ`，再用**已有的**高阶反射 `ext_exists_reflectHalfSpace_memWkp_norm`
   （它只要求 `MemWkpOn p k H`）得 `R_δ`，最后平移回去 `R := R_δ(· + δ eₙ)`：
   `R = V` 于 `H⁰`，且 `‖R‖ = ‖R_δ‖`。故缺口 3 归结为**平移不变性**：
   `W^{k,p}(ℝⁿ)` 在 `f ↦ f(· + a)` 下不变、半范数不变（换元 `y = z - a`，
   `|det| = 1`）。这一条在库中尚未单独写出。
4. **卡的高阶导数界**。一般 `k` 的复合估计需要 `Ψ` 直到 `k` 阶的迭代导数在
   `closure V'` 上的界（`hM`）。这要从 `ContDiffOn ℝ k ⇑Ψ Ψ.source` 与紧性得到，
   需要「`C^k` ⟹ `iterDeriv` 连续到 `k` 阶」的桥（库中只有 `C^∞` 版
   `ext_contDiffOn_iterDeriv`）。
5. **`p = ∞`**。本文件的 §1–§3 对 `1 ≤ p ≤ ∞` 统一成立（截断、载体桥、内部片），
   半空间反射 `ext_exists_reflectHalfSpace_memWkp_norm` 也是 `p` 统一的；笔记 Step 5
   所需的代表元（`corollary:ch05-Wkinfty代表元` 的 `⟹` 方向）现已可用：
   `S04f_W1infty.Wkinfty_rep_exists` 对**局部载体** `extMemWkpOnLoc ⊤ k U u` 给出
   `C^{k-1}` 且 `|α| ≤ k-1` 阶导数局部 Lipschitz 的代表元。缺的是
   **换元（复合）估计的 `p = ∞` 版**：`S04f` 的复合估计带 `hp : p ≠ ⊤`，因为换元公式含
   `|det DΦ^{-1}|^{1/p}`；`p = ∞` 时该因子为 `1`，估计式应为
   `‖u∘Φ‖_{W^{k,∞}} ≤ (#项数)·(1+M+⋯+M^k)·‖u‖_{W^{k,∞}}`，其中「复合不增 `L^∞` 范数」
   只需 `Φ` 把零测集拉回零测集（`eLpNorm` 的 `⊤` 情形）。故 `p = ∞` 的缺口与
   `p < ∞` 同源（第 1–3 条），只是常数与换元因子更简单。
-/

end LeanProject.PDE
