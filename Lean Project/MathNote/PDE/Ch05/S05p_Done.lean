import MathNote.PDE.Ch05.S05o_Final
import MathNote.PDE.Approximation.PartitionOfUnityFinite
import MathNote.PDE.Trace.TraceACL

/-!
# 第 5 章 §5.5 Step 8：三步拼接与 `W^{k,p}_0(U) = ker T_k`

对应 LaTeX：`contents/Chapter-05/section-05.tex`，Step 8（第 752–837 行）。

本文件完成笔记 Step 8 的三步拼接：

1. **乘截断**（第 675–685 行，`eq:ch05-证明-cutoff`、`eq:ch05-证明-vi`）：
   由 Step 7 得 `v_i ∈ W^{k,p}_0(ℝⁿ₊)`；取 `χ ∈ C_c^∞(B(0,r_i))`
   （**不是** `C_c^∞(B_i⁺)`，见 `NOTES_ISSUES` 第 8 条）使 `χ ≡ 1` 于 `tsupport v_i` 的
   一个开邻域，则 `χ w_j ∈ C_c^∞(B_i⁺)` 且 `χ w_j → v_i` 于 `W^{k,p}(B_i⁺)`，
   即 `v_i ∈ W^{k,p}_0(B_i⁺)`（`memWkp0On_ballPlus_of_memWkp0On_halfSpace`）；
2. **拉回 `U`**（第 692–701 行，`eq:ch05-证明-uij`）：`v_{i,j}∘Φ_i` 只有 `C^k` 正则性
   （`NOTES_ISSUES` 第 43 条：`Φ_i` 只 `C^k`），故用磨光/挤压到 `U` 的 `C^k_c` 函数
   替代；`C^k_c(U) ⊆ W^{k,p}_0(U)` 由磨光给出
   （`memWkp0On_of_contDiff_fin_of_hasCompactSupport`）；
3. **单位分解求和**（第 708–716 行）：`u = Σ_i ζ_i u`。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、`C^k` 紧支撑函数属于 `W^{k,p}_0`（`NOTES_ISSUES` 第 43 条的修正）

笔记 Step 8 用 `u_{i,j} ∈ C_c^∞(U)` 去逼近 `ζ_i u`。而 `v_{i,j}∘Φ_i` 只有 `C^k`
正则性，`C_c^∞` 换上 `C^k_c` 之后必须补一条：`C^k_c(U) ⊆ W^{k,p}_0(U)`。
这正是第 43 条所述的磨光。 -/

/-- **`C^k` 紧支撑（支撑含于开集 `Ω`）属于 `W^{k,p}_0(Ω)`**（`1 ≤ p < ∞`）。

证明：`f` 的弱导数就是经典导数 `D^α f`（连续紧支撑，故全局 `L^p`），
于是 `exists_testFunction_approx_of_hasCompactSupport`（磨光）给出
`C_c^∞(Ω)` 逼近列。 -/
theorem memWkp0On_of_contDiff_fin_of_hasCompactSupport {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (m : ℕ∞) f)
    (hc : HasCompactSupport f) (hsub : tsupport f ⊆ Ω) :
    MemWkp0On p m Ω f := by
  classical
  have hLI : LocallyIntegrable f volume := hf.continuous.locallyIntegrable
  have hu : MemWkpOn p m Ω f := memWkpOn_of_contDiff_fin_of_hasCompactSupport hf hc p Ω
  have hMem : ∀ (α : MultiIndex n), α.length ≤ m → ∀ g,
      HasWeakDerivMulti f α g → MemLp g p volume := by
    intro α hα g hg
    have h1 : HasWeakDerivMulti f α (iterDeriv f α) := hasWeakDerivMulti_iterDeriv_fin hf α hα
    have hae : g =ᵐ[volume] iterDeriv f α := HasWeakDerivMulti.ae_eq hg h1
    have hcont : Continuous (iterDeriv f α) := by
      have h := contDiff_iterDeriv_fin hf α 0 (by omega)
      simpa using h.continuous
    have hc' : HasCompactSupport (iterDeriv f α) := hasCompactSupport_iterDeriv hc α
    exact MemLp.ae_eq hae.symm (hcont.memLp_of_hasCompactSupport hc')
  obtain ⟨uₘ, htest, hconv⟩ :=
    exists_testFunction_approx_of_hasCompactSupport (p := p) hp1 hp (k := m) (Ω := Ω)
      hΩo hc hsub hLI hu hMem
  exact ⟨hu, uₘ, htest, hconv⟩

/-! ## 二、Step 8 (a)：乘截断把 `W^{k,p}_0(ℝⁿ₊)` 收紧到 `W^{k,p}_0(B_i⁺)`

按 `NOTES_ISSUES` 第 8 条，截断函数取 `C_c^∞(B(0,r_i))`，不取 `C_c^∞(B_i⁺)`。 -/

namespace ExtCkChart

/-- **Step 8 (a)**（`eq:ch05-证明-cutoff`、`eq:ch05-证明-vi`，第 675–685 行）：
设 `V ∈ W^{k,p}_0(ℝⁿ₊)`，`V` 紧支撑于开球 `B(0,r_i)`（这正是笔记中
「`spt v_i` 与球面片有正距离」的内容，由 `tsupport_pushforward_subset_ball` 提供）。
则 `V ∈ W^{k,p}_0(B_i⁺)`。

证明：取 `χ ∈ C_c^∞(B(0,r_i))`、`χ ≡ 1` 于 `tsupport V` 的开邻域 `W₀`。
对 `V` 的试验函数列 `w_j` 考察 `χ w_j`：它是 `B_i⁺` 上的试验函数，且
`χ w_j - V = χ(w_j - V)`。由 Leibniz 公式与 `eLpNorm_leib_le`，
`‖D^α(χw_j) - D^αV‖_{L^p(B_i⁺)}` 被 `‖D^βw_j - D^βV‖_{L^p(ℝⁿ₊)}` 的有限和控住，
故趋于零。其中把 `D^αV` 换成 `leib χ (D^·V)` 用到
`χ·V = V`（逐点）与弱导数的局部唯一性。 -/
theorem memWkp0On_ballPlus_of_memWkp0On_halfSpace [NeZero n] {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (C : ExtCkChart (n := n) k U x) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : MemWkp0On p k (traceHalfSpaceAt (lastCoord (n := n))) V)
    (hc : HasCompactSupport V) (hsub : tsupport V ⊆ Metric.ball 0 C.r) :
    MemWkp0On p k C.ballPlus V := by
  classical
  obtain ⟨hVmem, v, hvtest, hvconv⟩ := hV
  obtain ⟨W₀, hW₀o, hKW₀, -, χ, hχcd, hχc, hχs, -, -, hχone⟩ :=
    exists_smoothPartitionOfUnity_compact (n := n) Metric.isOpen_ball hc.isCompact hsub
  -- `B_i⁺ ⊆ ℝⁿ₊`
  have hballPlus_H : C.ballPlus ⊆ traceHalfSpaceAt (lastCoord (n := n)) :=
    Set.inter_subset_right
  -- 候选试验函数 `χ · w_j`
  have htest : ∀ j, TestFunction C.ballPlus (fun y => χ y * v j y) := by
    intro j
    refine ⟨hχcd.mul (hvtest j).1, hχc.mul_right, ?_⟩
    exact Set.subset_inter (tsupport_mul_subset_left.trans hχs)
      (tsupport_mul_subset_right.trans (hvtest j).2.2)
  -- `V` 的弱导数在半空间上属于 `L^p`（对一切多指标，超出 `k` 阶取零）
  have hmemH : ∀ t : MultiIndex n,
      MemLp (cbJet hVmem t) p (volume.restrict (traceHalfSpaceAt (lastCoord (n := n)))) := by
    intro t
    by_cases ht : t.length ≤ k
    · exact cbJet_memLp hVmem ht
    · rw [cbJet, dite_eq_right ht]; exact MemLp.zero
  have hmemB : ∀ t : MultiIndex n, MemLp (cbJet hVmem t) p (volume.restrict C.ballPlus) :=
    fun t => (hmemH t).mono_measure (Measure.restrict_mono hballPlus_H le_rfl)
  -- `χ · V = V` 逐点（在半空间上）
  have hχVeq : (fun y => χ y * V y)
      =ᵐ[volume.restrict (traceHalfSpaceAt (lastCoord (n := n)))] V := by
    filter_upwards [ae_restrict_mem
      (isOpen_traceHalfSpaceAt (lastCoord (n := n))).measurableSet] with y _
    by_cases hys : y ∈ tsupport V
    · rw [hχone y (hKW₀ hys), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hys, mul_zero]
  -- `D^αV =ᵐ leib χ (D^·V)`（`V` 与 `χ·V` 有同一个弱导数）
  have hae_leib : ∀ α : MultiIndex n, α.length ≤ k →
      cbJet hVmem α =ᵐ[volume.restrict (traceHalfSpaceAt (lastCoord (n := n)))]
        leib χ (fun t => cbJet hVmem t) α := by
    intro α hα
    have hleib : extHasWeakDerivMultiOn (fun y => χ y * V y) α
        (leib χ (fun t => cbJet hVmem t) α)
        (traceHalfSpaceAt (lastCoord (n := n))) :=
      extHasWeakDerivMultiOn_leib_of_hasCompactSupport
        (U := traceHalfSpaceAt (lastCoord (n := n))) hχcd hχc hp1 hmemH
        (fun t i hle => extHasWeakDerivOn.of_hasWeakDeriv (cbJet_step hVmem t i hle))
        (cbJet_nil hVmem) α hα
    obtain ⟨g₂', hg₂'ae, hg₂'⟩ := extHasWeakDerivMultiOn.congrOn
      (isOpen_traceHalfSpaceAt (lastCoord (n := n))) hχVeq
      (EventuallyEq.refl (ae (volume.restrict (traceHalfSpaceAt (lastCoord (n := n)))))
        (leib χ (fun t => cbJet hVmem t) α)) hleib
    have hLI₁ : LocallyIntegrableOn (cbJet hVmem α)
        (traceHalfSpaceAt (lastCoord (n := n))) :=
      ext_locallyIntegrableOn_of_memLp (hmemH α) hp1
    have hLI₂ : LocallyIntegrableOn g₂' (traceHalfSpaceAt (lastCoord (n := n))) := by
      refine ext_locallyIntegrableOn_of_memLp ?_ hp1
      exact MemLp.ae_eq hg₂'ae.symm (memLp_leib_of_hasCompactSupport hχcd hχc hmemH α)
    exact (extHasWeakDerivMultiOn.ae_eq_restrict
      (isOpen_traceHalfSpaceAt (lastCoord (n := n)))
      (extHasWeakDerivMultiOn.of_hasWeakDerivMulti (cbJet_spec hVmem hα))
      hg₂' hLI₁ hLI₂).trans hg₂'ae
  -- 逐 `α` 的收敛
  have hconv : ∀ α : MultiIndex n, α.length ≤ k →
      Tendsto (fun j => eLpNorm (fun y => iterDeriv (fun y => χ y * v j y) α y
        - cbJet hVmem α y) p (volume.restrict C.ballPlus)) atTop (nhds 0) := by
    intro α hα
    choose M hM0 hM using fun σ : Mask α =>
      ext_exists_abs_bound_of_continuous
        (contDiff_iterDeriv hχcd (subIdx α σ)).continuous
        (hasCompactSupport_iterDeriv hχc (subIdx α σ))
    -- 每个 `j`：被积函数与 `leib χ (D^·(w_j - V))` 只差零测集
    have hae' : ∀ j, (fun y => iterDeriv (fun y => χ y * v j y) α y - cbJet hVmem α y)
        =ᵐ[volume.restrict C.ballPlus]
        (leib χ (fun t => iterDeriv (v j) t - cbJet hVmem t) α) := by
      intro j
      filter_upwards [ae_mono (Measure.restrict_mono hballPlus_H le_rfl) (hae_leib α hα)]
        with y hy
      rw [ext_iterDeriv_mul_eq_leib hχcd (hvtest j).1 α]
      rw [hy]
      rw [leib_apply_eq_sum, leib_apply_eq_sum, leib_apply_eq_sum]
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hbound : ∀ j, eLpNorm (fun y => iterDeriv (fun y => χ y * v j y) α y
          - cbJet hVmem α y) p (volume.restrict C.ballPlus)
        ≤ ∑ σ : Mask α, ENNReal.ofReal (M σ) *
            eLpNorm (fun y => iterDeriv (v j) (subIdx α (cmask σ)) y
              - cbJet hVmem (subIdx α (cmask σ)) y) p (volume.restrict C.ballPlus) := by
      intro j
      calc eLpNorm (fun y => iterDeriv (fun y => χ y * v j y) α y - cbJet hVmem α y) p
            (volume.restrict C.ballPlus)
          = eLpNorm (leib χ (fun t => iterDeriv (v j) t - cbJet hVmem t) α) p
              (volume.restrict C.ballPlus) := eLpNorm_congr_ae (hae' j)
        _ ≤ ∑ σ : Mask α, ENNReal.ofReal (M σ) *
              eLpNorm (fun y => iterDeriv (v j) (subIdx α (cmask σ)) y
                - cbJet hVmem (subIdx α (cmask σ)) y) p (volume.restrict C.ballPlus) := by
            refine eLpNorm_leib_le (U := C.ballPlus) hχcd hα hM0 hM (fun t => ?_) hp1
            exact ((contDiff_iterDeriv (hvtest j).1 t).continuous.memLp_of_hasCompactSupport
              (hasCompactSupport_iterDeriv (hvtest j).2.1 t)).sub (hmemB t)
    have hterm : ∀ σ ∈ (Finset.univ : Finset (Mask α)),
        Tendsto (fun j => ENNReal.ofReal (M σ) *
          eLpNorm (fun y => iterDeriv (v j) (subIdx α (cmask σ)) y
            - cbJet hVmem (subIdx α (cmask σ)) y) p (volume.restrict C.ballPlus))
          atTop (nhds 0) := by
      intro σ _
      refine tendsto_const_mul_zero ENNReal.ofReal_lt_top ?_
      have hlen : (subIdx α (cmask σ)).length ≤ k :=
        le_trans (subIdx_length_le α (cmask σ)) hα
      obtain ⟨g, hg, htend⟩ := hvconv (subIdx α (cmask σ)) hlen
      have hgae : g =ᵐ[volume] cbJet hVmem (subIdx α (cmask σ)) :=
        HasWeakDerivMulti.ae_eq hg (cbJet_spec hVmem hlen)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
        (fun j => bot_le) (fun j => ?_)
      calc eLpNorm (fun y => iterDeriv (v j) (subIdx α (cmask σ)) y
              - cbJet hVmem (subIdx α (cmask σ)) y) p (volume.restrict C.ballPlus)
          = eLpNorm (fun y => iterDeriv (v j) (subIdx α (cmask σ)) y - g y) p
              (volume.restrict C.ballPlus) := by
            refine eLpNorm_congr_ae ?_
            filter_upwards [ae_restrict_of_ae hgae.symm] with y hy
            rw [hy]
        _ ≤ eLpNorm (fun y => iterDeriv (v j) (subIdx α (cmask σ)) y - g y) p
              (volume.restrict (traceHalfSpaceAt (lastCoord (n := n)))) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono hballPlus_H le_rfl)
    have hsum : Tendsto (fun j => ∑ σ : Mask α, ENNReal.ofReal (M σ) *
        eLpNorm (fun y => iterDeriv (v j) (subIdx α (cmask σ)) y
          - cbJet hVmem (subIdx α (cmask σ)) y) p (volume.restrict C.ballPlus))
        atTop (nhds 0) := tendsto_finset_sum_zero _ hterm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun j => bot_le) (fun j => hbound j)
  refine ⟨?_, fun j => fun y => χ y * v j y, htest, ?_⟩
  · intro is his
    exact ⟨cbJet hVmem is, cbJet_spec hVmem his, hmemB is⟩
  · intro α hα
    exact ⟨cbJet hVmem α, cbJet_spec hVmem hα, hconv α hα⟩


end ExtCkChart

/-! ## 三、Step 8 (b) 的准备：`L^p` 拼接、拉回常数、截断常数 -/

/-- 弱导数对减法线性（与 `S09l_Energy.lean` 的同名引理相同，
此处重证以避开 `S09` 的 `import`）。 -/
theorem ext_hasWeakDerivMulti_sub {u₁ g₁ u₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {is : MultiIndex n} (h₁ : HasWeakDerivMulti u₁ is g₁)
    (h₂ : HasWeakDerivMulti u₂ is g₂) :
    HasWeakDerivMulti (u₁ - u₂) is (g₁ - g₂) := by
  have h := HasWeakDerivMulti.add h₁ (HasWeakDerivMulti.neg h₂)
  simpa only [sub_eq_add_neg] using h

theorem eLpNorm_le_of_ae_eq_on_inter {p : ℝ≥0∞}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {U W : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hWm : MeasurableSet W)
    (h1 : f =ᵐ[volume.restrict (U ∩ W)] g)
    (h2 : f =ᵐ[volume.restrict (U \ W)] 0) :
    eLpNorm f p (volume.restrict U) ≤ eLpNorm g p (volume.restrict (U ∩ W)) := by
  have hUWm : MeasurableSet (U ∩ W) := hUo.measurableSet.inter hWm
  have hae : f =ᵐ[volume.restrict U] (U ∩ W).indicator g := by
    show ∀ᵐ x ∂(volume.restrict U), f x = (U ∩ W).indicator g x
    rw [ae_restrict_iff' hUo.measurableSet]
    have h1' : ∀ᵐ x ∂(volume), x ∈ U ∩ W → f x = g x :=
      (ae_restrict_iff' hUWm).1 h1
    have h2' : ∀ᵐ x ∂(volume), x ∈ U \ W → f x = 0 :=
      (ae_restrict_iff' (hUo.measurableSet.diff hWm)).1 h2
    filter_upwards [h1', h2'] with x hx1 hx2 hxU
    by_cases hxW : x ∈ W
    · have hxin : x ∈ U ∩ W := ⟨hxU, hxW⟩
      rw [hx1 hxin, Set.indicator_of_mem hxin]
    · have hxout : x ∈ U \ W := ⟨hxU, hxW⟩
      rw [hx2 hxout, Set.indicator_of_notMem (fun hc : x ∈ U ∩ W => hxW hc.2)]
  have hEq : eLpNorm f p (volume.restrict U)
      = eLpNorm g p (volume.restrict (U ∩ W)) := by
    rw [eLpNorm_congr_ae hae]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hUWm.nullMeasurableSet]
    congr 1
    rw [Measure.restrict_restrict hUWm]
    congr 1
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  exact le_of_eq hEq

namespace ExtCkChart

/-- 拉回估计的常数（只依赖卡 `C` 与 `k`，与函数无关）。 -/
noncomputable def pullbackConst [NeZero n] {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (C : ExtCkChart (n := n) k U x) : ℝ :=
  extCompConstK n k (Classical.choose C.deriv_bound)

/-- **拉回（Step 8 (b) 的复合估计）**：`W ∈ W^{k,p}(B_i⁺)` 时
`x ↦ W(Φ_i x) ∈ W^{k,p}(U∩W_i)`，且
`‖W∘Φ_i‖_{W^{k,p}(U∩W_i)} ≤ C.pullbackConst · ‖W‖_{W^{k,p}(B_i⁺)}`。 -/
theorem exists_comp_pullback_ballPlus [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (C : ExtCkChart (n := n) k U x) (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW : MemWkpOn p k C.ballPlus W) :
    ∃ hcomp : extMemWkpOnLoc p k (U ∩ C.W) (fun x => W (C.toFun x)),
      wkpENormLoc p k (U ∩ C.W) (fun x => W (C.toFun x)) hcomp
        ≤ ENNReal.ofReal C.pullbackConst * wkpENorm p k C.ballPlus W hW := by
  classical
  set M : ℝ := Classical.choose C.deriv_bound with hMdef
  obtain ⟨hM0, hM⟩ := Classical.choose_spec C.deriv_bound
  have hC : ∀ y ∈ ((C.pushHomeomorph hUo).symm).symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑(((C.pushHomeomorph hUo).symm).symm)) y).det| ≤ 1 := by
    intro y _
    rw [OpenPartialHomeomorph.symm_symm]
    show ENNReal.ofReal |(fderiv ℝ (⇑(C.pushHomeomorph hUo)) y).det| ≤ 1
    rw [show (⇑(C.pushHomeomorph hUo) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = C.invFun from rfl,
      C.det_invFun y]
    simp
  have hfinT : volume ((C.pushHomeomorph hUo).symm).target ≠ ⊤ := by
    rw [show ((C.pushHomeomorph hUo).symm).target = C.ballPlus from rfl]
    exact (Metric.isBounded_ball.subset (Set.inter_subset_left)).measure_lt_top.ne
  obtain ⟨hcomp, hle⟩ :=
    ext_exists_wkpENormLoc_comp_le_kck (n := n) hk ((C.pushHomeomorph hUo).symm)
      (by exact C.contDiff_toFun.contDiffOn)
      (by
        rw [OpenPartialHomeomorph.symm_symm]
        show ContDiffOn ℝ 1 C.invFun ((C.pushHomeomorph hUo).source)
        exact (C.contDiff_invFun.of_le (by exact_mod_cast hk)).contDiffOn)
      hC (by simp) hfinT hp1 hp hW hM0
      (fun γ hγ1 hγ2 l y hy => hM γ hγ1 hγ2 l y (Set.inter_subset_right hy))
  refine ⟨hcomp, ?_⟩
  refine hle.trans (le_of_eq ?_)
  rw [ENNReal.one_rpow, one_mul]
  rfl

/-- **截断常数可以取得与函数无关**（`ext_exists_wkpENormLoc_truncation_le_kcf` 的
一致常数版）：存在 `Cθ ≥ 0`，使对一切 `u ∈ W^{k,p}(Ω)`，
`‖θ·u‖ ≤ Cθ ‖u‖`。 -/
theorem exists_truncation_const {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}
      (hu : extMemWkpOnLoc p k Ω u),
      ∃ h : extMemWkpOnLoc p k Ω (fun x => θ x * u x),
        wkpENormLoc p k Ω (fun x => θ x * u x) h
          ≤ ENNReal.ofReal C * wkpENormLoc p k Ω u hu := by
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
  obtain ⟨-, -, hC⟩ :=
    ext_exists_truncation_jet_le_kcf hp1 hΩ (extWkpJetOf hu) hθ hθc hMder0 hMder
  refine ⟨(extTruncJetKcf hp1 (extWkpJetOf hu) hθ hθc).extMemWkpOnLoc, ?_⟩
  rw [wkpENormLoc_eq_jet hΩ hp1 _ (extTruncJetKcf hp1 (extWkpJetOf hu) hθ hθc)]
  rw [wkpENormLoc_eq_jet hΩ hp1 hu (extWkpJetOf hu)]
  exact hC


/-- **Step 8 (b)**（`eq:ch05-证明-uij`、`eq:ch05-证明-zi`，第 692–707 行）：
设 `v_i = (ζ_iu)∘Ψ_i ∈ W^{k,p}_0(B_i⁺)`（Step 8 (a) 的输出），
`ζ` 光滑紧支撑于 `W_i`。则 `ζ_iu ∈ W^{k,p}_0(U)`。

证明：取 `v_j ∈ C_c^∞(B_i⁺)`、`v_j → v_i` 于 `W^{k,p}(B_i⁺)`，并取
`θ ∈ C_c^∞(W_i)`、`θ ≡ 1` 于 `tsupport ζ`。令 `ψ_j := θ·(v_j∘Φ_i)`：
由 `tsupport v_j ⋐ B_i⁺` 得 `tsupport ψ_j ⋐ U`，故 `ψ_j ∈ C^k_c(U) ⊆ W^{k,p}_0(U)`；
再由复合估计与乘子估计得 `ψ_j → ζu` 于 `W^{k,p}(U)`，用 `W^{k,p}_0` 的极限封闭性收尾。 -/
theorem memWkp0On_of_memWkp0On_ballPlus [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (C : ExtCkChart (n := n) k U x) (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ C.W)
    (hV0 : MemWkp0On p k C.ballPlus (fun y => ζ (C.invFun y) * u (C.invFun y))) :
    MemWkp0On p k U (fun x => ζ x * u x) := by
  classical
  set V : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => ζ (C.invFun y) * u (C.invFun y) with hVdef
  have hmemζ : MemWkpOn p k U (fun x => ζ x * u x) :=
    MemWkpOn.mul_cutoff (n := n) hp1 hk hu hζ hζc
  -- 截断 `θ`
  obtain ⟨W₁, hW₁o, hKW₁, -, θ, hθcd, hθc, hθs, -, -, hθone⟩ :=
    exists_smoothPartitionOfUnity_compact (n := n) C.W_open hζc.isCompact hζs
  obtain ⟨hVmem, v, hvtest, hvconv⟩ := hV0
  set ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j x => θ x * v j (C.toFun x) with hψdef
  have hψcd : ∀ j, ContDiff ℝ (k : ℕ∞) (ψ j) := by
    intro j
    exact (hθcd.of_le (by simp)).mul
      (((hvtest j).1.of_le (by simp)).comp C.contDiff_toFun)
  have hψtsubθ : ∀ j, tsupport (ψ j) ⊆ tsupport θ := by
    intro j
    simpa only [hψdef] using
      (tsupport_mul_subset_left (f := θ) (g := fun x => v j (C.toFun x)))
  have hψtsub : ∀ j, tsupport (ψ j) ⊆ C.W := fun j => (hψtsubθ j).trans hθs
  have hψtsubU : ∀ j, tsupport (ψ j) ⊆ U := by
    intro j
    have hAclosed : IsClosed (tsupport θ ∩ C.toFun ⁻¹' tsupport (v j)) :=
      (isClosed_tsupport θ).inter
        ((isClosed_tsupport (v j)).preimage C.contDiff_toFun.continuous)
    have hAsub : tsupport θ ∩ C.toFun ⁻¹' tsupport (v j) ⊆ U := by
      intro y hy
      have hmem : C.toFun y ∈ C.ballPlus := (hvtest j).2.2 hy.2
      exact (C.mem_iff y (hθs hy.1)).mpr hmem.2
    refine (closure_minimal ?_ hAclosed).trans hAsub
    intro y hy
    refine ⟨subset_tsupport _ (fun h0 => hy (by simp [hψdef, h0])),
      subset_tsupport _ (fun h0 => hy (by simp [hψdef, h0]))⟩
  have hψc : ∀ j, HasCompactSupport (ψ j) := by
    intro j
    exact (hθc.isCompact).of_isClosed_subset (isClosed_tsupport _) (hψtsubθ j)
  have hψmem : ∀ j, MemWkp0On p k U (ψ j) :=
    fun j => memWkp0On_of_contDiff_fin_of_hasCompactSupport hp1 hp hUo
      (hψcd j) (hψc j) (hψtsubU j)
  -- 逐 `j` 的复合载体与截断载体
  have hVj : ∀ j, MemWkpOn p k C.ballPlus (fun y => v j y - V y) := by
    intro j
    exact (memWkpOn_of_contDiff_fin_of_hasCompactSupport
      ((hvtest j).1.of_le (by simp)) (hvtest j).2.1 p
      C.ballPlus).sub hVmem
  choose hcompj hcompjle using fun j =>
    C.exists_comp_pullback_ballPlus hk hUo hp1 hp (hVj j)
  obtain ⟨Cθ, hCθ0, htrunc⟩ := exists_truncation_const (p := p) hp1 (k := k)
    (Ω := U ∩ C.W) (hUo.inter C.W_open) hθcd hθc
  choose hTj hTjle using fun j => htrunc (hcompj j)
  -- 逐点恒等式：`ψ_j - ζu = θ((v_j-V)∘Φ)`
  have hGpt : ∀ j (y : EuclideanSpace ℝ (Fin n)), y ∈ U →
      ψ j y - ζ y * u y = θ y * ((v j - V) (C.toFun y)) := by
    intro j y _
    simp only [hψdef, Pi.sub_apply]
    by_cases hyW : y ∈ C.W
    · have hVval : V (C.toFun y) = ζ y * u y := by
        simp only [hVdef]
        rw [C.left_inv y]
      rw [hVval]
      by_cases hζy : ζ y = 0
      · rw [hζy, zero_mul]; ring
      · rw [hθone y (hKW₁ (subset_tsupport _ (Function.mem_support.mpr hζy)))]
        ring
    · have hθ0 : θ y = 0 := by
        by_contra h0
        exact hyW (hθs (subset_tsupport _ (Function.mem_support.mpr h0)))
      have hζ0' : ζ y = 0 := by
        by_contra h0
        exact hyW (hζs (subset_tsupport _ (Function.mem_support.mpr h0)))
      rw [hθ0, hζ0']; ring
  -- 收敛
  have hconv : ∀ α : MultiIndex n, α.length ≤ k →
      Tendsto (fun j => eLpNorm (fun x => iterDeriv (ψ j) α x
        - cbJet hmemζ α x) p (volume.restrict U)) atTop (nhds 0) := by
    intro α hα
    have hsuppW : ∀ j, tsupport (fun x => ψ j x - ζ x * u x) ⊆ C.W := by
      intro j
      have h1 : Function.support (fun x => ψ j x - ζ x * u x)
          ⊆ tsupport (ψ j) ∪ tsupport (fun x => ζ x * u x) := by
        intro y hy
        by_cases h : ψ j y = 0
        · right
          refine subset_tsupport _ (Function.mem_support.mpr ?_)
          intro h2
          exact hy (by simp only [Pi.sub_apply, h, h2, sub_zero])
        · left
          exact subset_tsupport _ (Function.mem_support.mpr h)
      have h2b : tsupport (fun x => ζ x * u x) ⊆ tsupport ζ := tsupport_mul_subset_left
      have h2 : tsupport (ψ j) ∪ tsupport (fun x => ζ x * u x) ⊆ C.W :=
        Set.union_subset (hψtsub j) (h2b.trans hζs)
      exact (closure_minimal h1 ((isClosed_tsupport _).union
        (isClosed_tsupport _))).trans h2
    have hDae : ∀ j, iterDeriv (ψ j) α - cbJet hmemζ α
        =ᵐ[volume.restrict (U ∩ C.W)] (extWkpJetOf (hTj j)).jet α := by
      intro j
      have hD : HasWeakDerivMulti (fun x => ψ j x - ζ x * u x) α
          (iterDeriv (ψ j) α - cbJet hmemζ α) :=
        ext_hasWeakDerivMulti_sub (hasWeakDerivMulti_iterDeriv_fin (hψcd j) α hα)
          (cbJet_spec hmemζ hα)
      have hloc1 : extHasWeakDerivMultiOn (fun x => ψ j x - ζ x * u x) α
          (iterDeriv (ψ j) α - cbJet hmemζ α) (U ∩ C.W) :=
        extHasWeakDerivMultiOn.of_hasWeakDerivMulti hD
      have hfun : (fun x => ψ j x - ζ x * u x)
          =ᵐ[volume.restrict (U ∩ C.W)] (fun x => θ x * ((v j - V) (C.toFun x))) := by
        filter_upwards [ae_restrict_mem (hUo.measurableSet.inter C.W_open.measurableSet)]
          with y hy
        exact hGpt j y hy.1
      obtain ⟨g₂', hg₂'ae, hg₂'⟩ := extHasWeakDerivMultiOn.congrOn
        (hUo.inter C.W_open) hfun
        (EventuallyEq.refl _ (iterDeriv (ψ j) α - cbJet hmemζ α)) hloc1
      have hMemLpD : MemLp (iterDeriv (ψ j) α - cbJet hmemζ α) p
          (volume.restrict (U ∩ C.W)) := by
        refine ((contDiff_iterDeriv_fin (hψcd j) α 0 (by omega)).continuous
          |>.memLp_of_hasCompactSupport
          (hasCompactSupport_iterDeriv (hψc j) α)).mono_measure
          (Measure.restrict_mono (Set.inter_subset_left) le_rfl) |>.sub ?_
        exact (cbJet_memLp hmemζ hα).mono_measure
          (Measure.restrict_mono (Set.inter_subset_left) le_rfl)
      have hLIg : LocallyIntegrableOn g₂' (U ∩ C.W) :=
        ext_locallyIntegrableOn_of_memLp (MemLp.ae_eq hg₂'ae.symm hMemLpD) hp1
      have hLIJT : LocallyIntegrableOn ((extWkpJetOf (hTj j)).jet α) (U ∩ C.W) :=
        (extWkpJetOf (hTj j)).locallyIntegrableOn hp1 hα
      have huniq := extHasWeakDerivMultiOn.ae_eq_restrict (hUo.inter C.W_open)
        hg₂' ((extWkpJetOf (hTj j)).toMultiOn α hα) hLIg hLIJT
      exact (hg₂'ae.symm).trans huniq
    have hzero : ∀ j, (iterDeriv (ψ j) α - cbJet hmemζ α)
        =ᵐ[volume.restrict (U \ C.W)] 0 := by
      intro j
      have hD : HasWeakDerivMulti (fun x => ψ j x - ζ x * u x) α
          (iterDeriv (ψ j) α - cbJet hmemζ α) :=
        ext_hasWeakDerivMulti_sub (hasWeakDerivMulti_iterDeriv_fin (hψcd j) α hα)
          (cbJet_spec hmemζ hα)
      have hzeroO := HasWeakDerivMulti.ae_eq_zero_on_of_eq_zero
        (isClosed_tsupport (fun x => ψ j x - ζ x * u x)).isOpen_compl
        (fun x hx => image_eq_zero_of_notMem_tsupport hx) hD
      have hsub : U \ C.W ⊆ (tsupport (fun x => ψ j x - ζ x * u x))ᶜ := by
        intro y hy
        intro hc
        exact hy.2 (hsuppW j hc)
      exact ae_mono (Measure.restrict_mono hsub le_rfl) hzeroO
    have hbound : ∀ j, eLpNorm (fun x => iterDeriv (ψ j) α x - cbJet hmemζ α x) p
          (volume.restrict U)
        ≤ ENNReal.ofReal Cθ * (ENNReal.ofReal C.pullbackConst *
            wkpENorm p k C.ballPlus (fun y => v j y - V y) (hVj j)) := by
      intro j
      calc eLpNorm (fun x => iterDeriv (ψ j) α x - cbJet hmemζ α x) p
            (volume.restrict U)
          ≤ eLpNorm ((extWkpJetOf (hTj j)).jet α) p (volume.restrict (U ∩ C.W)) :=
            eLpNorm_le_of_ae_eq_on_inter hUo C.W_open.measurableSet (hDae j) (hzero j)
        _ ≤ wkpENormLoc p k (U ∩ C.W)
              (fun x => θ x * ((v j - V) (C.toFun x))) (hTj j) := by
            show eLpNorm ((extWkpJetOf (hTj j)).jet α) p (volume.restrict (U ∩ C.W))
              ≤ ∑ β ∈ listsUpTo (n := n) k,
                  eLpNorm ((extWkpJetOf (hTj j)).jet β) p (volume.restrict (U ∩ C.W))
            exact Finset.single_le_sum
              (f := fun β => eLpNorm ((extWkpJetOf (hTj j)).jet β) p
                (volume.restrict (U ∩ C.W))) (fun _ _ => bot_le) (mem_listsUpTo.mpr hα)
        _ ≤ ENNReal.ofReal Cθ * wkpENormLoc p k (U ∩ C.W)
              (fun x => (v j - V) (C.toFun x)) (hcompj j) := hTjle j
        _ ≤ ENNReal.ofReal Cθ * (ENNReal.ofReal C.pullbackConst *
              wkpENorm p k C.ballPlus (fun y => v j y - V y) (hVj j)) :=
            mul_le_mul_right (hcompjle j) _
    have hnorm : Tendsto (fun j => wkpENorm p k C.ballPlus
        (fun y => v j y - V y) (hVj j)) atTop (nhds 0) := by
      have hterm : ∀ β ∈ listsUpTo (n := n) k,
          Tendsto (fun j => eLpNorm (wkpRep (hVj j) β) p (volume.restrict C.ballPlus))
            atTop (nhds 0) := by
        intro β hβ
        have hlen : β.length ≤ k := mem_listsUpTo.mp hβ
        have hrep : ∀ j, HasWeakDerivMulti (fun y => v j y - V y) β (wkpRep (hVj j) β) :=
          fun j => (wkpRep_spec (hVj j) hlen).1
        obtain ⟨g, hg, htend⟩ := hvconv β hlen
        have hgae : g =ᵐ[volume] cbJet hVmem β :=
          HasWeakDerivMulti.ae_eq hg (cbJet_spec hVmem hlen)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
          (fun j => bot_le) (fun j => ?_)
        have hae' : wkpRep (hVj j) β
            =ᵐ[volume] (fun y => iterDeriv (v j) β y - cbJet hVmem β y) :=
          HasWeakDerivMulti.ae_eq (hrep j)
            (ext_hasWeakDerivMulti_sub (hasWeakDerivMulti_iterDeriv_fin
              ((hvtest j).1.of_le (by simp)) β hlen)
              (cbJet_spec hVmem hlen))
        have hEq : eLpNorm (wkpRep (hVj j) β) p (volume.restrict C.ballPlus)
            = eLpNorm (fun y => iterDeriv (v j) β y - g y) p
                (volume.restrict C.ballPlus) := by
          rw [eLpNorm_congr_ae (ae_restrict_of_ae hae')]
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hgae.symm] with y hy
          rw [hy]
        exact le_of_eq hEq
      have hfun : (fun j => wkpENorm p k C.ballPlus (fun y => v j y - V y) (hVj j))
          = fun j => ∑ β ∈ listsUpTo (n := n) k,
              eLpNorm (wkpRep (hVj j) β) p (volume.restrict C.ballPlus) :=
        funext fun j => wkpENorm_eq_sum_rep (hVj j)
      rw [hfun]
      exact tendsto_finset_sum_zero _ hterm
    have hupper : Tendsto (fun j => ENNReal.ofReal Cθ * (ENNReal.ofReal C.pullbackConst *
        wkpENorm p k C.ballPlus (fun y => v j y - V y) (hVj j))) atTop (nhds 0) := by
      have h2 : Tendsto (fun j => ENNReal.ofReal C.pullbackConst *
          wkpENorm p k C.ballPlus (fun y => v j y - V y) (hVj j)) atTop (nhds 0) :=
        tendsto_const_mul_zero ENNReal.ofReal_lt_top hnorm
      exact tendsto_const_mul_zero ENNReal.ofReal_lt_top h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun j => bot_le) (fun j => hbound j)
  exact memWkp0On_of_tendsto (p := p) hp1 (k := k) (U := U) hmemζ hψmem
    (g := fun α => cbJet hmemζ α) (G := fun α j => iterDeriv (ψ j) α)
    (fun α hα => cbJet_spec hmemζ hα)
    (fun α hα j => hasWeakDerivMulti_iterDeriv_fin (hψcd j) α hα) hconv


end ExtCkChart

/-! ## 四、Step 8 (c)：单位分解求和（`eq:ch05-证明-包含2`，第 708–716 行） -/

/-- **`W^{k,p}_0` 在开集上只依赖逐点值**：若 `u = u'` 于开集 `U` 上逐点成立、
`u ∈ W^{k,p}_0(U)`、`u' ∈ W^{k,p}(U)`，则 `u' ∈ W^{k,p}_0(U)`。

证明：用 `memWkp0On_of_tendsto`，取常序列；两函数的各阶弱导数在 `U` 上
a.e. 相等（`cb_hasWeakDerivMulti_ae_eq_on_open`），故 `L^p` 误差恒为零。 -/
theorem MemWkp0On.of_eqOn {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u u' : EuclideanSpace ℝ (Fin n) → ℝ} (heq : ∀ x ∈ U, u x = u' x)
    (hu : MemWkp0On p k U u) (hu' : MemWkpOn p k U u') :
    MemWkp0On p k U u' := by
  classical
  have hmem : MemWkpOn p k U u := hu.1
  have hUae : u =ᵐ[volume.restrict U] u' := by
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    exact heq x hx
  refine memWkp0On_of_tendsto (p := p) hp1 (k := k) (U := U) (u := u') hu'
    (v := fun _ => u) (fun _ => hu)
    (g := fun α => cbJet hu' α) (G := fun α _ => cbJet hmem α) ?_ ?_ ?_
  · exact fun α hα => cbJet_spec hu' hα
  · intro α hα _
    exact cbJet_spec hmem hα
  · intro α hα
    have hae : cbJet hmem α =ᵐ[volume.restrict U] cbJet hu' α :=
      cb_hasWeakDerivMulti_ae_eq_on_open hUo hUae (cbJet_spec hmem hα) (cbJet_spec hu' hα)
    have hconst : (fun _ : ℕ => eLpNorm (fun x => cbJet hmem α x - cbJet hu' α x) p
        (volume.restrict U)) = fun _ => 0 := by
      funext m
      rw [show eLpNorm (fun x => cbJet hmem α x - cbJet hu' α x) p (volume.restrict U)
          = eLpNorm (0 : EuclideanSpace ℝ (Fin n) → ℝ) p (volume.restrict U) from by
        refine eLpNorm_congr_ae ?_
        filter_upwards [hae] with x hx
        simp [hx]]
      simp
    rw [hconst]
    exact tendsto_const_nhds

namespace ExtCkChart

/-- **Step 8 (c)**（`eq:ch05-证明-i0`、`eq:ch05-证明-zi`、第 708–716 行）：
设 `{ζ_i}_{i=0}^{N}` 是从属于 `{W₀, W_1, …, W_N}` 的单位分解（`W₀ ⊆ U`、
`W_i = (C i).W` 为拉平卡的源），`u ∈ W^{k,p}(U)`，且
* 内部片：`tsupport ζ₀ ⊆ U`（故 `ζ₀u ∈ W^{k,p}_0(U)`，`S05j`）；
* 边界片：每个 `(ζ_{i+1}u)∘Ψ_i` 属于 `W^{k,p}_0(B_i⁺)`（Step 7 的输出）；
* `∑_i ζ_i = 1` 于 `closure U` 上。
则 `u ∈ W^{k,p}_0(U)`。

这正是笔记 `eq:ch05-证明-包含2` 的拼接：`u = Σ_i ζ_i u`，每片都在
`W^{k,p}_0(U)` 中，再用线性性。 -/
theorem memWkp0On_of_boundary_pieces [NeZero n] {k : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u)
    {N : ℕ} {x₀ : Fin N → EuclideanSpace ℝ (Fin n)}
    (C : ∀ i, ExtCkChart (n := n) k U (x₀ i))
    {W₀ : Set (EuclideanSpace ℝ (Fin n))} (hW₀U : W₀ ⊆ U)
    {ζ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hζcd : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (ζ i))
    (hζc : ∀ i, HasCompactSupport (ζ i))
    (hζsub₀ : tsupport (ζ 0) ⊆ W₀)
    (hζsub : ∀ i : Fin N, tsupport (ζ i.succ) ⊆ (C i).W)
    (hζsum : ∀ x ∈ closure U, ∑ i, ζ i x = 1)
    (hpieces : ∀ i : Fin N, MemWkp0On p k (C i).ballPlus
      (fun y => ζ i.succ ((C i).invFun y) * u ((C i).invFun y))) :
    MemWkp0On p k U u := by
  classical
  -- 内部片
  have hint : MemWkp0On p k U (fun x => ζ 0 x * u x) :=
    memWkp0On_mul_of_tsupport_subset hp1 hp hUo hu (hζcd 0) (hζc 0)
      (hζsub₀.trans hW₀U)
  -- 边界片
  have hbnd : ∀ i : Fin N, MemWkp0On p k U (fun x => ζ i.succ x * u x) :=
    fun i => (C i).memWkp0On_of_memWkp0On_ballPlus hk hUo hp1 hp hu
      (hζcd i.succ) (hζc i.succ) (hζsub i) (hpieces i)
  have hpiece : ∀ i : Fin (N + 1), MemWkp0On p k U (fun x => ζ i x * u x) := by
    intro i
    refine Fin.cases hint (fun j => hbnd j) i
  -- 求和
  have hsum : MemWkp0On p k U (fun x => ∑ i, ζ i x * u x) := by
    have key : ∀ s : Finset (Fin (N + 1)),
        MemWkp0On p k U (fun x => ∑ i ∈ s, ζ i x * u x) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          simpa using memWkp0On_of_contDiff_fin_of_hasCompactSupport (p := p) (m := k)
            hp1 hp hUo (contDiff_const : ContDiff ℝ (k : ℕ∞)
              (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)))
            HasCompactSupport.zero (by simp)
      | insert a s ha ih =>
          have hsplit : (fun x => ∑ i ∈ insert a s, ζ i x * u x)
              = (fun x => ζ a x * u x) + (fun x => ∑ i ∈ s, ζ i x * u x) := by
            funext x
            rw [Finset.sum_insert ha]
            rfl
          rw [hsplit]
          exact (hpiece a).add hp1 ih
    simpa using key Finset.univ
  -- `u = Σ ζ_i u` 于 `U` 上
  have heq : ∀ x ∈ U, (fun x => ∑ i, ζ i x * u x) x = u x := by
    intro x hx
    show ∑ i, ζ i x * u x = u x
    have h1 : ∑ i, ζ i x * u x = (∑ i, ζ i x) * u x := (Finset.sum_mul ..).symm
    rw [h1, hζsum x (subset_closure hx), one_mul]
  exact MemWkp0On.of_eqOn hp1 hUo heq hsum hu

end ExtCkChart

end LeanProject.PDE



