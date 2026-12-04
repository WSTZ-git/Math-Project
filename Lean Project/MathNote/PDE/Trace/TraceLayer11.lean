import MathNote.PDE.Trace.TraceLayer10

/-!
# `traceOperatorCore_kernel` 的 `⇐` 方向：主定理

本文件把 `TraceLayer10.lean` 的两条 `L^q` 收敛（零阶与一阶）接到
`TraceACL.memWkp0On_of_tendsto`，得到**核刻画的 `⇐` 方向**：

`traceClass G u = 0 ⟹ u ∈ W^{1,p}_0(U)`（`1 ≤ p < ∞`、`U` 有界开、`∂U` 为 `C¹`）。

路线：取光滑逼近 `a_k`、截断尺度 `δ̃_k = min δ_k R`（`R` 为满足全部卡片几何条件的阈值），
`v_k := ζ_{δ̃_k} a_k ∈ W^{1,p}_0(U)`；两条收敛给出 `v_k → u` 于 `W^{1,p}(U)`，
再用 `memWkp0On_of_tendsto` 收尾（`W^{1,p}_0` 对 `W^{1,p}` 极限封闭）。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal NNReal Pointwise BigOperators

namespace LeanProject.PDE

variable {m : ℕ}

set_option maxHeartbeats 4000000 in
/-- **核刻画的 `⇐` 方向（`k = 1`）**：若 `u ∈ W^{1,p}(U)` 的规范迹 `traceClass G u` 为零，
则 `u ∈ W^{1,p}_0(U)`。

证明：取 `∂U` 的有限拉平覆盖 `C` 与各卡的 Lipschitz 常数 `L_j`、光滑截断的 Lipschitz
常数 `L_τ`，令 `R > 0` 使 `(2+L_j)·3R ≤ r_j/4` 对一切 `j` 成立，`δ̃_k := min δ_k R`，
`v_k := ζ_{δ̃_k} a_k`。则 `v_k ∈ W^{1,p}_0(U)`，且由 `TraceLayer10` 的两条收敛
（零阶与一阶）得 `v_k → u` 于 `W^{1,p}(U)`，故 `u ∈ W^{1,p}_0(U)`。 -/
theorem memWkp0On_of_traceClass_eq_zero {U : Set (traceRn (m + 1))} {p : ℝ≥0∞}
    (G : traceGeo p U) {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u)
    (h0 : traceClass G u = 0) : MemWkp0On p 1 U u := by
  classical
  have hp := G.one_le_p
  have hptop := G.p_ne_top
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  -- 有限拉平覆盖
  obtain ⟨C⟩ := trace_exists_chartCover G.isBounded G.isC1Boundary
  -- 各卡的 Lipschitz 常数与截断的 Lipschitz 常数
  choose L hL using fun j : C.ι =>
    trace_exists_lipschitzOnWith_closedBall (C.f_contDiff j) (‖C.e j (C.x j)‖ + C.r j)
  obtain ⟨Lτ, hLτ⟩ := exists_smoothTransition_lipschitz
  -- 几何阈值
  set R0 : ℝ := if h : Nonempty C.ι then
    (Finset.univ.inf' Finset.univ_nonempty (fun j : C.ι => C.r j / 4)) else 1 with hR0
  have hR0pos : 0 < R0 := by
    rw [hR0]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro j _
      exact div_pos (C.r_pos j) (by norm_num)
    · norm_num
  have hR0le : ∀ j : C.ι, R0 ≤ C.r j / 4 := by
    intro j
    rw [hR0, dif_pos (⟨j⟩ : Nonempty C.ι)]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  set Lmax : ℝ≥0 := ∑ j : C.ι, L j with hLmaxdef
  set R : ℝ := R0 / (3 * (2 + (Lmax : ℝ))) with hRdef
  have hRpos : 0 < R := by
    rw [hRdef]
    exact div_pos hR0pos (by positivity)
  have hR2 : ∀ j, (2 + (L j : ℝ)) * (3 * R) ≤ C.r j / 4 := by
    intro j
    have hLj : (L j : ℝ) ≤ (Lmax : ℝ) := by
      have h := Finset.single_le_sum (f := L) (fun i _ => (L i).coe_nonneg) (Finset.mem_univ j)
      exact_mod_cast h
    have h1 : (2 + (L j : ℝ)) ≤ 2 + (Lmax : ℝ) := by linarith
    have h3 : (2 + (L j : ℝ)) * (3 * R) ≤ (2 + (Lmax : ℝ)) * (3 * R) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : (2 + (Lmax : ℝ)) * (3 * R) = R0 := by
      rw [hRdef]
      field_simp
    linarith [hR0le j]
  -- 主构造
  refine memWkp0On_of_tendsto hp hu
    (v := fun k x => traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hRpos k) x
      * (traceApproxData G hu).1 k x)
    (g := fun α => (traceApproxData G hu).2 α)
    (G := fun α k => iterDeriv (fun x => traceCutoff U (traceDeltaCap G hu R k)
      (traceDeltaCap_pos G hu hRpos k) x * (traceApproxData G hu).1 k x) α) ?_ ?_ ?_ ?_
  · -- `v_k ∈ W^{1,p}_0(U)`
    intro k
    exact trace_cutoff_mul_memWkp0On G.isOpen G.isBounded hp hptop
      (traceDeltaCap_pos G hu hRpos k) (traceApproxData_contDiff G hu k)
  · -- 弱导数
    intro α hα
    exact (traceApproxData_jet G hu hα).1
  · -- 弱导数的代表
    intro α hα k
    exact hasWeakDerivMulti_iterDeriv
      (trace_contDiff_cutoff_mul (traceDeltaCap_pos G hu hRpos k) (traceApproxData_contDiff G hu k)) α
  · -- 收敛
    intro α hα
    rcases α with _ | ⟨i, is⟩
    · -- 零阶
      have hconv := trace_lintegral_cutoff_mul_sub_tendsto (G := G) hu h0 hRpos
      have hmem_nil : MemLp ((traceApproxData G hu).2 []) p (volume.restrict U) := by
        rw [traceApproxData_nil_eq G hu]
        exact trace_memLp_of_memWkpOn hu
      have hmeas : ∀ k, AEStronglyMeasurable (fun x : traceRn (m + 1) =>
          (fun y => traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hRpos k) y
            * (traceApproxData G hu).1 k y) x - (traceApproxData G hu).2 [] x)
          (volume.restrict U) := fun k =>
        (trace_contDiff_cutoff_mul (traceDeltaCap_pos G hu hRpos k)
          (traceApproxData_contDiff G hu k)).continuous.aestronglyMeasurable.sub
          hmem_nil.aestronglyMeasurable
      exact trace_tendsto_eLpNorm_of_tendsto_lintegral (μ := volume.restrict U) hp0 hptop hmeas hconv
    · have his : is = [] := by simpa using hα
      subst his
      have hconv := trace_lintegral_cutoff_deriv_sub_tendsto (G := G) hu h0 C L hL hLτ hRpos hR2 i
      have hmeas : ∀ k, AEStronglyMeasurable (fun x : traceRn (m + 1) =>
          iterDeriv (fun y => traceCutoff U (traceDeltaCap G hu R k)
            (traceDeltaCap_pos G hu hRpos k) y * (traceApproxData G hu).1 k y) [i] x
            - (traceApproxData G hu).2 [i] x) (volume.restrict U) := fun k =>
        (contDiff_iterDeriv (trace_contDiff_cutoff_mul (traceDeltaCap_pos G hu hRpos k)
          (traceApproxData_contDiff G hu k)) [i]).continuous.aestronglyMeasurable.sub
          (trace_memLp_approxData G hu i).aestronglyMeasurable
      exact trace_tendsto_eLpNorm_of_tendsto_lintegral (μ := volume.restrict U) hp0 hptop hmeas hconv

/-! ## 零维情形

`traceRn 0 = EuclideanSpace ℝ (Fin 0)` 是单点空间：
唯一的多重指标是 `[]`。若 `U = univ` 用常函数列逼近，
若 `U = ∅` 用零函数列（此时 `volume.restrict U = 0`）。 -/

/-- 零维时 `W^{k,p}(U) = W^{k,p}_0(U)`。 -/
theorem memWkp0On_of_memWkpOn_zero {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn 0)}
    {u : traceRn 0 → ℝ} (hu : MemWkpOn p k U u) : MemWkp0On p k U u := by
  classical
  haveI : Subsingleton (traceRn 0) := inferInstance
  by_cases hUne : U.Nonempty
  · -- `U = univ`：用常函数 `u 0` 逼近
    have hUuniv : U = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨y, hy⟩ := hUne
      rw [Subsingleton.elim x y]
      exact hy
    subst hUuniv
    refine ⟨hu, fun _ => fun _ => u 0, ?_, ?_⟩
    · intro m
      exact ⟨contDiff_const, (isClosed_tsupport _).isCompact, Set.subset_univ _⟩
    · intro α hα
      rcases α with _ | ⟨i, is⟩
      · refine ⟨u, rfl, ?_⟩
        have hfun : (fun x : traceRn 0 => (fun _ => u 0) x - u x) = 0 := by
          funext x
          rw [Subsingleton.elim x 0]
          simp
        have hconst : (fun m => eLpNorm (fun x : traceRn 0 =>
            iterDeriv (fun _ => u 0) [] x - u x) p (volume.restrict Set.univ)) = fun _ : ℕ => (0 : ℝ≥0∞) := by
          funext m
          rw [iterDeriv_nil]
          rw [show (fun x : traceRn 0 => (fun _ => u 0) x - u x) = 0 from hfun]
          simp
        rw [hconst]
        simp
      · exact i.elim0
  · -- `U = ∅`：用零函数
    have hUe : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hUne
    subst hUe
    refine ⟨hu, fun _ => 0, ?_, ?_⟩
    · intro m
      exact ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport_zero]⟩
    · intro α hα
      rcases α with _ | ⟨i, is⟩
      · refine ⟨u, rfl, ?_⟩
        simp
      · exact i.elim0

end LeanProject.PDE
