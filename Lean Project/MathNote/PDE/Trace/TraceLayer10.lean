import MathNote.PDE.Trace.TraceLayer9

/-!
# `traceOperatorCore_kernel` 的 `⇐` 方向：零阶与一阶 `L^q` 收敛

本文件把 `TraceLayer8.lean` 的三项估计与 `TraceLayer9.lean` 的加强层估计组装成
两条 `L^q` 收敛结论，它们是 `memWkp0On_of_tendsto` 的 `htend` 输入（`α = []` 与 `α = [i]`）。

## 内容

1. 两个**抽象收尾引理**：`F ≤ c(A+B)` 且 `A,B → 0` ⟹ `F → 0`；三项版本；
2. `trace_lintegral_jetDensity_layer_tendsto_zero`：jet 和 `Σ_j|∂_j w_k|^q` 在
   收缩边界层上的积分趋于零；
3. `trace_lintegral_cutoff_mul_sub_tendsto`：零阶 `ζ_k a_k - g₀` 的 `L^q` 收敛；
4. `trace_lintegral_cutoff_deriv_sub_tendsto`：一阶 `∂ᵢ(ζ_k a_k) - g_i` 的 `L^q` 收敛。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal NNReal Pointwise BigOperators

namespace LeanProject.PDE

variable {m : ℕ}

/-! ## 一、两个抽象收尾引理 -/

/-- **两项收尾**：`F_k ≤ c(A_k + B_k)`、`A_k → 0`、`B_k → 0`、`c < ⊤` ⟹ `F_k → 0`。 -/
theorem trace_tendsto_zero_of_le_mul_add {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {F A B : ℕ → ℝ≥0∞} (h : ∀ k, F k ≤ c * (A k + B k))
    (hA : Tendsto A atTop (nhds 0)) (hB : Tendsto B atTop (nhds 0)) :
    Tendsto F atTop (nhds 0) := by
  have hAB : Tendsto (fun k => A k + B k) atTop (nhds (0 + 0)) := hA.add hB
  have hcAB : Tendsto (fun k => c * (A k + B k)) atTop (nhds 0) := by
    have h1 := trace_tendsto_const_mul_zero hc (by simpa using hAB)
    simpa using h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcAB
    (Eventually.of_forall fun k => bot_le) (Eventually.of_forall h)

/-- **三项收尾**：`F_k ≤ c(c(A_k + B_k) + C_k)`、三者均 `→ 0`、`c < ⊤` ⟹ `F_k → 0`。 -/
theorem trace_tendsto_zero_of_le_mul_add3 {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {F A B C : ℕ → ℝ≥0∞} (h : ∀ k, F k ≤ c * (c * (A k + B k) + C k))
    (hA : Tendsto A atTop (nhds 0)) (hB : Tendsto B atTop (nhds 0))
    (hC : Tendsto C atTop (nhds 0)) :
    Tendsto F atTop (nhds 0) := by
  have hAB : Tendsto (fun k => A k + B k) atTop (nhds (0 + 0)) := hA.add hB
  have h1 : Tendsto (fun k => c * (A k + B k)) atTop (nhds 0) := by
    have h2 := trace_tendsto_const_mul_zero hc (by simpa using hAB)
    simpa using h2
  have h2 : Tendsto (fun k => c * (A k + B k) + C k) atTop (nhds (0 + 0)) := h1.add hC
  have h3 : Tendsto (fun k => c * (c * (A k + B k) + C k)) atTop (nhds 0) := by
    have h4 := trace_tendsto_const_mul_zero hc (by simpa using h2)
    simpa using h4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun k => bot_le) (Eventually.of_forall h)

/-! ## 二、通过 `traceApproxData` 取得的基本事实 -/

/-- 逼近数据的第零阶弱导数代表就是 `u` 本身（`[]` 阶的 `HasWeakDerivMulti` 是等式）。 -/
theorem traceApproxData_nil_eq {p : ℝ≥0∞} {U : Set (traceRn (m + 1))} (G : traceGeo p U)
    {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u) :
    (traceApproxData G hu).2 [] = u :=
  (traceApproxData_jet G hu (α := []) (by simp)).1

/-- `u ∈ L^p(U)`（由 `MemWkpOn p 1 U u` 的零阶分量）。 -/
theorem trace_memLp_of_memWkpOn {p : ℝ≥0∞} {U : Set (traceRn (m + 1))}
    {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u) :
    MemLp u p (volume.restrict U) := by
  obtain ⟨g, hg, hmem⟩ := hu [] (by simp)
  rwa [show g = u from hg] at hmem

/-! ## 三、jet 和在收缩边界层上的收敛 -/

set_option maxHeartbeats 2000000 in
/-- **jet 和在收缩边界层上的积分趋于零**。

设 `w_k` 光滑、`v_j` 在 `L^q(U)` 中可测、`∫_U |∂_j w_k - v_j|^q → 0`（每个 `j`），
`∫_U |v_j|^q < ⊤`，`η_k → 0`、`η_k > 0`。则
`∫_{U ∩ {d < η_k}} Σ_j |∂_j w_k|^q → 0`。 -/
theorem trace_lintegral_jetDensity_layer_tendsto_zero {U : Set (traceRn (m + 1))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Uᶜ.Nonempty)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {w : ℕ → traceRn (m + 1) → ℝ} (hw : ∀ k, ContDiff ℝ (↑(⊤ : ℕ∞)) (w k))
    {v : Fin (m + 1) → traceRn (m + 1) → ℝ}
    (hv : ∀ j, AEStronglyMeasurable (v j) (volume.restrict U))
    (hconv : ∀ j : Fin (m + 1), Tendsto (fun k => ∫⁻ x in U,
      ENNReal.ofReal |iterDeriv (w k) [j] x - v j x| ^ p.toReal) atTop (nhds 0))
    (hfinv : ∀ j : Fin (m + 1), (∫⁻ x in U, ENNReal.ofReal |v j x| ^ p.toReal) ≠ ⊤)
    {η : ℕ → ℝ} (hη0 : ∀ n, 0 < η n) (hη : Tendsto η atTop (nhds 0)) :
    Tendsto (fun k => ∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
      traceJetDensity p (w k) x) atTop (nhds 0) := by
  classical
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hq0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  -- (i) 每个 `j`：`∫_{层} ofReal(|∂_j w_k|^q) → 0`
  have hj : ∀ j : Fin (m + 1), Tendsto (fun k =>
      ∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
        ENNReal.ofReal (|iterDeriv (w k) [j] x| ^ p.toReal)) atTop (nhds 0) := by
    intro j
    have hbase : Tendsto (fun k => ∫⁻ x in U,
        ENNReal.ofReal |iterDeriv (w k) [j] x - v j x| ^ p.toReal) atTop (nhds 0) := hconv j
    have hshrink : Tendsto (fun k =>
        ∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
          ENNReal.ofReal |v j x| ^ p.toReal) atTop (nhds 0) :=
      trace_lintegral_layer_shrink_tendsto_zero hU hUb hUc (hfinv j) hη0 hη
    refine trace_tendsto_zero_of_le_mul_add
      (c := ENNReal.ofReal (2 ^ (p.toReal - 1))) ENNReal.ofReal_ne_top (fun k => ?_) hbase hshrink
    have hfun : (fun x : traceRn (m + 1) => ENNReal.ofReal (|iterDeriv (w k) [j] x| ^ p.toReal))
        = fun x => ENNReal.ofReal
            |((iterDeriv (w k) [j] x - v j x) + v j x)| ^ p.toReal := by
      funext x
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
      congr 1
      rw [show (iterDeriv (w k) [j] x - v j x) + v j x = iterDeriv (w k) [j] x by ring]
    rw [hfun]
    have hmeasA : AEMeasurable (fun x : traceRn (m + 1) =>
        ENNReal.ofReal |iterDeriv (w k) [j] x - v j x| ^ p.toReal)
        (volume.restrict (U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k})) :=
      ((by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal |t| ^ p.toReal).comp_aemeasurable
        ((((contDiff_iterDeriv (hw k) [j]).continuous.aestronglyMeasurable).sub
          (hv j)).aemeasurable)).mono_measure
        (Measure.restrict_mono_set volume Set.inter_subset_left)
    calc (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
          ENNReal.ofReal |((iterDeriv (w k) [j] x - v j x) + v j x)| ^ p.toReal)
        ≤ (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
            ENNReal.ofReal (2 ^ (p.toReal - 1)) *
              (ENNReal.ofReal |iterDeriv (w k) [j] x - v j x| ^ p.toReal
                + ENNReal.ofReal |v j x| ^ p.toReal)) :=
          lintegral_mono fun x => trace_ofReal_abs_add_rpow_le hq1 _ _
      _ = ENNReal.ofReal (2 ^ (p.toReal - 1)) *
            ((∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
                ENNReal.ofReal |iterDeriv (w k) [j] x - v j x| ^ p.toReal)
              + (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
                ENNReal.ofReal |v j x| ^ p.toReal)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hmeasA]
      _ ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
            ((∫⁻ x in U, ENNReal.ofReal |iterDeriv (w k) [j] x - v j x| ^ p.toReal)
              + (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
                ENNReal.ofReal |v j x| ^ p.toReal)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) bot_le
          exact lintegral_mono_set Set.inter_subset_left
  -- (ii) 有限和
  have hsum : Tendsto (fun k => ∑ j : Fin (m + 1),
      ∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
        ENNReal.ofReal (|iterDeriv (w k) [j] x| ^ p.toReal)) atTop (nhds 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin (m + 1)))
      (f := fun j k => ∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < η k},
        ENNReal.ofReal (|iterDeriv (w k) [j] x| ^ p.toReal))
      (a := fun _ => 0) (fun j _ => hj j)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun k => bot_le) (Eventually.of_forall fun k => ?_)
  refine le_of_eq ?_
  have hjet : traceJetDensity p (w k) = fun x : traceRn (m + 1) =>
      ∑ j : Fin (m + 1), ENNReal.ofReal (|iterDeriv (w k) [j] x| ^ p.toReal) := rfl
  rw [hjet]
  exact lintegral_finsetSum' _ fun j _ =>
    (by fun_prop : Measurable fun t : ℝ =>
      ENNReal.ofReal (|t| ^ p.toReal)).comp_aemeasurable
      ((contDiff_iterDeriv (hw k) [j]).continuous.aestronglyMeasurable).aemeasurable

/-! ## 四、零阶收敛 -/

set_option maxHeartbeats 3000000 in
/-- **零阶 `L^q` 收敛**：`ζ_k a_k - g₀ → 0` 于 `L^q(U)`（`g₀ = D^0 u`）。 -/
theorem trace_lintegral_cutoff_mul_sub_tendsto {U : Set (traceRn (m + 1))} {p : ℝ≥0∞}
    (G : traceGeo p U) {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u)
    (h0 : traceClass G u = 0) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun k => ∫⁻ x in U, ENNReal.ofReal
      |traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x
        * (traceApproxData G hu).1 k x - (traceApproxData G hu).2 [] x| ^ p.toReal)
      atTop (nhds 0) := by
  classical
  have hp := G.one_le_p
  have hptop := G.p_ne_top
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hU := G.isOpen
  have hUb := G.isBounded
  have hUc : Uᶜ.Nonempty := trace_compl_nonempty_of_isBounded hUb
  have hg0 : (traceApproxData G hu).2 [] = u := traceApproxData_nil_eq G hu
  have hmem : MemLp ((traceApproxData G hu).2 []) p (volume.restrict U) := by
    rw [hg0]; exact trace_memLp_of_memWkpOn hu
  have hw : ∀ k, AEStronglyMeasurable ((traceApproxData G hu).1 k) (volume.restrict U) :=
    fun k => ((traceApproxData_contDiff G hu k).continuous).aestronglyMeasurable
  have hwlim : AEStronglyMeasurable ((traceApproxData G hu).2 [])
      (volume.restrict U) := hmem.aestronglyMeasurable
  have hconv : Tendsto (fun k => ∫⁻ x in U,
      ENNReal.ofReal |(traceApproxData G hu).1 k x - (traceApproxData G hu).2 [] x| ^ p.toReal)
      atTop (nhds 0) :=
    trace_approx_jet_lintegral_tendsto_zero (G := G) hu [] (by simp)
  have hfinw : (∫⁻ x in U, ENNReal.ofReal |(traceApproxData G hu).2 [] x| ^ p.toReal) ≠ ⊤ :=
    trace_lintegral_ofReal_rpow_lt_top_of_memLp hp0 hptop hmem
  have hη0 : ∀ k, 0 < 3 * traceDeltaCap G hu R k := fun k =>
    mul_pos (by norm_num) (traceDeltaCap_pos G hu hR k)
  have hη : Tendsto (fun k => 3 * traceDeltaCap G hu R k) atTop (nhds 0) := by
    have h := (traceDeltaCap_tendsto_zero (G := G) hu hR h0).const_mul 3
    simpa using h
  have hlayer := trace_layer_lintegral_approx_tendsto_zero hU hUb hUc hp hptop hw hwlim
    hconv hfinw hη0 hη
  refine trace_tendsto_zero_of_le_mul_add
    (c := ENNReal.ofReal (2 ^ (p.toReal - 1))) ENNReal.ofReal_ne_top (fun k => ?_) hconv hlayer
  -- 逐点分解：`ζ a - g₀ = (a - g₀) + (ζ - 1) a`
  have hcongr : (∫⁻ x in U, ENNReal.ofReal
        |traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x
          * (traceApproxData G hu).1 k x - (traceApproxData G hu).2 [] x| ^ p.toReal)
      = ∫⁻ x in U, ENNReal.ofReal
        |((traceApproxData G hu).1 k x - (traceApproxData G hu).2 [] x)
          + (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1)
            * (traceApproxData G hu).1 k x| ^ p.toReal := by
    refine lintegral_congr fun x => ?_
    have hx : traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x
          * (traceApproxData G hu).1 k x - (traceApproxData G hu).2 [] x
        = ((traceApproxData G hu).1 k x - (traceApproxData G hu).2 [] x)
          + (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1)
            * (traceApproxData G hu).1 k x := by ring
    rw [hx]
  rw [hcongr]
  -- 第二项受层积分控制
  have hkey : (∫⁻ x in U, ENNReal.ofReal
        |(traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1)
          * (traceApproxData G hu).1 k x| ^ p.toReal)
      ≤ (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < 3 * traceDeltaCap G hu R k},
          ENNReal.ofReal |(traceApproxData G hu).1 k x| ^ p.toReal) :=
    trace_lintegral_cutoff_sub_one_mul_le hp0 hptop (traceDeltaCap_pos G hu hR k) hU
  have hmeasB : AEMeasurable (fun x : traceRn (m + 1) => ENNReal.ofReal
        |(traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1)
          * (traceApproxData G hu).1 k x| ^ p.toReal) (volume.restrict U) :=
    ((by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal |t| ^ p.toReal).comp_aemeasurable
      (((traceCutoff_contDiff (traceDeltaCap_pos G hu hR k)).continuous.sub continuous_const).mul
        ((traceApproxData_contDiff G hu k).continuous)).aestronglyMeasurable.aemeasurable)
  calc (∫⁻ x in U, ENNReal.ofReal
        |((traceApproxData G hu).1 k x - (traceApproxData G hu).2 [] x)
          + (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1)
            * (traceApproxData G hu).1 k x| ^ p.toReal)
      ≤ (∫⁻ x in U, ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          (ENNReal.ofReal |(traceApproxData G hu).1 k x - (traceApproxData G hu).2 [] x| ^ p.toReal
            + ENNReal.ofReal
                |(traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1)
                  * (traceApproxData G hu).1 k x| ^ p.toReal)) :=
        lintegral_mono fun x => trace_ofReal_abs_add_rpow_le hq1 _ _
    _ = ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          ((∫⁻ x in U, ENNReal.ofReal
              |(traceApproxData G hu).1 k x - (traceApproxData G hu).2 [] x| ^ p.toReal)
            + (∫⁻ x in U, ENNReal.ofReal
                |(traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1)
                  * (traceApproxData G hu).1 k x| ^ p.toReal)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right' _ hmeasB]
    _ ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          ((∫⁻ x in U, ENNReal.ofReal
              |(traceApproxData G hu).1 k x - (traceApproxData G hu).2 [] x| ^ p.toReal)
            + (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < 3 * traceDeltaCap G hu R k},
                ENNReal.ofReal |(traceApproxData G hu).1 k x| ^ p.toReal)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl hkey) bot_le

/-! ## 五、一阶收敛 -/

/-- 三项逐点不等式：`ofReal|x+y+z|^q ≤ c(c(ofReal|x|^q + ofReal|y|^q) + ofReal|z|^q)`。 -/
theorem trace_ofReal_abs_three_add_rpow_le {q : ℝ} (hq : 1 ≤ q) (x y z : ℝ) :
    ENNReal.ofReal |x + y + z| ^ q
      ≤ ENNReal.ofReal (2 ^ (q - 1)) *
          (ENNReal.ofReal (2 ^ (q - 1)) *
              (ENNReal.ofReal |x| ^ q + ENNReal.ofReal |y| ^ q)
            + ENNReal.ofReal |z| ^ q) := by
  have h1 : ENNReal.ofReal |x + y + z| ^ q
      ≤ ENNReal.ofReal (2 ^ (q - 1)) *
          (ENNReal.ofReal |x + y| ^ q + ENNReal.ofReal |z| ^ q) :=
    trace_ofReal_abs_add_rpow_le hq (x + y) z
  have h2 : ENNReal.ofReal |x + y| ^ q
      ≤ ENNReal.ofReal (2 ^ (q - 1)) *
          (ENNReal.ofReal |x| ^ q + ENNReal.ofReal |y| ^ q) :=
    trace_ofReal_abs_add_rpow_le hq x y
  calc ENNReal.ofReal |x + y + z| ^ q
      ≤ ENNReal.ofReal (2 ^ (q - 1)) *
          (ENNReal.ofReal |x + y| ^ q + ENNReal.ofReal |z| ^ q) := h1
    _ ≤ ENNReal.ofReal (2 ^ (q - 1)) *
          (ENNReal.ofReal (2 ^ (q - 1)) *
              (ENNReal.ofReal |x| ^ q + ENNReal.ofReal |y| ^ q)
            + ENNReal.ofReal |z| ^ q) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) bot_le
        exact h2

/-- **三项收尾（最终成立版本，`c*(A + c*(B + C))` 形）**。 -/
theorem trace_tendsto_zero_of_le_mul_add3' {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {F A B C : ℕ → ℝ≥0∞} (h : ∀ᶠ k in atTop, F k ≤ c * (A k + c * (B k + C k)))
    (hA : Tendsto A atTop (nhds 0)) (hB : Tendsto B atTop (nhds 0))
    (hC : Tendsto C atTop (nhds 0)) :
    Tendsto F atTop (nhds 0) := by
  have hBC : Tendsto (fun k => B k + C k) atTop (nhds (0 + 0)) := hB.add hC
  have h1 : Tendsto (fun k => c * (B k + C k)) atTop (nhds 0) := by
    have h2 := trace_tendsto_const_mul_zero hc (by simpa using hBC)
    simpa using h2
  have h2 : Tendsto (fun k => A k + c * (B k + C k)) atTop (nhds (0 + 0)) := hA.add h1
  have h3 : Tendsto (fun k => c * (A k + c * (B k + C k))) atTop (nhds 0) := by
    have h4 := trace_tendsto_const_mul_zero hc (by simpa using h2)
    simpa using h4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun k => bot_le) h

/-- 可测性：`x ↦ ofReal|x|^q`。 -/
theorem trace_measurable_ofReal_abs_rpow (q : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal |t| ^ q := by fun_prop

/-- `traceApproxData` 的一阶分量属于 `L^p(U)`。 -/
theorem trace_memLp_approxData {p : ℝ≥0∞} {U : Set (traceRn (m + 1))} (G : traceGeo p U)
    {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u) (i : Fin (m + 1)) :
    MemLp ((traceApproxData G hu).2 [i]) p (volume.restrict U) := by
  obtain ⟨g, hg, hgm⟩ := hu [i] (by simp)
  have hae : (traceApproxData G hu).2 [i] =ᵐ[volume.restrict U] g :=
    ae_restrict_of_ae (HasWeakDerivMulti.ae_eq (traceApproxData_jet G hu (α := [i]) (by simp)).1 hg)
  exact hgm.ae_eq hae.symm

set_option maxHeartbeats 4000000 in
/-- **一阶的逐 `k` 估计**：三项分解后每一项换成可取极限的上界。 -/
theorem trace_lintegral_cutoff_deriv_sub_bound {U : Set (traceRn (m + 1))} {p : ℝ≥0∞}
    (G : traceGeo p U) {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u)
    (C : traceChartCover U) (L : C.ι → ℝ≥0)
    (hL : ∀ j, LipschitzOnWith (L j) (C.f j)
      (Metric.closedBall (0 : traceRn (m + 1)) (‖C.e j (C.x j)‖ + C.r j)))
    {Lτ : ℝ≥0} (hLτ : LipschitzWith Lτ Real.smoothTransition)
    {R : ℝ} (hR : 0 < R) (hR2 : ∀ j, (2 + (L j : ℝ)) * (3 * R) ≤ C.r j / 4)
    (i : Fin (m + 1)) (k : ℕ)
    (hεk : traceEps G hu k ≤ traceDeltaCap G hu R k) :
    (∫⁻ x in U, ENNReal.ofReal |iterDeriv (fun y => traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) y * ((traceApproxData G hu).1 k) y) [i] x
        - ((traceApproxData G hu).2 [i]) x| ^ p.toReal)
      ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
        (ENNReal.ofReal (2 ^ (p.toReal - 1)) * ((∫⁻ x in U, ENNReal.ofReal |iterDeriv ((traceApproxData G hu).1 k) [i] x - ((traceApproxData G hu).2 [i]) x| ^ p.toReal)
              + (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < 3 * traceDeltaCap G hu R k}, ENNReal.ofReal |((traceApproxData G hu).2 [i]) x| ^ p.toReal))
          + (traceK1 C L Lτ p * ENNReal.ofReal (traceDeltaCap G hu R k)
                  + traceK2 C L Lτ p * (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < (1 + (↑(Finset.univ.sum (fun j : C.ι => L j)) : ℝ)) * (3 * traceDeltaCap G hu R k)}, traceJetDensity p ((traceApproxData G hu).1 k) x))) := by
  classical
  have hp := G.one_le_p
  have hptop := G.p_ne_top
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hU := G.isOpen
  have hUb := G.isBounded
  have hUc : Uᶜ.Nonempty := trace_compl_nonempty_of_isBounded hUb
  have hδ : 0 < traceDeltaCap G hu R k := traceDeltaCap_pos G hu hR k
  have hLmax : ∀ j : C.ι, L j ≤ (Finset.univ.sum (fun j : C.ι => L j)) := fun j =>
    Finset.single_le_sum (f := L) (fun i _ => (L i).coe_nonneg) (Finset.mem_univ j)
  have hgeom : ∀ j, (2 + (L j : ℝ)) * (3 * traceDeltaCap G hu R k) ≤ C.r j / 4 := by
    intro j
    have h1 : (0 : ℝ) ≤ 2 + (L j : ℝ) := by positivity
    have h2 : 3 * traceDeltaCap G hu R k ≤ 3 * R := by linarith [traceDeltaCap_le_R G hu R k]
    exact (mul_le_mul_of_nonneg_left h2 h1).trans (hR2 j)
  have hΔ : ∀ j, (1 + (L j : ℝ)) * (3 * traceDeltaCap G hu R k) ≤ (1 + (↑(Finset.univ.sum (fun j : C.ι => L j)) : ℝ)) * (3 * traceDeltaCap G hu R k) := by
    intro j
    have h1 : (0 : ℝ) ≤ 3 * traceDeltaCap G hu R k := by positivity
    have h2 : (1 + (L j : ℝ)) ≤ (1 + (↑(Finset.univ.sum (fun j : C.ι => L j)) : ℝ)) := by
      have h3 : (L j : ℝ) ≤ (↑(Finset.univ.sum (fun j : C.ι => L j)) : ℝ) := by
        exact_mod_cast hLmax j
      linarith
    exact mul_le_mul_of_nonneg_right h2 h1
  have hBmass : (∫⁻ z in frontier U, ENNReal.ofReal |((traceApproxData G hu).1 k) z| ^ p.toReal
        ∂(traceSurfaceMeasure U)) = ENNReal.ofReal ((traceEps G hu k) ^ p.toReal) :=
    trace_boundary_lintegral_eq_ofReal_rpow hp0 hptop
      ((traceApproxData_contDiff G hu k).continuous.aestronglyMeasurable)
      (traceMemLp_of_continuous G.isBounded G.isC1Boundary
        ((traceApproxData_contDiff G hu k).continuous)).eLpNorm_lt_top.ne
  have ha1 : ContDiff ℝ 1 ((traceApproxData G hu).1 k) :=
    (traceApproxData_contDiff G hu k).of_le (by simp)
  have hthird := trace_lintegral_cutoff_deriv_le (p := p) (a := ((traceApproxData G hu).1 k)) hp hptop C hU hUc L hL hLτ i
    hδ hgeom hΔ ha1
    (traceEps_nonneg G hu k) hεk hBmass
  -- 乘积法则
  have hprod : ∀ x, iterDeriv (fun y => traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) y * ((traceApproxData G hu).1 k) y) [i] x
      = traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x * iterDeriv (((traceApproxData G hu).1 k)) [i] x
        + iterDeriv (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k)) [i] x * ((traceApproxData G hu).1 k) x := fun x =>
    congr_fun (trace_iterDeriv_cutoff_mul_single hδ (traceApproxData_contDiff G hu k) i) x
  have hcongr : (∫⁻ x in U, ENNReal.ofReal
        |iterDeriv (fun y => traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) y * ((traceApproxData G hu).1 k) y) [i] x - ((traceApproxData G hu).2 [i]) x| ^ p.toReal)
      = ∫⁻ x in U, ENNReal.ofReal
        |(traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x * (iterDeriv (((traceApproxData G hu).1 k)) [i] x - ((traceApproxData G hu).2 [i]) x))
          + ((traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1) * ((traceApproxData G hu).2 [i]) x)
          + (iterDeriv (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k)) [i] x * ((traceApproxData G hu).1 k) x)| ^ p.toReal := by
    refine lintegral_congr fun x => ?_
    have hx : iterDeriv (fun y => traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) y * ((traceApproxData G hu).1 k) y) [i] x - ((traceApproxData G hu).2 [i]) x
        = (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x * (iterDeriv (((traceApproxData G hu).1 k)) [i] x - ((traceApproxData G hu).2 [i]) x))
          + ((traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1) * ((traceApproxData G hu).2 [i]) x)
          + (iterDeriv (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k)) [i] x * ((traceApproxData G hu).1 k) x) := by
      rw [hprod x]; ring
    rw [hx]
  rw [hcongr]
  -- 三项的测度性
  have hg_meas : AEStronglyMeasurable ((traceApproxData G hu).2 [i]) (volume.restrict U) :=
    (trace_memLp_approxData G hu i).aestronglyMeasurable
  have hY : AEStronglyMeasurable (fun x : traceRn (m + 1) =>
      traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x * (iterDeriv (((traceApproxData G hu).1 k)) [i] x - ((traceApproxData G hu).2 [i]) x))
      (volume.restrict U) :=
    (traceCutoff_contDiff hδ).continuous.aestronglyMeasurable.mul
      (((contDiff_iterDeriv (traceApproxData_contDiff G hu k) [i]).continuous.aestronglyMeasurable).sub
        hg_meas)
  have hZ : AEStronglyMeasurable (fun x : traceRn (m + 1) =>
      (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1) * ((traceApproxData G hu).2 [i]) x) (volume.restrict U) :=
    ((traceCutoff_contDiff hδ).continuous.sub continuous_const).aestronglyMeasurable.mul hg_meas
  have hW : AEStronglyMeasurable (fun x : traceRn (m + 1) =>
      iterDeriv (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k)) [i] x * ((traceApproxData G hu).1 k) x) (volume.restrict U) :=
    (contDiff_iterDeriv (traceCutoff_contDiff hδ) [i]).continuous.aestronglyMeasurable.mul
      ((traceApproxData_contDiff G hu k).continuous.aestronglyMeasurable)
  have hZW : AEStronglyMeasurable (fun x : traceRn (m + 1) =>
      ((traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1) * ((traceApproxData G hu).2 [i]) x)
        + (iterDeriv (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k)) [i] x * ((traceApproxData G hu).1 k) x)) (volume.restrict U) :=
    hZ.add hW
  -- 逐项界
  have hbY : (∫⁻ x in U, ENNReal.ofReal
        |(traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x * (iterDeriv (((traceApproxData G hu).1 k)) [i] x - ((traceApproxData G hu).2 [i]) x))| ^ p.toReal)
      ≤ (∫⁻ x in U, ENNReal.ofReal
          |iterDeriv (((traceApproxData G hu).1 k)) [i] x - ((traceApproxData G hu).2 [i]) x| ^ p.toReal) :=
    trace_lintegral_cutoff_mul_le hδ
  have hbZ : (∫⁻ x in U, ENNReal.ofReal
        |((traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1) * ((traceApproxData G hu).2 [i]) x)| ^ p.toReal)
      ≤ (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < 3 * traceDeltaCap G hu R k},
          ENNReal.ofReal |((traceApproxData G hu).2 [i]) x| ^ p.toReal) :=
    trace_lintegral_cutoff_sub_one_mul_le hp0 hptop hδ hU
  have hbW : (∫⁻ x in U, ENNReal.ofReal
        |iterDeriv (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k)) [i] x * ((traceApproxData G hu).1 k) x| ^ p.toReal)
      ≤ traceK1 C L Lτ p * ENNReal.ofReal (traceDeltaCap G hu R k)
        + traceK2 C L Lτ p * (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < (1 + (↑(Finset.univ.sum (fun j : C.ι => L j)) : ℝ)) * (3 * traceDeltaCap G hu R k)},
                  traceJetDensity p ((traceApproxData G hu).1 k) x) := hthird
  -- 两项 `q` 次幂不等式
  have hstep1 := trace_lintegral_add_rpow_le (μ := volume.restrict U) hq1 (hY.add hZ) hW
  have hstep2 := trace_lintegral_add_rpow_le (μ := volume.restrict U) hq1 hY hZ
  calc (∫⁻ x in U, ENNReal.ofReal
        |(traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x * (iterDeriv ((traceApproxData G hu).1 k) [i] x - ((traceApproxData G hu).2 [i]) x))
          + ((traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1) * ((traceApproxData G hu).2 [i]) x)
          + (iterDeriv (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k)) [i] x * ((traceApproxData G hu).1 k) x)| ^ p.toReal)
      ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          ((∫⁻ x in U, ENNReal.ofReal
              |(traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x * (iterDeriv ((traceApproxData G hu).1 k) [i] x - ((traceApproxData G hu).2 [i]) x))
                + ((traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1) * ((traceApproxData G hu).2 [i]) x)| ^ p.toReal)
            + (∫⁻ x in U, ENNReal.ofReal |iterDeriv (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k)) [i] x * ((traceApproxData G hu).1 k) x| ^ p.toReal)) := hstep1
    _ ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          (ENNReal.ofReal (2 ^ (p.toReal - 1)) *
              ((∫⁻ x in U, ENNReal.ofReal
                  |(traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x * (iterDeriv ((traceApproxData G hu).1 k) [i] x - ((traceApproxData G hu).2 [i]) x))| ^ p.toReal)
                + (∫⁻ x in U, ENNReal.ofReal
                    |((traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) x - 1) * ((traceApproxData G hu).2 [i]) x)| ^ p.toReal))
            + (∫⁻ x in U, ENNReal.ofReal |iterDeriv (traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k)) [i] x * ((traceApproxData G hu).1 k) x| ^ p.toReal)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) bot_le
        exact hstep2
    _ ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          (ENNReal.ofReal (2 ^ (p.toReal - 1)) *
              ((∫⁻ x in U, ENNReal.ofReal |iterDeriv ((traceApproxData G hu).1 k) [i] x - ((traceApproxData G hu).2 [i]) x| ^ p.toReal)
                + (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < 3 * traceDeltaCap G hu R k}, ENNReal.ofReal |((traceApproxData G hu).2 [i]) x| ^ p.toReal))
            + (traceK1 C L Lτ p * ENNReal.ofReal (traceDeltaCap G hu R k)
                + traceK2 C L Lτ p * (∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < (1 + (↑(Finset.univ.sum (fun j : C.ι => L j)) : ℝ)) * (3 * traceDeltaCap G hu R k)}, traceJetDensity p ((traceApproxData G hu).1 k) x))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hbW) bot_le
        refine mul_le_mul_of_nonneg_left (add_le_add hbY hbZ) bot_le

set_option maxHeartbeats 4000000 in
/-- **一阶 `L^q` 收敛**：`∂ᵢ(ζ_k a_k) - g_i → 0` 于 `L^q(U)`。

证明：逐 `k` 用 `trace_lintegral_cutoff_deriv_sub_bound`，三项上界分别由
`L^q` 逼近（`trace_approx_jet_lintegral_tendsto_zero`）、固定函数的收缩层
（`trace_lintegral_layer_shrink_tendsto_zero`）、jet 在收缩层上的收敛
（`trace_lintegral_jetDensity_layer_tendsto_zero`）给出。`ε_k ≤ δ_k` 只需**最终**成立。 -/
theorem trace_lintegral_cutoff_deriv_sub_tendsto {U : Set (traceRn (m + 1))} {p : ℝ≥0∞}
    (G : traceGeo p U) {u : traceRn (m + 1) → ℝ} (hu : MemWkpOn p 1 U u)
    (h0 : traceClass G u = 0) (C : traceChartCover U) (L : C.ι → ℝ≥0)
    (hL : ∀ j, LipschitzOnWith (L j) (C.f j)
      (Metric.closedBall (0 : traceRn (m + 1)) (‖C.e j (C.x j)‖ + C.r j)))
    {Lτ : ℝ≥0} (hLτ : LipschitzWith Lτ Real.smoothTransition)
    {R : ℝ} (hR : 0 < R) (hR2 : ∀ j, (2 + (L j : ℝ)) * (3 * R) ≤ C.r j / 4)
    (i : Fin (m + 1)) :
    Tendsto (fun k => ∫⁻ x in U, ENNReal.ofReal
      |iterDeriv (fun y => traceCutoff U (traceDeltaCap G hu R k) (traceDeltaCap_pos G hu hR k) y * ((traceApproxData G hu).1 k) y) [i] x - ((traceApproxData G hu).2 [i]) x| ^ p.toReal)
      atTop (nhds 0) := by
  classical
  have hp := G.one_le_p
  have hptop := G.p_ne_top
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hU := G.isOpen
  have hUb := G.isBounded
  have hUc : Uᶜ.Nonempty := trace_compl_nonempty_of_isBounded hUb
  have hcne : ENNReal.ofReal (2 ^ (p.toReal - 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
  -- 三个序列
  set A : ℕ → ℝ≥0∞ := fun k => ∫⁻ x in U, ENNReal.ofReal
    |iterDeriv (((traceApproxData G hu).1 k)) [i] x - ((traceApproxData G hu).2 [i]) x| ^ p.toReal with hAdef
  set B : ℕ → ℝ≥0∞ := fun k => ∫⁻ x in U ∩ {x : traceRn (m + 1) |
      traceBndDist U x < 3 * traceDeltaCap G hu R k}, ENNReal.ofReal |((traceApproxData G hu).2 [i]) x| ^ p.toReal with hBdef
  set J : ℕ → ℝ≥0∞ := fun k => ∫⁻ x in U ∩ {x : traceRn (m + 1) | traceBndDist U x < (1 + (↑(Finset.univ.sum (fun j : C.ι => L j)) : ℝ)) * (3 * traceDeltaCap G hu R k)},
    traceJetDensity p (((traceApproxData G hu).1 k)) x with hJdef
  set Cc : ℕ → ℝ≥0∞ := fun k => traceK1 C L Lτ p * ENNReal.ofReal (traceDeltaCap G hu R k)
    + traceK2 C L Lτ p * J k with hCdef
  -- (i) `A → 0`
  have hA : Tendsto A atTop (nhds 0) :=
    trace_approx_jet_lintegral_tendsto_zero (G := G) hu [i] (by simp)
  -- (ii) `B → 0`
  have hmemg : MemLp (((traceApproxData G hu).2 [i])) p (volume.restrict U) := trace_memLp_approxData G hu i
  have hfing : (∫⁻ x in U, ENNReal.ofReal |((traceApproxData G hu).2 [i]) x| ^ p.toReal) ≠ ⊤ :=
    trace_lintegral_ofReal_rpow_lt_top_of_memLp hp0 hptop hmemg
  have hB : Tendsto B atTop (nhds 0) :=
    trace_lintegral_layer_shrink_tendsto_zero hU hUb hUc hfing
      (fun k => mul_pos (by norm_num) (traceDeltaCap_pos G hu hR k))
      (by
        have h := (traceDeltaCap_tendsto_zero (G := G) hu hR h0).const_mul 3
        simpa using h)
  -- (iii) `J → 0`
  have hJ : Tendsto J atTop (nhds 0) := by
    have hΔ0 : ∀ k, 0 < (1 + (↑(Finset.univ.sum (fun j : C.ι => L j)) : ℝ)) * (3 * traceDeltaCap G hu R k) := fun k => by
      have h1 : (0 : ℝ) < 1 + (↑(Finset.univ.sum (fun j : C.ι => L j)) : ℝ) := by positivity
      exact mul_pos h1 (mul_pos (by norm_num) (traceDeltaCap_pos G hu hR k))
    have hΔt : Tendsto (fun k => (1 + (↑(Finset.univ.sum (fun j : C.ι => L j)) : ℝ)) * (3 * traceDeltaCap G hu R k)) atTop (nhds 0) := by
      have h := ((traceDeltaCap_tendsto_zero (G := G) hu hR h0).const_mul 3).const_mul
        (1 + (↑(Finset.univ.sum (fun j : C.ι => L j)) : ℝ))
      simpa using h
    exact trace_lintegral_jetDensity_layer_tendsto_zero hU hUb hUc hp hptop
      (fun k => traceApproxData_contDiff G hu k)
      (fun j => (trace_memLp_approxData G hu j).aestronglyMeasurable)
      (fun j => trace_approx_jet_lintegral_tendsto_zero (G := G) hu [j] (by simp))
      (fun j => trace_lintegral_ofReal_rpow_lt_top_of_memLp hp0 hptop
        (trace_memLp_approxData G hu j)) hΔ0 hΔt
  -- (iv) `C = K₁ δ + K₂ J → 0`
  have hK1 : traceK1 C L Lτ p ≠ ⊤ := (traceK1_lt_top C L Lτ p).ne
  have hK2 : traceK2 C L Lτ p ≠ ⊤ := (traceK2_lt_top C L Lτ p hp hptop).ne
  have hδt : Tendsto (fun k => ENNReal.ofReal (traceDeltaCap G hu R k)) atTop (nhds 0) := by
    have h := ENNReal.continuous_ofReal.tendsto (0 : ℝ)
    have h2 := h.comp (traceDeltaCap_tendsto_zero (G := G) hu hR h0)
    simp only [Function.comp_apply, ENNReal.ofReal_zero] at h2
    exact h2
  have hC : Tendsto Cc atTop (nhds 0) := by
    have h1 := trace_tendsto_const_mul_zero hK1 hδt
    have h2 := trace_tendsto_const_mul_zero hK2 hJ
    have h3 : Tendsto (fun k => traceK1 C L Lτ p * ENNReal.ofReal (traceDeltaCap G hu R k)
        + traceK2 C L Lτ p * J k) atTop (nhds (0 + 0)) := h1.add h2
    simpa only [hCdef, add_zero] using h3
  -- 组装
  have hAB : Tendsto (fun k => A k + B k) atTop (nhds (0 + 0)) := hA.add hB
  have h1 : Tendsto (fun k => ENNReal.ofReal (2 ^ (p.toReal - 1)) * (A k + B k)) atTop (nhds 0) := by
    have h := trace_tendsto_const_mul_zero hcne (by simpa using hAB)
    simpa using h
  have h2 : Tendsto (fun k => ENNReal.ofReal (2 ^ (p.toReal - 1)) * (A k + B k) + Cc k) atTop (nhds (0 + 0)) :=
    h1.add hC
  have hbig : Tendsto (fun k => ENNReal.ofReal (2 ^ (p.toReal - 1)) * (ENNReal.ofReal (2 ^ (p.toReal - 1)) * (A k + B k) + Cc k))
      atTop (nhds 0) := by
    have h := trace_tendsto_const_mul_zero hcne (by simpa using h2)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbig
    (Eventually.of_forall fun k => bot_le) ?_
  filter_upwards [traceEps_le_traceDeltaCap_eventually (G := G) hu hR h0] with k hεk
  exact trace_lintegral_cutoff_deriv_sub_bound G hu C L hL hLτ hR hR2 i k hεk

end LeanProject.PDE
