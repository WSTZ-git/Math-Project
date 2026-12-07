import MathNote.PDE.Ch05.S07c_RellichCase3
import MathNote.PDE.WeakDeriv.SobolevInftyLocComplete
import MathNote.PDE.Ch05.S02j_RadialNecessity
import MathNote.PDE.WeakDeriv.Ch05RadialGeneralP
import MathNote.PDE.Inequalities.Hardy
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.Ch05.S02i_ProductLeibniz

/-!
# 第 5 章 §7 Rellich--Kondrachov：情形 (4)（零迹）与 `q` 范围的反例

对应 LaTeX：`contents/Chapter-05/section-07.tex` 第 450–505 行。

* `rk_zero_extension`：`u ∈ W_0^{1,p}(U)` 的零延拓属于 `W^{1,p}(V)`（`U ⊆ V`），
  半范数不增，支撑含于 `closure U`；
* `RkEmbedding0` + `rk_rellich_case4*`：`W_0^{1,p}(U) ⊂⊂ L^q(U)`（`1 ≤ q < p*`）；
* `rk_qrange_*`：`section-07.tex` 第 461–505 行 `remark`（无 `\label`）的反例（`n = 2`、`p = 1`、
  `u = χ‖x‖^{-1/2}`）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace LeanProject.PDE.Ch05

open LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 8000000

/-! ## 0. 辅助：零延拓的 `L^p` 半范数 -/

/-- 支撑含于 `U ⊆ V` 的函数在 `V`、`U` 上的 `L^p` 半范数相同。 -/
theorem rk_eLpNorm_restrict_eq_of_tsupport_subset {p : ℝ≥0∞}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hUV : U ⊆ V)
    (hUm : NullMeasurableSet U volume) (hVm : NullMeasurableSet V volume)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : tsupport f ⊆ U) :
    eLpNorm f p (volume.restrict V) = eLpNorm f p (volume.restrict U) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume) (p := p) hVm,
    ← eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume) (p := p) hUm]
  congr 1
  funext x
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hUV hx)]
  · have hfx : f x = 0 := by
      by_contra h
      exact hx (hf (subset_tsupport f (Function.mem_support.mpr h)))
    by_cases hxV : x ∈ V
    · rw [Set.indicator_of_mem hxV, Set.indicator_of_notMem hx, hfx]
    · rw [Set.indicator_of_notMem hxV, Set.indicator_of_notMem hx]

/-- `U ⊆ V` 时 `U.indicator h` 在 `V` 上的 `L^p` 半范数等于 `h` 在 `U` 上的。 -/
theorem rk_eLpNorm_indicator_restrict {p : ℝ≥0∞}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hUV : U ⊆ V)
    (hUm : NullMeasurableSet U volume) (hVm : NullMeasurableSet V volume)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    eLpNorm (U.indicator h) p (volume.restrict V)
      = eLpNorm h p (volume.restrict U) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume) (p := p) hVm]
  have hind : V.indicator (U.indicator h) = U.indicator h := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem (hUV hx), Set.indicator_of_mem hx]
    · by_cases hxV : x ∈ V
      · rw [Set.indicator_of_mem hxV, Set.indicator_of_notMem hx]
      · rw [Set.indicator_of_notMem hxV, Set.indicator_of_notMem hx]
  rw [hind]
  exact eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume) (p := p) hUm

/-- `MemWkpOn p k U u` 的零阶分量：`u ∈ L^p(U)`。 -/
theorem rk_memLp_of_memWkpOn {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn p k U u) : MemLp u p (volume.restrict U) := by
  obtain ⟨g, hg, hl⟩ := h [] (Nat.zero_le k)
  rwa [show g = u from hg] at hl

/-! ## 1. 零延拓：`W_0^{1,p}(U) → W^{1,p}(V)` -/

/-- **零延拓**（`theorem:Rellich--Kondrachov紧性定理`，`section-07.tex` 第 450–457 行）：设 `U ⊆ V` 均为开集、`U` 有界，
`u ∈ W_0^{1,p}(U)`（`MemWkp0On`，即 `C_c^∞(U)` 在 `W^{1,p}` 中的闭包）。
则 `ũ := 1_U·u`：

* `ũ ∈ W^{1,p}(V)`（`extMemWkpOnLoc`）；
* `ũ` 紧支撑、`tsupport ũ ⊆ closure U`；
* `ũ = u` 于 `U`（逐点）；
* `‖ũ‖_{W^{1,p}(V)} ≤ ‖u‖_{W^{1,p}(U)}`。

证明按笔记：取 `u_m ∈ C_c^∞(U)` 在 `W^{1,p}(U)` 中逼近 `u`；`u_m` 也是 `V` 上的
试验函数，其零延拓就是 `u_m` 本身，弱导数恒等式 `∫ u_m ∂_iφ = -∫ ∂_i u_m φ` 在
`V` 上过 `L^p` 极限即得 `1_U u` 的弱导数恒等式。 -/
theorem rk_zero_extension [NeZero n] {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUV : U ⊆ V) (hV : IsOpen V)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkp0On p 1 U u) :
    ∃ (F : EuclideanSpace ℝ (Fin n) → ℝ) (hF : extMemWkpOnLoc p 1 V F),
      HasCompactSupport F ∧ tsupport F ⊆ closure U ∧
        F =ᵐ[volume.restrict U] u ∧
        wkpENormLoc p 1 V F hF ≤ wkpENorm p 1 U u hu.toMemWkpOn := by
  classical
  have hUm : NullMeasurableSet U volume := hUo.measurableSet.nullMeasurableSet
  have hVm : NullMeasurableSet V volume := hV.measurableSet.nullMeasurableSet
  -- ── 逼近列 `u_m ∈ C_c^∞(U)`（LaTeX 第 370 行「u ∈ W_0^{1,p}(U)」）
  obtain ⟨uₘ, htest, hconv⟩ := hu.2
  have htestV : ∀ m, TestFunction V (uₘ m) := fun m =>
    ⟨(htest m).contDiff, (htest m).hasCompactSupport, (htest m).tsupport_subset.trans hUV⟩
  -- 各阶弱导数 `g is`
  set gfun : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun is => if h : is.length ≤ 1 then Classical.choose (hconv is h) else 0 with hgfundef
  have hgfun : ∀ (is : MultiIndex n) (h : is.length ≤ 1),
      HasWeakDerivMulti u is (gfun is) := by
    intro is h
    have e : gfun is = Classical.choose (hconv is h) := by
      rw [hgfundef]; exact dif_pos h
    rw [e]
    exact (Classical.choose_spec (hconv is h)).1
  have hconvfun : ∀ (is : MultiIndex n) (h : is.length ≤ 1),
      Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) is x - gfun is x) p
        (volume.restrict U)) atTop (nhds 0) := by
    intro is h
    have e : gfun is = Classical.choose (hconv is h) := by
      rw [hgfundef]; exact dif_pos h
    rw [e]
    exact (Classical.choose_spec (hconv is h)).2
  -- ── 载体：`F := 1_U u`，`G is := 1_U (g is)`
  set F : EuclideanSpace ℝ (Fin n) → ℝ := U.indicator u with hFdef
  set G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun is => U.indicator (gfun is) with hGdef
  have hG0 : G [] = F := by
    have e : gfun [] = u := hgfun [] (by simp)
    rw [hGdef, hFdef]
    simp only [e]
  -- 零阶 `L^p` 归属
  have hFLp : MemLp F p (volume.restrict V) := by
    have huLp : MemLp u p (volume.restrict U) := rk_memLp_of_memWkpOn hu.toMemWkpOn
    have h1 : MemLp (U.indicator u) p volume :=
      (memLp_indicator_iff_restrict hUm).mpr huLp
    exact h1.mono_measure Measure.restrict_le_self
  -- 各阶 `L^p` 归属
  have hgLp : ∀ (is : MultiIndex n) (h : is.length ≤ 1),
      MemLp (gfun is) p (volume.restrict U) := by
    intro is h
    have hae : Classical.choose (hu.toMemWkpOn is h) =ᵐ[volume] gfun is :=
      HasWeakDerivMulti.ae_eq ((Classical.choose_spec (hu.toMemWkpOn is h)).1) (hgfun is h)
    exact MemLp.ae_eq (ae_restrict_of_ae hae)
      ((Classical.choose_spec (hu.toMemWkpOn is h)).2)
  have hGLp : ∀ (is : MultiIndex n) (h : is.length ≤ 1),
      MemLp (G is) p (volume.restrict V) := by
    intro is h
    have h1 : MemLp (U.indicator (gfun is)) p volume :=
      (memLp_indicator_iff_restrict hUm).mpr (hgLp is h)
    exact h1.mono_measure Measure.restrict_le_self
  -- ── 零阶极限 `u_m → F` 于 `L^p(V)`
  have hFtendsto : Tendsto (fun m => eLpNorm (fun x => uₘ m x - F x) p
      (volume.restrict V)) atTop (nhds 0) := by
    have hEq : (fun m => eLpNorm (fun x => uₘ m x - F x) p (volume.restrict V))
        = fun m => eLpNorm (fun x => uₘ m x - u x) p (volume.restrict U) := by
      funext m
      have hpw : (fun x => uₘ m x - F x) =ᵐ[volume.restrict V]
          U.indicator (fun x => uₘ m x - u x) := by
        rw [Filter.EventuallyEq]
        filter_upwards with x
        by_cases hx : x ∈ U
        · simp only [hFdef, Set.indicator_of_mem hx]
        · have h0 : uₘ m x = 0 := by
            by_contra hne
            exact hx ((htest m).tsupport_subset
              (subset_tsupport _ (Function.mem_support.mpr hne)))
          simp only [hFdef, Set.indicator_of_notMem hx, h0, sub_self]
      rw [eLpNorm_congr_ae hpw, rk_eLpNorm_indicator_restrict hUV hUm hVm]
    rw [hEq]
    have h := hconvfun [] (by simp)
    simpa only [iterDeriv_nil, show gfun [] = u from hgfun [] (by simp)] using h
  -- ── 一阶极限 `∂_i u_m → G [i]` 于 `L^p(V)`
  have hGtendsto : ∀ i : Fin n, Tendsto (fun m => eLpNorm
      (fun x => iterDeriv (uₘ m) [i] x - G [i] x) p (volume.restrict V))
      atTop (nhds 0) := by
    intro i
    have hEq : (fun m => eLpNorm (fun x => iterDeriv (uₘ m) [i] x - G [i] x) p
          (volume.restrict V))
        = fun m => eLpNorm (fun x => iterDeriv (uₘ m) [i] x - gfun [i] x) p
          (volume.restrict U) := by
      funext m
      have hpw : (fun x => iterDeriv (uₘ m) [i] x - G [i] x) =ᵐ[volume.restrict V]
          U.indicator (fun x => iterDeriv (uₘ m) [i] x - gfun [i] x) := by
        rw [Filter.EventuallyEq]
        filter_upwards with x
        by_cases hx : x ∈ U
        · simp only [hGdef, Set.indicator_of_mem hx]
        · have h0 : iterDeriv (uₘ m) [i] x = 0 := by
            by_contra hne
            exact hx (((tsupport_iterDeriv_subset' [i]).trans (htest m).tsupport_subset)
              (subset_tsupport _ (Function.mem_support.mpr hne)))
          simp only [hGdef, Set.indicator_of_notMem hx, h0]
          simp
      rw [eLpNorm_congr_ae hpw, rk_eLpNorm_indicator_restrict hUV hUm hVm]
    rw [hEq]
    exact hconvfun [i] (by simp)
  -- ── 一阶弱导数恒等式（LaTeX 第 370 行「将 u 零延拓」）
  have hstep : ∀ i : Fin n, extHasWeakDerivOn F (G [i]) V i := by
    intro i
    have hm : ∀ m, extHasWeakDerivOn (uₘ m) (iterDeriv (uₘ m) [i]) V i := by
      intro m
      have hd : HasWeakDeriv (uₘ m) (iterDeriv (uₘ m) [i]) i := by
        obtain ⟨h, hh, hd⟩ := hasWeakDerivMulti_iterDeriv (htest m).contDiff [i]
        rw [show h = uₘ m from hh] at hd
        exact hd
      exact extHasWeakDerivOn.of_hasWeakDeriv hd
    have hf : ∀ m, MemLp (uₘ m) p (volume.restrict V) := fun m =>
      rk_memLp_of_memWkpOn (memWkpOn_of_testFunction (k := 1) (htestV m))
    have hg : ∀ m, MemLp (iterDeriv (uₘ m) [i]) p (volume.restrict V) := fun m =>
      ((contDiff_iterDeriv (htest m).contDiff [i]).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_iterDeriv (htest m).hasCompactSupport [i])).mono_measure
        Measure.restrict_le_self
    exact extHasWeakDerivOn.of_tendsto_eLpNorm hp1 hm hf hg hFLp (hGLp [i] (by simp))
      hFtendsto (hGtendsto i)
  -- ── `F ∈ W^{1,p}(V)`
  have hloc : extMemWkpOnLoc p 1 V F := by
    intro is his
    match is with
    | [] => exact ⟨F, rfl, hFLp⟩
    | [i] => exact ⟨G [i], ⟨F, rfl, hstep i⟩, hGLp [i] (by simp)⟩
    | _ :: _ :: _ => exact absurd his (by simp)
  -- ── 支撑
  have hsupp : tsupport F ⊆ closure U := by
    rw [hFdef]
    refine closure_mono ?_
    intro x hx
    by_contra hxU
    exact hx (by simp [Set.indicator_of_notMem hxU])
  have hcs : HasCompactSupport F :=
    hUb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) hsupp
  refine ⟨F, hloc, hcs, hsupp, ?_, ?_⟩
  · -- `F = u` 于 `U`
    rw [hFdef]
    filter_upwards [ae_restrict_mem₀ hUm] with x hx
    exact Set.indicator_of_mem hx u
  · -- 半范数比较
    have hjet : ∀ (is : MultiIndex n) (h : is.length ≤ 1),
        (extWkpJetOf hloc).jet is =ᵐ[volume.restrict V] G is := by
      intro is h
      match is with
      | [] =>
          rw [ExtWkpJet.nil, hG0]
      | [i] =>
          refine extHasWeakDerivMultiOn.ae_eq_restrict hV
            ((extWkpJetOf hloc).toMultiOn [i] h)
            (show extHasWeakDerivMultiOn F [i] (G [i]) V from ⟨F, rfl, hstep i⟩)
            ((extWkpJetOf hloc).locallyIntegrableOn hp1 h)
            (ext_locallyIntegrableOn_of_memLp (hGLp [i] h) hp1)
      | _ :: _ :: _ => exact absurd h (by simp)
    calc wkpENormLoc p 1 V F hloc
        = ∑ is ∈ listsUpTo (n := n) 1,
            eLpNorm ((extWkpJetOf hloc).jet is) p (volume.restrict V) := rfl
      _ = ∑ is ∈ listsUpTo (n := n) 1,
            eLpNorm (G is) p (volume.restrict V) := by
          refine Finset.sum_congr rfl ?_
          intro is his
          rw [eLpNorm_congr_ae (hjet is (mem_listsUpTo.mp his))]
      _ = ∑ is ∈ listsUpTo (n := n) 1,
            eLpNorm (gfun is) p (volume.restrict U) := by
          refine Finset.sum_congr rfl ?_
          intro is his
          rw [hGdef]
          exact rk_eLpNorm_indicator_restrict hUV hUm hVm (gfun is)
      _ = ∑ is ∈ listsUpTo (n := n) 1, wkpTerm p 1 U u hu.toMemWkpOn is := by
          refine Finset.sum_congr rfl ?_
          intro is his
          have hlen : is.length ≤ 1 := mem_listsUpTo.mp his
          rw [wkpTerm, dif_pos hlen]
          exact eLpNorm_congr_ae (ae_restrict_of_ae
            (HasWeakDerivMulti.ae_eq (hgfun is hlen)
              ((Classical.choose_spec (hu.toMemWkpOn is hlen)).1)))
      _ ≤ wkpENorm p 1 U u hu.toMemWkpOn := le_of_eq (wkpENorm_eq_sum _).symm


/-! ## 2. `q` 范围的反例（`section-07.tex` 第 461–505 行，无 `\label` 的 `remark`；内含 `eq:ch05-Rellich反例分部积分`，第 482 行）

取 `n = 2`、`p = 1`（`p* = 2`）、`U = B(0,1)`、`u(x) = χ(x)‖x‖^{-1/2}`，
其中 `χ ∈ C_c^∞(B(0,1))`、`χ ≡ 1` 于 `B(0,1/2)`。 -/

/-- 反例的两维空间 `ℝ²`。 -/
abbrev RkE2 : Type := EuclideanSpace ℝ (Fin 2)

/-- 反例区域 `U = B(0,1)`。 -/
noncomputable abbrev rkU2 : Set RkE2 := Metric.ball 0 1

/-- 中心半球 `B(0,1/2)`（笔记中所有积分都在此球上计算）。 -/
noncomputable abbrev rkHalfBall2 : Set RkE2 := Metric.ball 0 (1 / 2)

theorem rkHalfBall2_subset : rkHalfBall2 ⊆ rkU2 :=
  Metric.ball_subset_ball (by norm_num)

/-- 截断函数 `χ`：`C_c^∞(B(0,1))`、`χ ≡ 1` 于 `B(0,1/2)`、`0 ≤ χ ≤ 1`。 -/
theorem rk_exists_cutoff :
    ∃ χ : RkE2 → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ rkU2 ∧ (∀ x ∈ rkHalfBall2, χ x = 1) ∧
        (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) := by
  have hKU : Metric.closedBall (0 : RkE2) (1 / 2) ⊆ rkU2 := by
    intro x hx
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    linarith
  obtain ⟨V, _, hKV, _, ζ, hζcd, hζc, hζs, hζ0, hζ1, hζeq⟩ :=
    exists_smoothPartitionOfUnity_compact (n := 2) (U := rkU2) Metric.isOpen_ball
      (K := Metric.closedBall (0 : RkE2) (1 / 2)) (isCompact_closedBall _ _) hKU
  refine ⟨ζ, hζcd, hζc, hζs, ?_, hζ0, hζ1⟩
  intro x hx
  exact hζeq x (hKV (Metric.ball_subset_closedBall hx))

noncomputable def rkChi : RkE2 → ℝ := Classical.choose rk_exists_cutoff

theorem rkChi_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) rkChi :=
  (Classical.choose_spec rk_exists_cutoff).1

theorem rkChi_hasCompactSupport : HasCompactSupport rkChi :=
  (Classical.choose_spec rk_exists_cutoff).2.1

theorem rkChi_tsupport_subset : tsupport rkChi ⊆ rkU2 :=
  (Classical.choose_spec rk_exists_cutoff).2.2.1

theorem rkChi_eq_one : ∀ x ∈ rkHalfBall2, rkChi x = 1 :=
  (Classical.choose_spec rk_exists_cutoff).2.2.2.1

/-- 反例中的径向奇异函数 `v(x) = ‖x‖^{-1/2}`。 -/
noncomputable abbrev rkV : RkE2 → ℝ := fun x => ‖x‖ ^ (-(1 / 2) : ℝ)

/-- 反例函数 `u(x) = χ(x)‖x‖^{-1/2}`。 -/
noncomputable abbrev rkU : RkE2 → ℝ := rkChi * rkV

/-- `v ∈ W^{1,1}(B(0,1))`（`α = 1/2`、`p = 1` 时的 `example:ch05-径向奇异`）。 -/
theorem rkV_memWkp : MemWkpOn (ENNReal.ofReal 1) 1 rkU2 rkV := by
  have h := radial_singular_memWkp_general (n := 2) (α := (1 / 2 : ℝ)) (p := 1)
    (by norm_num) (by norm_num) (by norm_num)
  exact h

theorem rkV_memLp_one : MemLp rkV 1 (volume.restrict rkU2) := by
  simpa using rk_memLp_of_memWkpOn rkV_memWkp

/-- **`u ∈ W_0^{1,1}(U)`**：`u = χv`，由 `χ ∈ C_c^∞(U)` 的 Leibniz 法则属于
`W^{1,1}(U)`；`u` 紧支撑于 `U`，故属于 `W_0^{1,1}(U)`（LaTeX 第 397 行）。 -/
theorem rkU_memWkp0On : MemWkp0On 1 1 rkU2 rkU := by
  have hv : MemWkp 1 1 rkU2 rkV :=
    ⟨ext_locallyIntegrableOn_of_memLp rkV_memLp_one le_rfl,
      extMemWkpOnLoc.of_memWkpOn rkV_memWkp⟩
  have hχ : MemTestFun rkU2 rkChi :=
    ⟨rkChi_contDiff, rkChi_hasCompactSupport, rkChi_tsupport_subset⟩
  have hu : MemWkp 1 1 rkU2 rkU := by
    have h := (weakDeriv_property_four (n := 2) (p := 1) (k := 1)
      Metric.isOpen_ball le_rfl hv hχ).1
    exact h
  have hu_cs : HasCompactSupport rkU := by
    have h := rkChi_hasCompactSupport.mul_right (f' := rkV)
    simpa only [rkU] using h
  have hu_ts : tsupport rkU ⊆ rkU2 := by
    intro x hx
    have hx' : x ∈ tsupport (rkChi * rkV) := by simpa only [rkU] using hx
    exact rkChi_tsupport_subset ((tsupport_mul_subset_left (f := rkChi) (g := rkV)) hx')
  have hu_on : MemWkpOn 1 1 rkU2 rkU :=
    (extMemWkpOnLoc.memWkpOn_of_hasCompactSupport Metric.isOpen_ball le_rfl
      hu.2 hu_cs hu_ts).mono_set (Set.subset_univ rkU2)
  exact hardySharp_memWkp0On_of_hasCompactSupport le_rfl (by simp) Metric.isOpen_ball
    hu_cs hu_ts hu_on

/-- **`∫_{B(0,1/2)} |u| < ∞`**（`section-07.tex` 第 469–470 行；在中心半球上 `u = ‖x‖^{-1/2}`）。 -/
theorem rkU_integrableOn_halfBall : IntegrableOn rkU rkHalfBall2 volume := by
  have hv1 : MemLp rkV 1 (volume.restrict rkHalfBall2) :=
    rkV_memLp_one.mono_measure (Measure.restrict_mono rkHalfBall2_subset le_rfl)
  have hInt : Integrable rkV (volume.restrict rkHalfBall2) :=
    memLp_one_iff_integrable.mp hv1
  refine hInt.congr ?_
  filter_upwards [ae_restrict_mem₀ (Metric.isOpen_ball.measurableSet.nullMeasurableSet)]
    with x hx
  simp [rkU, rkChi_eq_one x hx]

/-- **`∫_{B(0,1/2)} ‖x‖^{-3/2} < ∞`**（`section-07.tex` 第 474–475 行）。 -/
theorem rk_integrableOn_halfBall_rpow :
    IntegrableOn (fun x : RkE2 => ‖x‖ ^ (-(3 / 2) : ℝ)) rkHalfBall2 volume := by
  have h := memLp_radial_norm_general (n := 2) (α := (3 / 2 : ℝ)) (p := 1)
    (by norm_num) (by simp) (by norm_num)
  have h' : MemLp (fun x : RkE2 => ‖x‖ ^ (-(3 / 2) : ℝ)) 1 (volume.restrict rkU2) := by
    simpa using h
  exact memLp_one_iff_integrable.mp
    (h'.mono_measure (Measure.restrict_mono rkHalfBall2_subset le_rfl))

/-- **`|∇u(x)| ≤ (1/2)‖x‖^{-3/2}`**（LaTeX 第 392 行；在中心半球上 `u = v`，
`∇v(x) = -(1/2)‖x‖^{-5/2} x`，故 `|∇v(x)| ≤ (1/2)‖x‖^{-3/2}`）。 -/
theorem rkU_fderiv_bound {x : RkE2} (hx0 : x ≠ 0) (hx : ‖x‖ < 1 / 2) :
    ‖fderiv ℝ rkU x‖ ≤ (1 / 2) * ‖x‖ ^ (-(3 / 2) : ℝ) := by
  have hxpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx0
  have hxball : x ∈ rkHalfBall2 := by
    rw [Metric.mem_ball, dist_zero_right]; exact hx
  have hev : rkU =ᶠ[𝓝 x] rkV := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxball] with y hy
    simp [rkU, rkChi_eq_one y hy]
  rw [Filter.EventuallyEq.fderiv_eq hev]
  have hder := hasFDerivAt_norm_rpow_neg (n := 2) (α := (1 / 2 : ℝ)) hx0
  rw [hder.fderiv]
  set c : ℝ := (-(1 / 2 : ℝ) / 2) * ‖x‖ ^ (-(1 / 2 : ℝ) - 2) with hcdef
  have hcabs : |c| = (1 / 4) * ‖x‖ ^ (-(5 / 2) : ℝ) := by
    rw [hcdef, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    have h1 : |(-(1 / 2 : ℝ) / 2)| = 1 / 4 := by norm_num
    rw [h1]
    congr 1
    norm_num
  have hpow : ‖x‖ ^ (-(5 / 2) : ℝ) * ‖x‖ = ‖x‖ ^ (-(3 / 2) : ℝ) := by
    calc ‖x‖ ^ (-(5 / 2) : ℝ) * ‖x‖
        = ‖x‖ ^ (-(5 / 2) : ℝ) * ‖x‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖x‖ ^ (-(5 / 2 : ℝ) + 1) := by rw [Real.rpow_add hxpos]
      _ = ‖x‖ ^ (-(3 / 2) : ℝ) := by
          congr 1
          norm_num
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro w
  rw [show (c • (2 • innerSL ℝ x)) w = c * (2 * inner ℝ x w) from by
    simp [innerSL_apply_apply]]
  have hinner : |inner ℝ x w| ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
  calc ‖c * (2 * inner ℝ x w)‖
      = |c| * (2 * |inner ℝ x w|) := by
        rw [Real.norm_eq_abs, abs_mul c (2 * inner ℝ x w), abs_mul (2 : ℝ) (inner ℝ x w),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ = ((1 / 4) * ‖x‖ ^ (-(5 / 2) : ℝ)) * (2 * |inner ℝ x w|) := by rw [hcabs]
    _ ≤ ((1 / 4) * ‖x‖ ^ (-(5 / 2) : ℝ)) * (2 * (‖x‖ * ‖w‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [hinner]
    _ = (1 / 2) * ‖x‖ ^ (-(3 / 2) : ℝ) * ‖w‖ := by
        rw [show ((1 / 4) * ‖x‖ ^ (-(5 / 2) : ℝ)) * (2 * (‖x‖ * ‖w‖))
            = (1 / 2) * (‖x‖ ^ (-(5 / 2) : ℝ) * ‖x‖) * ‖w‖ by ring]
        rw [hpow]

/-- **`‖x‖^{-s}` 在 `B(0,1/2)` 上不可积**（`s ≥ n`）：`not_integrableOn_ball_norm_rpow`
的半径 `1/2` 版本（极坐标化为 `∫_0^{1/2} y^{n-1-s}`，指数 `≤ -1` 时发散）。 -/
theorem rk_not_integrableOn_halfBall_norm_rpow [NeZero n] {s : ℝ} (hs : (n : ℝ) ≤ s) :
    ¬ IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-s))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) volume := by
  intro hInt
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have h1 : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) •
      (fun t : ℝ => t ^ (-s)) y) (Set.Ioo 0 (1 / 2)) volume := by
    rw [← MeasureTheory.integrableOn_fun_norm_addHaar (μ := volume)
      (f := fun y : ℝ => y ^ (-s)) (r := 1 / 2)]
    exact hInt
  have h2 : IntegrableOn (fun y : ℝ => y ^ (((n : ℝ) - 1) - s)) (Set.Ioo 0 (1 / 2)) volume := by
    refine h1.congr_fun ?_ measurableSet_Ioo
    intro y hy
    have hy0 : 0 < y := hy.1
    simp only [hfin]
    show y ^ (n - 1) • y ^ (-s) = y ^ ((↑n - 1) - s)
    rw [smul_eq_mul, ← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy0, Nat.cast_sub hn]
    ring_nf
  have h3 := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := ((n : ℝ) - 1) - s)
    (t := 1 / 2) (by norm_num)).mp h2
  have hcast : ((n : ℝ) - 1) - s ≤ -1 := by
    push_cast [Nat.cast_sub hn] at *
    linarith
  linarith

/-- **`u ∉ L^4(U)`**（`section-07.tex` 第 499–504 行）：在 `B(0,1/2)` 上 `|u|^4 = ‖x‖^{-2}`，
而 `‖x‖^{-2}` 在 `B(0,1/2)` 上不可积。 -/
theorem rkU_not_memLp_four : ¬ MemLp rkU (ENNReal.ofReal 4) (volume.restrict rkU2) := by
  intro h4
  have h4' : MemLp rkU (ENNReal.ofReal 4) (volume.restrict rkHalfBall2) :=
    h4.mono_measure (Measure.restrict_mono rkHalfBall2_subset le_rfl)
  -- 在中心半球上 `u = v`
  have haeU : rkU =ᵐ[volume.restrict rkHalfBall2] rkV := by
    filter_upwards [ae_restrict_mem₀ (Metric.isOpen_ball.measurableSet.nullMeasurableSet)]
      with x hx
    simp [rkU, rkChi_eq_one x hx]
  have h4v : MemLp rkV (ENNReal.ofReal 4) (volume.restrict rkHalfBall2) :=
    MemLp.ae_eq haeU h4'
  have hint : Integrable (fun x => ‖rkV x‖ ^ (ENNReal.ofReal (4 : ℝ)).toReal)
      (volume.restrict rkHalfBall2) :=
    h4v.integrable_norm_rpow (by norm_num) (by simp)
  have hfun : (fun x : RkE2 => ‖rkV x‖ ^ (ENNReal.ofReal (4 : ℝ)).toReal)
      =ᵐ[volume.restrict rkHalfBall2] (fun x : RkE2 => ‖x‖ ^ (-(2 : ℝ))) := by
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4)]
    have h1 : ‖rkV x‖ = ‖x‖ ^ (-(1 / 2) : ℝ) := by
      rw [rkV, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    rw [h1, ← Real.rpow_mul (norm_nonneg x)]
    congr 1
    ring
  have hint' : IntegrableOn (fun x : RkE2 => ‖x‖ ^ (-(2 : ℝ))) rkHalfBall2 volume :=
    hint.congr hfun
  exact rk_not_integrableOn_halfBall_norm_rpow (n := 2) (s := 2) (by norm_num) hint'

/-! ## 1.5 情形 (4)：`W_0^{1,p}(U) ⊂⊂ L^q(U)` -/

/-- `W_0^{1,p}(U) ⊂⊂ L^q(U)` 的序列形式（`definition:ch05-紧嵌入`，载体为 `MemWkp0On`）：
* (i) 定量范数不等式；
* (ii) `W_0^{1,p}(U)` 中每个有界序列都有子列在 `L^q(U)` 中收敛。 -/
def RkEmbedding0 (p q : ℝ≥0∞) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkp0On p 1 U u),
      eLpNorm u q (volume.restrict U) ≤ ENNReal.ofReal C * wkpENorm p 1 U u hu.toMemWkpOn) ∧
    ∀ (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ m, MemWkp0On p 1 U (u m)) →
      (∃ C : ℝ, ∀ m (h : MemWkp0On p 1 U (u m)),
        wkpENorm p 1 U (u m) h.toMemWkpOn ≤ ENNReal.ofReal C) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (sub : ℕ → ℕ), StrictMono sub ∧
        MemLp v q (volume.restrict U) ∧
        Filter.Tendsto (fun j => eLpNorm (fun x => u (sub j) x - v x) q (volume.restrict U))
          Filter.atTop (nhds 0)

/-- **情形 (4) 的核心**（`section-07.tex` 第 450–457 行）：若 `U ⊂⊂ V`、`V` 有 `C¹` 边界，
把 `V` 上的紧嵌入拉回 `U`。证明按笔记：`u` 零延拓为 `ũ ∈ W^{1,p}(V)`（半范数不增），
`V` 上的有界列抽出 `L^q(V)` 收敛子列，限制回 `U` 即得 `L^q(U)` 收敛子列。 -/
theorem rk_rellich0_of_rk [NeZero n] {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUV : U ⊆ V) (hV : IsOpen V)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hVemb : RkEmbedding p q V) :
    RkEmbedding0 p q U := by
  constructor
  · -- ── 连续嵌入
    obtain ⟨C, hC, hcont⟩ := hVemb.1
    refine ⟨C, hC, ?_⟩
    intro u hu
    obtain ⟨F, hF, -, -, hFeq, hFnorm⟩ := rk_zero_extension hUo hUb hUV hV hp1 hu
    calc eLpNorm u q (volume.restrict U)
        = eLpNorm F q (volume.restrict U) := (eLpNorm_congr_ae hFeq).symm
      _ ≤ eLpNorm F q (volume.restrict V) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl)
      _ ≤ ENNReal.ofReal C * wkpENormLoc p 1 V F hF := hcont F hF
      _ ≤ ENNReal.ofReal C * wkpENorm p 1 U u hu.toMemWkpOn :=
          mul_le_mul' le_rfl hFnorm
  · -- ── 紧性
    intro u hu huC
    obtain ⟨C, hC⟩ := huC
    choose F hF _ hFts hFeq hFn using fun m =>
      rk_zero_extension hUo hUb hUV hV hp1 (hu m)
    have hbnd : ∃ C' : ℝ, ∀ m (h : extMemWkpOnLoc p 1 V (F m)),
        wkpENormLoc p 1 V (F m) h ≤ ENNReal.ofReal C' := by
      refine ⟨C, fun m h => ?_⟩
      have hproof : wkpENormLoc p 1 V (F m) h = wkpENormLoc p 1 V (F m) (hF m) := by
        rw [wkpENormLoc_eq_jet hV hp1 h (extWkpJetOf (hF m)),
          ← wkpENormLoc_eq_jet hV hp1 (hF m) (extWkpJetOf (hF m))]
      rw [hproof]
      exact le_trans (hFn m) (hC m (hu m))
    obtain ⟨v, sub, hsub, hv, hconv⟩ := hVemb.2 F hF hbnd
    refine ⟨v, sub, hsub, hv.mono_measure (Measure.restrict_mono hUV le_rfl), ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun j => bot_le)
      (fun j => ?_)
    have h1 : eLpNorm (fun x => u (sub j) x - v x) q (volume.restrict U)
        = eLpNorm (fun x => F (sub j) x - v x) q (volume.restrict U) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hFeq (sub j)] with x hx
      rw [hx]
    rw [h1]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl)
