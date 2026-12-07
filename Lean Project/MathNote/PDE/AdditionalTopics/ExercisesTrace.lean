import MathNote.PDE.AdditionalTopics.Exercises
import MathNote.PDE.WeakDeriv.LipschitzOnRep

/-!
# 习题 4 的 p = ∞ 分支

对应 LaTeX：Chapter-05/section-10.tex 的 enumerate 第 4 项（AdditionalTopics/Exercises.lean
中 exercise4_traceBounded 的 p = ∞ 补充）。

exercise4_traceBounded 只覆盖 1 ≤ p < ∞（库内 traceBounded 要求 p ≠ ⊤）。
本文件另立 exercise4_traceBounded_top，用一条**独立**的迹算子 ex4Trace 给出
p = ∞ 的迹估计：

* ex4Trace：取 u 的**连续代表元** v（W^{1,∞}(U) 有局部 Lipschitz 代表元），
  在边界点取 v 沿 U 的上极限（用固定可数稠密子集写成可数上确界，保证可测）；
* 逐点界：|v| ≤ ‖u‖_{L^∞(U)}（连续函数在开集内部的逐点值被 L^∞ 半范数控制），
  故上极限也被同一常数控制，得 ‖T u‖_{L^∞(σ)} ≤ ‖u‖_{W^{1,∞}(U)}；
* 相容性：u ∈ C¹(Ū) 时 T u = u|_{∂U}（σ-a.e.）。

这条路线不需要面积公式：p = ∞ 的迹估计是**逐点**的，不做 L^p 逼近。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 可数稠密子集与「找到稠密点」 -/

/-- ℝⁿ 的一个固定可数稠密子集（把上极限写成可数上确界用）。 -/
noncomputable def ex4DenseSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Classical.choose (TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n)))

theorem ex4DenseSet_countable (n : ℕ) : (ex4DenseSet n).Countable :=
  (Classical.choose_spec
    (TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n)))).1

theorem ex4DenseSet_dense (n : ℕ) : Dense (ex4DenseSet n) :=
  (Classical.choose_spec
    (TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n)))).2

/-- **稠密点引理**：U 开、x ∈ closure U、ρ > 0 时，U ∩ D ∩ B(x,ρ) 非空。 -/
theorem ex4_exists_dense_point (n : ℕ) {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure U) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ y ∈ U ∩ ex4DenseSet n, dist x y < ρ := by
  obtain ⟨y₀, hy₀U, hy₀x⟩ := Metric.mem_closure_iff.mp hx ρ hρ
  obtain ⟨ε, hε0, hεU⟩ := Metric.isOpen_iff.mp hUo y₀ hy₀U
  have hδε : 0 < min ε (ρ - dist x y₀) := lt_min hε0 (by linarith)
  have hball : Metric.ball y₀ (min ε (ρ - dist x y₀)) ⊆ U ∩ Metric.ball x ρ := by
    intro z hz
    rw [Metric.mem_ball] at hz
    refine ⟨hεU (Metric.mem_ball.mpr (lt_of_lt_of_le hz (min_le_left _ _))), ?_⟩
    rw [Metric.mem_ball]
    have h2 : dist z y₀ < ρ - dist x y₀ := lt_of_lt_of_le hz (min_le_right _ _)
    calc dist z x ≤ dist z y₀ + dist y₀ x := dist_triangle _ _ _
      _ = dist z y₀ + dist x y₀ := by rw [dist_comm y₀ x]
      _ < ρ := by linarith
  have hne : (U ∩ Metric.ball x ρ).Nonempty :=
    ⟨y₀, hy₀U, Metric.mem_ball.mpr (by rw [dist_comm]; exact hy₀x)⟩
  obtain ⟨y, hy⟩ :=
    (ex4DenseSet_dense n).inter_open_nonempty _ (hUo.inter Metric.isOpen_ball) hne
  refine ⟨y, ⟨hy.1.1, hy.2⟩, ?_⟩
  rw [dist_comm]
  exact Metric.mem_ball.mp hy.1.2

/-! ## 迹算子（p = ∞） -/

/-- 上极限公式中第 k 个上确界：sup {v y | y ∈ U ∩ D, |y - x| < 1/(k+1)}。

指数类型取 Option {y // y ∈ U ∩ D} 是为了让它非空（ciSup/ciInf 的引理要求非空
指数类型）；
one 项取 -B-1，严格小于 v 在 U 上的所有取值（当 |v| ≤ B 时），
因而不改变上确界。 -/
noncomputable def ex4SupAt (U : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (B : ℝ) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) : ℝ :=
  ⨆ y : Option {y : EuclideanSpace ℝ (Fin n) // y ∈ U ∩ ex4DenseSet n},
    match y with
    | none => -B - 1
    | some y => if dist x y.1 < ((k : ℝ) + 1)⁻¹ then v y.1 else -B - 1

/-- **习题 4（p = ∞）的迹算子**：取 u 的连续代表元 v，在 x 处取 v 沿 U
的上极限 inf_k sup_{y ∈ U ∩ D, |y-x| < 1/(k+1)} v y。 -/
noncomputable def ex4Trace (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if h : ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u then
    ⨅ k : ℕ,
      ex4SupAt U (Classical.choose h) (eLpNorm u ∞ (volume.restrict U)).toReal x k
  else 0

/-- 展开 ex4Trace：连续代表元由 Classical.choose 给出。 -/
theorem ex4Trace_eq_choose {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hex : ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u) (x : EuclideanSpace ℝ (Fin n)) :
    ex4Trace U u x = ⨅ k : ℕ,
      ex4SupAt U (Classical.choose hex) (eLpNorm u ∞ (volume.restrict U)).toReal x k := by
  rw [ex4Trace, dif_pos hex]

/-- ex4SupAt 只依赖 v 在 U 上的取值。 -/
theorem ex4SupAt_congr {U : Set (EuclideanSpace ℝ (Fin n))}
    {v v' : EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ} (h : ∀ y ∈ U, v y = v' y)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ex4SupAt U v B x k = ex4SupAt U v' B x k := by
  refine iSup_congr fun y => ?_
  cases y with
  | none => rfl
  | some y =>
      dsimp only
      by_cases hd : dist x y.1 < ((k : ℝ) + 1)⁻¹
      · rw [if_pos hd, if_pos hd, h y.1 y.2.1]
      · rw [if_neg hd, if_neg hd]

/-- ex4Trace U u 可测。 -/
theorem ex4Trace_measurable {U : Set (EuclideanSpace ℝ (Fin n))}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Measurable (ex4Trace U u) := by
  classical
  by_cases hex : ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn v U ∧ v =ᵐ[volume.restrict U] u
  · haveI : Countable {y : EuclideanSpace ℝ (Fin n) // y ∈ U ∩ ex4DenseSet n} :=
      (ex4DenseSet_countable n).mono Set.inter_subset_right |>.to_subtype
    have hfun : ex4Trace U u = fun x : EuclideanSpace ℝ (Fin n) =>
        ⨅ k : ℕ, ⨆ y : Option {y : EuclideanSpace ℝ (Fin n) // y ∈ U ∩ ex4DenseSet n},
          match y with
          | none => -(eLpNorm u ∞ (volume.restrict U)).toReal - 1
          | some y => if dist x y.1 < ((k : ℝ) + 1)⁻¹ then Classical.choose hex y.1
                      else -(eLpNorm u ∞ (volume.restrict U)).toReal - 1 := by
      funext x
      exact ex4Trace_eq_choose hex x
    rw [hfun]
    refine Measurable.iInf fun k => Measurable.iSup fun y => ?_
    cases y with
    | none => exact measurable_const
    | some y =>
        have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
            dist x y.1 < ((k : ℝ) + 1)⁻¹} :=
          measurableSet_lt (by fun_prop) measurable_const
        simpa only [Set.mem_setOf_eq] using
          (Measurable.ite hset measurable_const
            (measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin n) =>
              -(eLpNorm u ∞ (volume.restrict U)).toReal - 1))
  · have hzero : ex4Trace U u = fun _ => 0 := by
      funext x
      rw [ex4Trace, dif_neg hex]
    rw [hzero]
    exact measurable_const

/-! ## 连续函数的逐点 L^∞ 界 -/

/-- 连续函数在开集内部的逐点值被开集上的 L^∞ 半范数控制。 -/
theorem ex4_enorm_le_eLpNorm_top {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ‖f x‖ₑ ≤ eLpNorm f ∞ (volume.restrict U) := by
  have hmeas : AEStronglyMeasurable f (volume.restrict U) :=
    hf.aestronglyMeasurable hU.measurableSet
  rw [eLpNorm_exponent_top hmeas, eLpNormEssSup_eq_essSup_eNorm]
  set M : ℝ≥0∞ := essSup (fun y => ‖f y‖ₑ) (volume.restrict U) with hM
  have hae : ∀ᵐ y ∂(volume.restrict U), ‖f y‖ₑ ≤ M := by
    rw [hM]
    exact ENNReal.ae_le_essSup (fun y => ‖f y‖ₑ)
  have hcontE : ContinuousOn (fun y => ‖f y‖ₑ) U := by
    have h1 : (fun y : EuclideanSpace ℝ (Fin n) => ‖f y‖ₑ)
        = fun y => ENNReal.ofReal |f y| := funext fun y => Real.eNorm_eq_ofReal_abs (f y)
    rw [h1]
    exact ENNReal.continuous_ofReal.comp_continuousOn hf.abs
  by_contra hcon
  have hval : M < ‖f x‖ₑ := not_le.mp hcon
  have hnhds1 : {y : EuclideanSpace ℝ (Fin n) | ¬ ‖f y‖ₑ ≤ M} ∈ 𝓝 x := by
    have hca : ContinuousAt (fun y => ‖f y‖ₑ) x := hcontE.continuousAt (hU.mem_nhds hx)
    have hpre : (fun y => ‖f y‖ₑ) ⁻¹' (Set.Ioi M) ∈ 𝓝 x :=
      hca.preimage_mem_nhds (isOpen_Ioi.mem_nhds hval)
    have hset : {y : EuclideanSpace ℝ (Fin n) | ¬ ‖f y‖ₑ ≤ M}
        = (fun y => ‖f y‖ₑ) ⁻¹' (Set.Ioi M) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, not_le]
    rwa [hset]
  obtain ⟨t, htsub, htopen, hxt⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) hnhds1)
  have htU : t ⊆ U := fun y hy => (htsub hy).1
  have hts : t ⊆ {y : EuclideanSpace ℝ (Fin n) | ¬ ‖f y‖ₑ ≤ M} := fun y hy => (htsub hy).2
  have htpos : volume t ≠ 0 := Measure.IsOpenPosMeasure.open_pos t htopen ⟨x, hxt⟩
  have hzero : (volume.restrict U)
      {y : EuclideanSpace ℝ (Fin n) | ¬ ‖f y‖ₑ ≤ M} = 0 := ae_iff.mp hae
  have hone : (volume.restrict U) t ≤ 0 := by
    have hmono : (volume.restrict U) t
        ≤ (volume.restrict U) {y : EuclideanSpace ℝ (Fin n) | ¬ ‖f y‖ₑ ≤ M} :=
      measure_mono hts
    rwa [hzero] at hmono
  have hrestrict : (volume.restrict U) t = volume t := by
    rw [Measure.restrict_apply htopen.measurableSet, Set.inter_eq_left.mpr htU]
  have hzero' : volume t = 0 := by
    rw [← hrestrict]
    exact le_bot_iff.mp hone
  exact htpos hzero'

/-! ## 上极限公式的求值 -/

/-- ex4SupAt 所对的指数族的上界性（|v| ≤ B 于 U 时）。 -/
theorem ex4SupAt_bddAbove {U : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hvB : ∀ y ∈ U, |v y| ≤ B) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    BddAbove (Set.range fun y : Option
      {y : EuclideanSpace ℝ (Fin n) // y ∈ U ∩ ex4DenseSet n} =>
      match y with
      | none => -B - 1
      | some y => if dist x y.1 < ((k : ℝ) + 1)⁻¹ then v y.1 else -B - 1) := by
  refine ⟨B, ?_⟩
  rintro a ⟨y, rfl⟩
  cases y with
  | none => dsimp only; linarith
  | some y =>
      dsimp only
      by_cases hd : dist x y.1 < ((k : ℝ) + 1)⁻¹
      · rw [if_pos hd]
        exact (abs_le.mp (hvB y.1 y.2.1)).2
      · rw [if_neg hd]
        linarith

/-- 上确界的上界：|v| ≤ B 于 U 时 ex4SupAt ≤ B。 -/
theorem ex4SupAt_le {U : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hvB : ∀ y ∈ U, |v y| ≤ B) (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ex4SupAt U v B x k ≤ B := by
  refine ciSup_le fun y => ?_
  cases y with
  | none => dsimp only; linarith
  | some y =>
      dsimp only
      by_cases hd : dist x y.1 < ((k : ℝ) + 1)⁻¹
      · rw [if_pos hd]
        exact (abs_le.mp (hvB y.1 y.2.1)).2
      · rw [if_neg hd]
        linarith

/-- 上确界的下界：|v| ≤ B 于 U、x ∈ closure U 时 ex4SupAt ≥ -B。 -/
theorem ex4SupAt_ge {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hvB : ∀ y ∈ U, |v y| ≤ B) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure U) (k : ℕ) :
    -B ≤ ex4SupAt U v B x k := by
  obtain ⟨y, hy, hd⟩ :=
    ex4_exists_dense_point n hUo hx (ρ := ((k : ℝ) + 1)⁻¹) (by positivity)
  have hterm : -B ≤ (if dist x y < ((k : ℝ) + 1)⁻¹ then v y else -B - 1) := by
    by_cases hd' : dist x y < ((k : ℝ) + 1)⁻¹
    · rw [if_pos hd']
      exact (abs_le.mp (hvB y hy.1)).1
    · rw [if_neg hd']
      linarith
  exact hterm.trans (le_ciSup (ex4SupAt_bddAbove hB0 hvB x k) (some ⟨y, hy⟩))

/-- **上极限的求值**：v 在 U 上连续、|v| ≤ B、v = w 于 U，w 在 x 处连续，
x ∈ closure U，则上极限等于 w x。 -/
theorem ex4_limsup_eq {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {v w : EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hvB : ∀ y ∈ U, |v y| ≤ B) (hvw : ∀ y ∈ U, v y = w y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure U) (hw : ContinuousAt w x) :
    (⨅ k : ℕ, ex4SupAt U v B x k) = w x := by
  -- w x 也被 B 控制：沿 U 取极限
  haveI hne : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hwx : |w x| ≤ B := by
    have h1 : Tendsto (fun y => |w y|) (𝓝[U] x) (𝓝 |w x|) :=
      hw.abs.tendsto.mono_left inf_le_left
    have h2 : ∀ᶠ y in 𝓝[U] x, |w y| ≤ B := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← hvw y hy]
      exact hvB y hy
    exact le_of_tendsto h1 h2
  have hwx' : -B ≤ w x := (abs_le.mp hwx).1
  refine le_antisymm ?_ ?_
  · -- inf ≤ w x
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hw ε hε
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ((k : ℝ) + 1)⁻¹ < δ := by
      have hev := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (isOpen_Iio.mem_nhds hδ0)
      obtain ⟨k, hk⟩ := Filter.Eventually.exists hev
      exact ⟨k, by simpa only [one_div] using hk⟩
    have hsk : ex4SupAt U v B x k ≤ w x + ε := by
      refine ciSup_le fun y => ?_
      cases y with
      | none => dsimp only; linarith
      | some y =>
          dsimp only
          by_cases hd : dist x y.1 < ((k : ℝ) + 1)⁻¹
          · rw [if_pos hd, hvw y.1 y.2.1]
            have h1 : dist y.1 x < δ := by
              rw [dist_comm]
              exact lt_trans hd hk
            have h2 : |w y.1 - w x| < ε := by
              have := hδ (x := y.1) h1
              rwa [Real.dist_eq] at this
            have h3 := (abs_lt.mp h2).2
            linarith
          · rw [if_neg hd]
            linarith
    have hbdd : BddBelow (Set.range fun k : ℕ => ex4SupAt U v B x k) := by
      refine ⟨-B - 1, ?_⟩
      rintro a ⟨j, rfl⟩
      exact le_ciSup (ex4SupAt_bddAbove hB0 hvB x j) none
    calc (⨅ k : ℕ, ex4SupAt U v B x k) ≤ ex4SupAt U v B x k := ciInf_le hbdd k
      _ ≤ w x + ε := hsk
  · -- w x ≤ inf
    refine le_ciInf fun k => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hw ε hε
    obtain ⟨y, hy, hd⟩ := ex4_exists_dense_point n hUo hx
      (ρ := min ((k : ℝ) + 1)⁻¹ δ) (lt_min (by positivity) hδ0)
    have h1 : dist x y < ((k : ℝ) + 1)⁻¹ := lt_of_lt_of_le hd (min_le_left _ _)
    have h2 : dist y x < δ := by
      rw [dist_comm]
      exact lt_of_lt_of_le hd (min_le_right _ _)
    have h3 : |w y - w x| < ε := by
      have := hδ (x := y) h2
      rwa [Real.dist_eq] at this
    have h4 : w x - ε < w y := by
      have := (abs_lt.mp h3).1
      linarith
    have h5 : w x - ε < v y := by
      rw [hvw y hy.1]
      exact h4
    have h6 : (if dist x y < ((k : ℝ) + 1)⁻¹ then v y else -B - 1) = v y := if_pos h1
    have h7 : v y ≤ ex4SupAt U v B x k := by
      have h8 : (if dist x y < ((k : ℝ) + 1)⁻¹ then v y else -B - 1) = v y := if_pos h1
      have h9 := le_ciSup (ex4SupAt_bddAbove hB0 hvB x k) (some ⟨y, hy⟩)
      dsimp only at h9
      rwa [h8] at h9
    rw [← h6] at h5
    linarith

/-! ## 主定理 -/

/-- **习题 4（p = ∞）的迹估计**：‖T u‖_{L^∞(σ)} ≤ ‖u‖_{W^{1,∞}(U)}。

取 T = ex4Trace：W^{1,∞}(U) 有局部 Lipschitz 代表元 v（extMemWkpOnLoc_locallyLipschitzOn_rep），
‖v y‖ₑ ≤ ‖u‖_{L^∞(U)} 逐点成立（ex4_enorm_le_eLpNorm_top），故 v 沿 U 的上极限也
被 ‖u‖_{L^∞(U)} 控制，即 ‖T u‖_{L^∞(σ)} ≤ ‖u‖_{L^∞(U)} ≤ ‖u‖_{W^{1,∞}(U)}。 -/
theorem ex4Trace_ae_bound [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn ∞ 1 U u) :
    ∀ᵐ x ∂(traceSurfaceMeasure U), ‖ex4Trace U u x‖ₑ ≤ eLpNorm u ∞ (volume.restrict U) := by
  classical
  obtain ⟨v, hvloc, hvae, -⟩ := extMemWkpOnLoc_locallyLipschitzOn_rep hUo (extMemWkpOnLoc.of_memWkpOn hu)
  have hvc : ContinuousOn v U := hvloc.continuousOn
  have hex : ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn w U ∧ w =ᵐ[volume.restrict U] u := ⟨v, hvc, hvae⟩
  have hspec := Classical.choose_spec hex
  have htop : eLpNorm u ∞ (volume.restrict U) ≠ ⊤ :=
    (otherSpaces.MemWkpOn.memLp hu).eLpNorm_ne_top
  have hB0 : 0 ≤ (eLpNorm u ∞ (volume.restrict U)).toReal := ENNReal.toReal_nonneg
  -- 逐点界 |choose| ≤ B
  have hvB : ∀ y ∈ U, |Classical.choose hex y| ≤ (eLpNorm u ∞ (volume.restrict U)).toReal := by
    intro y hy
    have h1 : ‖Classical.choose hex y‖ₑ ≤ eLpNorm (Classical.choose hex) ∞ (volume.restrict U) :=
      ex4_enorm_le_eLpNorm_top hUo hspec.1 hy
    have h2 : eLpNorm (Classical.choose hex) ∞ (volume.restrict U)
        = eLpNorm u ∞ (volume.restrict U) := eLpNorm_congr_ae hspec.2
    rw [Real.eNorm_eq_ofReal_abs, h2, ← ENNReal.ofReal_toReal htop] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hB0).mp h1
  filter_upwards [ae_restrict_mem measurableSet_frontier] with x hx
  have hxl : x ∈ closure U := frontier_subset_closure hx
  rw [ex4Trace_eq_choose hex x, Real.eNorm_eq_ofReal_abs]
  have hmain : ENNReal.ofReal |⨅ k, ex4SupAt U (Classical.choose hex)
        (eLpNorm u ∞ (volume.restrict U)).toReal x k|
      ≤ ENNReal.ofReal (eLpNorm u ∞ (volume.restrict U)).toReal := by
    refine (ENNReal.ofReal_le_ofReal_iff hB0).mpr ?_
    have hub : ∀ k, ex4SupAt U (Classical.choose hex)
          (eLpNorm u ∞ (volume.restrict U)).toReal x k
        ≤ (eLpNorm u ∞ (volume.restrict U)).toReal :=
      fun k => ex4SupAt_le hB0 hvB x k
    have hlb : ∀ k, -(eLpNorm u ∞ (volume.restrict U)).toReal
        ≤ ex4SupAt U (Classical.choose hex) (eLpNorm u ∞ (volume.restrict U)).toReal x k :=
      fun k => ex4SupAt_ge hUo hB0 hvB hxl k
    have hlow : -(eLpNorm u ∞ (volume.restrict U)).toReal
        ≤ ⨅ k, ex4SupAt U (Classical.choose hex)
            (eLpNorm u ∞ (volume.restrict U)).toReal x k :=
      le_ciInf hlb
    have hbdd : BddBelow (Set.range fun k : ℕ =>
        ex4SupAt U (Classical.choose hex)
          (eLpNorm u ∞ (volume.restrict U)).toReal x k) :=
      ⟨-(eLpNorm u ∞ (volume.restrict U)).toReal, by rintro a ⟨k, rfl⟩; exact hlb k⟩
    have hup : (⨅ k, ex4SupAt U (Classical.choose hex)
          (eLpNorm u ∞ (volume.restrict U)).toReal x k)
        ≤ (eLpNorm u ∞ (volume.restrict U)).toReal :=
      (ciInf_le hbdd 0).trans (hub 0)
    rw [abs_le]
    exact ⟨hlow, hup⟩
  rwa [ENNReal.ofReal_toReal htop] at hmain

/-- **相容性**：u ∈ C¹(Ū) 时，ex4Trace U u 在 ∂U 上 σ-a.e. 等于 u。 -/
theorem ex4Trace_eq_of_memCkUpTo {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : traceMemCkUpTo 1 U u) :
    ex4Trace U u =ᵐ[traceSurfaceMeasure U] u := by
  classical
  obtain ⟨V, hVo, hUV, hcd⟩ := hu
  have huU : ContinuousOn u U :=
    hcd.continuousOn.mono (fun x hx => hUV (subset_closure hx))
  have hex : ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn w U ∧ w =ᵐ[volume.restrict U] u := ⟨u, huU, ae_eq_refl u⟩
  have hspec := Classical.choose_spec hex
  have hEqOn : ∀ y ∈ U, Classical.choose hex y = u y :=
    Measure.eqOn_open_of_ae_eq hspec.2 hUo hspec.1 huU
  -- u 在 closure U 上连续，closure U 紧，故 u 有界；于是 ‖u‖_{L^∞(U)} < ⊤
  have hCl : IsCompact (closure U) := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    exact ⟨isClosed_closure, hUb.closure⟩
  obtain ⟨C, hC⟩ := hCl.exists_bound_of_continuousOn (hcd.continuousOn.mono hUV)
  have hle : eLpNorm u ∞ (volume.restrict U) ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top (huU.aestronglyMeasurable hUo.measurableSet)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hC x (subset_closure hx))
  have htop : eLpNorm u ∞ (volume.restrict U) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hB0 : 0 ≤ (eLpNorm u ∞ (volume.restrict U)).toReal := ENNReal.toReal_nonneg
  have hvB : ∀ y ∈ U, |Classical.choose hex y| ≤ (eLpNorm u ∞ (volume.restrict U)).toReal := by
    intro y hy
    have h1 : ‖Classical.choose hex y‖ₑ ≤ eLpNorm (Classical.choose hex) ∞ (volume.restrict U) :=
      ex4_enorm_le_eLpNorm_top hUo hspec.1 hy
    have h2 : eLpNorm (Classical.choose hex) ∞ (volume.restrict U)
        = eLpNorm u ∞ (volume.restrict U) := eLpNorm_congr_ae hspec.2
    rw [Real.eNorm_eq_ofReal_abs, h2, ← ENNReal.ofReal_toReal htop] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hB0).mp h1
  filter_upwards [ae_restrict_mem measurableSet_frontier] with x hx
  rw [ex4Trace_eq_choose hex x]
  exact ex4_limsup_eq hUo hB0 hvB hEqOn (frontier_subset_closure hx)
    (hcd.continuousOn.continuousAt (hVo.mem_nhds (hUV (frontier_subset_closure hx))))

/-- **习题 4 的 p = ∞ 分支**：存在迹算子 T，使
‖T u‖_{L^∞(σ)} ≤ C‖u‖_{W^{1,∞}(U)}，且 u ∈ C¹(Ū) 时 T u = u|_{∂U}（σ-a.e.）。

与 exercise4_traceBounded 平行的独立陈述（后者只覆盖 1 ≤ p < ∞，且用库内
traceOperator）；这里 p = ∞ 的迹算子 ex4Trace 走上极限，不需要面积公式。 -/
theorem exercise4_traceBounded_top [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsC1Boundary U) :
    ∃ (T : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ),
      0 ≤ C ∧
        (∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (h : MemWkpOn ∞ 1 U u),
          eLpNorm (T u) ∞ (traceSurfaceMeasure U) ≤
            ENNReal.ofReal C * wkpENorm ∞ 1 U u h) ∧
        (∀ u : EuclideanSpace ℝ (Fin n) → ℝ, traceMemCkUpTo 1 U u →
          T u =ᵐ[traceSurfaceMeasure U] u) := by
  refine ⟨ex4Trace U, 1, zero_le_one, ?_, ?_⟩
  · intro u hu
    rw [eLpNorm_exponent_top (ex4Trace_measurable u).aestronglyMeasurable]
    calc eLpNormEssSup (ex4Trace U u) (traceSurfaceMeasure U)
        ≤ eLpNorm u ∞ (volume.restrict U) :=
          eLpNormEssSup_le_of_ae_eNorm_bound (ex4Trace_ae_bound hUo hu)
      _ ≤ wkpENorm ∞ 1 U u hu := otherSpaces.eLpNorm_le_wkpENorm hu
      _ = ENNReal.ofReal 1 * wkpENorm ∞ 1 U u hu := by
          rw [ENNReal.ofReal_one, one_mul]
  · intro u hu
    exact ex4Trace_eq_of_memCkUpTo hUo hUb hu

end LeanProject.PDE
