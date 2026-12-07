import MathNote.PDE.Ch05.S06c_GenSobolev
import MathNote.PDE.Ch05.S08j_BallHardy
import MathNote.PDE.Holder.HolderNorm

/-!
# 第 5 章 §6 剩余小项

对应 LaTeX：`contents/Chapter-05/section-06.tex`

* `corollary:ch05-Morrey局部估计`（L683–800）
* `corollary:Sobolev嵌入Lqq大于n` 的 `n = 1` 分支（L209–247）
* `theorem:ch05-W1p有界估计` 的 `p = ∞` 分支（L645–680）
* `theorem:ch05-Winfty光滑性`（L1260–1295）
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 0. 工具：`W^{1,p}` 半范数的分解与平移不变性 -/

/-- `wkpENormLoc p 1 Ω u` = 零阶项 + 一阶梯度半范数。 -/
theorem s06d_wkpENormLoc_one_eq {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p 1 Ω u) :
    wkpENormLoc p 1 Ω u hu
      = eLpNorm u p (volume.restrict Ω) + weakGradENormLoc p Ω u hu := by
  rw [wkpENormLoc_eq_jet hΩ hp1 hu (extWkpJetOf hu), wkpENormLocJet, sum_listsUpTo_one]
  show eLpNorm ((extWkpJetOf hu).jet []) p (volume.restrict Ω)
      + ∑ i : Fin n, eLpNorm ((extWkpJetOf hu).jet [i]) p (volume.restrict Ω) = _
  rw [weakGradENormLoc_eq_jet hΩ hp1 hu (extWkpJetOf hu)]
  rw [(extWkpJetOf hu).nil]

/-- 减常数不改变梯度半范数。 -/
theorem s06d_weakGrad_sub_const {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p 1 Ω u) (c : ℝ)
    (h : extMemWkpOnLoc p 1 Ω (fun x => u x - c)) :
    weakGradENormLoc p Ω (fun x => u x - c) h = weakGradENormLoc p Ω u hu := by
  classical
  set J : ExtWkpJet p 1 Ω u := extWkpJetOf hu with hJ
  set K : ExtWkpJet p 1 Ω (fun _ => c) := constJet c 1 Ω hp1 with hK
  have hV : (J.sub hp1 K : ExtWkpJet p 1 Ω (u - fun _ => c)).jet
      = fun is => fun x => J.jet is x - K.jet is x := rfl
  rw [weakGradENormLoc_eq_jet hΩ hp1 h (J.sub hp1 K),
    weakGradENormLoc_eq_jet hΩ hp1 hu (extWkpJetOf hu)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show (J.sub hp1 K).jet [i] = fun x => J.jet [i] x - K.jet [i] x from congrFun hV [i],
    constJet_jet_cons, hJ]
  simp

/-! ## 1. `corollary:ch05-Morrey局部估计`：单位球情形（有限指数）

笔记 `\textbf{Step 2}`（L733–762）：`v = u - (u)_{B(0,1)}`，Poincaré 消去零阶项，
再用 `theorem:ch05-W1p有界估计` 得 `|v(z)-v(0)| ≤ C‖Dv‖_{L^p}`。 -/

/-- **单位球上的 Morrey 型估计（有限指数）**：设 `n < q < ∞`。则存在只依赖 `n`、`q`
的常数 `C`，使对每个 `w ∈ W^{1,q}(B(0,1))` 存在连续代表元 `w'`，且
`|w'(z) - w'(0)| ≤ C‖Dw‖_{L^q(B(0,1))}` 对一切 `z ∈ B(0,1)` 成立。 -/
theorem s06d_morrey_unit_ball_finite [NeZero n] {q : ℝ} (hnq : (n : ℝ) < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ)
        (hw : extMemWkpOnLoc (ENNReal.ofReal q) 1
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) w),
      ∃ w' : EuclideanSpace ℝ (Fin n) → ℝ,
        w' =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)] w ∧
        ContinuousOn w' (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
        ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          |w' z - w' 0| ≤
            C * (weakGradENormLoc (ENNReal.ofReal q)
              (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) w hw).toReal := by
  classical
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hq0 : (0 : ℝ) < q := lt_trans hn0 hnq
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hq1 : (1 : ℝ) ≤ q := le_trans hn1 hnq.le
  have hq1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
  have h1q : (1 : ℝ≥0∞) < ENNReal.ofReal q :=
    (ENNReal.ofReal_lt_ofReal_iff (p := 1) (q := q) hq0).mpr (by linarith)
  obtain ⟨CP, hCP, hP⟩ :=
    ch05_ballPoincareInequality (n := n) (p := ENNReal.ofReal q) hq1e
  obtain ⟨CM, hCM, hM⟩ :=
    s06_w1p_bounded_estimate (n := n) (U := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      Metric.isOpen_ball Metric.isBounded_ball
      (Ch05.isCkBoundary_ball (0 : EuclideanSpace ℝ (Fin n)) (R := 1) one_pos (k := 1) le_rfl)
      hnq
  refine ⟨(CM * (CP + 1) + 1) * 2 + 1, by positivity, ?_⟩
  intro w hw
  have hfin : IsFiniteMeasure
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt (lt_of_le_of_lt
      (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top))
  haveI hfinI := hfin
  set c : ℝ := ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, w z with hc
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun x => w x - c with hFdef
  have hF : extMemWkpOnLoc (ENNReal.ofReal q) 1
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) F :=
    hw.sub hq1e (extMemWkpOnLoc_const hq1e c 1 _)
  have hpoin : eLpNorm F (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
      ≤ ENNReal.ofReal CP * weakGradENormLoc (ENNReal.ofReal q)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) w hw := by
    have h := hP (0 : EuclideanSpace ℝ (Fin n)) 1 one_pos w hw
    have h' : ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, w z = c := hc.symm
    rw [h', ENNReal.ofReal_one, mul_one] at h
    simpa only [hFdef] using h
  have hgrad : weakGradENormLoc (ENNReal.ofReal q)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) F hF
      = weakGradENormLoc (ENNReal.ofReal q)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) w hw := by
    simpa only [hFdef] using
      s06d_weakGrad_sub_const hq1e Metric.isOpen_ball hw c hF
  have hwkp : wkpENormLoc (ENNReal.ofReal q) 1
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) F hF
      ≤ ENNReal.ofReal (CP + 1) * weakGradENormLoc (ENNReal.ofReal q)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) w hw := by
    rw [s06d_wkpENormLoc_one_eq hq1e Metric.isOpen_ball hF, hgrad,
      ENNReal.ofReal_add hCP.le zero_le_one, add_mul, ENNReal.ofReal_one, one_mul]
    exact add_le_add hpoin le_rfl
  obtain ⟨F', hF'ae, hF'holder, hF'sup, -⟩ := hM F hF
  have hγ : 0 < s06MorreyExponent n (ENNReal.ofReal q) := by
    rw [s06MorreyExponent_ofReal hq0.le, sub_pos, div_lt_one hq0]
    exact hnq
  set G : ℝ := (weakGradENormLoc (ENNReal.ofReal q)
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) w hw).toReal with hGdef
  have hG0 : (0 : ℝ) ≤ G := ENNReal.toReal_nonneg
  have hGtop : weakGradENormLoc (ENNReal.ofReal q)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) w hw = ENNReal.ofReal G := by
    rw [hGdef]
    exact (ENNReal.ofReal_toReal (weakGradENormLoc_lt_top hw).ne).symm
  have hmain : supNormOn (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) F'
      ≤ ENNReal.ofReal (CM * ((CP + 1) * G)) := by
    refine le_trans hF'sup (le_trans (mul_le_mul' le_rfl hwkp) ?_)
    rw [hGtop, ← mul_assoc, ← ENNReal.ofReal_mul hCM,
      ← ENNReal.ofReal_mul (mul_nonneg hCM (by linarith : (0 : ℝ) ≤ CP + 1))]
    refine le_of_eq ?_
    congr 1
    ring
  have hC0 : (0 : ℝ) ≤ CM * ((CP + 1) * G) := mul_nonneg hCM (by positivity)
  refine ⟨fun z => F' z + c, ?_, ?_, ?_⟩
  · have h1 : (fun z => F' z + c) =ᵐ[volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)] (fun z => F z + c) :=
      hF'ae.add (Filter.EventuallyEq.rfl)
    have h2 : (fun z => F z + c) = fun z => w z := by
      funext z; simp only [hFdef]; ring
    rw [h2] at h1
    exact h1
  · exact (HolderOn.continuousOn hF'holder hγ).add continuousOn_const
  · intro z hz
    have hzt : ENNReal.ofReal |F' z| ≤
        supNormOn (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) F' :=
      le_iSup (fun x : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =>
        ENNReal.ofReal |F' x|) ⟨z, hz⟩
    have h0t : ENNReal.ofReal |F' 0| ≤
        supNormOn (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) F' :=
      le_iSup (fun x : ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =>
        ENNReal.ofReal |F' x|) ⟨0, Metric.mem_ball_self one_pos⟩
    have hzr : |F' z| ≤ CM * ((CP + 1) * G) :=
      (ENNReal.ofReal_le_ofReal_iff hC0).mp (le_trans hzt hmain)
    have h0r : |F' 0| ≤ CM * ((CP + 1) * G) :=
      (ENNReal.ofReal_le_ofReal_iff hC0).mp (le_trans h0t hmain)
    have heq : (F' z + c) - (F' 0 + c) = F' z - F' 0 := by ring
    rw [heq]
    have hD0 : (0 : ℝ) ≤ CM * (CP + 1) := mul_nonneg hCM (by linarith)
    have hzr2 : |F' z| ≤ (CM * (CP + 1)) * G := by nlinarith [hzr]
    have h0r2 : |F' 0| ≤ (CM * (CP + 1)) * G := by nlinarith [h0r]
    have hfin : |F' z - F' 0| ≤ (2 * (CM * (CP + 1))) * G := by
      calc |F' z - F' 0| ≤ |F' z| + |F' 0| := abs_sub _ _
        _ ≤ (CM * (CP + 1)) * G + (CM * (CP + 1)) * G := add_le_add hzr2 h0r2
        _ = (2 * (CM * (CP + 1))) * G := by ring
    refine le_trans hfin ?_
    have hstep : ((CM * (CP + 1) + 1) * 2 + 1) * G
        = (2 * (CM * (CP + 1))) * G + 3 * G := by ring
    rw [hstep]
    have h3 : (0 : ℝ) ≤ 3 * G := by linarith
    linarith

end LeanProject.PDE
