import MathNote.PDE.Ch05.S06d_Rest
import MathNote.PDE.Ch05.S06l_Winfty1d

/-!
# 第 5 章 §6 收尾（三）：Morrey 局部估计、`W^{∞,p}` 的光滑性、`p = ∞` 与 `n = 1`

对应 LaTeX：`contents/Chapter-05/section-06.tex`

* `corollary:ch05-Morrey局部估计`（L683–800）的伸缩转移与最终组装
* `theorem:ch05-Winfty光滑性`（L1260–1295）的载体对接
* `theorem:ch05-W1p有界估计` 的 `p = ∞` 分支（L646–680）
* `corollary:Sobolev嵌入Lqq大于n` 的 `n = 1` 分支（L209–247）

载体一律用笔记载体 `extMemWkpOnLoc`（`S00_Carrier.lean` 的说明）。
-/

open MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. `corollary:ch05-Morrey局部估计`：伸缩与组装

笔记 `\textbf{Step 2}`（L733–798）：单位球上 `v = u - (u)_{B(0,1)}`、Poincaré 消去零阶项、
再用 `theorem:ch05-W1p有界估计` 得 `|v(z)-v(0)| ≤ C‖Dv‖_{L^p(B(0,1))}`；随后
`w(z) = u(x+rz)` 拉回一般球，用 `\eqref{eq:ch05-Morrey-缩放范数-修正}`
`‖Dw‖_{L^p(B(0,1))} = r^{1-n/p}‖Du‖_{L^p(B(x,r))}` 得到最终估计。 -/

/-- **球的伸缩：弱梯度半范数的伸缩公式**（`\eqref{eq:ch05-Morrey-缩放范数-修正}` 的
射流版本）：对 `u ∈ W^{1,p}(B(x,r))`，`w(z) := u(x+rz) ∈ W^{1,p}(B(0,1))` 且

`weakGradENormLoc p (B(0,1)) w = r^{1-n/p} · weakGradENormLoc p (B(x,r)) u`。

证明与 `ch05_ballPoincareInequality` 中的同名计算逐行相同（`eLpNorm_comp_add_smul`
+ 逐坐标弱导数的伸缩 `extHasWeakDerivOn_comp_add_smul`）。 -/
theorem s06e_scale_ball_jet {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p 1 (Metric.ball x r) u) :
    ∃ hw : extMemWkpOnLoc p 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun y => u (x + r • y)),
      weakGradENormLoc p (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
          (fun y => u (x + r • y)) hw
        = ENNReal.ofReal (r ^ (1 - (n : ℝ) / p.toReal))
          * weakGradENormLoc p (Metric.ball x r) u hu := by
  classical
  have huLp : MemLp u p (volume.restrict (Metric.ball x r)) := by
    have h := (extWkpJetOf hu).memLp [] (Nat.zero_le 1)
    rwa [(extWkpJetOf hu).nil] at h
  have hvLp : MemLp (fun y => u (x + r • y)) p
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    memLp_comp_add_smul (n := n) (x := x) hr huLp
  have hgrad_i : ∀ i : Fin n,
      extHasWeakDerivOn (fun y => u (x + r • y))
          (fun y => r * (extWkpJetOf hu).jet [i] (x + r • y))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) i
        ∧ MemLp (fun y => r * (extWkpJetOf hu).jet [i] (x + r • y)) p
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    intro i
    have hstep : extHasWeakDerivOn u ((extWkpJetOf hu).jet [i]) (Metric.ball x r) i := by
      have h := (extWkpJetOf hu).step [] i (by simp : (i :: ([] : MultiIndex n)).length ≤ 1)
      rwa [(extWkpJetOf hu).nil] at h
    have hmem : MemLp ((extWkpJetOf hu).jet [i]) p (volume.restrict (Metric.ball x r)) :=
      (extWkpJetOf hu).memLp [i] (by simp)
    exact ⟨extHasWeakDerivOn_comp_add_smul (n := n) (x := x) hr hstep,
      (memLp_comp_add_smul (n := n) (x := x) (p := p) hr hmem).const_mul r⟩
  -- 射流的逐坐标 a.e. 相等，再逐项算 `eLpNorm`
  let hv : extMemWkpOnLoc p 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun y => u (x + r • y)) :=
    extMemWkpOnLoc_one hvLp (fun i => ⟨_, (hgrad_i i).1, (hgrad_i i).2⟩)
  have hjet : ∀ i : Fin n,
      (extWkpJetOf hv).jet [i] =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
        (fun y => r * (extWkpJetOf hu).jet [i] (x + r • y)) := by
    intro i
    refine extHasWeakDerivMultiOn.ae_eq_restrict (u := fun y => u (x + r • y))
      (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (is := [i]) Metric.isOpen_ball ?_ ?_ ?_ ?_
    · exact (extWkpJetOf hv).toMultiOn [i] (by simp)
    · exact ⟨fun y => u (x + r • y), rfl, (hgrad_i i).1⟩
    · exact ext_locallyIntegrableOn_of_memLp ((extWkpJetOf hv).memLp [i] (by simp)) hp1
    · exact ext_locallyIntegrableOn_of_memLp (hgrad_i i).2 hp1
  have hterm : ∀ i : Fin n,
      eLpNorm ((extWkpJetOf hv).jet [i]) p
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
        = ENNReal.ofReal (r ^ (1 - (n : ℝ) / p.toReal))
          * eLpNorm ((extWkpJetOf hu).jet [i]) p (volume.restrict (Metric.ball x r)) := by
    intro i
    rw [eLpNorm_congr_ae (hjet i)]
    have h1 : (fun y => r * (extWkpJetOf hu).jet [i] (x + r • y))
        = r • (fun y => (extWkpJetOf hu).jet [i] (x + r • y)) := rfl
    rw [h1, eLpNorm_const_smul,
      eLpNorm_comp_add_smul (n := n) (x := x) hr
        ((extWkpJetOf hu).memLp [i] (by simp)).aestronglyMeasurable]
    rw [show ‖r‖ₑ = ENNReal.ofReal (r ^ (1 : ℝ)) from by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos hr, Real.rpow_one]]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
      show (1 : ℝ) + -(n : ℝ) / p.toReal = 1 - (n : ℝ) / p.toReal from by ring]
  refine ⟨hv, ?_⟩
  rw [weakGradENormLoc, weakGradENormLoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hterm i

/-- **一般球上的 Morrey 型估计（有限指数）**：设 `n < q < ∞`。则存在只依赖 `n`、`q`
的常数 `C`，使对每个 `w ∈ W^{1,q}(B(x,r))` 存在连续代表元 `w'`，且
`|w'(y) - w'(x)| ≤ C r^{1-n/q}‖Dw‖_{L^q(B(x,r))}` 对一切 `y ∈ B(x,r)` 成立。

这是笔记 `\textbf{Step 2}` 的伸缩部分（L764–798）：把 `w` 拉回单位球用
`s06d_morrey_unit_ball_finite`，再用 `\eqref{eq:ch05-Morrey-缩放范数-修正}` 换回。 -/
theorem s06e_morrey_ball_finite [NeZero n] {q : ℝ} (hnq : (n : ℝ) < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (hu : extMemWkpOnLoc (ENNReal.ofReal q) 1 (Metric.ball x r) u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict (Metric.ball x r)] u ∧
        ContinuousOn u' (Metric.ball x r) ∧
        ∀ y ∈ Metric.ball x r,
          |u' y - u' x| ≤ C * r ^ (1 - (n : ℝ) / q) *
            (weakGradENormLoc (ENNReal.ofReal q) (Metric.ball x r) u hu).toReal := by
  classical
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hq0 : (0 : ℝ) < q := lt_trans hn0 hnq
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hq1 : (1 : ℝ) ≤ q := le_trans hn1 hnq.le
  have hq1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
  have hq0e : ENNReal.ofReal q ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; positivity
  obtain ⟨CU, hCU, hU⟩ := s06d_morrey_unit_ball_finite (n := n) hnq
  refine ⟨CU, hCU, ?_⟩
  intro x r hr u hu
  obtain ⟨hw, hnorm⟩ := s06e_scale_ball_jet (p := ENNReal.ofReal q) hq1e hr hu
  obtain ⟨w', hw'ae, hw'cont, hw'est⟩ := hU (fun z => u (x + r • z)) hw
  -- 拉回映射 `T y = r⁻¹ • (y - x)`，把 `B(x,r)` 送到 `B(0,1)`
  have hTcont : Continuous fun y : EuclideanSpace ℝ (Fin n) => r⁻¹ • (y - x) := by
    fun_prop
  have hTmaps : Set.MapsTo (fun y : EuclideanSpace ℝ (Fin n) => r⁻¹ • (y - x))
      (Metric.ball x r) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    calc r⁻¹ * ‖y - x‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hy (inv_pos.mpr hr)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have hTx : r⁻¹ • (x - x) = (0 : EuclideanSpace ℝ (Fin n)) := by simp
  refine ⟨fun y => w' (r⁻¹ • (y - x)), ?_, ?_, ?_⟩
  · -- 代表元的 a.e. 相等：用 `eLpNorm` 的伸缩把「单位球上的零」搬回大球
    have huLp : MemLp u (ENNReal.ofReal q) (volume.restrict (Metric.ball x r)) := by
      have h := (extWkpJetOf hu).memLp [] (Nat.zero_le 1)
      rwa [(extWkpJetOf hu).nil] at h
    have hzero : eLpNorm (fun z => w' z - u (x + r • z)) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) = 0 := by
      have h1 : (fun z => w' z - u (x + r • z))
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)] 0 := by
        filter_upwards [hw'ae] with z hz
        rw [hz, sub_self]
        simp
      rw [eLpNorm_congr_ae h1]
      simp
    have hmeasG : AEStronglyMeasurable
        (fun y => w' (r⁻¹ • (y - x)) - u y)
        (volume.restrict (Metric.ball x r)) :=
      ((hw'cont.comp hTcont.continuousOn hTmaps).aestronglyMeasurable
        Metric.isOpen_ball.measurableSet).sub huLp.aestronglyMeasurable
    have hcomp := eLpNorm_comp_add_smul (n := n) (x := x) (p := ENNReal.ofReal q) hr hmeasG
    have hleft : (fun y => (fun y => w' (r⁻¹ • (y - x)) - u y) (x + r • y))
        = fun z => w' z - u (x + r • z) := by
      funext z
      have hz : r⁻¹ • (x + r • z - x) = z := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      simp only [hz]
    rw [hleft, hzero] at hcomp
    have hc0 : ENNReal.ofReal (r ^ (-(n : ℝ) / (ENNReal.ofReal q).toReal)) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]; positivity
    have hG0 : eLpNorm (fun y => w' (r⁻¹ • (y - x)) - u y) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball x r)) = 0 :=
      (mul_eq_zero.mp hcomp.symm).resolve_left hc0
    have hae0 := (eLpNorm_eq_zero_iff hq0e).mp hG0
    filter_upwards [hae0] with y hy
    exact sub_eq_zero.mp hy
  · exact hw'cont.comp hTcont.continuousOn hTmaps
  · -- 逐点估计：单位球估计 + `\eqref{eq:ch05-Morrey-缩放范数-修正}`
    intro y hy
    have hTy := hTmaps hy
    have h1 : |w' (r⁻¹ • (y - x)) - w' 0| ≤
        CU * (weakGradENormLoc (ENNReal.ofReal q)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun z => u (x + r • z)) hw).toReal :=
      hw'est _ hTy
    have h2 : (weakGradENormLoc (ENNReal.ofReal q)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (fun z => u (x + r • z)) hw).toReal
        = r ^ (1 - (n : ℝ) / q) *
            (weakGradENormLoc (ENNReal.ofReal q) (Metric.ball x r) u hu).toReal := by
      rw [hnorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _),
        ENNReal.toReal_ofReal hq0.le]
    calc |w' (r⁻¹ • (y - x)) - w' (r⁻¹ • (x - x))|
        = |w' (r⁻¹ • (y - x)) - w' 0| := by rw [hTx]
      _ ≤ CU * (r ^ (1 - (n : ℝ) / q) *
            (weakGradENormLoc (ENNReal.ofReal q) (Metric.ball x r) u hu).toReal) := by
          rw [← h2]; exact h1
      _ = CU * r ^ (1 - (n : ℝ) / q) *
            (weakGradENormLoc (ENNReal.ofReal q) (Metric.ball x r) u hu).toReal := by ring


/-- **一般球上的 Morrey 型估计（p = ∞）**：存在常数 C > 0，使对每个
w ∈ W^{1,∞}(B(x,r)) 存在 w 在 B(x,r) 上的 Lipschitz 代表元 w'，且
|w'(y) - w'(x)| ≤ C r ‖Dw‖_{L^∞(B(x,r))} 对一切 y ∈ B(x,r) 成立。

笔记 \textbf{Step 1} 的 p = ∞ 情形（\cref{theorem:ch05-W1p有界估计} 的 p = ∞
分支给出 Lipschitz 代表元）；这里用 W1infty_local_part_two 的**局部** Lipschitz
代表元：对 y 取以 x、y 为直径端的闭球（含于 B(x,(r+‖y-x‖)/2) ⊂⊂ B(x,r)），
在其上用局部 Lipschitz 常数（≤ ∑_i ‖D_i u‖_{L^∞(B(x,r))}）。 -/
theorem s06e_morrey_ball_top [NeZero n] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (hu : extMemWkpOnLoc ⊤ 1 (Metric.ball x r) u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict (Metric.ball x r)] u ∧
        ContinuousOn u' (Metric.ball x r) ∧
        ∀ y ∈ Metric.ball x r,
          |u' y - u' x| ≤ C * r *
            (weakGradENormLoc ⊤ (Metric.ball x r) u hu).toReal := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro x r hr u hu
  obtain ⟨g, v, hgder, hgmem, hvloc, hvae, hlip⟩ := W1infty_local_part_two Metric.isOpen_ball hu
  refine ⟨v, hvae, hvloc.continuousOn, ?_⟩
  intro y hy
  have hd_lt : ‖y - x‖ < r := by
    have h := hy
    rw [Metric.mem_ball, dist_eq_norm] at h
    exact h
  by_cases hd0 : ‖y - x‖ = 0
  · have hyx : y = x := by
      have h : y - x = 0 := norm_eq_zero.mp hd0
      exact sub_eq_zero.mp h
    rw [hyx, sub_self, abs_zero]
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hd : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
  set d : ℝ := ‖y - x‖ with hddef
  set s : ℝ := (r + d) / 2 with hsdef
  have hs0 : 0 < s := by rw [hsdef]; linarith
  have hsr : s < r := by rw [hsdef]; linarith
  set c : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (x + y) with hcdef
  set ρ : ℝ := d / 2 with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have hcx : c - x = (1 / 2 : ℝ) • (y - x) := by rw [hcdef]; module
  have hxy : x - c = -((1 / 2 : ℝ) • (y - x)) := by rw [hcdef]; module
  have hyc : y - c = (1 / 2 : ℝ) • (y - x) := by rw [hcdef]; module
  have hballsub : Metric.closedBall c ρ ⊆ Metric.ball x s := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖z - x‖ ≤ ‖z - c‖ + ‖c - x‖ := by
      calc ‖z - x‖ = ‖(z - c) + (c - x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖z - c‖ + ‖c - x‖ := norm_add_le _ _
    have h2 : ‖c - x‖ = d / 2 := by
      rw [hcx, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hddef]
      ring
    have h3 : ‖z - c‖ ≤ ρ := hz
    rw [hρdef] at h3
    linarith
  have hLip := hlip c ρ (Metric.ball x s) hρ Metric.isOpen_ball (convex_ball x s)
    (by rw [closure_ball x hs0.ne']; exact isCompact_closedBall x s)
    (by rw [closure_ball x hs0.ne']; exact Metric.closedBall_subset_ball hsr) hballsub
  have hxc : dist x c = ρ := by
    rw [dist_eq_norm, hxy, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← hddef, hρdef]
    ring
  have hyc' : dist y c = ρ := by
    rw [dist_eq_norm, hyc, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← hddef, hρdef]
    ring
  have hxm : x ∈ Metric.closedBall c ρ := by
    rw [Metric.mem_closedBall]; exact le_of_eq hxc
  have hym : y ∈ Metric.closedBall c ρ := by
    rw [Metric.mem_closedBall]; exact le_of_eq hyc'
  have hdist := hLip.dist_le_mul y hym x hxm
  rw [Real.dist_eq] at hdist
  -- 把 Lipschitz 常数改写成可操作的形式（NNReal 的匿名构造子在求和里不便直接重写）
  let hF : Fin n → ℝ≥0 := fun i =>
    ⟨(eLpNorm (g i) ⊤ (volume.restrict (Metric.ball x s))).toReal, ENNReal.toReal_nonneg⟩
  have hFval : ∀ i : Fin n,
      (hF i : ℝ) = (eLpNorm (g i) ⊤ (volume.restrict (Metric.ball x s))).toReal :=
    fun i => rfl
  have hKform : (∑ i, hF i)
      = ∑ i, ⟨(eLpNorm (g i) ⊤ (volume.restrict (Metric.ball x s))).toReal,
          ENNReal.toReal_nonneg⟩ := rfl
  -- 局部 Lipschitz 常数被 weakGradENormLoc 控制
  have hsub : Metric.ball x s ⊆ Metric.ball x r := Metric.ball_subset_ball hsr.le
  have hterm_le : ∀ i : Fin n, eLpNorm (g i) ⊤ (volume.restrict (Metric.ball x s))
      ≤ eLpNorm ((extWkpJetOf hu).jet [i]) ⊤ (volume.restrict (Metric.ball x r)) := by
    intro i
    have hae : g i =ᵐ[volume.restrict (Metric.ball x s)] (extWkpJetOf hu).jet [i] := by
      refine extHasWeakDerivMultiOn.ae_eq_restrict (u := u) (Ω := Metric.ball x s) (is := [i])
        Metric.isOpen_ball ?_ ?_ ?_ ?_
      · exact ⟨u, rfl, (hgder i).mono hsub⟩
      · exact (extWkpJetOf hu).toMultiOn [i] (by simp) |>.mono hsub
      · exact ext_locallyIntegrableOn_of_memLp
          (p := ⊤) (MemLp.mono_measure (Measure.restrict_mono hsub le_rfl) (hgmem i)) le_top
      · exact ext_locallyIntegrableOn_of_memLp
          (p := ⊤) (MemLp.mono_measure (Measure.restrict_mono hsub le_rfl)
            ((extWkpJetOf hu).memLp [i] (by simp))) le_top
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure (f := fun z => (extWkpJetOf hu).jet [i] z)
      (Measure.restrict_mono hsub le_rfl)
  have hLle : (((∑ i, hF i) : ℝ≥0) : ℝ)
      ≤ (weakGradENormLoc ⊤ (Metric.ball x r) u hu).toReal := by
    rw [NNReal.coe_sum Finset.univ hF]
    simp only [hFval]
    rw [weakGradENormLoc,
      ENNReal.toReal_sum (fun i _ => ((extWkpJetOf hu).memLp [i] (by simp)).eLpNorm_lt_top.ne)]
    exact Finset.sum_le_sum (fun i _ =>
      ENNReal.toReal_mono (((extWkpJetOf hu).memLp [i] (by simp)).eLpNorm_lt_top.ne)
        (hterm_le i))
  have hdist' : |v y - v x| ≤ (((∑ i, hF i) : ℝ≥0) : ℝ) * ‖y - x‖ := by
    rw [← hKform]
    exact hdist
  have hmain : |v y - v x| ≤ (weakGradENormLoc ⊤ (Metric.ball x r) u hu).toReal * d := by
    have h2 : (((∑ i, hF i) : ℝ≥0) : ℝ) * ‖y - x‖
        = (((∑ i, hF i) : ℝ≥0) : ℝ) * d := by rw [← hddef]
    have h3 : (((∑ i, hF i) : ℝ≥0) : ℝ) * d
        ≤ (weakGradENormLoc ⊤ (Metric.ball x r) u hu).toReal * d :=
      mul_le_mul_of_nonneg_right hLle (norm_nonneg _)
    linarith [hdist', h2, h3]
  have hdr : d ≤ r := le_of_lt hd_lt
  calc |v y - v x| ≤ (weakGradENormLoc ⊤ (Metric.ball x r) u hu).toReal * d := hmain
    _ ≤ (weakGradENormLoc ⊤ (Metric.ball x r) u hu).toReal * r :=
        mul_le_mul_of_nonneg_left hdr ENNReal.toReal_nonneg
    _ = 1 * r * (weakGradENormLoc ⊤ (Metric.ball x r) u hu).toReal := by ring


/-- **`corollary:ch05-Morrey局部估计`**（LaTeX L683–693）。

设 `n < p ≤ ∞`、`x ∈ ℝⁿ`、`r > 0`。则存在只依赖 `n`、`p` 的常数 `C`，使对每个
`u ∈ W^{1,p}(B(x,2r))` 存在 `u` 的连续代表元 `u*`，且对一切 `y ∈ B(x,r)` 有

`|u*(y) - u*(x)| ≤ C r^{1-n/p}‖Du‖_{L^p(B(x,2r))}`（`\eqref{eq:ch05-Morrey局部估计}`），

并且同一个 `u*` 还满足「右端换成 `B(x,r)`」的版本
（`\eqref{eq:ch05-Morrey局部估计-球内}`，笔记 L688–692 的「特别地」）。

证明按笔记：一般半径的估计由 `s06e_morrey_ball_finite` / `s06e_morrey_ball_top`
给出；`B(x,2r)` 版本由把半径换成 `2r` 得到（`(2r)^{1-n/p} ≤ 2r^{1-n/p}`，
因 `1-n/p ≤ 1`）；`B(x,r)` 版本用 `eqOn_open_of_ae_eq` 把同一代表元上的估计换过去。 -/
theorem s06e_morrey_local [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hnp : (n : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r),
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (hu : extMemWkpOnLoc p 1 (Metric.ball x (2 * r)) u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict (Metric.ball x (2 * r))] u ∧
        ContinuousOn u' (Metric.ball x (2 * r)) ∧
        (∀ y ∈ Metric.ball x r,
          |u' y - u' x| ≤ C * r ^ (1 - (n : ℝ) / p.toReal) *
            (weakGradENormLoc p (Metric.ball x (2 * r)) u hu).toReal) ∧
        (∀ y ∈ Metric.ball x r,
          |u' y - u' x| ≤ C * r ^ (1 - (n : ℝ) / p.toReal) *
            (weakGradENormLoc p (Metric.ball x r) u
              (hu.mono le_rfl (Metric.ball_subset_ball (by linarith)))).toReal) := by
  classical
  -- ── 第一步：一般半径版本（常数只依赖 `n`、`p`）
  have hC0 : ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
        ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
          (hu : extMemWkpOnLoc p 1 (Metric.ball x r) u),
        ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
          u' =ᵐ[volume.restrict (Metric.ball x r)] u ∧
          ContinuousOn u' (Metric.ball x r) ∧
          ∀ y ∈ Metric.ball x r,
            |u' y - u' x| ≤ C₀ * r ^ (1 - (n : ℝ) / p.toReal) *
              (weakGradENormLoc p (Metric.ball x r) u hu).toReal := by
    by_cases hpt : p = ⊤
    · subst hpt
      obtain ⟨C, hC, h⟩ := s06e_morrey_ball_top (n := n)
      refine ⟨C, hC, ?_⟩
      intro x r hr u hu
      simpa using h x r hr u hu
    · obtain ⟨q, rfl⟩ : ∃ q : ℝ, p = ENNReal.ofReal q :=
        ⟨p.toReal, (ENNReal.ofReal_toReal hpt).symm⟩
      have hq0 : (0 : ℝ) ≤ q := by
        by_contra h
        have h' : q < 0 := not_le.mp h
        rw [ENNReal.ofReal_eq_zero.mpr h'.le] at hp1
        exact absurd hp1 (not_le.mpr zero_lt_one)
      have hle : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0
      have hq : (n : ℝ) < q := by
        have h1 : ((n : ℝ≥0∞)).toReal < (ENNReal.ofReal q).toReal := by
          rw [ENNReal.toReal_lt_toReal (by simp) ENNReal.ofReal_ne_top]
          exact hnp
        simpa [hle] using h1
      obtain ⟨C, hC, h⟩ := s06e_morrey_ball_finite (n := n) hq
      refine ⟨C, hC, ?_⟩
      intro x r hr u hu
      simpa [hle] using h x r hr u hu
  obtain ⟨C₀, hC0pos, hC0⟩ := hC0
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro x r hr u hu
  have hr2 : 0 < 2 * r := by linarith
  obtain ⟨u', hu'ae, hu'cont, hu'est⟩ := hC0 x (2 * r) hr2 u hu
  -- 指数不等式 `(2r)^γ ≤ 2 r^γ`
  have hγ1 : 1 - (n : ℝ) / p.toReal ≤ 1 := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) / p.toReal :=
      div_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg
    linarith
  have h2r : (2 * r) ^ (1 - (n : ℝ) / p.toReal)
      ≤ 2 * r ^ (1 - (n : ℝ) / p.toReal) := by
    rw [Real.mul_rpow (by norm_num) hr.le]
    have h2 : (2 : ℝ) ^ (1 - (n : ℝ) / p.toReal) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hγ1
      rwa [Real.rpow_one] at h
    nlinarith [Real.rpow_nonneg hr.le (1 - (n : ℝ) / p.toReal), h2]
  refine ⟨u', hu'ae, hu'cont, ?_, ?_⟩
  · -- `B(x,2r)` 版本
    intro y hy
    have hy2 : y ∈ Metric.ball x (2 * r) := Metric.ball_subset_ball (by linarith) hy
    have h1 := hu'est y hy2
    have hG : (0 : ℝ) ≤ (weakGradENormLoc p (Metric.ball x (2 * r)) u hu).toReal :=
      ENNReal.toReal_nonneg
    calc |u' y - u' x| ≤ C₀ * (2 * r) ^ (1 - (n : ℝ) / p.toReal) *
          (weakGradENormLoc p (Metric.ball x (2 * r)) u hu).toReal := h1
      _ ≤ C₀ * (2 * r ^ (1 - (n : ℝ) / p.toReal)) *
          (weakGradENormLoc p (Metric.ball x (2 * r)) u hu).toReal := by
          apply mul_le_mul_of_nonneg_right _ hG
          exact mul_le_mul_of_nonneg_left h2r hC0pos.le
      _ = 2 * C₀ * r ^ (1 - (n : ℝ) / p.toReal) *
          (weakGradENormLoc p (Metric.ball x (2 * r)) u hu).toReal := by ring
  · -- `B(x,r)` 版本（同一个代表元）
    have hrle : r ≤ 2 * r := by linarith
    have hmono : extMemWkpOnLoc p 1 (Metric.ball x r) u :=
      hu.mono le_rfl (Metric.ball_subset_ball hrle)
    obtain ⟨u2, hu2ae, hu2cont, hu2est⟩ := hC0 x r hr u hmono
    have hae2 : u2 =ᵐ[volume.restrict (Metric.ball x r)] u' := by
      have h2 : u' =ᵐ[volume.restrict (Metric.ball x r)] u :=
        ae_mono (Measure.restrict_mono (Metric.ball_subset_ball hrle) le_rfl) hu'ae
      exact hu2ae.trans h2.symm
    have heq : Set.EqOn u2 u' (Metric.ball x r) :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq hae2 Metric.isOpen_ball hu2cont
        (hu'cont.mono (Metric.ball_subset_ball hrle))
    intro y hy
    have hxmem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
    rw [← heq hy, ← heq hxmem]
    have h2 := hu2est y hy
    have hG : (0 : ℝ) ≤ (weakGradENormLoc p (Metric.ball x r) u hmono).toReal :=
      ENNReal.toReal_nonneg
    calc |u2 y - u2 x| ≤ C₀ * r ^ (1 - (n : ℝ) / p.toReal) *
          (weakGradENormLoc p (Metric.ball x r) u hmono).toReal := h2
      _ ≤ 2 * C₀ * r ^ (1 - (n : ℝ) / p.toReal) *
          (weakGradENormLoc p (Metric.ball x r) u hmono).toReal := by
          apply mul_le_mul_of_nonneg_right _ hG
          nlinarith [hC0pos, Real.rpow_nonneg hr.le (1 - (n : ℝ) / p.toReal)]
/-! ## 2. `theorem:ch05-Winfty光滑性`：载体对接

笔记 L1260–1295。`Inequalities/SobolevInequality.lean` 里已证过这条定理的两个包含方向，
但载体是全空间弱导数 `MemSobolevInftyOn`（外加 `HasExtension`）。这里把载体换成笔记的
`extMemWkpOnLoc`，用 `Ch05/S00_Carrier.lean` 的桥与 `S06c` 的定量估计。

**关于 `C^∞(Ū) ⊆ W^{∞,p}(U)` 一侧**：`SobolevInequality.lean:3727` 记录的
「原陈述为假」针对的是**全空间**载体 `MemWkpOn` —— 那里 `HasWeakDeriv` 的检验函数
取遍 `C_c^∞(ℝⁿ)`，`v` 在 `U` 之外的值会影响弱导数（反例：`U=(0,1)`、`v=0` 于 `U`、
`v x = (x-2)⁻²` 于 `U` 外）。笔记的载体 `extMemWkpOnLoc` 只用**支撑含于 `U`** 的
检验函数，该反例不适用：下面证明 `MemCinftyClosure U v → extMemSobolevInftyOnLoc p U v`
**不需要**额外的 `hvw` 假设。 -/

/-- **`C^∞(Ū)` 的各阶迭代导数是局部弱导数**：`v ∈ C^k(Ū)`、`|is| ≤ k` 时
`D^{is}v` 是 `v` 在 `U` 上的 `is` 阶局部弱导数。

逐次用 `ext_hasWeakDerivOn_iterDeriv_of_contDiffOn`（`C^k` 函数的经典导数是局部弱导数）。 -/
theorem s06e_extHasWeakDerivMultiOn_iterDeriv {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiffOn ℝ (k : ℕ∞) v U) :
    ∀ is : MultiIndex n, is.length ≤ k → extHasWeakDerivMultiOn v is (iterDeriv v is) U := by
  intro is
  induction is with
  | nil => intro _; rfl
  | cons i is ih =>
      intro hlen
      have hlen' : is.length ≤ k := by
        simp only [List.length_cons] at hlen
        omega
      have hγ : is.length + 1 ≤ k := by
        simp only [List.length_cons] at hlen
        exact hlen
      exact ⟨iterDeriv v is, ih hlen',
        ext_hasWeakDerivOn_iterDeriv_of_contDiffOn hUo hv hγ i⟩

set_option maxHeartbeats 1000000 in
/-- **`C^∞(Ū) ⊆ W^{∞,p}(U)`**（`theorem:ch05-Winfty光滑性` (2) 的反向包含，笔记载体）。

设 `U` 有界开（有限测度）、`v ∈ C^∞(Ū)`。则 `v ∈ W^{∞,p}(U)`：对每个 `|is| ≤ k`，
取局部弱导数 `D^{is}v`（`s06e_extHasWeakDerivMultiOn_iterDeriv`）；它一致连续故在
`U` 上有界，再配上 `|U| < ∞` 得 `L^p(U)` 归属。 -/
theorem s06e_memSobolevInftyOnLoc_of_memCinftyClosure {p : ℝ≥0∞} (_hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemCinftyClosure U v) :
    extMemSobolevInftyOnLoc p U v := by
  haveI : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt (lt_of_le_of_lt (measure_mono (subset_closure))
      hUb.isCompact_closure.measure_lt_top))
  intro k is his
  have hwk : extHasWeakDerivMultiOn v is (iterDeriv v is) U :=
    s06e_extHasWeakDerivMultiOn_iterDeriv hUo ((hv k).1) is his
  have huc : ContinuousOn (iterDeriv v is) U := ((hv k).2 is his).continuousOn
  obtain ⟨C, hC⟩ := exists_bound_of_uniformContinuousOnBdd hUb ((hv k).2 is his)
  exact ⟨iterDeriv v is, hwk, MemLp.of_bound (huc.aestronglyMeasurable hUo.measurableSet) C
    (by
      filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
      rw [Real.norm_eq_abs]
      exact hC x hx)⟩

set_option maxHeartbeats 4000000 in
/-- **`W^{∞,p}(U) ⊆ C^∞(Ū)`**（`theorem:ch05-Winfty光滑性` (2) 的正向，笔记载体）。

设 `U` 有界开、`∂U` 为 `C^∞`、`1 ≤ p ≤ ∞`、`u ∈ W^{∞,p}(U)`（笔记载体）。
则存在 `u` 的等价形 `u* ∈ C^∞(Ū)`。

逐阶用一般 Sobolev 不等式（`s06c_general_sobolev_gt_ni` / `_gt_int` / `_gt_top`
），再用
`si_memCinftyClosure_of_forall_memCkClosure` 把各阶代表元粘成同一个 `C^∞(Ū)` 代表元
（各阶代表元都连续且在 `U` 上 a.e. 相等，故在开集 `U` 上处处相等）。

分支覆盖（`p` 有限时把 `p` 写成 `ofReal q`）：
`p = ∞`（`s06c_general_sobolev_gt_top`）、`n/q` 非整数（`_gt_ni`）、
`n/q` 为整数且 `2 ≤ n`（`_gt_int`）、**`n = 1 ∧ p = 1`
（`s06l_exists_memCkClosure_one_dim`，取 `k = m + 2`）**。
最后这一支原先由 `hnp : 2 ≤ n ∨ p ≠ 1` 排除，现不再需要该假设。 -/
theorem s06e_exists_memCinftyClosure [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hCk : ∀ k : ℕ, IsCkBoundary U k)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemSobolevInftyOnLoc p U u) :
    ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
      u' =ᵐ[volume.restrict U] u ∧ MemCinftyClosure U u' := by
  classical
  have hstep : ∀ m : ℕ, ∃ v, v =ᵐ[volume.restrict U] u ∧ MemCkClosure m U v := by
    intro m
    by_cases hpt : p = ⊤
    · -- `p = ∞`：用 `p = ∞` 的一般 Sobolev 不等式（`C^{k-1,γ}`）
      subst hpt
      obtain ⟨C, hC, hmain⟩ := s06c_general_sobolev_gt_top (n := n) hUo hUb
        (k := m + 1) (Nat.le_add_left 1 m) (hCk (m + 1)) (γ := 1 / 2)
        (by norm_num) (by norm_num)
      obtain ⟨u', hu'ae, hmem, -, -⟩ := hmain u (hu (m + 1))
      exact ⟨u', hu'ae, by simpa using hmem.1⟩
    · -- `p` 有限：写成 `ofReal q`
      obtain ⟨q, rfl⟩ : ∃ q : ℝ, p = ENNReal.ofReal q :=
        ⟨p.toReal, (ENNReal.ofReal_toReal hpt).symm⟩
      have hq1 : (1 : ℝ) ≤ q := ENNReal.one_le_ofReal.mp hp1
      have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
      by_cases hni : sobolevIneq.IsNonInteger n q
      · -- `n/q` 非整数
        have hk1 : 1 ≤ m + 1 + Nat.floor ((n : ℝ) / q) := by omega
        have hJ1 : (n : ℝ) / q < (Nat.floor ((n : ℝ) / q) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hkp : (n : ℝ) < ((m + 1 + Nat.floor ((n : ℝ) / q) : ℕ) : ℝ) * q := by
          have h2 : ((Nat.floor ((n : ℝ) / q) : ℝ) + 1)
              ≤ ((m + 1 + Nat.floor ((n : ℝ) / q) : ℕ) : ℝ) := by
            exact_mod_cast (by omega :
              Nat.floor ((n : ℝ) / q) + 1 ≤ m + 1 + Nat.floor ((n : ℝ) / q))
          have h3 : (n : ℝ) / q < ((m + 1 + Nat.floor ((n : ℝ) / q) : ℕ) : ℝ) :=
            lt_of_lt_of_le hJ1 h2
          rw [div_lt_iff₀ hq0] at h3
          linarith
        have hreg : sobolevIneq.regularityOrder n
            (m + 1 + Nat.floor ((n : ℝ) / q)) q = m := by
          rw [sobolevIneq.regularityOrder]
          omega
        obtain ⟨C, hC, hmain⟩ :=
          s06c_general_sobolev_gt_ni (n := n) hUo hUb hk1 (hCk _) hq1 hkp hni
        obtain ⟨u', hu'ae, hmem, -, -⟩ := hmain u (hu _)
        have hmc : MemCkClosure m U u' := by
          have h := hmem.1
          rwa [hreg] at h
        exact ⟨u', hu'ae, hmc⟩
      · -- `n/q` 为整数
        have hint : (n : ℝ) / q = (Nat.floor ((n : ℝ) / q) : ℝ) := by
          have h := not_lt.mp hni
          rw [sobolevIneq.IsNonInteger] at hni
          exact le_antisymm h (Nat.floor_le (by positivity))
        by_cases hn2 : 2 ≤ n
        · have hk1 : 1 ≤ m + 1 + Nat.floor ((n : ℝ) / q) := by omega
          have hkp : (n : ℝ) < ((m + 1 + Nat.floor ((n : ℝ) / q) : ℕ) : ℝ) * q := by
            have h3 : (n : ℝ) / q < ((m + 1 + Nat.floor ((n : ℝ) / q) : ℕ) : ℝ) := by
              calc (n : ℝ) / q = (Nat.floor ((n : ℝ) / q) : ℝ) := hint
                _ < ((m + 1 + Nat.floor ((n : ℝ) / q) : ℕ) : ℝ) := by
                    exact_mod_cast (by omega :
                      Nat.floor ((n : ℝ) / q) < m + 1 + Nat.floor ((n : ℝ) / q))
            rw [div_lt_iff₀ hq0] at h3
            linarith
          have hreg : sobolevIneq.regularityOrder n
              (m + 1 + Nat.floor ((n : ℝ) / q)) q = m := by
            rw [sobolevIneq.regularityOrder]
            omega
          obtain ⟨C, hC, hmain⟩ :=
            s06c_general_sobolev_gt_int (n := n) hUo hUb hk1 (hCk _) hq1 hn2 hkp hint
              (γ := 1 / 2) (by norm_num) (by norm_num)
          obtain ⟨u', hu'ae, hmem, -, -⟩ := hmain u (hu _)
          have hmc : MemCkClosure m U u' := by
            have h := hmem.1
            rwa [hreg] at h
          exact ⟨u', hu'ae, hmc⟩
        · -- `n = 1`、`q = 1`：一维端点（`S06l_Winfty1d.lean` 的
          -- `s06l_exists_memCkClosure_one_dim`，取 `k = m + 2`）
          have hn1 : n = 1 := by
            have hnpos : 0 < n := NeZero.pos n
            omega
          subst hn1
          have hqeq : q = 1 := by
            have h1 : (0 : ℝ) < 1 / q := by positivity
            have hle1 : (1 : ℝ) / q ≤ 1 := by rw [div_le_one hq0]; exact hq1
            have hni' : ¬ ((Nat.floor ((1 : ℝ) / q) : ℝ) < (1 : ℝ) / q) := hni
            have hx : (1 : ℝ) / q = (Nat.floor ((1 : ℝ) / q) : ℝ) :=
              le_antisymm (not_lt.mp hni') (Nat.floor_le h1.le)
            have hpos : 0 < Nat.floor ((1 : ℝ) / q) := by
              have h2 : (0 : ℝ) < (Nat.floor ((1 : ℝ) / q) : ℝ) := by rw [← hx]; exact h1
              exact_mod_cast h2
            have hle : Nat.floor ((1 : ℝ) / q) ≤ 1 := by
              have h2 : (Nat.floor ((1 : ℝ) / q) : ℝ) ≤ 1 := by rw [← hx]; exact hle1
              exact_mod_cast h2
            have hfl : Nat.floor ((1 : ℝ) / q) = 1 := by omega
            have hone : (1 : ℝ) / q = 1 := by rw [hx, hfl]; norm_num
            rw [div_eq_one_iff_eq hq0.ne'] at hone
            exact hone.symm
          subst hqeq
          exact s06l_exists_memCkClosure_one_dim hUo hUb (hCk (m + 2)) (hu (m + 2))
  exact si_memCinftyClosure_of_forall_memCkClosure hUo hstep

/-- **`theorem:ch05-Winfty光滑性` (1)(2)**（笔记载体）：设 `U` 有界开、`∂U` 为 `C^∞`、
`1 ≤ p ≤ ∞`。则作为集合 `W^{∞,p}(U) = C^∞(Ū)`：

* 每个 `W^{∞,p}(U)` 的等价类都有 `C^∞(Ū)` 的代表；
* 反之 `C^∞(Ū) ⊆ W^{∞,p}(U)`。

两个方向分别由 `s06e_exists_memCinftyClosure` 与
`s06e_memSobolevInftyOnLoc_of_memCinftyClosure` 给出。

**端点 `n = 1 ∧ p = 1`**：笔记 (1) 的证明（L1436–1449）取 `k ≥ m + 2` 后仍有 `k > n/p`，
故一般 Sobolev 不等式 (ii) 的引用在端点合法。Lean 侧原先因
`s06c_general_sobolev_gt_int` 带 `2 ≤ n` 而只能加 `hnp : 2 ≤ n ∨ p ≠ 1` 排除该端点；
现由 `s06l_exists_memCkClosure_one_dim`（`S06l_Winfty1d.lean`）补上，`hnp` 已删除。 -/
theorem s06e_winfty [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hCk : ∀ k : ℕ, IsCkBoundary U k) :
    (∀ u : EuclideanSpace ℝ (Fin n) → ℝ, extMemSobolevInftyOnLoc p U u →
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict U] u ∧ MemCinftyClosure U u') ∧
    (∀ v : EuclideanSpace ℝ (Fin n) → ℝ, MemCinftyClosure U v →
      extMemSobolevInftyOnLoc p U v) :=
  ⟨fun u hu => s06e_exists_memCinftyClosure hp1 hUo hUb hCk hu,
    fun v hv => s06e_memSobolevInftyOnLoc_of_memCinftyClosure hp1 hUo hUb hv⟩

end LeanProject.PDE
