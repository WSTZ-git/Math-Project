import MathNote.PDE.AdditionalTopics.AdditionalTopics
import MathNote.PDE.WeakDeriv.LipschitzOnRep
import MathNote.PDE.Ch05.S02i_ProductLeibniz
import MathNote.PDE.Ch05.S05j_Sup
import MathNote.PDE.Ch05.S00_Carrier

/-!
# §5.6 几乎处处可微性（`theorem:ch05-a.e.可微`）：与笔记逐字对应的陈述

对应 LaTeX：`contents/Chapter-05/section-06.tex` 第 919–972 行
（`definition:ch05-可微` 921–931、`theorem:ch05-a.e.可微` 933–935、证明 939–972）。

## 本文件的内容（自下而上）

1. `ae_differentiable_grad`：有限 `p > n`、**全空间**载体 `MemWkpOn (ofReal p) 1 univ`
   的加强版结论——存在连续代表元 `v`、a.e. 可微，且**逐坐标** `∂ᵢv = Gᵢ` a.e.，
   其中 `G` 是 `u` 的弱梯度。这是 `AdditionalTopics.ae_differentiable`
   （`Ch05/AdditionalTopics/AdditionalTopics.lean:2553`）的加强；旧声明的**陈述不改动**，
   以免连锁改动下游。
2. `exists_continuousOn_rep_of_cover`：可数开覆盖上连续代表元的拼接
   （笔记 Step 0 的「不同球上的代表元在其公共部分上处处相等」）。
3. `memWkp_of_exponent_le_of_bounded`：有界集上 `W^{1,q} ⊆ W^{1,p}`（`p ≤ q`），
   即笔记 Step 3 的 `W^{1,∞}_{loc} ⊆ W^{1,q}_{loc}`。
4. `chart_aeDiff_of_finite`：单个球上的连续代表元 + a.e. 可微 + 梯度 = 弱梯度
   （笔记 Step 1–2 的全部解析内容：`si_morrey_global` + Morrey 局部估计
   + `L^q` 的 Lebesgue 点定理）。
5. `exists_weakGrad_of_local`：由局部假设 `W^{1,p}_{loc}(U)` 拼出 `u` 的弱梯度整体代表。
6. `ae_differentiable_loc`：**`theorem:ch05-a.e.可微` 的逐字对应陈述**（一般开集
   `U`、`n < p ≤ ∞`、连续等价形、a.e. 可微、梯度 a.e. = 弱梯度）。

结论中不含任何 `sorry`、`admit` 或自定义公理（见文件末尾的核验记录）。 -/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、有限 `p > n`、全空间版：连续代表元 + a.e. 可微 + 梯度 = 弱梯度 -/

/-- **加强版 `ae_differentiable`（全空间、有限 `p > n`）**。

与 `AdditionalTopics.ae_differentiable` 相同的分析输入（`sobolevIneq.si_morrey_global`
给连续代表元、`sobolevIneq.morrey_local` + `bmoAe_ae_tendsto_lintegral_abs_sub_pow`
给 a.e. 可微），但**结论里多出两件事**：

* 代表元 `v` 的**连续性**写在结论里（旧版只在证明内部出现）；
* a.e. 处 `fderiv v` 的逐坐标分量恰等于取定的弱梯度 `Gᵢ`（旧版只给可微性，
  而 `L := ∑ᵢ Gᵢ(x) • eᵢ` 只在证明内部出现）。

这两件事正是笔记 `theorem:ch05-a.e.可微`（`section-06.tex:933–935`）
「其梯度在几乎处处的意义下等于 `u` 的弱梯度」所需的内容。 -/
theorem ae_differentiable_grad [NeZero n] {p : ℝ} (hpn : (n : ℝ) < p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn (ENNReal.ofReal p) 1 Set.univ u) :
    ∃ (G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i, HasWeakDeriv u (G i) i) ∧
        (∀ i, MemLp (G i) (ENNReal.ofReal p) volume) ∧
        Continuous v ∧ v =ᵐ[volume] u ∧
        ∀ᵐ x ∂volume, DifferentiableAtReal v x ∧
          ∀ i, fderiv ℝ v x (EuclideanSpace.single i 1) = G i x := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp1 : 1 ≤ p := le_trans hn1 hpn.le
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  -- ① p > n 时的连续代表元
  obtain ⟨C, hC, hmor⟩ := si_morrey_global (n := n) (q := p) hn hpn
  obtain ⟨v, hvu, hvcont, hvsup, hvhol⟩ := hmor u hu
  -- ② u、v 的 L^p 及弱导数代表 G
  have hu_memLp : MemLp u (ENNReal.ofReal p) volume := by
    obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
    rw [show g = u from hg, Measure.restrict_univ] at hgm
    exact hgm
  have hv_memLp : MemLp v (ENNReal.ofReal p) volume := MemLp.ae_eq hvu.symm hu_memLp
  set G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i => Classical.choose (hu [i] (by simp)) with hGdef
  have hGspec : ∀ i : Fin n, HasWeakDerivMulti u [i] (G i) := fun i =>
    (Classical.choose_spec (hu [i] (by simp))).1
  have hGmem : ∀ i : Fin n, MemLp (G i) (ENNReal.ofReal p) volume := fun i => by
    have h : MemLp (G i) (ENNReal.ofReal p) (volume.restrict Set.univ) :=
      (Classical.choose_spec (hu [i] (by simp))).2
    rwa [Measure.restrict_univ] at h
  have hGu : ∀ i : Fin n, HasWeakDeriv u (G i) i := by
    intro i
    obtain ⟨h, hh, hw⟩ := hGspec i
    rw [show h = u from hh] at hw
    exact hw
  have hGv : ∀ i : Fin n, HasWeakDeriv v (G i) i := fun i =>
    (hGu i).congr hvu.symm (Filter.EventuallyEq.refl _ _)
  -- 装配：结论中的 G 就是上面取定的弱梯度代表
  refine ⟨G, v, hGu, hGmem, hvcont, hvu, ?_⟩
  -- ③ a.e. 的 Lebesgue 点
  have hgood : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ∀ i : Fin n,
      Tendsto (fun r : ℝ =>
          (∫⁻ y in Metric.closedBall x r, ENNReal.ofReal (|G i y - G i x| ^ p)) /
            volume (Metric.closedBall x r))
        (𝓝[>] 0) (𝓝 0) := by
    rw [Filter.eventually_all]
    intro i
    exact bmoAe_ae_tendsto_lintegral_abs_sub_pow hp1 (hGmem i)
  filter_upwards [hgood] with x hLP
  set γ : ℝ := sobolevIneq.morreyExponent n p with hγdef
  have hγpos : 0 < γ := sobolevIneq.morreyExponent_pos hn0 hpn
  -- ④ 线性泛函 L 与仿射函数 w = v - L_x
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i : Fin n, G i x • dualBasis n i with hLdef
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun y => v y - v x - L (y - x) with hwdef
  have hwcont : Continuous w := by
    rw [hwdef]
    exact (hvcont.sub continuous_const).sub
      (L.continuous.comp (continuous_id.sub continuous_const))
  have hwx : w x = 0 := by
    simp [hwdef]
  have hLx : ∀ i : Fin n, L (EuclideanSpace.single i 1) = G i x := by
    intro i
    rw [hLdef, sum_dualBasis_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  -- ⑤ 仿射部分的弱导数
  have hlin : ∀ i : Fin n, HasWeakDeriv (fun y : EuclideanSpace ℝ (Fin n) => L y)
      (fun _ => L (EuclideanSpace.single i 1)) i := by
    intro i
    have h1 := hasWeakDeriv_of_contDiff (L.contDiff) i
    have h2 : (fun y : EuclideanSpace ℝ (Fin n) => (fderiv ℝ (fun y => L y) y)
        (EuclideanSpace.single i 1)) = fun _ => L (EuclideanSpace.single i 1) := by
      funext y
      rw [(ContinuousLinearMap.hasFDerivAt L).fderiv]
    simpa only [h2] using h1
  have hphi : ∀ i : Fin n, HasWeakDeriv (fun y : EuclideanSpace ℝ (Fin n) => L (y - x))
      (fun _ => G i x) i := by
    intro i
    have h1 : HasWeakDeriv ((fun y : EuclideanSpace ℝ (Fin n) => L y) - fun _ => L x)
        ((fun _ => L (EuclideanSpace.single i 1)) - 0) i :=
      (hlin i).sub (hasWeakDeriv_const (L x) i)
    have h2 : ((fun y : EuclideanSpace ℝ (Fin n) => L y) - fun _ => L x)
        = fun y => L (y - x) := by
      funext y
      simp
    have h3 : ((fun _ : EuclideanSpace ℝ (Fin n) => L (EuclideanSpace.single i 1)) - 0)
        = fun _ => G i x := by
      funext y
      simp [hLx i]
    rw [h2, h3] at h1
    exact h1
  have hGw : ∀ i : Fin n, HasWeakDeriv w (fun y => G i y - G i x) i := by
    intro i
    have h1 : HasWeakDeriv (fun y : EuclideanSpace ℝ (Fin n) => v y - v x) (G i) i := by
      have h0 := (hGv i).sub (hasWeakDeriv_const (v x) i)
      exact h0.congr (Filter.Eventually.of_forall fun y => by simp)
        (Filter.Eventually.of_forall fun y => by simp)
    have h2 : HasWeakDeriv (fun y : EuclideanSpace ℝ (Fin n) => v y - v x - L (y - x))
        (fun y => G i y - G i x) i := by
      have h0 := h1.sub (hphi i)
      exact h0.congr (Filter.Eventually.of_forall fun y => by simp)
        (Filter.Eventually.of_forall fun y => by simp)
    simpa only [hwdef] using h2
  -- ⑥ w 在球上的 W^{1,p} 与梯度半范数的对齐
  have hmem_ball : ∀ r : ℝ, 0 < r → MemLp (fun y : EuclideanSpace ℝ (Fin n) => L (y - x))
      (ENNReal.ofReal p) (volume.restrict (Metric.ball x (2 * r))) := by
    intro r hr
    haveI hfin : IsFiniteMeasure (volume.restrict (Metric.ball x (2 * r))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine MemLp.of_bound (by fun_prop) (‖L‖ * (2 * r)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_eq_abs]
    calc |L (y - x)| ≤ ‖L‖ * ‖y - x‖ := L.le_opNorm (y - x)
      _ ≤ ‖L‖ * (2 * r) := by
          gcongr
          have hd : ‖y - x‖ = dist y x := by rw [dist_eq_norm]
          rw [hd]
          exact le_of_lt hy
  have hwmem : ∀ r : ℝ, 0 < r → MemWkpOn (ENNReal.ofReal p) 1 (Metric.ball x (2 * r)) w := by
    intro r hr is his
    haveI hfin : IsFiniteMeasure (volume.restrict (Metric.ball x (2 * r))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    rcases is with _ | ⟨i, is'⟩
    · refine ⟨w, rfl, ?_⟩
      have hv1 : MemLp v (ENNReal.ofReal p) (volume.restrict (Metric.ball x (2 * r))) :=
        MemLp.restrict _ hv_memLp
      have h2 : MemLp (fun y : EuclideanSpace ℝ (Fin n) => v y - v x - L (y - x))
          (ENNReal.ofReal p) (volume.restrict (Metric.ball x (2 * r))) :=
        (hv1.sub (memLp_const (v x))).sub (hmem_ball r hr)
      simpa only [hwdef] using h2
    rcases is' with _ | ⟨j, is''⟩
    · refine ⟨fun y => G i y - G i x, ⟨w, rfl, hGw i⟩, ?_⟩
      exact (MemLp.mono_measure Measure.restrict_le_self (hGmem i)).sub
        (memLp_const (G i x))
    · simp at his
  have hwbdd : ∀ (r : ℝ) (hr : 0 < r),
      sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * r)) w (hwmem r hr) ≤
        ∑ i : Fin n, eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x (2 * r))) := by
    intro r hr
    refine Finset.sum_le_sum fun i _ => ?_
    have hchoose : HasWeakDerivMulti w [i]
        (Classical.choose (hwmem r hr [i] (by simp))) :=
      (Classical.choose_spec (hwmem r hr [i] (by simp))).1
    have hch : HasWeakDeriv w (Classical.choose (hwmem r hr [i] (by simp))) i := by
      obtain ⟨h, hh, hw'⟩ := hchoose
      rw [show h = w from hh] at hw'
      exact hw'
    exact le_of_eq (eLpNorm_congr_ae (ae_restrict_of_ae (hch.ae_eq (hGw i))))
  -- ⑦ Morrey 局部估计：梯度半范数有限
  obtain ⟨Cm, hCm, hmor⟩ := sobolevIneq.morrey_local (n := n) (p := p) hn hpn
  have hMtop : ∀ (r : ℝ) (hr : 0 < r),
      sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * r)) w (hwmem r hr) ≠ ⊤ := by
    intro r hr
    have hlt : (∑ i : Fin n, eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball x (2 * r)))) < ⊤ := by
      rw [ENNReal.sum_lt_top]
      intro i _
      haveI hfin : IsFiniteMeasure (volume.restrict (Metric.ball x (2 * r))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact ((MemLp.mono_measure Measure.restrict_le_self (hGmem i)).sub
        (memLp_const (G i x))).eLpNorm_lt_top
    exact ne_top_of_le_ne_top hlt.ne (hwbdd r hr)
  -- ⑧ 连续性把 Morrey 的 a.e. 估计提升为球内逐点估计
  have hpt : ∀ (r : ℝ) (hr : 0 < r), ∀ y ∈ Metric.ball x r,
      |w y| ≤ Cm * r ^ γ *
        (sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * r)) w (hwmem r hr)).toReal := by
    intro r hr
    set M := sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * r)) w (hwmem r hr)
    have hM : M ≠ ⊤ := hMtop r hr
    have h := hmor x r hr w (hwmem r hr) hwcont.continuousAt
    have hae : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), |w y| ≤ Cm * r ^ γ * M.toReal := by
      filter_upwards [h] with y hy
      rw [hwx, sub_zero] at hy
      rw [← hγdef] at hy
      have hB : 0 ≤ Cm * r ^ γ * M.toReal :=
        mul_nonneg (mul_nonneg hCm (Real.rpow_nonneg hr.le γ)) ENNReal.toReal_nonneg
      have h2 : ENNReal.ofReal (Cm * r ^ γ * M.toReal) = ENNReal.ofReal (Cm * r ^ γ) * M := by
        rw [ENNReal.ofReal_mul (mul_nonneg hCm (Real.rpow_nonneg hr.le γ)),
          ENNReal.ofReal_toReal hM]
      rw [← h2] at hy
      exact (ENNReal.ofReal_le_ofReal_iff hB).mp hy
    exact bmoAe_forall_le_of_ae (f := fun y => |w y|) hwcont.abs hae
  -- ⑨ 梯度 `L^p` 半范数除以 `s^{n/p}` 后趋于 0
  have hdecay : ∀ i : Fin n,
      Tendsto (fun s : ℝ => (eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x s))).toReal / s ^ ((n : ℝ) / p))
        (𝓝[>] 0) (𝓝 0) := by
    intro i
    set Q : ℝ → ℝ≥0∞ := fun s => (∫⁻ y in Metric.closedBall x s,
        ENNReal.ofReal (|G i y - G i x| ^ p)) / volume (Metric.closedBall x s) with hQdef
    have hQ : Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 0) := hLP i
    have hupper : Tendsto (fun s : ℝ => 2 ^ ((n:ℝ)/p) * (gns.ballConst n) ^ (1/p) *
        (Q s).toReal ^ (1 / p)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hQ1 : Tendsto (fun s : ℝ => (Q s).toReal) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have h := (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp hQ
        simpa [Function.comp_def] using h
      have hQ2 : Tendsto (fun s : ℝ => (Q s).toReal ^ (1 / p)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have h := (Real.continuousAt_rpow_const 0 (1 / p) (Or.inr (by positivity))).tendsto.comp
          hQ1
        rw [show (0:ℝ) ^ (1 / p) = 0 from Real.zero_rpow (by positivity)] at h
        simpa [Function.comp_def] using h
      have h := hQ2.const_mul (2 ^ ((n:ℝ)/p) * (gns.ballConst n) ^ (1/p))
      simpa using h
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Set.mem_Ioi] at hs
      exact div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hs.le _)
    · filter_upwards [self_mem_nhdsWithin,
        hQ.eventually (Iio_mem_nhds (by simp : (0:ℝ≥0∞) < ⊤))] with s hs hQs
      simp only [Set.mem_Ioi] at hs
      have hQtop : Q s ≠ ⊤ := hQs.ne
      have hsne : s ^ ((n:ℝ)/p) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      have hbp : 0 < s ^ n * gns.ballConst n :=
        mul_pos (pow_pos hs n) (gns.ballConst_pos n)
      have hB0 : volume (Metric.ball x s) ≠ 0 := (Metric.measure_ball_pos volume x hs).ne'
      have hBt : volume (Metric.ball x s) ≠ ⊤ := measure_ball_lt_top.ne
      have hBc0 : volume (Metric.closedBall x s) ≠ 0 :=
        (Metric.measure_closedBall_pos volume x hs).ne'
      have hBct : volume (Metric.closedBall x s) ≠ ⊤ := measure_closedBall_lt_top.ne
      have hBreal : (volume (Metric.ball x s)).toReal = s ^ n * gns.ballConst n := by
        rw [gns.volume_ball_eq hn hs.le, ENNReal.toReal_ofReal hbp.le]
      haveI hfin : IsFiniteMeasure (volume.restrict (Metric.ball x s)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hAESM : AEStronglyMeasurable (fun y => G i y - G i x)
          (volume.restrict (Metric.ball x s)) :=
        ((MemLp.mono_measure Measure.restrict_le_self (hGmem i)).sub
          (memLp_const (G i x))).aestronglyMeasurable
      have hE1 : eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x s))
          = (∫⁻ y in Metric.ball x s,
              ENNReal.ofReal (|G i y - G i x| ^ p)) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
          ENNReal.ofReal_ne_top hAESM]
        simp only [ENNReal.toReal_ofReal hp0.le]
        congr 1
        exact lintegral_congr fun y => by
          rw [Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      have hsplit : (∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p))
          = ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
              volume (Metric.ball x s)) * volume (Metric.ball x s) := by
        rw [ENNReal.div_eq_inv_mul, mul_comm (volume (Metric.ball x s))⁻¹ _, mul_assoc,
          ENNReal.inv_mul_cancel hB0 hBt, mul_one]
      have hAtoR : (∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)).toReal
          = ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
              volume (Metric.ball x s)).toReal * (s ^ n * gns.ballConst n) := by
        conv_lhs => rw [hsplit]
        rw [ENNReal.toReal_mul, hBreal]
      have hBroot : (s ^ n * gns.ballConst n) ^ (1 / p)
          = s ^ ((n:ℝ)/p) * gns.ballConst n ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) (gns.ballConst_pos n).le]
        congr 1
        rw [show s ^ n = s ^ (n:ℝ) from (Real.rpow_natCast s n).symm, ← Real.rpow_mul hs.le]
        ring
      have hEnorm : (eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
          (volume.restrict (Metric.ball x s))).toReal
          = ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
              volume (Metric.ball x s)).toReal ^ (1 / p) *
              (s ^ ((n:ℝ)/p) * gns.ballConst n ^ (1 / p)) := by
        rw [hE1, ← ENNReal.toReal_rpow, hAtoR,
          Real.mul_rpow ENNReal.toReal_nonneg hbp.le, hBroot]
      have hcmp : ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
            volume (Metric.ball x s)) ≤ ENNReal.ofReal (2 ^ n) * Q s := by
        have hAB : (∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) ≤
            (∫⁻ y in Metric.closedBall x s, ENNReal.ofReal (|G i y - G i x| ^ p)) :=
          lintegral_mono' (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl) le_rfl
        have hVc : volume (Metric.closedBall x s) ≤
            ENNReal.ofReal (2 ^ n) * volume (Metric.ball x s) := by
          have hsub : Metric.closedBall x s ⊆ Metric.ball x (2 * s) := by
            intro y hy
            rw [Metric.mem_closedBall] at hy
            rw [Metric.mem_ball]
            calc dist y x ≤ s := hy
              _ < 2 * s := by linarith
          have h2 : volume (Metric.closedBall x s) ≤ volume (Metric.ball x (2 * s)) :=
            measure_mono hsub
          rw [gns.volume_ball_eq hn (by positivity : (0:ℝ) ≤ 2 * s)] at h2
          calc volume (Metric.closedBall x s)
              ≤ ENNReal.ofReal ((2 * s) ^ n * gns.ballConst n) := h2
            _ = ENNReal.ofReal (2 ^ n * (s ^ n * gns.ballConst n)) := by
                rw [show (2 * s) ^ n * gns.ballConst n = 2 ^ n * (s ^ n * gns.ballConst n) by
                  rw [mul_pow]; ring]
            _ = ENNReal.ofReal (2 ^ n) * ENNReal.ofReal (s ^ n * gns.ballConst n) :=
                ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 ^ n)
            _ = ENNReal.ofReal (2 ^ n) * volume (Metric.ball x s) := by
                rw [gns.volume_ball_eq hn hs.le]
        have hsplitB : (∫⁻ y in Metric.closedBall x s, ENNReal.ofReal (|G i y - G i x| ^ p))
            = ((∫⁻ y in Metric.closedBall x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
                volume (Metric.closedBall x s)) * volume (Metric.closedBall x s) := by
          rw [ENNReal.div_eq_inv_mul, mul_comm (volume (Metric.closedBall x s))⁻¹ _, mul_assoc,
            ENNReal.inv_mul_cancel hBc0 hBct, mul_one]
        refine bmoAe_div_le_of_le_mul hB0 hBt ?_
        calc (∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p))
            ≤ (∫⁻ y in Metric.closedBall x s, ENNReal.ofReal (|G i y - G i x| ^ p)) := hAB
          _ = ((∫⁻ y in Metric.closedBall x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
                volume (Metric.closedBall x s)) * volume (Metric.closedBall x s) := hsplitB
          _ ≤ ((∫⁻ y in Metric.closedBall x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
                volume (Metric.closedBall x s)) *
                (ENNReal.ofReal (2 ^ n) * volume (Metric.ball x s)) := by gcongr
          _ = (ENNReal.ofReal (2 ^ n) * ((∫⁻ y in Metric.closedBall x s,
                ENNReal.ofReal (|G i y - G i x| ^ p)) / volume (Metric.closedBall x s))) *
                volume (Metric.ball x s) := by ring
      have htoReal : ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
            volume (Metric.ball x s)).toReal ≤ 2 ^ n * (Q s).toReal := by
        have hfin2 : ENNReal.ofReal (2 ^ n) * Q s ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQtop
        have h := ENNReal.toReal_mono hfin2 hcmp
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2 ^ n)] at h
      have hmain : ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
            volume (Metric.ball x s)).toReal ^ (1 / p)
          ≤ 2 ^ ((n:ℝ)/p) * (Q s).toReal ^ (1 / p) := by
        calc ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
              volume (Metric.ball x s)).toReal ^ (1 / p)
            ≤ (2 ^ n * (Q s).toReal) ^ (1 / p) :=
              Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (by positivity)
          _ = 2 ^ ((n:ℝ)/p) * (Q s).toReal ^ (1 / p) := by
              rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
              congr 1
              rw [show (2:ℝ) ^ n = 2 ^ (n:ℝ) from (Real.rpow_natCast 2 n).symm,
                ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
              ring
      rw [hEnorm, mul_div_assoc, mul_div_cancel_left₀ _ hsne]
      calc ((∫⁻ y in Metric.ball x s, ENNReal.ofReal (|G i y - G i x| ^ p)) /
            volume (Metric.ball x s)).toReal ^ (1 / p) * gns.ballConst n ^ (1 / p)
          ≤ (2 ^ ((n:ℝ)/p) * (Q s).toReal ^ (1 / p)) * gns.ballConst n ^ (1 / p) :=
            mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg (gns.ballConst_pos n).le _)
        _ = 2 ^ ((n:ℝ)/p) * gns.ballConst n ^ (1 / p) * (Q s).toReal ^ (1 / p) := by ring
  -- ⑩ 装配：`w = o(‖y - x‖)`
  set S : ℝ → ℝ := fun s => (∑ i : Fin n, (eLpNorm (fun y => G i y - G i x)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball x s))).toReal) / s ^ ((n : ℝ) / p)
    with hSdef
  have hS : Tendsto S (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => ∑ i : Fin n, (eLpNorm (fun y => G i y - G i x)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball x s))).toReal / s ^ ((n : ℝ) / p))
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have h := tendsto_finsetSum Finset.univ (fun i _ => hdecay i)
      simpa using h
    refine h1.congr' ?_
    filter_upwards with s
    rw [hSdef]
    exact (Finset.sum_div _ _ _).symm
  set η : ℝ → ℝ := fun ρ => Cm * (2 ^ ((n:ℝ)/p) * 2) * S (2 * (2 * ρ)) with hηdef
  have hS4 : Tendsto (fun ρ : ℝ => S (2 * (2 * ρ))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h2 : Tendsto (fun ρ : ℝ => 2 * (2 * ρ)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : Continuous (fun ρ : ℝ => 2 * (2 * ρ)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with ρ hρ
        simp only [Set.mem_Ioi] at hρ
        show (0:ℝ) < 2 * (2 * ρ)
        linarith
    exact hS.comp h2
  have heta : Tendsto η (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [hηdef]
    have h := hS4.const_mul (Cm * (2 ^ ((n:ℝ)/p) * 2))
    simpa using h
  -- 逐点：`|w y| ≤ η ρ · ρ`（`ρ > 0`，`y ∈ B(x,2ρ)`）
  have hbound : ∀ (ρ : ℝ), 0 < ρ → ∀ y ∈ Metric.ball x (2 * ρ), |w y| ≤ η ρ * ρ := by
    intro ρ hρ y hy
    have hr : 0 < 2 * ρ := by positivity
    have h1 := hpt (2 * ρ) hr y hy
    have hne : 2 * (2 * ρ) ≠ 0 := by positivity
    have hsumtop : (∑ i : Fin n, eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball x (2 * (2 * ρ))))) < ⊤ := by
      rw [ENNReal.sum_lt_top]
      intro i _
      haveI hfin : IsFiniteMeasure (volume.restrict (Metric.ball x (2 * (2 * ρ)))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact ((MemLp.mono_measure Measure.restrict_le_self (hGmem i)).sub
        (memLp_const (G i x))).eLpNorm_lt_top
    have hMle : (sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * (2 * ρ)))
          w (hwmem (2 * ρ) hr)).toReal ≤
        (2 * (2 * ρ)) ^ ((n:ℝ)/p) * S (2 * (2 * ρ)) := by
      have h2 : (sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * (2 * ρ)))
            w (hwmem (2 * ρ) hr)).toReal ≤
          (∑ i : Fin n, eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (2 * (2 * ρ))))).toReal :=
        ENNReal.toReal_mono hsumtop.ne (hwbdd (2 * ρ) hr)
      have h3 : (∑ i : Fin n, eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (2 * (2 * ρ))))).toReal =
          ∑ i : Fin n, (eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (2 * (2 * ρ))))).toReal := by
        exact ENNReal.toReal_sum (fun i _ => by
          haveI hfin : IsFiniteMeasure (volume.restrict (Metric.ball x (2 * (2 * ρ)))) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
          exact ((MemLp.mono_measure Measure.restrict_le_self (hGmem i)).sub
            (memLp_const (G i x))).eLpNorm_lt_top.ne)
      have h4 : (∑ i : Fin n, (eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (2 * (2 * ρ))))).toReal)
          = S (2 * (2 * ρ)) * (2 * (2 * ρ)) ^ ((n:ℝ)/p) := by
        rw [hSdef]
        field_simp
      calc (sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * (2 * ρ)))
            w (hwmem (2 * ρ) hr)).toReal
          ≤ (∑ i : Fin n, eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (2 * (2 * ρ))))).toReal := h2
        _ = (∑ i : Fin n, (eLpNorm (fun y => G i y - G i x) (ENNReal.ofReal p)
            (volume.restrict (Metric.ball x (2 * (2 * ρ))))).toReal) := h3
        _ = S (2 * (2 * ρ)) * (2 * (2 * ρ)) ^ ((n:ℝ)/p) := h4
        _ = (2 * (2 * ρ)) ^ ((n:ℝ)/p) * S (2 * (2 * ρ)) := by ring
    have hpow : (2 * ρ) ^ γ * (2 * (2 * ρ)) ^ ((n:ℝ)/p) = (2 ^ ((n:ℝ)/p) * 2) * ρ := by
      have hγval : γ = 1 - (n:ℝ)/p := by rw [hγdef, sobolevIneq.morreyExponent]
      have hA : (2 * ρ) ^ γ = 2 ^ γ * ρ ^ γ := Real.mul_rpow (by norm_num) hρ.le
      have hB : (2 * (2 * ρ)) ^ ((n:ℝ)/p) = 2 ^ (2 * ((n:ℝ)/p)) * ρ ^ ((n:ℝ)/p) := by
        rw [show (2 * (2 * ρ)) = (2:ℝ) ^ 2 * ρ by ring,
          Real.mul_rpow (by positivity) hρ.le]
        congr 1
        rw [show (2:ℝ) ^ 2 = (2:ℝ) ^ (2:ℝ) from (Real.rpow_natCast (2:ℝ) 2).symm,
          ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      have e1 : (2:ℝ) ^ (1 - (n:ℝ)/p) * (2:ℝ) ^ (2 * ((n:ℝ)/p)) =
          (2:ℝ) ^ (1 + (n:ℝ)/p) := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
        congr 1
        ring
      have e2 : ρ ^ (1 - (n:ℝ)/p) * ρ ^ ((n:ℝ)/p) = ρ := by
        rw [← Real.rpow_add hρ, show 1 - (n:ℝ)/p + (n:ℝ)/p = 1 by ring, Real.rpow_one]
      have e3 : (2:ℝ) ^ (1 + (n:ℝ)/p) = (2:ℝ) ^ ((n:ℝ)/p) * 2 := by
        rw [show 1 + (n:ℝ)/p = (n:ℝ)/p + 1 by ring,
          Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
      rw [hA, hB, hγval]
      calc (2:ℝ) ^ (1 - (n:ℝ)/p) * ρ ^ (1 - (n:ℝ)/p) *
              ((2:ℝ) ^ (2 * ((n:ℝ)/p)) * ρ ^ ((n:ℝ)/p))
          = ((2:ℝ) ^ (1 - (n:ℝ)/p) * (2:ℝ) ^ (2 * ((n:ℝ)/p))) *
              (ρ ^ (1 - (n:ℝ)/p) * ρ ^ ((n:ℝ)/p)) := by ring
        _ = (2:ℝ) ^ (1 + (n:ℝ)/p) * ρ := by rw [e1, e2]
        _ = ((2:ℝ) ^ ((n:ℝ)/p) * 2) * ρ := by rw [e3]
    calc |w y| ≤ Cm * (2 * ρ) ^ γ *
          (sobolevIneq.weakGradENorm (ENNReal.ofReal p) (Metric.ball x (2 * (2 * ρ)))
            w (hwmem (2 * ρ) hr)).toReal := h1
      _ ≤ Cm * (2 * ρ) ^ γ * ((2 * (2 * ρ)) ^ ((n:ℝ)/p) * S (2 * (2 * ρ))) := by gcongr
      _ = η ρ * ρ := by
          rw [hηdef]
          calc Cm * (2 * ρ) ^ γ * ((2 * (2 * ρ)) ^ ((n:ℝ)/p) * S (2 * (2 * ρ)))
              = Cm * ((2 * ρ) ^ γ * (2 * (2 * ρ)) ^ ((n:ℝ)/p)) * S (2 * (2 * ρ)) := by ring
            _ = Cm * ((2 ^ ((n:ℝ)/p) * 2) * ρ) * S (2 * (2 * ρ)) := by rw [hpow]
            _ = Cm * (2 ^ ((n:ℝ)/p) * 2) * S (2 * (2 * ρ)) * ρ := by ring
  have hfd : HasFDerivAt v L x := by
    refine (hasFDerivAt_iff_isLittleO_nhds_zero).mpr ?_
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hev : ∀ᶠ ρ in 𝓝[>] (0:ℝ), η ρ ≤ c := heta.eventually (Iic_mem_nhds hc)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hev
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδpos, fun y hy => ?_⟩
    have hyδ : ‖y‖ < δ := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · have hρ : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hη : η ‖y‖ ≤ c :=
        hδ (by rw [Metric.mem_ball, dist_zero_right]; simpa using hyδ) hρ
      have hmem : x + y ∈ Metric.ball x (2 * ‖y‖) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        linarith
      have h1 := hbound ‖y‖ hρ (x + y) hmem
      have hweq : w (x + y) = v (x + y) - v x - L y := by
        rw [hwdef]
        simp
      calc ‖v (x + y) - v x - L y‖ = |w (x + y)| := by rw [hweq, Real.norm_eq_abs]
        _ ≤ η ‖y‖ * ‖y‖ := h1
        _ ≤ c * ‖y‖ := by gcongr
  exact ⟨⟨L, hfd⟩, fun i => by rw [hfd.fderiv]; exact hLx i⟩

/-! ## 二、可数开覆盖上的连续代表元拼接

对应笔记 `section-06.tex` 第 941 行（`Step 0`）：「$u$ 在每个球 $B(x,2r)\subset\subset U$
上有连续等价形；不同球上的代表元在其公共部分上处处相等（两个连续函数在开集上几乎处处
相等则处处相等），故它们拼成 $U$ 上的一个连续等价形。」

Lean 侧与 `WeakDeriv/LipschitzOnRep.lean` 的 `ext_exists_locallyLipschitzOn_rep_of_cover`
同构（那里要求每个代表元 Lipschitz），差别只有两点：
* 这里的代表元只要求**连续**（有限 `p>n` 的 Morrey 代表元只给到 `C^{0,γ}`，不是 Lipschitz）；
* 因为代表元是**全局连续**的，拼接后的 `u⁎` 在每个覆盖球上**恰等于**该球的代表元，
  故 `u⁎` 在每个覆盖球内连续，从而在 `U` 上连续。 -/

/-- **可数开覆盖上的连续代表元拼接**：设 `U` 开，`{B i}` 是可数族开集，每项落在 `U` 内，
好指标（`P i`）的球覆盖 `U`；好指标上给出全局连续的 `v i`，且一切 `i` 上
`v i =ᵐ u` 于 `B i`。则存在**同一个** `u'`，在 `U` 上连续且 `u' =ᵐ u` 于 `U`。 -/
theorem exists_continuousOn_rep_of_cover
    {ι : Type*} [Countable ι] [Nonempty ι]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (B : ι → Set (EuclideanSpace ℝ (Fin n))) (P : ι → Prop)
    (hBo : ∀ i, IsOpen (B i)) (hBU : ∀ i, B i ⊆ U)
    (hcover : ∀ x ∈ U, ∃ i, P i ∧ x ∈ B i)
    (v : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hcont : ∀ i, P i → Continuous (v i))
    (hae : ∀ i, v i =ᵐ[volume.restrict (B i)] u) :
    ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u' U ∧ u' =ᵐ[volume.restrict U] u := by
  classical
  -- (1) 每点挑一个好指标
  let idx : EuclideanSpace ℝ (Fin n) → ι :=
    fun x => if h : ∃ i, P i ∧ x ∈ B i then Classical.choose h else Classical.ofNonempty
  have hidx : ∀ x (hx : x ∈ U), P (idx x) ∧ x ∈ B (idx x) := by
    intro x hx
    have h : ∃ i, P i ∧ x ∈ B i := hcover x hx
    have hval : idx x = Classical.choose h := dite_eq_left h
    rw [hval]
    exact Classical.choose_spec h
  -- (2) 定义整体代表元
  let u' : EuclideanSpace ℝ (Fin n) → ℝ := fun x => v (idx x) x
  -- (3) 重叠处的相容性：两个连续代表元在开集上同 a.e. 等于 `u`，故处处相等
  have hcompat : ∀ (i : ι), P i → ∀ y ∈ B i, v (idx y) y = v i y := by
    intro i hi y hy
    have hyU : y ∈ U := hBU i hy
    obtain ⟨hPy, hyB⟩ := hidx y hyU
    have h1 : v (idx y) =ᵐ[volume.restrict (B (idx y) ∩ B i)] u :=
      lipOn_ae_eq_restrict_mono Set.inter_subset_left (hae (idx y))
    have h2 : v i =ᵐ[volume.restrict (B (idx y) ∩ B i)] u :=
      lipOn_ae_eq_restrict_mono Set.inter_subset_right (hae i)
    have h3 : v (idx y) =ᵐ[volume.restrict (B (idx y) ∩ B i)] v i := h1.trans h2.symm
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq h3
      ((hBo (idx y)).inter (hBo i)) ((hcont (idx y) hPy).continuousOn)
      ((hcont i hi).continuousOn) ⟨hyB, hy⟩
  have hpatch : ∀ (i : ι), P i → ∀ y ∈ B i, u' y = v i y := fun i hi y hy => hcompat i hi y hy
  -- (4) `u'` 在每个覆盖球内连续，故在 `U` 上连续
  have hcontU : ContinuousOn u' U := by
    intro x hx
    obtain ⟨hPx, hxB⟩ := hidx x hx
    have heq : u' =ᶠ[𝓝 x] v (idx x) := by
      filter_upwards [(hBo (idx x)).mem_nhds hxB] with y hy
      exact hpatch (idx x) hPx y hy
    exact ((hcont (idx x) hPx).continuousAt.congr heq.symm).continuousWithinAt
  refine ⟨u', hcontU, ?_⟩
  -- (5) a.e. 相等：`{u' ≠ u} ∩ U ⊆ ⋃ i, {v i ≠ u} ∩ B i` 是可数多个零测集之并
  rw [lipOn_ae_eq_iff, MeasureTheory.ae_iff, Measure.restrict_apply' hUo.measurableSet]
  refine measure_mono_null (t := ⋃ i, ({a | v i a ≠ u a} ∩ B i)) ?_ ?_
  · intro z hz
    obtain ⟨hzne, hzU⟩ := hz
    obtain ⟨-, hzB⟩ := hidx z hzU
    have hvne : v (idx z) z ≠ u z := fun hcon => hzne hcon
    exact Set.mem_iUnion.mpr ⟨idx z, hvne, hzB⟩
  · rw [measure_iUnion_null_iff]
    intro i
    rw [← Measure.restrict_apply' (hBo i).measurableSet]
    exact MeasureTheory.ae_iff.mp (lipOn_ae_eq_iff.mp (hae i))


/-! ## 三、单个球上的代表元与 a.e. 可微性（有限 `q > n`）

对应笔记 `section-06.tex` 第 941 行（Step 0，有限 `p` 分支）与第 943–964 行（Step 1–2）。 -/

/-- **球上的连续代表元与 a.e. 可微性（`n < q < ∞`）**：设 `u ∈ W^{1,q}(B(c,2r))`，`q > n`。
则存在 `u` 的弱梯度代表 `G`（在 `B(c,r)` 上）与**全局连续**函数 `v`，使

* `v =ᵐ u` 于 `B(c,r)`；
* `Gᵢ ∈ L^q(B(c,r))`；
* 于 a.e. `x ∈ B(c,r)`，`v` 可微且 `∂ᵢv(x) = Gᵢ(x)`。

证明按笔记：
* 取截断 `ζ ∈ C_c^∞(B(c,2r))`（`ζ ≡ 1` 于 `closedBall c r` 上；`exists_smoothPartitionOfUnity_compact`），
  由 `theorem:ch05-弱导数性质`(4)（`weakDeriv_property_four`）得 `ζu ∈ W^{1,q}(B(c,2r))`；
* `ζu` 紧支撑于 `B(c,2r)`，故 `ζu ∈ W^{1,q}(ℝⁿ)`
  （`extMemWkpOnLoc.memWkpOn_of_hasCompactSupport`）；
* 对 `ζu` 用 `ae_differentiable_grad`（= `si_morrey_global` 的连续代表元 + Morrey 局部估计
  + `L^q` 的 Lebesgue 点定理）得 `v` 与 `G`；
* 在 `B(c,r)` 上 `ζ ≡ 1`，故 `v =ᵐ u`，且 `G` 在该球上也是 `u` 的弱导数
  （`extHasWeakDerivOn.congrOn`）。 -/
theorem chart_aeDiff_of_finite [NeZero n] {q : ℝ} (hnq : (n : ℝ) < q)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkp (ENNReal.ofReal q) 1 (Metric.ball c (2 * r)) u) :
    ∃ (G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i, extHasWeakDerivOn u (G i) (Metric.ball c r) i) ∧
      (∀ i, MemLp (G i) (ENNReal.ofReal q) (volume.restrict (Metric.ball c r))) ∧
      Continuous v ∧ v =ᵐ[volume.restrict (Metric.ball c r)] u ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball c r)),
        DifferentiableAtReal v x ∧
          ∀ i, fderiv ℝ v x (EuclideanSpace.single i 1) = G i x := by
  classical
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hq1 : (1 : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
    linarith
  have hq1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq1
  -- ── 截断 `ζ`：`ζ ≡ 1` 于 `closedBall c r`，`tsupport ζ ⊆ B(c,2r)`
  obtain ⟨V, -, hKV, -, ζ, hζcd, hζc, hζs, -, -, hζV⟩ :=
    exists_smoothPartitionOfUnity_compact (n := n) Metric.isOpen_ball
      (isCompact_closedBall c r) (Metric.closedBall_subset_ball (by linarith : r < 2 * r))
  have hζtest : MemTestFun (Metric.ball c (2 * r)) ζ := ⟨hζcd, hζc, hζs⟩
  -- ── `ζu ∈ W^{1,q}(B(c,2r))`（弱导数性质 (4)）
  have hwu : MemWkp (ENNReal.ofReal q) 1 (Metric.ball c (2 * r))
      (fun x => ζ x * u x) :=
    (weakDeriv_property_four (n := n) Metric.isOpen_ball hq1e hu hζtest).1
  -- ── 紧支撑 ⟹ 全空间载体
  have hc : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) => ζ x * u x) := hζc.mul_right
  have hsub : tsupport (fun x : EuclideanSpace ℝ (Fin n) => ζ x * u x) ⊆
      Metric.ball c (2 * r) := tsupport_mul_subset_left.trans hζs
  have hglob : MemWkpOn (ENNReal.ofReal q) 1 Set.univ
      (fun x => ζ x * u x) :=
    extMemWkpOnLoc.memWkpOn_of_hasCompactSupport Metric.isOpen_ball hq1e hwu.2 hc hsub
  -- ── 加强版 a.e. 可微定理
  obtain ⟨G, v, hGwd, hGmem, hvcont, hvae, hvdiff⟩ := ae_differentiable_grad (n := n) hnq hglob
  -- ── 在 `B(c,r)` 上 `ζ ≡ 1`
  have hζone : ∀ x ∈ Metric.ball c r, ζ x = 1 := by
    intro x hx
    exact hζV x (hKV (Metric.ball_subset_closedBall hx))
  have hproda : (fun x : EuclideanSpace ℝ (Fin n) => ζ x * u x)
      =ᵐ[volume.restrict (Metric.ball c r)] u := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [hζone x hx, one_mul]
  -- ── `G` 是 `u` 在 `B(c,r)` 上的弱导数
  have hGon : ∀ i, extHasWeakDerivOn u (G i) (Metric.ball c r) i := by
    intro i
    have h1 : extHasWeakDerivOn (fun x => ζ x * u x) (G i) (Metric.ball c r) i :=
      extHasWeakDerivOn.of_hasWeakDeriv (hGwd i)
    exact h1.congrOn Metric.isOpen_ball hproda (Filter.EventuallyEq.refl _ _)
  have hGmem' : ∀ i, MemLp (G i) (ENNReal.ofReal q) (volume.restrict (Metric.ball c r)) :=
    fun i => MemLp.mono_measure Measure.restrict_le_self (hGmem i)
  refine ⟨G, v, hGon, hGmem', hvcont, ?_, ?_⟩
  · exact Filter.EventuallyEq.trans (ae_mono Measure.restrict_le_self hvae) hproda
  · exact ae_mono Measure.restrict_le_self hvdiff


/-! ## 四、局部假设下的弱梯度整体代表

笔记 `theorem:ch05-a.e.可微` 的假设是 `u ∈ W^{1,p}_{loc}(U)`（`section-02.tex:30`：
对任意 `V ⊂⊂ U` 都有 `u ∈ W^{1,p}(V)`），而结论中「等于 `u` 的弱梯度」需要把各局部
弱导数代表拼成一个函数。本节的 `exists_weakGrad_of_local` 做这件事。 -/

/-- **指数单调（有界集上）**：`W^{1,q}(V) ⊆ W^{1,p}(V)`（`p ≤ q`，`V` 有界）。

对应笔记 §5.2「`L^p_{loc}(U) ⊆ L^q_{loc}(U)`（`q ≤ p`）在紧集上」以及 Step 3 的
「`u ∈ W^{1,∞}_{loc}(U)` ⟹ 对任意 `n<q<∞` 有 `u ∈ W^{1,q}_{loc}(U)`」
（`section-06.tex` 第 966–971 行）。 -/
theorem memWkp_of_exponent_le_of_bounded {p q : ℝ≥0∞}
    {V : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : Bornology.IsBounded V) (hpq : p ≤ q) (h : MemWkp q 1 V u) :
    MemWkp p 1 V u := by
  obtain ⟨R, hR⟩ := hV.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hfin : IsFiniteMeasure (volume.restrict V) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hR) (isCompact_closedBall _ _).measure_lt_top
  refine ⟨h.1, fun is his => ?_⟩
  obtain ⟨g, hg, hmem⟩ := h.2 is his
  exact ⟨g, hg, MemLp.mono_exponent hmem hpq⟩

/-- **局部假设下弱梯度的整体代表**：设 `u` 在 `U` 的每个有界子集上属于 `W^{1,p}`
（即 `u ∈ W^{1,p}_{loc}(U)`）。则存在一族函数 `g`，使每个 `gᵢ` 在 `U` 的每个有界子集上
都是 `u` 的第 `i` 个弱导数，且 `gᵢ` 在每个有界子集上属于 `L^p`。

构造：用递增穷竭 `U_k = U ∩ B(0,k+1)`，在每个 `U_k` 上由假设取一组弱导数代表，
再用「指标最小」的 `k(x)` 拼成 `gᵢ(x) = rep_{k(x),i}(x)`。
不同 `k` 的代表元在 `U_k` 上 a.e. 相等（弱导数唯一性），故拼接在每点局部有效。 -/
theorem exists_weakGrad_of_local [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ V : Set (EuclideanSpace ℝ (Fin n)), V ⊆ U → Bornology.IsBounded V →
      MemWkp p 1 V u) :
    ∃ g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ i, ∀ V : Set (EuclideanSpace ℝ (Fin n)), V ⊆ U → Bornology.IsBounded V →
        extHasWeakDerivOn u (g i) V i) ∧
      (∀ i, ∀ V : Set (EuclideanSpace ℝ (Fin n)), V ⊆ U → Bornology.IsBounded V →
        MemLp (g i) p (volume.restrict V)) := by
  classical
  let Uk : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => U ∩ Metric.ball 0 ((k : ℝ) + 1)
  have hUkopen : ∀ k, IsOpen (Uk k) := fun k => hUo.inter Metric.isOpen_ball
  have hUkmono : Monotone Uk := by
    intro k l hkl x hx
    exact ⟨hx.1, Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hkl) hx.2⟩
  have hUksub : ∀ k, Uk k ⊆ U := fun k => Set.inter_subset_left
  have hUkbdd : ∀ k, Bornology.IsBounded (Uk k) := fun k =>
    Metric.isBounded_ball.subset Set.inter_subset_right
  have hUkex : ∀ x ∈ U, ∃ k, x ∈ Uk k := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k, hx, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
  -- 指标函数：`kf x` = 使 `x ∈ U_k` 的最小 `k`
  let kf : EuclideanSpace ℝ (Fin n) → ℕ :=
    fun x => if h : x ∈ U then Nat.find (hUkex x h) else 0
  have hkf_val : ∀ x (hx : x ∈ U), kf x = Nat.find (hUkex x hx) := fun x hx => dite_eq_left hx
  have hkf_spec : ∀ x (hx : x ∈ U), x ∈ Uk (kf x) := by
    intro x hx
    rw [hkf_val x hx]
    exact Nat.find_spec (hUkex x hx)
  have hkf_min : ∀ x (hx : x ∈ U) (k : ℕ), x ∈ Uk k → kf x ≤ k := by
    intro x hx k hk
    rw [hkf_val x hx]
    exact Nat.find_min' (hUkex x hx) hk
  -- 各 `U_k` 上的弱导数代表
  let rep : ℕ → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun k i =>
    Classical.choose ((hu (Uk k) (hUksub k) (hUkbdd k)).2 [i] (by simp))
  have hrep_multi : ∀ k i, extHasWeakDerivMultiOn u [i] (rep k i) (Uk k) := fun k i =>
    (Classical.choose_spec ((hu (Uk k) (hUksub k) (hUkbdd k)).2 [i] (by simp))).1
  have hrep_mem : ∀ k i, MemLp (rep k i) p (volume.restrict (Uk k)) := fun k i =>
    (Classical.choose_spec ((hu (Uk k) (hUksub k) (hUkbdd k)).2 [i] (by simp))).2
  have hrep_wd : ∀ k i, extHasWeakDerivOn u (rep k i) (Uk k) i := by
    intro k i
    obtain ⟨h, hh, hw⟩ := hrep_multi k i
    rw [show h = u from hh] at hw
    exact hw
  have hrep_li : ∀ k i, LocallyIntegrableOn (rep k i) (Uk k) := fun k i =>
    ext_locallyIntegrableOn_of_memLp (hrep_mem k i) hp1
  -- 关键：在有界开集 `W` 上，拼接函数与某个 `rep K i` a.e. 相等
  have key : ∀ (i : Fin n) (W : Set (EuclideanSpace ℝ (Fin n))), IsOpen W → W ⊆ U →
      Bornology.IsBounded W →
      ∃ K : ℕ, W ⊆ Uk K ∧ (fun x => rep (kf x) i x) =ᵐ[volume.restrict W] rep K i := by
    intro i W hWo hWU hWb
    obtain ⟨R, hR⟩ := hWb.subset_ball (0 : EuclideanSpace ℝ (Fin n))
    refine ⟨Nat.ceil R, ?_, ?_⟩
    · intro x hx
      refine ⟨hWU hx, ?_⟩
      have hx' := hR hx
      rw [Metric.mem_ball, dist_zero_right] at hx' ⊢
      have h1 : R ≤ ((Nat.ceil R : ℕ) : ℝ) := Nat.le_ceil R
      linarith
    · rw [Filter.EventuallyEq, MeasureTheory.ae_iff,
        Measure.restrict_apply' hWo.measurableSet]
      have hsub : {x | ¬ (fun x => rep (kf x) i x) x = rep (Nat.ceil R) i x} ∩ W
          ⊆ ⋃ k ∈ ((Finset.range (Nat.ceil R + 1) : Finset ℕ) : Set ℕ),
              (Uk k ∩ {x | rep k i x ≠ rep (Nat.ceil R) i x}) := by
        intro x hx
        obtain ⟨hxne, hxW⟩ := hx
        have hxU : x ∈ U := hWU hxW
        have hxK : x ∈ Uk (Nat.ceil R) := by
          refine ⟨hxU, ?_⟩
          have hx' := hR hxW
          rw [Metric.mem_ball, dist_zero_right] at hx' ⊢
          have h1 : R ≤ ((Nat.ceil R : ℕ) : ℝ) := Nat.le_ceil R
          linarith
        have hkK : kf x ≤ Nat.ceil R := hkf_min x hxU _ hxK
        exact Set.mem_biUnion
          (show kf x ∈ ((Finset.range (Nat.ceil R + 1) : Finset ℕ) : Set ℕ) from
            Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hkK)))
          ⟨hkf_spec x hxU, fun hcon => hxne hcon⟩
      refine measure_mono_null hsub ?_
      rw [measure_biUnion_null_iff (Finset.finite_toSet _).countable]
      intro k hk
      have hkK : k ≤ Nat.ceil R :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hk))
      have h1 := extHasWeakDerivOn.ae_eq_restrict (hUkopen k) (hrep_wd k i)
        ((hrep_wd (Nat.ceil R) i).mono (hUkmono hkK)) (hrep_li k i)
        ((hrep_li (Nat.ceil R) i).mono_set (hUkmono hkK))
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff,
        Measure.restrict_apply' (hUkopen k).measurableSet] at h1
      have hset : Uk k ∩ {x | rep k i x ≠ rep (Nat.ceil R) i x}
          = {x | ¬ rep k i x = rep (Nat.ceil R) i x} ∩ Uk k := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, and_comm]
      rw [hset]
      exact h1
  refine ⟨fun i x => rep (kf x) i x, ?_, ?_⟩
  · intro i V hVU hVb
    obtain ⟨R, hR⟩ := hVb.subset_ball (0 : EuclideanSpace ℝ (Fin n))
    have hWo : IsOpen (U ∩ Metric.ball 0 (R + 1)) := hUo.inter Metric.isOpen_ball
    have hWU : U ∩ Metric.ball 0 (R + 1) ⊆ U := Set.inter_subset_left
    have hWb : Bornology.IsBounded (U ∩ Metric.ball 0 (R + 1)) :=
      Metric.isBounded_ball.subset Set.inter_subset_right
    have hVW : V ⊆ U ∩ Metric.ball 0 (R + 1) := by
      intro x hx
      refine ⟨hVU hx, ?_⟩
      have hx' := hR hx
      rw [Metric.mem_ball, dist_zero_right] at hx' ⊢
      linarith
    obtain ⟨K, hWK, hae⟩ := key i _ hWo hWU hWb
    exact (((hrep_wd K i).mono hWK).congrOn hWo (Filter.EventuallyEq.refl _ _)
      hae.symm).mono hVW
  · intro i V hVU hVb
    obtain ⟨R, hR⟩ := hVb.subset_ball (0 : EuclideanSpace ℝ (Fin n))
    have hWo : IsOpen (U ∩ Metric.ball 0 (R + 1)) := hUo.inter Metric.isOpen_ball
    have hWU : U ∩ Metric.ball 0 (R + 1) ⊆ U := Set.inter_subset_left
    have hWb : Bornology.IsBounded (U ∩ Metric.ball 0 (R + 1)) :=
      Metric.isBounded_ball.subset Set.inter_subset_right
    have hVW : V ⊆ U ∩ Metric.ball 0 (R + 1) := by
      intro x hx
      refine ⟨hVU hx, ?_⟩
      have hx' := hR hx
      rw [Metric.mem_ball, dist_zero_right] at hx' ⊢
      linarith
    obtain ⟨K, hWK, hae⟩ := key i _ hWo hWU hWb
    refine MemLp.ae_eq (lipOn_ae_eq_restrict_mono hVW hae).symm ?_
    exact MemLp.mono_measure (Measure.restrict_mono hVW le_rfl)
      (MemLp.mono_measure (Measure.restrict_mono hWK le_rfl) (hrep_mem K i))


/-! ## 五、主定理：`theorem:ch05-a.e.可微`（一般开集、`n < p ≤ ∞`） -/

/-- **几乎处处可微性**（`theorem:ch05-a.e.可微`，`section-06.tex` 第 933–935 行）。

笔记原文：
> 设 `n ∈ ℕ`，`U` 是 `ℝⁿ` 中的开集，`u ∈ W^{1,p}_{loc}(U)`，其中 `n < p ≤ ∞`。
> 则存在 `u` 的连续等价形 `u*`（`n<p<∞` 时由 `theorem:ch05-W1p有界估计` 局部应用于 `U`
> 中的球给出，`p=∞` 时由 `theorem:ch05-W1infty局部刻画` 给出），使得 `u*` 在 `U` 中
> 几乎处处可微，且其梯度在几乎处处的意义下等于 `u` 的弱梯度。

**假设对应**：笔记的 `u ∈ W^{1,p}_{loc}(U)` 在 `section-02.tex:30` 定义为
「对任意 `V ⊂⊂ U`，`u ∈ W^{1,p}(V)`」；Lean 写成
`hu : ∀ V, V ⊆ U → Bornology.IsBounded V → MemWkp p 1 V u`（用有界子集代替 `⊂⊂`，
两者等价：`V ⊂⊂ U` 时取有界开 `W` 使 `V ⊆ W ⊆ U`）。`n < p ≤ ∞` 写成
`hp : (n : ℝ≥0∞) < p`（**不排除 `p = ∞`**）。

**结论对应**（逐项）：
* 「存在 `u` 的连续等价形 `u*`」↔ `ContinuousOn u' U` 与 `u' =ᵐ[volume.restrict U] u`；
* 「`u*` 在 `U` 中几乎处处可微」↔ `∀ᵐ x ∂(volume.restrict U), DifferentiableAtReal u' x`；
  （「可微」按 `definition:ch05-可微`：`DifferentiableAtReal u' x` 即 `DifferentiableAt ℝ u' x`，
  与 `s06DifferentiableAt` 等价，见 `s06DifferentiableAt_iff`。）
* 「其梯度在几乎处处的意义下等于 `u` 的弱梯度」↔ 存在 `g`，使每个 `gᵢ` 在 `U` 的每个
  有界子集上都是 `u` 的弱导数，且 `∀ᵐ x, ∂ᵢu'(x) = gᵢ(x)`。弱梯度只定到零测集，
  故取任一弱梯度代表即可（`g` 的存在性见 `exists_weakGrad_of_local`）；
* `U` 是**一般开集**（不是 `ℝⁿ`），`p = ∞` 也在结论内。

**量词顺序**：笔记把 `n`、`U`、`u`（连同 `n<p≤∞`）都放在前提里，只对 `u*` 作存在量化；
Lean 同样是 `∀ p U u, ∃ u' g`，`u'` 在前、`g` 在后；`g` 的出现只是把「`u` 的弱梯度」
这个 a.e. 等价类选出一个代表函数，不改变量词的实质。

**常数**：笔记与 Lean 都只有存在性断言，没有显式常数。

**反向检查（把 Lean 陈述读回成中文）**：
> 设 `n ≥ 1`，`p` 满足 `n < p`（含 `p = ∞`），`U ⊆ ℝⁿ` 开，`u : ℝⁿ → ℝ` 在 `U` 的
> 每个有界子集上属于 `W^{1,p}`。则存在 `u' : ℝⁿ → ℝ` 与 `g`（每个 `gᵢ : ℝⁿ → ℝ`），使
> （1）`u'` 在 `U` 上连续；（2）`u'` 与 `u` 在 `U` 上几乎处处相等；
> （3）每个 `gᵢ` 在 `U` 的每个有界子集上都是 `u` 的第 `i` 个弱导数；
> （4）对 `U` 中几乎处处的 `x`，`u'` 在 `x` 处可微，且 `∂ᵢu'(x) = gᵢ(x)` 对每个 `i` 成立。

逐句与笔记 `section-06.tex:933–935` 比对：（1）（2）合起来是「`u'` 是 `u` 的连续等价形」；
（4）是「`u*` 在 `U` 中几乎处处可微」；（3）+（4）是「其梯度在几乎处处的意义下等于 `u`
的弱梯度」（弱梯度只定到零测集，故（3）只需在每个有界子集上成立）。除下面登记的 `n ≥ 1`
外无一处与笔记不同。

**⚠ 与笔记不一致（陈述层，唯一一处）**：Lean 需要 `[NeZero n]`（即 `n ≥ 1`）。
笔记允许 `n = 0`；此时 `ℝ⁰` 是单点空间、`U ∈ {∅, ℝ⁰}`，结论退化成立。
本项目同类定理（`ae_differentiable`、`si_morrey_global`）同样带 `[NeZero n]`，此处沿用；
`n = 0` 的退化情形**另立声明** `ae_differentiable_loc_dim_zero`（`Ch05/S06p_DimZero.lean`，
陈述与原定理逐字一致、只把 `n` 取 `0`），故 `[NeZero n]` 约定不破坏、退化情形也已覆盖。

**证明对应**（`section-06.tex` 第 939–972 行）：
* `step0`（第 941 行，代表元的约定）：`n<p<∞` 时逐球取连续代表元
  （`chart_aeDiff_of_finite`），再用 `exists_continuousOn_rep_of_cover` 拼成整体连续
  等价形；`p=∞` 的分支先降到 `n<q<∞`（`memWkp_of_exponent_le_of_bounded`）；
* `step1_2`（第 943–964 行）：Morrey 局部估计 + `L^q` 的 Lebesgue 点定理，
  全部封装在 `chart_aeDiff_of_finite` 内（其证明逐行对应笔记这两步）；
* `step3`（第 966–971 行）：`p=∞` 时「对任意 `n<q<∞`，`u ∈ W^{1,q}_{loc}(U)`」
  由 `memWkp_of_exponent_le_of_bounded` 给出，随后套用 `q` 的结论；两个指数下弱梯度的
  一致性由弱导数唯一性（`extHasWeakDerivOn.ae_eq_restrict`）给出。

**证明层的路线差异（不影响陈述）**：笔记 `step0`（第 941 行）对 `p = ∞` 用
`theorem:ch05-W1infty局部刻画`(2) 取**局部 Lipschitz** 连续代表元；Lean 对 `p = ∞`
直接降到有限 `q`（`n<q<∞`）后由 Morrey 取**连续**代表元。两者都是 `u` 的连续等价形，
而两个连续函数在开集上 a.e. 相等则处处相等，故代表元相同；`W1infty_local_part_two`
给出的局部 Lipschitz 结论更强，本证明未使用它（笔记的定理陈述只要求连续性）。
-/

theorem ae_differentiable_loc [NeZero n] {p : ℝ≥0∞} (hp : (n : ℝ≥0∞) < p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ V : Set (EuclideanSpace ℝ (Fin n)), V ⊆ U → Bornology.IsBounded V →
      MemWkp p 1 V u) :
    ∃ (u' : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      ContinuousOn u' U ∧ u' =ᵐ[volume.restrict U] u ∧
      (∀ i, ∀ V : Set (EuclideanSpace ℝ (Fin n)), V ⊆ U → Bornology.IsBounded V →
        extHasWeakDerivOn u (g i) V i) ∧
      ∀ᵐ x ∂(volume.restrict U),
        DifferentiableAtReal u' x ∧
          ∀ i, fderiv ℝ u' x (EuclideanSpace.single i 1) = g i x := by
  classical
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1e : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hnpos
  have hp1 : (1 : ℝ≥0∞) ≤ p := le_trans hn1e hp.le
  -- ── Step 3 前半：取 `q > n` 使 `ofReal q ≤ p`（`p = ∞` 时取 `q = n+1`）
  obtain ⟨q, hnq, hqp⟩ : ∃ q : ℝ, (n : ℝ) < q ∧ ENNReal.ofReal q ≤ p := by
    by_cases htop : p = ⊤
    · exact ⟨(n : ℝ) + 1, by linarith, by rw [htop]; exact le_top⟩
    · refine ⟨p.toReal, ?_, le_of_eq (ENNReal.ofReal_toReal htop)⟩
      have h1 : ((n : ℝ≥0∞)).toReal < p.toReal :=
        (ENNReal.toReal_lt_toReal (by simp) htop).mpr hp
      have h2 : ((n : ℝ≥0∞)).toReal = (n : ℝ) := by
        rw [show ((n : ℝ≥0∞)) = ENNReal.ofReal ((n : ℝ)) from (ENNReal.ofReal_natCast n).symm]
        exact ENNReal.toReal_ofReal (Nat.cast_nonneg n)
      rwa [h2] at h1
  have hq1 : (1 : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
    linarith
  have hq1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq1
  -- ── `U = ∅` 的退化情形
  rcases U.eq_empty_or_nonempty with hUe | hUne
  · subst hUe
    refine ⟨u, 0, continuousOn_empty u, ?_, ?_, ?_⟩
    · simp
    · intro i V hV _
      have hV0 : V = ∅ := Set.subset_empty_iff.mp hV
      subst hV0
      intro φ hφ hc hsub
      have hzero : φ = 0 := by
        funext x
        by_contra hx
        exact absurd (hsub (subset_tsupport φ (Function.mem_support.mpr hx))) (by simp)
      simp [hzero]
    · simp
  -- ── 可数稠密集与球覆盖
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  haveI : Countable ↥D := hDc.to_subtype
  haveI : Nonempty ↥D := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (EuclideanSpace ℝ (Fin n)))
    have hx₀ : x₀ ∈ closure (D : Set (EuclideanSpace ℝ (Fin n))) := by rw [hDd.closure_eq]; trivial
    obtain ⟨y, hyD, -⟩ := Metric.mem_closure_iff.mp hx₀ 1 one_pos
    exact ⟨⟨y, hyD⟩⟩
  let cc : ↥D × ℕ → EuclideanSpace ℝ (Fin n) := fun i => (i.1 : EuclideanSpace ℝ (Fin n))
  let rad : ↥D × ℕ → ℝ := fun i => ((i.2 : ℝ) + 1)⁻¹
  have hrpos : ∀ i, 0 < rad i := fun i => by positivity
  let good : (↥D × ℕ) → Prop := fun i => Metric.closedBall (cc i) (rad i) ⊆ U
  have hcover : ∀ x ∈ U, ∃ i, good i ∧ x ∈ Metric.ball (cc i) (rad i / 2) := by
    intro x hx
    obtain ⟨ρ, hρ0, hρU⟩ := Metric.isOpen_iff.mp hUo x hx
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 / ρ < (m : ℝ) := exists_nat_gt (4 / ρ)
    have hmpos : (0 : ℝ) < (m : ℝ) := by
      have h4pos : (0 : ℝ) < 4 / ρ := by positivity
      linarith
    have hrm : ((m : ℝ) + 1)⁻¹ < ρ / 4 := by
      have hmul : 4 < (m : ℝ) * ρ := by
        have h4 : 4 / ρ < (m : ℝ) := hm
        rw [div_lt_iff₀ hρ0] at h4
        linarith
      have hkey : ((m : ℝ))⁻¹ * 4 < ρ := by
        have hstep := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hmpos)
        rwa [← mul_assoc, inv_mul_cancel₀ hmpos.ne', one_mul] at hstep
      have hinv : ((m : ℝ) + 1)⁻¹ ≤ ((m : ℝ))⁻¹ := inv_anti₀ hmpos (by linarith)
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hxcl : x ∈ closure (D : Set (EuclideanSpace ℝ (Fin n))) := by rw [hDd.closure_eq]; trivial
    obtain ⟨y, hyD, hyx⟩ := Metric.mem_closure_iff.mp hxcl (((m : ℝ) + 1)⁻¹ / 4) (by positivity)
    refine ⟨(⟨y, hyD⟩, m), ?_, ?_⟩
    · change Metric.closedBall y ((m : ℝ) + 1)⁻¹ ⊆ U
      intro z hz
      rw [Metric.mem_closedBall] at hz
      refine hρU ?_
      rw [Metric.mem_ball]
      have h2 : dist y x < ((m : ℝ) + 1)⁻¹ / 4 := by rw [dist_comm]; exact hyx
      have h3 : dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
      linarith
    · change x ∈ Metric.ball y (((m : ℝ) + 1)⁻¹ / 2)
      rw [Metric.mem_ball]
      have hrp : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      linarith
  -- 好球指标构成的类型
  haveI : Nonempty {i : ↥D × ℕ // good i} := by
    obtain ⟨x, hx⟩ := hUne
    obtain ⟨i, hi, -⟩ := hcover x hx
    exact ⟨⟨i, hi⟩⟩
  -- ── Step 0：逐球的连续代表元 + a.e. 可微性（Step 1–2 封装在 `chart_aeDiff_of_finite` 内）
  have hex : ∀ i : {i : ↥D × ℕ // good i},
      ∃ w : (Fin n → EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, extHasWeakDerivOn u (w.1 j) (Metric.ball (cc i.val) (rad i.val / 2)) j) ∧
        (∀ j, MemLp (w.1 j) (ENNReal.ofReal q)
          (volume.restrict (Metric.ball (cc i.val) (rad i.val / 2)))) ∧
        Continuous w.2 ∧
        w.2 =ᵐ[volume.restrict (Metric.ball (cc i.val) (rad i.val / 2))] u ∧
        (∀ᵐ x ∂(volume.restrict (Metric.ball (cc i.val) (rad i.val / 2))),
          DifferentiableAtReal w.2 x ∧
            ∀ j, fderiv ℝ w.2 x (EuclideanSpace.single j 1) = w.1 j x) := by
    intro i
    have hr2 : 0 < rad i.val / 2 := by positivity
    have hsub : Metric.ball (cc i.val) (rad i.val) ⊆ U :=
      (Metric.ball_subset_closedBall).trans i.2
    have hbdd : Bornology.IsBounded (Metric.ball (cc i.val) (rad i.val)) := Metric.isBounded_ball
    have huB : MemWkp p 1 (Metric.ball (cc i.val) (rad i.val)) u := hu _ hsub hbdd
    have huB' : MemWkp (ENNReal.ofReal q) 1 (Metric.ball (cc i.val) (rad i.val)) u :=
      memWkp_of_exponent_le_of_bounded hbdd hqp huB
    have htwo : 2 * (rad i.val / 2) = rad i.val := by ring
    rw [← htwo] at huB'
    obtain ⟨G, v, h1, h2, h3, h4, h5⟩ := chart_aeDiff_of_finite (n := n) hnq hr2 huB'
    exact ⟨(G, v), h1, h2, h3, h4, h5⟩
  let Gf : {i : ↥D × ℕ // good i} → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i => (Classical.choose (hex i)).1
  let vf : {i : ↥D × ℕ // good i} → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i => (Classical.choose (hex i)).2
  have hspec : ∀ i : {i : ↥D × ℕ // good i},
      (∀ j, extHasWeakDerivOn u (Gf i j) (Metric.ball (cc i.val) (rad i.val / 2)) j) ∧
      (∀ j, MemLp (Gf i j) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (cc i.val) (rad i.val / 2)))) ∧
      Continuous (vf i) ∧
      vf i =ᵐ[volume.restrict (Metric.ball (cc i.val) (rad i.val / 2))] u ∧
      (∀ᵐ x ∂(volume.restrict (Metric.ball (cc i.val) (rad i.val / 2))),
        DifferentiableAtReal (vf i) x ∧
          ∀ j, fderiv ℝ (vf i) x (EuclideanSpace.single j 1) = Gf i j x) :=
    fun i => Classical.choose_spec (hex i)
  -- 覆盖集族
  let Bf : {i : ↥D × ℕ // good i} → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i => Metric.ball (cc i.val) (rad i.val / 2)
  have hBo : ∀ i, IsOpen (Bf i) := fun i => Metric.isOpen_ball
  have hBU : ∀ i, Bf i ⊆ U := fun i =>
    (Metric.ball_subset_closedBall).trans
      ((Metric.closedBall_subset_closedBall (by linarith [hrpos i.val])).trans i.2)
  have hcoverB : ∀ x ∈ U, ∃ i, x ∈ Bf i := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := hcover x hx
    exact ⟨⟨j, hj⟩, hxj⟩
  have haeB : ∀ i, vf i =ᵐ[volume.restrict (Bf i)] u := fun i => (hspec i).2.2.2.1
  -- ── 连续代表元的拼接
  obtain ⟨u', hu'cont, hu'ae⟩ :=
    exists_continuousOn_rep_of_cover hUo Bf (fun _ => True) hBo hBU
      (fun x hx => by obtain ⟨i, hi⟩ := hcoverB x hx; exact ⟨i, trivial, hi⟩) vf
      (fun i _ => (hspec i).2.2.1) haeB
  -- ── 弱梯度的整体代表
  obtain ⟨g, hgw, hgLp⟩ := exists_weakGrad_of_local hp1 hUo hu
  refine ⟨u', g, hu'cont, hu'ae, hgw, ?_⟩
  -- ── 逐球：`u'` 与 `vf i` 在 `Bf i` 上处处相等，故可微性与梯度逐球搬运
  have hone : ∀ i : {i : ↥D × ℕ // good i}, ∀ᵐ x ∂(volume.restrict (Bf i)),
      DifferentiableAtReal u' x ∧
        ∀ j, fderiv ℝ u' x (EuclideanSpace.single j 1) = g j x := by
    intro i
    have hBdd : Bornology.IsBounded (Bf i) := Metric.isBounded_ball
    have hEqOn : Set.EqOn u' (vf i) (Bf i) := by
      refine MeasureTheory.Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (hBo i)
        (hu'cont.mono (hBU i)) ((hspec i).2.2.1).continuousOn
      exact Filter.EventuallyEq.trans (lipOn_ae_eq_restrict_mono (hBU i) hu'ae) (haeB i).symm
    have h1 : ∀ᵐ x ∂(volume.restrict (Bf i)),
        DifferentiableAtReal u' x ∧
          ∀ j, fderiv ℝ u' x (EuclideanSpace.single j 1) = Gf i j x := by
      filter_upwards [(hspec i).2.2.2.2, ae_restrict_mem (hBo i).measurableSet] with x hx hxB
      have heq : u' =ᶠ[𝓝 x] vf i := by
        filter_upwards [(hBo i).mem_nhds hxB] with y hy
        exact hEqOn hy
      exact ⟨heq.differentiableAt_iff.mpr hx.1, fun j => by rw [heq.fderiv_eq, hx.2 j]⟩
    have h2 : ∀ᵐ x ∂(volume.restrict (Bf i)), ∀ j, Gf i j x = g j x := by
      rw [Filter.eventually_all]
      intro j
      have hli1 : LocallyIntegrableOn (Gf i j) (Bf i) :=
        ext_locallyIntegrableOn_of_memLp ((hspec i).2.1 j) hq1e
      have hli2 : LocallyIntegrableOn (g j) (Bf i) :=
        ext_locallyIntegrableOn_of_memLp (hgLp j (Bf i) (hBU i) hBdd) hp1
      exact extHasWeakDerivOn.ae_eq_restrict (hBo i) ((hspec i).1 j)
        (hgw j (Bf i) (hBU i) hBdd) hli1 hli2
    filter_upwards [h1, h2] with x hx hx2
    exact ⟨hx.1, fun j => by rw [hx.2 j]; exact hx2 j⟩
  -- ── 可数并：坏集落在可数个零测集之并内
  rw [MeasureTheory.ae_iff, Measure.restrict_apply' hUo.measurableSet]
  refine measure_mono_null
    (t := ⋃ i : {i : ↥D × ℕ // good i},
      ({x | ¬ (DifferentiableAtReal u' x ∧
        ∀ j, fderiv ℝ u' x (EuclideanSpace.single j 1) = g j x)} ∩ Bf i)) ?_ ?_
  · intro x hx
    obtain ⟨hxne, hxU⟩ := hx
    obtain ⟨i, hxi⟩ := hcoverB x hxU
    exact Set.mem_iUnion.mpr ⟨i, hxne, hxi⟩
  · rw [measure_iUnion_null_iff]
    intro i
    rw [← Measure.restrict_apply' (hBo i).measurableSet]
    exact MeasureTheory.ae_iff.mp (hone i)


/-! ## 核验记录

硬指标（`lake build`、`sorry`/`admit`/自定义 `axiom` 计数、`#print axioms`）以
`Ch05/ENV_AUDIT.md` §10 为权威来源；本文件不含 `sorry`、`admit` 或自定义 `axiom`。

-/
end LeanProject.PDE
