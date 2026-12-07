import MathNote.PDE.Ch05.S06b_Remaining
import MathNote.PDE.Ch05.S06b_SobolevEmbedding

/-!
# 5.6 节 `corollary:Sobolev嵌入Lqq大于n` 的 `n = 1` 分支

对应 LaTeX：`Chapter-05/section-06.tex` 第 209-247 行（`n = 1` 分支）。

本文件把 `S08k_Hardy.lean` 中的 `s08k_cut_fderiv_le` 与 `s08k_one_dim_sup_le`
原样下沉（名称与证明不变），使它们早于 `S05i_Rest` 可用，从而断开
`S05i_Rest → S08k_Hardy` 的 import 边：该边经 `S08k → S08j → S08i` 与
5.6 节的 `S06d_Rest → S08j → S08i` 两条路径与 5.8 节的 Poincare 构成循环，
使得 `S08i` 无法引用 `S07d` 的 `rk_rellich_case2_dim_one`（`n = 1` 的 Rellich）。
-/

open MeasureTheory Filter Metric
open scoped ENNReal Topology NNReal

namespace LeanProject.PDE

noncomputable section

variable {n : Nat}

/-! ## 二、corollary:Sobolev嵌入Lqq大于n 的 
 = 1 分支（NOTES_ISSUES 第 11 条的截断路线）

笔记 section-06.tex 第 209–247 行对 
 = 1 给出 W^{1,1}(ℝ) ⊆ L^∞(ℝ)：
沿直线的微积分基本定理 + 无穷远极限给出 |ũ(x)| ≤ ‖ũ'‖_{L¹}。Lean 中改走
NOTES_ISSUES 第 11 条的截断路线（与 
 ≥ 2 分支一致）：对 ζ_R u 用紧支撑情形
s06_one_dim_linfty_norm_of_compactSupport，再令 R → ∞ 取上确界极限。 -/

/-- **截断的导数随半径衰减**：|∂ᵢ(ψ(·/R))| ≤ ‖∂ᵢψ‖_∞ / R。 -/
theorem s08k_cut_fderiv_le (n : ℕ) {R : ℝ} (hR : 1 ≤ R) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    |(fderiv ℝ (s06Cut n R) x) (EuclideanSpace.single i 1)|
      ≤ s06BumpDerivBound n i / R := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := (s06Bump n : EuclideanSpace ℝ (Fin n) → ℝ) with hψdef
  have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ := s06Bump_contDiff n
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => R⁻¹ • y)
      ((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := by
    have h : HasFDerivAt
        (⇑((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))
        ((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      ContinuousLinearMap.hasFDerivAt _
    exact h
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ (R⁻¹ • x)) (R⁻¹ • x) :=
    (hψcd.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y => ψ (R⁻¹ • y))
      ((fderiv ℝ ψ (R⁻¹ • x)).comp ((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin n)))) x := hψd.comp x hlin
  have hcut : s06Cut n R = fun y => ψ (R⁻¹ • y) := rfl
  rw [hcut, hcomp.fderiv]
  have hcomp_app : ((fderiv ℝ ψ (R⁻¹ • x)).comp
      ((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))
      (EuclideanSpace.single i 1)
      = R⁻¹ * ((fderiv ℝ ψ (R⁻¹ • x)) (EuclideanSpace.single i 1)) := by
    rw [ContinuousLinearMap.comp_apply]
    have h1 : ((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (EuclideanSpace.single i 1) = R⁻¹ • (EuclideanSpace.single i 1) := rfl
    rw [h1, map_smul, smul_eq_mul]
  rw [hcomp_app, abs_mul, abs_inv, abs_of_pos hRpos]
  calc R⁻¹ * |(fderiv ℝ ψ (R⁻¹ • x)) (EuclideanSpace.single i 1)|
      ≤ R⁻¹ * s06BumpDerivBound n i :=
        mul_le_mul_of_nonneg_left (s06BumpDerivBound_le n i _) (by positivity)
    _ = s06BumpDerivBound n i / R := by rw [div_eq_mul_inv, mul_comm]

/-- **一维端点：‖u‖_{L^∞} ≤ ‖u'‖_{L¹}**（W^{1,1}(ℝ) ⊆ L^∞(ℝ)，`corollary:Sobolev嵌入Lqq大于n`，`section-06.tex` 第 210–247 行）。

证明（截断路线，NOTES_ISSUES 第 11 条）：对 ζ_R u（ζ_R = ψ(·/R)）用紧支撑情形的
s06_one_dim_linfty_norm_of_compactSupport，得
‖ζ_R u‖_∞ ≤ ‖ζ_R u'‖_1 + ‖(∂ζ_R)u‖_1 ≤ ‖u'‖_1 + (M/R)‖u‖_1；
令 R → ∞ 即得。 -/
theorem s08k_one_dim_sup_le {u g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : extHasWeakDerivOn u g Set.univ (0 : Fin 1))
    (hgm : MemLp g (ENNReal.ofReal 1) volume)
    (hu : MemLp u (ENNReal.ofReal 1) volume) :
    eLpNorm u ⊤ volume ≤ eLpNorm g (ENNReal.ofReal 1) volume := by
  classical
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 1 := le_of_eq (by simp)
  set M : ℝ := s06BumpDerivBound 1 (0 : Fin 1) with hM
  have hM0 : 0 ≤ M := s06BumpDerivBound_nonneg 1 (0 : Fin 1)
  -- 每个半径 R 的一致估计
  have hstep : ∀ R : ℝ, 1 ≤ R →
      eLpNorm (fun x => s06Cut 1 R x * u x) ⊤ volume
        ≤ eLpNorm g (ENNReal.ofReal 1) volume
          + ENNReal.ofReal (M / R) * eLpNorm u (ENNReal.ofReal 1) volume := by
    intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
    set θ : EuclideanSpace ℝ (Fin 1) → ℝ := s06Cut 1 R with hθ
    have hθcd : ContDiff ℝ (↑(⊤ : ℕ∞)) θ := s06Cut_contDiff 1 R
    have huLI : LocallyIntegrableOn u Set.univ :=
      ext_locallyIntegrableOn_of_memLp (Ω := Set.univ) (by rwa [Measure.restrict_univ]) hp1
    have hgLI : LocallyIntegrableOn g Set.univ :=
      ext_locallyIntegrableOn_of_memLp (Ω := Set.univ) (by rwa [Measure.restrict_univ]) hp1
    have hdθcd : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun x => (fderiv ℝ θ x) (EuclideanSpace.single (0 : Fin 1) 1)) :=
      ext_contDiff_fderiv_apply hθcd _
    have hwd : HasWeakDeriv (fun x => θ x * u x)
        (fun x => θ x * g x
          + (fderiv ℝ θ x) (EuclideanSpace.single (0 : Fin 1) 1) * u x) 0 :=
      extHasWeakDerivOn.hasWeakDeriv_mul (Ω := Set.univ) isOpen_univ huLI hgLI hg hθcd
        (Set.subset_univ _)
    have hmeas_g : AEStronglyMeasurable (fun x => θ x * g x) volume :=
      hθcd.continuous.aestronglyMeasurable.mul hgm.aestronglyMeasurable
    have hmeas_u : AEStronglyMeasurable
        (fun x => (fderiv ℝ θ x) (EuclideanSpace.single (0 : Fin 1) 1) * u x) volume :=
      hdθcd.continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable
    have h1 : MemLp (fun x => θ x * g x) (ENNReal.ofReal 1) volume := by
      refine MemLp.of_le hgm hmeas_g ?_
      filter_upwards with x
      rw [norm_mul]
      calc ‖θ x‖ * ‖g x‖ ≤ 1 * ‖g x‖ := by
            gcongr
            rw [Real.norm_eq_abs]
            exact s06Cut_abs_le 1 R x
        _ = ‖g x‖ := one_mul _
    have h2 : MemLp (fun x => (fderiv ℝ θ x) (EuclideanSpace.single (0 : Fin 1) 1) * u x)
        (ENNReal.ofReal 1) volume := by
      have hb0 : MemLp (fun x => (M / R) * u x) (ENNReal.ofReal 1) volume := hu.const_mul (M / R)
      refine MemLp.of_le hb0 hmeas_u ?_
      filter_upwards with x
      have hfac : ‖M / R‖ = M / R := by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hM0 hRpos.le)]
      rw [norm_mul, norm_mul, hfac]
      gcongr
      rw [Real.norm_eq_abs]
      exact s08k_cut_fderiv_le 1 hR 0 x
    have hderiv_mem : MemLp (fun x => θ x * g x
        + (fderiv ℝ θ x) (EuclideanSpace.single (0 : Fin 1) 1) * u x)
        (ENNReal.ofReal 1) volume := h1.add h2
    have hcs : HasCompactSupport (fun x => θ x * u x) :=
      (s06Cut_hasCompactSupport 1 hRpos).mul_right
    have hmain := s06_one_dim_linfty_norm_of_compactSupport (f := fun x => θ x * u x)
      (g := fun x => θ x * g x
        + (fderiv ℝ θ x) (EuclideanSpace.single (0 : Fin 1) 1) * u x)
      hwd hderiv_mem hcs
    refine hmain.trans ?_
    have hadd : eLpNorm (fun x => θ x * g x
        + (fderiv ℝ θ x) (EuclideanSpace.single (0 : Fin 1) 1) * u x)
        (ENNReal.ofReal 1) volume
        ≤ eLpNorm (fun x => θ x * g x) (ENNReal.ofReal 1) volume
          + eLpNorm (fun x => (fderiv ℝ θ x)
              (EuclideanSpace.single (0 : Fin 1) 1) * u x) (ENNReal.ofReal 1) volume :=
      eLpNorm_add_le hp1
    have hle1 : eLpNorm (fun x => θ x * g x) (ENNReal.ofReal 1) volume
        ≤ eLpNorm g (ENNReal.ofReal 1) volume := by
      have h := ext_eLpNorm_mul_le_of_abs_le (p := ENNReal.ofReal 1) (μ := volume)
        (f := g) (ψ := θ) (M := 1) zero_le_one hgm.aestronglyMeasurable
        hθcd.continuous.aestronglyMeasurable (fun x => s06Cut_abs_le 1 R x)
      simpa using h
    have hle2 : eLpNorm (fun x => (fderiv ℝ θ x)
        (EuclideanSpace.single (0 : Fin 1) 1) * u x) (ENNReal.ofReal 1) volume
        ≤ ENNReal.ofReal (M / R) * eLpNorm u (ENNReal.ofReal 1) volume :=
      ext_eLpNorm_mul_le_of_abs_le (div_nonneg hM0 (le_of_lt hRpos))
        hu.aestronglyMeasurable hdθcd.continuous.aestronglyMeasurable
        (fun x => s08k_cut_fderiv_le 1 hR 0 x)
    calc eLpNorm (fun x => θ x * g x
          + (fderiv ℝ θ x) (EuclideanSpace.single (0 : Fin 1) 1) * u x)
          (ENNReal.ofReal 1) volume
        ≤ eLpNorm (fun x => θ x * g x) (ENNReal.ofReal 1) volume
          + eLpNorm (fun x => (fderiv ℝ θ x)
              (EuclideanSpace.single (0 : Fin 1) 1) * u x) (ENNReal.ofReal 1) volume := hadd
      _ ≤ eLpNorm g (ENNReal.ofReal 1) volume
          + ENNReal.ofReal (M / R) * eLpNorm u (ENNReal.ofReal 1) volume := by
          exact add_le_add hle1 hle2
  -- 极限
  set A : ℝ≥0∞ := eLpNorm g (ENNReal.ofReal 1) volume with hA
  set E : ℝ≥0∞ := eLpNorm u (ENNReal.ofReal 1) volume with hE
  have hEtop : E ≠ ⊤ := hu.eLpNorm_lt_top.ne
  have hEeq : E = ENNReal.ofReal E.toReal := (ENNReal.ofReal_toReal hEtop).symm
  have hb : ∀ k : ℕ, eLpNorm (fun x => s06Cut 1 ((k : ℝ) + 1) x * u x) ⊤ volume
      ≤ A + ENNReal.ofReal (M / ((k : ℝ) + 1)) * E := by
    intro k
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have h : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact hstep ((k : ℝ) + 1) hk
  have hb' : ∀ k : ℕ, eLpNorm (fun x => s06Cut 1 ((k : ℝ) + 1) x * u x) ⊤ volume
      ≤ A + ENNReal.ofReal (M / ((k : ℝ) + 1) * E.toReal) := by
    intro k
    have hb0 := hb k
    have hEq1 : ENNReal.ofReal (M / ((k : ℝ) + 1)) * E
        = ENNReal.ofReal (M / ((k : ℝ) + 1)) * ENNReal.ofReal E.toReal :=
      congrArg (fun t => ENNReal.ofReal (M / ((k : ℝ) + 1)) * t) hEeq
    have hEq2 : ENNReal.ofReal (M / ((k : ℝ) + 1)) * ENNReal.ofReal E.toReal
        = ENNReal.ofReal (M / ((k : ℝ) + 1) * E.toReal) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
    have hEq := hEq1.trans hEq2
    rw [hEq] at hb0
    exact hb0
  -- 界序列收敛到 A
  have htendM : Tendsto (fun k : ℕ => M / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun k : ℕ => M * ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 (M * 0)) :=
      tendsto_const_nhds.mul h1
    simpa [div_eq_mul_inv, mul_zero] using h2
  have hbtend : Tendsto (fun k : ℕ => A + ENNReal.ofReal (M / ((k : ℝ) + 1) * E.toReal))
      atTop (𝓝 A) := by
    have h3 : Tendsto (fun k : ℕ => M / ((k : ℝ) + 1) * E.toReal) atTop (𝓝 (0 * E.toReal)) :=
      htendM.mul_const E.toReal
    have h4 : Tendsto (fun k : ℕ => ENNReal.ofReal (M / ((k : ℝ) + 1) * E.toReal))
        atTop (𝓝 (ENNReal.ofReal (0 * E.toReal))) :=
      ENNReal.continuous_ofReal.tendsto (0 * E.toReal) |>.comp h3
    have h5 : Tendsto (fun k : ℕ => A + ENNReal.ofReal (M / ((k : ℝ) + 1) * E.toReal))
        atTop (𝓝 (A + ENNReal.ofReal (0 * E.toReal))) := tendsto_const_nhds.add h4
    simpa [zero_mul, ENNReal.ofReal_zero, add_zero] using h5
  -- a.e. 界
  have hae : ∀ᵐ x ∂volume, ‖u x‖ₑ ≤ A := by
    have hall : ∀ᵐ x ∂volume, ∀ k : ℕ,
        ‖s06Cut 1 ((k : ℝ) + 1) x * u x‖ₑ
          ≤ A + ENNReal.ofReal (M / ((k : ℝ) + 1) * E.toReal) := by
      rw [MeasureTheory.ae_all_iff]
      intro k
      have hmeas : AEStronglyMeasurable (fun x => s06Cut 1 ((k : ℝ) + 1) x * u x) volume :=
        (s06Cut_contDiff 1 _).continuous.aestronglyMeasurable.mul hu.aestronglyMeasurable
      have htop := eLpNorm_exponent_top hmeas
      filter_upwards [ae_le_eLpNormEssSup
        (f := fun x => s06Cut 1 ((k : ℝ) + 1) x * u x) (μ := volume)] with x hx
      rw [← htop] at hx
      exact le_trans hx (hb' k)
    filter_upwards [hall] with x hx
    have htendx : Tendsto (fun k : ℕ => ‖s06Cut 1 ((k : ℝ) + 1) x * u x‖ₑ) atTop (𝓝 ‖u x‖ₑ) := by
      have hev : ∀ᶠ k : ℕ in atTop, ‖x‖ ≤ (k : ℝ) + 1 := by
        refine Filter.eventually_atTop.2 ⟨Nat.ceil ‖x‖, fun k hk => ?_⟩
        have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
        have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hcont : Tendsto (fun k : ℕ => s06Cut 1 ((k : ℝ) + 1) x * u x) atTop (𝓝 (u x)) := by
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hev] with k hk
        rw [s06Cut_apply_one 1 (by
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith) hk, one_mul]
      have hnorm := hcont.norm
      have h2 : Tendsto (fun k : ℕ => ENNReal.ofReal ‖s06Cut 1 ((k : ℝ) + 1) x * u x‖)
          atTop (𝓝 (ENNReal.ofReal ‖u x‖)) :=
        ENNReal.continuous_ofReal.tendsto ‖u x‖ |>.comp hnorm
      simpa [Real.eNorm_eq_ofReal_abs] using h2
    exact le_of_tendsto_of_tendsto htendx hbtend (Filter.Eventually.of_forall hx)
  rw [eLpNorm_exponent_top hu.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound hae

end

end LeanProject.PDE
