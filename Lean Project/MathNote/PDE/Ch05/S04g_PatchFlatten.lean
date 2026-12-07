import MathNote.PDE.Ch05.S04_Extension
import MathNote.PDE.Trace.BoundaryTools

/-!
# 第 5 章 §4 两处遗留：片状 `W^{k,p}` 与边界拉直覆盖

对应 LaTeX `Chapter-05/section-04.tex`：

* `lemma:ch05-片状Wkp`（L1406–1940）；
* `lemma:ch05-边界拉直覆盖`（L2144–2507）。

## 一、`lemma:ch05-片状Wkp`

笔记的证明（Step 1–6，`k = 1`）把 `∫_B f ∂ᵢφ` 拆成 `B⁺` 与 `B⁻` 两块，在每块上用
截断 `θ_ε(x_n)` 把试验函数推进开半空间，取 `ε → 0⁺`，法向的边界项
`∫_{B⁰} fφ` 与 `B⁻` 侧的相反项相消（Step 6 结尾）。`k > 1` 由 Step 7 归纳。

本文件实现其中 Step 4／Step 6 的**一维换元与取极限**部分：截断 θ_ε(t) = σ(c_k t - 1)
的一元换元 	 = s/c_k（正、负半轴两版）与内层极限 ∫_{s>0}G(s/c_k)σ'(s-1)ds → G(0)∫σ'；
两边常数项相同，故相加后沿 B⁰ 的边界项相消。
## 二、`lemma:ch05-边界拉直覆盖`

`IsCkBoundary` 只给抽象的 `C^k` 拉平映射 `Ψ`；要得到 `|det DΦᵢ| = 1` 必须换成
显式剪切 `Φ(x) = (x', x_t - γ(x'))`。本文件从 `Ψ` 抽出 `∂U` 的图像表示
`x_t = γ(x')`（隐函数定理），再套 `GraphFlatten.lean` 的剪切。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

/-! ## 一、边界层的取极限工具

`lemma:ch05-片状Wkp` 的 Step 4／Step 6 需要把

`∫_{x_t > 0} F(x) · θ_ε'(x_t) dx` 与 `∫_{x_t < 0} F(x) · (θ_ε^-)'(x_t) dx`

之和取 `ε → 0⁺` 的极限，并证明其为零（沿 `B⁰` 的边界项相消）。取
`θ_ε(t) = σ(c t - 1)`（`σ = Real.smoothTransition`，`c = k+1`），则
`θ_ε'(t) = c σ'(c t - 1)`，`(θ_ε^-)'(t) = -c σ'(- c t - 1)`。

本节只用到 `σ'` 的**支撑**（含于 `[0,1]`）与有界性，**不需要**算出
`∫ σ' = 1`：两边的常数项正好相消。 -/

/-- 截断尺度 `c_k = k + 1`（取 `k+1` 而非 `k` 只为避免 `k = 0` 时的除法）。 -/
noncomputable def extCutoffScale (k : ℕ) : ℝ := (k : ℝ) + 1

theorem extCutoffScale_pos (k : ℕ) : 0 < extCutoffScale k := by
  unfold extCutoffScale; positivity

theorem extCutoffScale_one_le (k : ℕ) : 1 ≤ extCutoffScale k := by
  unfold extCutoffScale
  have h := Nat.cast_nonneg (α := ℝ) k
  linarith

theorem extCutoffScale_ne_zero (k : ℕ) : extCutoffScale k ≠ 0 :=
  (extCutoffScale_pos k).ne'

theorem extCutoffScale_tendsto_atTop : Tendsto extCutoffScale atTop atTop := by
  have h : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact h.atTop_add tendsto_const_nhds

theorem extCutoffScale_div_tendsto_zero (s : ℝ) :
    Tendsto (fun k : ℕ => s / extCutoffScale k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (extCutoffScale k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp extCutoffScale_tendsto_atTop
  have h2 : Tendsto (fun k : ℕ => s * (extCutoffScale k)⁻¹) atTop (𝓝 (s * 0)) :=
    tendsto_const_nhds.mul h1
  simpa [div_eq_mul_inv] using h2

/-- `σ'` 在 `[0,1]` 之外为零；`s ∉ [1,2]` 时 `σ'(s-1) = 0`。 -/
theorem ext_deriv_smoothTransition_eq_zero_of_notMem {s : ℝ} (hs : s ∉ Set.Icc (1 : ℝ) 2) :
    deriv Real.smoothTransition (s - 1) = 0 := by
  rcases lt_or_ge s 1 with h1 | h1
  · exact ext_deriv_smoothTransition_eq_zero_of_neg (by linarith)
  · have h2 : (2 : ℝ) < s := lt_of_not_ge fun h => hs ⟨h1, h⟩
    exact ext_deriv_smoothTransition_eq_zero_of_gt_one (by linarith)

/-- `s ↦ σ'(s-1)` 连续。 -/
theorem ext_continuous_deriv_smoothTransition_sub_one :
    Continuous (fun s : ℝ => deriv Real.smoothTransition (s - 1)) :=
  ((Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)).comp (by fun_prop)

/-- `s ↦ σ'(s-1)` 紧支撑（含于 `[1,2]`）。 -/
theorem ext_hasCompactSupport_deriv_smoothTransition_sub_one :
    HasCompactSupport (fun s : ℝ => deriv Real.smoothTransition (s - 1)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2)) ?_
  intro s hs
  exact ext_deriv_smoothTransition_eq_zero_of_notMem hs

/-- **一元换元**（`lemma:ch05-片状Wkp` Step 4 的内层换元 `t = s/c`）：
对 `c > 0`，
`∫_{t>0} G(t) · c σ'(c t - 1) dt = ∫_{s>0} G(s/c) σ'(s - 1) ds`。 -/
theorem ext_integral_cutoff_deriv_subst {G : ℝ → ℝ} {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi 0, G t * (c * deriv Real.smoothTransition (c * t - 1))
      = ∫ s in Set.Ioi 0, G (s / c) * deriv Real.smoothTransition (s - 1) := by
  have h := integral_comp_mul_left_Ioi
    (g := fun u : ℝ => G (u / c) * deriv Real.smoothTransition (u - 1)) (a := 0) (b := c) hc
  simp only [mul_zero] at h
  rw [show (fun x : ℝ => G (c * x / c) * deriv Real.smoothTransition (c * x - 1))
      = fun x : ℝ => G x * deriv Real.smoothTransition (c * x - 1) from by
    funext x; rw [mul_div_cancel_left₀ _ hc.ne']] at h
  have h2 : ∫ x in Set.Ioi 0, G x * (c * deriv Real.smoothTransition (c * x - 1))
      = c • ∫ x in Set.Ioi 0, G x * deriv Real.smoothTransition (c * x - 1) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [smul_eq_mul]; ring
  rw [h2, h, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- **一元换元（负半轴版）**（Step 6 的内层换元 `t = -s/c`）：对 `c > 0`，
`∫_{t<0} G(t) · c σ'(- c t - 1) dt = ∫_{s>0} G(-s/c) σ'(s - 1) ds`。 -/
theorem ext_integral_cutoff_deriv_subst_neg {G : ℝ → ℝ} {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Iio 0, G t * (c * deriv Real.smoothTransition (-(c * t) - 1))
      = ∫ s in Set.Ioi 0, G (-(s / c)) * deriv Real.smoothTransition (s - 1) := by
  have h1 : ∫ t in Set.Iio 0, G t * (c * deriv Real.smoothTransition (-(c * t) - 1))
      = ∫ t in Set.Iic 0, G t * (c * deriv Real.smoothTransition (-(c * t) - 1)) :=
    (integral_Iic_eq_integral_Iio (x := (0 : ℝ))
      (f := fun t : ℝ => G t * (c * deriv Real.smoothTransition (-(c * t) - 1)))).symm
  have h2 : ∫ t in Set.Iic 0, G t * (c * deriv Real.smoothTransition (-(c * t) - 1))
      = ∫ u in Set.Ioi 0,
          G (-u) * (c * deriv Real.smoothTransition (-(c * (-u)) - 1)) := by
    have := integral_comp_neg_Iic (c := (0 : ℝ))
      (f := fun y : ℝ => G (-y) * (c * deriv Real.smoothTransition (-(c * (-y)) - 1)))
    simpa only [neg_neg, neg_zero] using this
  rw [h1, h2]
  have h3 := ext_integral_cutoff_deriv_subst (G := fun u : ℝ => G (-u)) hc
  simpa only [mul_neg, neg_neg] using h3

/-- **内层积分的极限**（Step 4 的 `ε → 0⁺`）：对连续紧支撑的 `G`，

`∫_{s>0} G(s/c_k) σ'(s-1) ds → G(0) · ∫_{s>0} σ'(s-1) ds`。 -/
theorem ext_tendsto_integral_cutoff_inner {G : ℝ → ℝ} (hG : Continuous G)
    (hGs : HasCompactSupport G) :
    Tendsto (fun k : ℕ => ∫ s in Set.Ioi 0, G (s / extCutoffScale k)
        * deriv Real.smoothTransition (s - 1))
      atTop (𝓝 (G 0 * ∫ s in Set.Ioi 0, deriv Real.smoothTransition (s - 1))) := by
  obtain ⟨M, hM⟩ := hGs.exists_bound_of_continuous hG
  have hcont := ext_continuous_deriv_smoothTransition_sub_one
  have hcpt := ext_hasCompactSupport_deriv_smoothTransition_sub_one
  have hint : IntegrableOn (fun s : ℝ => deriv Real.smoothTransition (s - 1)) (Set.Ioi 0) :=
    (hcont.integrable_of_hasCompactSupport hcpt).integrableOn
  have hbound : ∀ k : ℕ, ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioi 0)),
      ‖G (s / extCutoffScale k) * deriv Real.smoothTransition (s - 1)‖
        ≤ M * ‖deriv Real.smoothTransition (s - 1)‖ := by
    intro k
    filter_upwards with s
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have hlim : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun k : ℕ => G (s / extCutoffScale k)
        * deriv Real.smoothTransition (s - 1)) atTop
        (𝓝 (G 0 * deriv Real.smoothTransition (s - 1))) := by
    filter_upwards with s
    have h1 : Tendsto (fun k : ℕ => s / extCutoffScale k) atTop (𝓝 0) :=
      extCutoffScale_div_tendsto_zero s
    exact (hG.continuousAt.tendsto.comp h1).mul_const _
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun s : ℝ => G (s / extCutoffScale k) * deriv Real.smoothTransition (s - 1))
      (volume.restrict (Set.Ioi 0)) := by
    intro k
    exact ((hG.comp (by fun_prop)).mul hcont).aestronglyMeasurable.restrict
  have hmain := tendsto_integral_of_dominated_convergence
    (fun s : ℝ => M * ‖deriv Real.smoothTransition (s - 1)‖)
    hmeas (hint.norm.const_mul M) hbound hlim
  have hsplit : ∫ s in Set.Ioi 0, G 0 * deriv Real.smoothTransition (s - 1)
      = G 0 * ∫ s in Set.Ioi 0, deriv Real.smoothTransition (s - 1) :=
    integral_const_mul _ _
  rwa [hsplit] at hmain

/-! ### 法向伸缩与边界项相消 -/

variable {m : ℕ}

/-- 沿法向把最后一个坐标缩到 `x_t / c`，其余坐标不变。 -/
noncomputable def extNormalScale (c : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  x - ((1 - c⁻¹) * x (lastCoord (n := m + 1))) •
    (EuclideanSpace.single (lastCoord (n := m + 1)) (1 : ℝ))

/-- 沿法向把最后一个坐标变成 `-x_t / c`，其余坐标不变。 -/
noncomputable def extNormalScaleNeg (c : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  x - ((1 + c⁻¹) * x (lastCoord (n := m + 1))) •
    (EuclideanSpace.single (lastCoord (n := m + 1)) (1 : ℝ))

/-- 切向投影 `x ↦ (x', 0)`。 -/
noncomputable def extTangentialProj (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  x - (x (lastCoord (n := m + 1))) • (EuclideanSpace.single (lastCoord (n := m + 1)) (1 : ℝ))

theorem extNormalScale_apply_last (c : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    extNormalScale c x (lastCoord (n := m + 1)) = x (lastCoord (n := m + 1)) / c := by
  rw [extNormalScale]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, PiLp.ofLp_single, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, div_eq_mul_inv]
  simp
  ring

theorem extNormalScale_apply_of_ne {c : ℝ} {j : Fin (m + 1)}
    (hj : j ≠ lastCoord (n := m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    extNormalScale c x j = x j := by
  rw [extNormalScale]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, PiLp.ofLp_single, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have h1 : (if lastCoord (n := m + 1) = j then (1 : ℝ) else 0) = 0 := if_neg (Ne.symm hj)
  have h2 : (if j = lastCoord (n := m + 1) then (1 : ℝ) else 0) = 0 := if_neg hj
  simp only [h1, h2, mul_zero, sub_zero]

theorem extNormalScaleNeg_apply_last (c : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    extNormalScaleNeg c x (lastCoord (n := m + 1)) = - x (lastCoord (n := m + 1)) / c := by
  rw [extNormalScaleNeg]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, PiLp.ofLp_single, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, div_eq_mul_inv]
  simp
  ring

theorem extNormalScaleNeg_apply_of_ne {c : ℝ} {j : Fin (m + 1)}
    (hj : j ≠ lastCoord (n := m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    extNormalScaleNeg c x j = x j := by
  rw [extNormalScaleNeg]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, PiLp.ofLp_single, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have h1 : (if lastCoord (n := m + 1) = j then (1 : ℝ) else 0) = 0 := if_neg (Ne.symm hj)
  have h2 : (if j = lastCoord (n := m + 1) then (1 : ℝ) else 0) = 0 := if_neg hj
  simp only [h1, h2, mul_zero, sub_zero]

/-- 伸缩作用在切片坐标上：`extNormalScale c (bndPoint t y) = bndPoint (t/c) y`。 -/
theorem extNormalScale_bndPoint {c : ℝ} (hc : c ≠ 0) (t : ℝ) (y : bndParam m) :
    extNormalScale c (bndPoint (lastCoord (n := m + 1)) t y)
      = bndPoint (lastCoord (n := m + 1)) (t / c) y := by
  ext j
  by_cases hj : j = lastCoord (n := m + 1)
  · rw [hj, extNormalScale_apply_last, bndPoint_apply_same, bndPoint_apply_same]
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := lastCoord (n := m + 1)) hj
    rw [← hk, extNormalScale_apply_of_ne (Fin.succAbove_ne (lastCoord (n := m + 1)) k), bndPoint_apply_succAbove,
      bndPoint_apply_succAbove]

/-- 负半轴伸缩作用在切片坐标上：`extNormalScaleNeg c (bndPoint t y) = bndPoint (-(t/c)) y`。 -/
theorem extNormalScaleNeg_bndPoint {c : ℝ} (hc : c ≠ 0) (t : ℝ) (y : bndParam m) :
    extNormalScaleNeg c (bndPoint (lastCoord (n := m + 1)) t y)
      = bndPoint (lastCoord (n := m + 1)) (-(t / c)) y := by
  ext j
  by_cases hj : j = lastCoord (n := m + 1)
  · rw [hj, extNormalScaleNeg_apply_last, bndPoint_apply_same, bndPoint_apply_same]
    ring
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := j) (y := lastCoord (n := m + 1)) hj
    rw [← hk, extNormalScaleNeg_apply_of_ne (Fin.succAbove_ne (lastCoord (n := m + 1)) k), bndPoint_apply_succAbove,
      bndPoint_apply_succAbove]

theorem extNormalScale_tendsto (x : EuclideanSpace ℝ (Fin (m + 1))) :
    Tendsto (fun k : ℕ => extNormalScale (extCutoffScale k) x) atTop
      (𝓝 (extTangentialProj x)) := by
  have h1 : Tendsto (fun k : ℕ => (1 - (extCutoffScale k)⁻¹)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp extCutoffScale_tendsto_atTop)
  have h2 : Tendsto (fun k : ℕ => ((1 - (extCutoffScale k)⁻¹)
      * x (lastCoord (n := m + 1))) • (EuclideanSpace.single (lastCoord (n := m + 1)) (1 : ℝ)))
      atTop (𝓝 (((1 - 0) * x (lastCoord (n := m + 1)))
        • (EuclideanSpace.single (lastCoord (n := m + 1)) (1 : ℝ)))) :=
    (h1.mul_const (x (lastCoord (n := m + 1)))).smul_const
      (EuclideanSpace.single (lastCoord (n := m + 1)) (1 : ℝ))
  have h3 : Tendsto (fun k : ℕ => x - ((1 - (extCutoffScale k)⁻¹)
      * x (lastCoord (n := m + 1))) • (EuclideanSpace.single (lastCoord (n := m + 1)) (1 : ℝ)))
      atTop (𝓝 (x - ((1 - 0) * x (lastCoord (n := m + 1)))
        • (EuclideanSpace.single (lastCoord (n := m + 1)) (1 : ℝ)))) :=
    tendsto_const_nhds.sub h2
  simpa only [extNormalScale, extTangentialProj, sub_zero, one_mul] using h3

theorem extNormalScaleNeg_tendsto (x : EuclideanSpace ℝ (Fin (m + 1))) :
    Tendsto (fun k : ℕ => extNormalScaleNeg (extCutoffScale k) x) atTop
      (𝓝 (extTangentialProj x)) := by
  have h1 : Tendsto (fun k : ℕ => (1 + (extCutoffScale k)⁻¹)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp extCutoffScale_tendsto_atTop)
  have h2 : Tendsto (fun k : ℕ => ((1 + (extCutoffScale k)⁻¹)
      * x (lastCoord (n := m + 1))) • (EuclideanSpace.single (lastCoord (n := m + 1)) (1 : ℝ)))
      atTop (𝓝 (((1 + 0) * x (lastCoord (n := m + 1)))
        • (EuclideanSpace.single (lastCoord (n := m + 1)) (1 : ℝ)))) :=
    (h1.mul_const (x (lastCoord (n := m + 1)))).smul_const
      (EuclideanSpace.single (lastCoord (n := m + 1)) (1 : ℝ))
  have h3 : Tendsto (fun k : ℕ => x - ((1 + (extCutoffScale k)⁻¹)
      * x (lastCoord (n := m + 1))) • (EuclideanSpace.single (lastCoord (n := m + 1)) (1 : ℝ)))
      atTop (𝓝 (x - ((1 + 0) * x (lastCoord (n := m + 1)))
        • (EuclideanSpace.single (lastCoord (n := m + 1)) (1 : ℝ)))) :=
    tendsto_const_nhds.sub h2
  simpa only [extNormalScaleNeg, extTangentialProj, add_zero, one_mul] using h3

/-- 光滑紧支撑、在闭球 `B(0, R+4)` 上等于 `1` 的截断函数（控制收敛的控制函数用）。 -/
theorem ext_exists_smooth_cutoff_ball (m : ℕ) (R : ℝ) :
    ∃ χ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧
      HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ R + 4 → χ x = 1) := by
  obtain ⟨V, hVo, hKV, -, χ, hχcd, hχc, -, hχ0, hχ1, hχV⟩ :=
    exists_smoothPartitionOfUnity_compact (n := m + 1) (U := Set.univ)
      isOpen_univ (K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (R + 4))
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (R + 4)) (Set.subset_univ _)
  exact ⟨χ, hχcd, hχc, hχ0, hχ1, fun x hx => hχV x (hKV (by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx))⟩

end LeanProject.PDE
