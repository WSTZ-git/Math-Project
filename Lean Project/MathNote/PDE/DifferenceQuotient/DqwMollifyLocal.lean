import MathNote.PDE.DifferenceQuotient.DqwMollifySlice
import MathNote.PDE.DifferenceQuotient.DqwBorelCantelli

/-!
# 磨光在**局部集**上的 `L^p` 压缩

本文件为 `memW1p_of_diffQuot_bounded` 的收尾路线补一块砖：`lpTools_eLpNorm_mollify_le`
说明磨光在**全空间** `L^p(ℝⁿ)` 上是压缩的，但收尾时我们只有差商 `D^h ũ` 在
`U` 的**内部子集**上的 `L^p` 界（`D^h ũ` 在 `∂U` 附近并不属于 `L^p(ℝⁿ)`）。
因此需要局部版本：

> 若 `y ∉ W`、`x ∈ V` 蕴含 `2ε ≤ ‖x - y‖`，则 `‖f^ε‖_{L^p(V)} ≤ ‖f‖_{L^p(W)}`。

即磨光只用到 `f` 在 `V` 的 `2ε`-邻域上的值，故 `L^p` 范数只需在该邻域上估计。

## 证明

与 `lpTools_eLpNorm_mollify_le` 完全相同，只是把 `∫⁻ x` 换成 `∫⁻ x in V`：

* `‖f^ε x‖ₑ ≤ ∫⁻ y, η_ε(x - y) ‖f y‖ₑ`（`eNorm_integral_le_lintegral_eNorm`）；
* 幂平均（`lpTools_rpow_lintegral_mul_le`，密度 `y ↦ η_ε(x - y)` 的总质量为 `1`）；
* Tonelli 交换 `x` 与 `y`（把 `∫⁻ x in V` 写成 `V ×ˢ univ` 的示性函数）；
  内层 `∫⁻ x in V, η_ε(x - y) ≤ 1`，且当 `y ∉ W` 时该内层积分为 `0`，
  于是外层只剩 `W` 上的积分。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Convolution Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-- 磨光核平移后的总质量仍为 1：对 x 积分时 `∫⁻ x, η_ε(x - y) = 1`。 -/
theorem lintegral_molKernel_sub_right (ε : ℝ) (hε : 0 < ε)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ x, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) = 1 := by
  rw [lintegral_sub_right_eq_self
      (fun z => ENNReal.ofReal (molKernel (n := n) ε hε z)) y,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_molKernel ε hε)
      (Eventually.of_forall (molKernel_nonneg ε hε)), integral_molKernel]
  simp

/-- 磨光核平移后的总质量仍为 `1`：`∫⁻ y, η_ε(x - y) = 1`。 -/
theorem lintegral_molKernel_sub_left (ε : ℝ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) = 1 := by
  rw [lintegral_sub_left_eq_self
      (fun z => ENNReal.ofReal (molKernel (n := n) ε hε z)) x,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_molKernel ε hε)
      (Eventually.of_forall (molKernel_nonneg ε hε)), integral_molKernel]
  simp

/-- **磨光在局部集上的 `L^p` 压缩**：`‖f^ε‖_{L^p(V)} ≤ ‖f‖_{L^p(W)}`。

条件 `hVW : y ∉ W → x ∈ V → 2ε ≤ ‖x - y‖` 保证 `x ∈ V` 时磨光核
`η_ε(x - y)` 在 `y ∉ W` 上为零。 -/
theorem eLpNorm_mollify_restrict_le {V W : Set (EuclideanSpace ℝ (Fin n))}
    (hV : MeasurableSet V) (hW : MeasurableSet W)
    {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEMeasurable f volume)
    (hF : AEStronglyMeasurable (mollify (n := n) ε hε f) volume)
    (hVW : ∀ y : EuclideanSpace ℝ (Fin n), y ∉ W → ∀ x ∈ V, 2 * ε ≤ ‖x - y‖) :
    eLpNorm (mollify (n := n) ε hε f) p (volume.restrict V)
      ≤ eLpNorm f p (volume.restrict W) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hr : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hptop hp
    simpa using h
  have hr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr
  have hfae : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) => ‖f y‖ₑ) volume :=
    hf.eNorm
  have hfpow : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) => ‖f y‖ₑ ^ p.toReal) volume :=
    hfae.pow_const _
  -- 记 `Ψ (x, y) = η_ε(x - y) * ‖f y‖ₑ ^ r`
  set Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun q => ENNReal.ofReal (molKernel (n := n) ε hε (q.1 - q.2)) * ‖f q.2‖ₑ ^ p.toReal
    with hΨdef
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hF.mono_measure Measure.restrict_le_self),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self)]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hr0.le)
  -- 逐点估计
  have hpoint : ∀ x ∈ V,
      ‖mollify (n := n) ε hε f x‖ₑ ^ p.toReal ≤ ∫⁻ y, Ψ (x, y) := by
    intro x _
    have h1 : ‖mollify (n := n) ε hε f x‖ₑ
        ≤ ∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖f y‖ₑ := by
      have h := eNorm_integral_le_lintegral_eNorm
        (fun y : EuclideanSpace ℝ (Fin n) => molKernel (n := n) ε hε (x - y) * f y)
        (μ := volume)
      simp only [mollify]
      refine h.trans_eq ?_
      apply lintegral_congr
      intro y
      rw [eNorm_mul, Real.eNorm_eq_ofReal (molKernel_nonneg ε hε (x - y)),
        Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    have hΦ : AEMeasurable
        (fun y : EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal (molKernel (n := n) ε hε (x - y))) volume :=
      ((continuous_molKernel ε hε).comp
        (continuous_const.sub continuous_id)).aemeasurable.ennreal_ofReal
    calc ‖mollify (n := n) ε hε f x‖ₑ ^ p.toReal
        ≤ (∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖f y‖ₑ) ^ p.toReal :=
          ENNReal.rpow_le_rpow h1 ENNReal.toReal_nonneg
      _ ≤ ∫⁻ y, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) * ‖f y‖ₑ ^ p.toReal :=
          lpTools_rpow_lintegral_mul_le (μ := volume)
            (Φ := fun y : EuclideanSpace ℝ (Fin n) =>
              ENNReal.ofReal (molKernel (n := n) ε hε (x - y)))
            (a := fun y : EuclideanSpace ℝ (Fin n) => ‖f y‖ₑ)
            hΦ hfae (lintegral_molKernel_sub_left ε hε x) hr
      _ = ∫⁻ y, Ψ (x, y) := rfl
  -- 可测性（用于 Tonelli）
  have hΨm : AEMeasurable Ψ (volume.prod volume) := by
    have h1 : AEMeasurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (molKernel (n := n) ε hε (q.1 - q.2))) (volume.prod volume) :=
      ((continuous_molKernel ε hε).comp
        (continuous_fst.sub continuous_snd)).aemeasurable.ennreal_ofReal
    exact h1.mul hfpow.comp_snd
  have hΨind : AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        (V ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))).indicator Ψ p)
      (volume.prod volume) :=
    AEMeasurable.indicator hΨm (hV.prod MeasurableSet.univ)
  -- 内层积分
  have hinner : ∀ y : EuclideanSpace ℝ (Fin n),
      ∫⁻ x in V, ENNReal.ofReal (molKernel (n := n) ε hε (x - y))
        ≤ ∫⁻ x, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) :=
    fun y => setLIntegral_le_lintegral V _
  have hzero : ∀ y : EuclideanSpace ℝ (Fin n), y ∉ W →
      ∫⁻ x in V, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) = 0 := by
    intro y hy
    rw [setLIntegral_congr_fun hV (g := fun _ => 0) (fun x hx => by
      rw [molKernel_eq_zero_of_le_dist ε hε (hVW y hy x hx)]; simp)]
    simp
  have hcne : ∀ y : EuclideanSpace ℝ (Fin n), ‖f y‖ₑ ^ p.toReal ≠ ⊤ := by
    intro y
    rw [Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_ne_top
  -- `V ×ˢ univ` 的示性函数形式（用于 Tonelli）
  have e1 : ∫⁻ x in V, ∫⁻ y, Ψ (x, y)
      = ∫⁻ x, ∫⁻ y, (V ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))).indicator Ψ (x, y) := by
    rw [← lintegral_indicator hV (fun x => ∫⁻ y, Ψ (x, y))]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx]
      congr 1
      funext y
      rw [Set.indicator_of_mem
        (show (x, y) ∈ V ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
          from ⟨hx, trivial⟩)]
    · rw [Set.indicator_of_notMem hx]
      symm
      have hz : ∫⁻ y, (V ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))).indicator Ψ (x, y) = 0 := by
        refine le_antisymm ?_ bot_le
        calc ∫⁻ y, (V ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))).indicator Ψ (x, y)
            ≤ ∫⁻ y, (0 : ℝ≥0∞) := lintegral_mono fun y => by
              rw [Set.indicator_of_notMem
                (show (x, y) ∉ V ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
                  from fun hc => hx hc.1)]
          _ = 0 := lintegral_zero
      rw [hz]
  -- 交换次序后：内层 `∫⁻ x in V, η_ε(x - y)`，外层只剩 `W`
  have e2 : ∀ y : EuclideanSpace ℝ (Fin n),
      ∫⁻ x, (V ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))).indicator Ψ (x, y)
        = ∫⁻ x in V, Ψ (x, y) := by
    intro y
    rw [← lintegral_indicator hV (fun x => Ψ (x, y))]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ V
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem
        (show (x, y) ∈ V ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
          from ⟨hx, trivial⟩)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem
        (show (x, y) ∉ V ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
          from fun hc => hx hc.1)]
  have e3 : ∀ y : EuclideanSpace ℝ (Fin n), ∫⁻ x in V, Ψ (x, y)
      = ‖f y‖ₑ ^ p.toReal
        * ∫⁻ x in V, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) := by
    intro y
    rw [show (∫⁻ x in V, Ψ (x, y))
        = ∫⁻ x, (fun x => ENNReal.ofReal (molKernel (n := n) ε hε (x - y))
            * ‖f y‖ₑ ^ p.toReal) x ∂(volume.restrict V) from rfl]
    rw [show (fun x => ENNReal.ofReal (molKernel (n := n) ε hε (x - y))
          * ‖f y‖ₑ ^ p.toReal)
        = fun x => ‖f y‖ₑ ^ p.toReal
          * ENNReal.ofReal (molKernel (n := n) ε hε (x - y)) from by
      funext x; ring]
    rw [lintegral_const_mul' _ _ (hcne y)]
  calc ∫⁻ x in V, ‖mollify (n := n) ε hε f x‖ₑ ^ p.toReal
      ≤ ∫⁻ x in V, ∫⁻ y, Ψ (x, y) := setLIntegral_mono' hV hpoint
    _ = ∫⁻ y, (∫⁻ x in V, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)))
          * ‖f y‖ₑ ^ p.toReal := by
        rw [e1, lintegral_lintegral_swap hΨind]
        refine lintegral_congr fun y => ?_
        rw [e2 y, e3 y, mul_comm]
    _ = ∫⁻ y in W, (∫⁻ x in V, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)))
          * ‖f y‖ₑ ^ p.toReal := by
        rw [← lintegral_indicator hW (fun y =>
          (∫⁻ x in V, ENNReal.ofReal (molKernel (n := n) ε hε (x - y))) * ‖f y‖ₑ ^ p.toReal)]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ W
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, hzero y hy, zero_mul]
    _ ≤ ∫⁻ y in W, ‖f y‖ₑ ^ p.toReal := by
        refine setLIntegral_mono' hW (fun y _ => ?_)
        calc (∫⁻ x in V, ENNReal.ofReal (molKernel (n := n) ε hε (x - y)))
              * ‖f y‖ₑ ^ p.toReal
            ≤ 1 * ‖f y‖ₑ ^ p.toReal := by
              gcongr
              exact (hinner y).trans (le_of_eq (lintegral_molKernel_sub_right ε hε y))
          _ = ‖f y‖ₑ ^ p.toReal := one_mul _

end LeanProject.PDE
