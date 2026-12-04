import MathNote.PDE.Holder.Holder
import MathNote.PDE.WeakDeriv.Ch05Gamma

/-!
# `Chapter-05/section-01.tex`：两个 Hölder 例子

对应 LaTeX：

* `section-01.tex:137` 例：`u(x) = |x|^γ sin(1/x)`（`u(0) = 0`，`0 < γ < 1`）。
  原文证三件事：在 `0` 连续、在 `0` 不可微、`u ∈ C^{0,γ/2}(Ū)`。
* `section-01.tex:253` 例：`U = (0,1)`、`γ = 1/2`，`u₁(x) = x`、`u₂(x) = √x + x`，
  原文断言两者的 Hölder 半范数恰为 `1` 与 `2`。

## 本文件的交付

1. `gammaSin_continuousAt_zero`：`|x|^γ sin(1/x)` 在 `0` 连续。
2. `gammaSin_not_differentiableAt`：`0 < γ < 1` 时它在 `0` 不可微。
3. `holderSeminorm_unitInterval_id_eq_one`：`[x]_{C^{0,1/2}((0,1))} = 1`。
4. `holderSeminorm_unitInterval_sqrt_add_eq_two`：`[√x + x]_{C^{0,1/2}((0,1))} = 2`。
5. `holderOn_unitInterval_sqrt_add`：`√x + x ∈ C^{0,1/2}`（半范数有限的显式版本）。

## 未覆盖的部分（`TODO`，如实记录）

* 原文第三条「`|x|^γ sin(1/x) ∈ C^{0,γ/2}(Ū)`」。按 `section-01.tex:150`–`180` 的分情形
  估计（`h = |x-y|`，分 `h ≥ 1`、`|x| ≤ 2h`、`2h < |x| < |y|` 且 `x ≤ √h`、`x > √h` 四类），
  需要 `|sin(1/x) - sin(1/y)| ≤ |1/x - 1/y|`（`|sin'| ≤ 1` 的中值定理版本）与
  `2^γ, 3^γ ≤ 2^{γ/2}·h^{γ/2}` 型的初等估计；估计总量约 150–200 行，本轮未做。
* 精确值的「不取到」部分（`|x-y|^{1/2}` 的上确界 `1` 不在 `U × U` 上取到）：
  本文件证明的是 `sSup` 的值，未单独陈述不取到性。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

/-! ## 一、`u(x) = |x|^γ sin(1/x)` -/

/-- `u(x) = |x|^γ sin(1/x)`，并约定 `u(0) = 0`。

注意 Lean 的 `1 / 0 = 0`、`Real.sin 0 = 0`，故 `x = 0` 处该表达式自动取 `0`，
与原文「补充定义 `u(0) = 0`」一致，无需显式分段。 -/
noncomputable def gammaSin (γ : ℝ) : ℝ → ℝ := fun x => |x| ^ γ * Real.sin (1 / x)

@[simp] theorem gammaSin_zero (γ : ℝ) : gammaSin γ 0 = 0 := by
  simp [gammaSin]

/-- **`|x|^γ sin(1/x)` 在 `0` 连续**（`section-01.tex:140`）。

用夹逼：`‖|x|^γ sin(1/x)‖ ≤ |x|^γ → 0`。 -/
theorem gammaSin_continuousAt_zero {γ : ℝ} (hγ : 0 < γ) :
    ContinuousAt (gammaSin γ) 0 := by
  have hf : Tendsto (fun x : ℝ => |x| ^ γ) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ => |x| ^ γ :=
      (Real.continuous_rpow_const (q := γ) hγ.le).comp continuous_abs
    have h1 : ContinuousAt (fun x : ℝ => |x| ^ γ) 0 := hc.continuousAt
    rw [ContinuousAt] at h1
    simpa [Real.zero_rpow hγ.ne'] using h1
  rw [ContinuousAt, gammaSin_zero]
  have hbound : ∀ x : ℝ, ‖gammaSin γ x‖ ≤ |x| ^ γ := by
    intro x
    rw [gammaSin, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) γ)]
    calc |x| ^ γ * |Real.sin (1 / x)| ≤ |x| ^ γ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.rpow_nonneg (abs_nonneg x) γ)
      _ = |x| ^ γ := mul_one _
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun x => norm_nonneg _) hbound hf

/-- **`|x|^γ sin(1/x)` 在 `0` 不可微**（`section-01.tex:145`，`0 < γ < 1`）。

证：若可微，则差商 `t⁻¹(u(t) - u(0))` 沿 `t → 0⁺` 收敛。取
`t_k = 1/(π/2 + 2πk)`（`sin(1/t_k) = 1`），差商为 `t_k^{γ-1} → +∞`，矛盾。 -/
theorem gammaSin_not_differentiableAt {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ¬ DifferentiableAt ℝ (gammaSin γ) 0 := by
  intro hdiff
  set c : ℝ := fderiv ℝ (gammaSin γ) 0 1 with hc
  have hderiv : HasDerivAt (gammaSin γ) c 0 := by
    have h := hdiff.hasFDerivAt.hasDerivAt
    simpa [hc] using h
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • (gammaSin γ (0 + t) - gammaSin γ 0))
      (𝓝[>] (0 : ℝ)) (𝓝 c) := hderiv.tendsto_slope_zero_right
  -- 在 `𝓝[>] 0` 上差商 `= t^(γ-1) sin(1/t)`
  have hEq : (fun t : ℝ => t⁻¹ • (gammaSin γ (0 + t) - gammaSin γ 0)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t => t ^ (γ - 1) * Real.sin (1 / t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hzero : gammaSin γ 0 = 0 := gammaSin_zero γ
    rw [zero_add, hzero, sub_zero, gammaSin, abs_of_pos ht0, smul_eq_mul]
    have hexp : t ^ (γ - 1) = t⁻¹ * t ^ γ := by
      rw [Real.rpow_sub ht0 γ 1, Real.rpow_one, div_eq_inv_mul]
    rw [hexp]
    ring
  have hslope' : Tendsto (fun t : ℝ => t ^ (γ - 1) * Real.sin (1 / t))
      (𝓝[>] (0 : ℝ)) (𝓝 c) := hslope.congr' hEq
  -- 沿 `s k` 的取值无界
  set s : ℕ → ℝ := fun k => 1 / (Real.pi / 2 + (k : ℝ) * (2 * Real.pi)) with hs
  have hspos : ∀ k, 0 < s k := by
    intro k
    have h1 : 0 < Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
      have := Real.pi_pos
      positivity
    exact one_div_pos.mpr h1
  have hstend : Tendsto s atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · -- `s k → 0`
      have hden : Tendsto (fun k : ℕ => (k : ℝ) * (2 * Real.pi) + Real.pi / 2) atTop atTop := by
        refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [Real.pi_gt_three]
      have hinv : Tendsto (fun k : ℕ => ((k : ℝ) * (2 * Real.pi) + Real.pi / 2)⁻¹)
          atTop (𝓝 0) := hden.inv_tendsto_atTop
      refine hinv.congr' (Eventually.of_forall fun k => ?_)
      simp only [hs]
      rw [one_div, add_comm]
    · exact Eventually.of_forall fun k => hspos k
  have hsin : ∀ k, Real.sin (1 / s k) = 1 := by
    intro k
    have hval : 1 / s k = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
      simp only [hs, one_div, inv_inv]
    rw [hval, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hrpow : Tendsto (fun k : ℕ => s k ^ (γ - 1)) atTop atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : γ - 1 < 0)).comp hstend
  -- 差商沿 `s k` 有界（由收敛性）却又趋于无穷
  have hbdd : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (γ - 1) * Real.sin (1 / t) < |c| + 1 :=
    hslope'.eventually (eventually_lt_nhds (by linarith [le_abs_self c]))
  have h2 : ∀ᶠ k : ℕ in atTop, s k ^ (γ - 1) * Real.sin (1 / s k) < |c| + 1 :=
    hstend.eventually hbdd
  have h3 : ∀ᶠ k : ℕ in atTop, |c| + 1 < s k ^ (γ - 1) :=
    hrpow.eventually (eventually_gt_atTop (|c| + 1))
  obtain ⟨k, hk2, hk3⟩ := (h2.and h3).exists
  rw [hsin k, mul_one] at hk2
  linarith


/-! ## 二、`U = (0,1)`、`γ = 1/2` 的两个例子 -/

/-- 开区间 `(0,1)`（`EuclideanSpace ℝ (Fin 1)` 中对应的一元区间）。 -/
def unitIntervalU : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}

/-- `holderSeminorm` 取上确界的那个比值集合。 -/
def holderRatioSet (U : Set (EuclideanSpace ℝ (Fin 1))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ) : Set ℝ :=
  {r : ℝ | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ r = |u x - u y| / ‖x - y‖ ^ γ}

/-- `holderSeminorm` 的定义展开。 -/
theorem holderSeminorm_eq_sSup {U : Set (EuclideanSpace ℝ (Fin 1))} {γ : ℝ}
    {u : EuclideanSpace ℝ (Fin 1) → ℝ} :
    holderSeminorm U γ u = sSup (ENNReal.ofReal '' holderRatioSet U γ u) := rfl

/-- `t / t^{1/2} = t^{1/2}`（`t ≥ 0`；`t = 0` 时两边都为 `0`）。 -/
theorem div_rpow_half_self {t : ℝ} (ht : 0 ≤ t) : t / t ^ (1 / 2 : ℝ) = t ^ (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h]; simp
  · rw [div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos h _)), ← Real.rpow_add h]
    norm_num

/-- **`√b - √a ≤ √(b-a)`**（`0 ≤ a ≤ b`）。 -/
theorem sqrt_sub_sqrt_le_sqrt_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sqrt b - Real.sqrt a ≤ Real.sqrt (b - a) := by
  have h1 : Real.sqrt b ≤ Real.sqrt a + Real.sqrt (b - a) := by
    have h2 : b ≤ (Real.sqrt a + Real.sqrt (b - a)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt (by linarith)]
      nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg (b - a),
        mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg (b - a))]
    calc Real.sqrt b ≤ Real.sqrt ((Real.sqrt a + Real.sqrt (b - a)) ^ 2) :=
          Real.sqrt_le_sqrt h2
      _ = Real.sqrt a + Real.sqrt (b - a) := Real.sqrt_sq (by positivity)
  linarith

/-- **`|√x - √y| ≤ √|x-y|`**（`x, y ≥ 0`）。

原文 `section-01.tex:270` 用「第一项的最大值是 1」一笔带过，这里给出初等证明。 -/
theorem abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  rcases le_total x y with hle | hle
  · have h1 : Real.sqrt x - Real.sqrt y ≤ 0 := sub_nonpos.mpr (Real.sqrt_le_sqrt hle)
    have habs : |x - y| = y - x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    rw [habs, abs_of_nonpos h1,
      show -(Real.sqrt x - Real.sqrt y) = Real.sqrt y - Real.sqrt x by ring]
    exact sqrt_sub_sqrt_le_sqrt_sub hx hle
  · have h1 : 0 ≤ Real.sqrt x - Real.sqrt y := sub_nonneg.mpr (Real.sqrt_le_sqrt hle)
    rw [show |x - y| = x - y from abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg h1]
    exact sqrt_sub_sqrt_le_sqrt_sub hy hle

/-- 单位区间的坐标范数：`‖x - y‖ = |x 0 - y 0|`。 -/
theorem unitInterval_norm_sub (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖x - y‖ = |x 0 - y 0| := by
  rw [euclid_one_norm_eq_abs]
  rfl

/-- 单位区间上的点：坐标在 `(0,1)` 内。 -/
theorem unitInterval_mem_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ unitIntervalU ↔ 0 < x 0 ∧ x 0 < 1 := Iff.rfl

/-! ### `u₁(x) = x` 的半范数 `= 1` -/

/-- **`[x]_{C^{0,1/2}((0,1))} = 1`**（`section-01.tex:258`）。 -/
theorem holderSeminorm_unitInterval_id :
    holderSeminorm unitIntervalU (1 / 2) (fun x : EuclideanSpace ℝ (Fin 1) => x 0) = 1 := by
  rw [holderSeminorm_eq_sSup]
  refine le_antisymm ?_ ?_
  · -- 上界：每个比值 `≤ 1`
    refine sSup_le ?_
    rintro b ⟨r, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
    refine ENNReal.ofReal_le_one.mpr ?_
    rw [unitInterval_norm_sub]
    rcases eq_or_lt_of_le (abs_nonneg (x 0 - y 0)) with h0 | hpos
    · rw [← h0]; simp
    · rw [div_rpow_half_self hpos.le]
      have ht1 : |x 0 - y 0| ≤ 1 := by
        rw [unitInterval_mem_iff] at hx hy
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      calc |x 0 - y 0| ^ (1 / 2 : ℝ) ≤ 1 ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hpos.le ht1 (by norm_num)
        _ = 1 := Real.one_rpow _
  · -- 下界：取 `x = 1 - δ/2`、`y = δ/2`，比值 `= (1-δ)^{1/2} → 1`
    have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal ((1 - δ) ^ (1 / 2 : ℝ)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hbase : Tendsto (fun d : ℝ => (1 - d) ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 1) := by
        have h3 : ContinuousAt (fun d : ℝ => (1 - d)) 0 := by fun_prop
        have h4 : ContinuousAt (fun y : ℝ => y ^ (1 / 2 : ℝ))
            ((fun d : ℝ => 1 - d) 0) :=
          Real.continuousAt_rpow_const ((fun d : ℝ => 1 - d) 0) (1 / 2 : ℝ)
            (Or.inl (by norm_num))
        have h5 : ContinuousAt (fun d : ℝ => (1 - d) ^ (1 / 2 : ℝ)) 0 := by
          have h := h4.comp h3
          simpa [Function.comp_def] using h
        rw [ContinuousAt] at h5
        simpa using h5
      have h5 := (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp hbase
      rw [ENNReal.ofReal_one] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with δ hδ0 hδ1
    refine le_sSup ⟨(1 - δ) ^ (1 / 2 : ℝ), ⟨EuclideanSpace.single 0 (1 - δ / 2),
      ?_, EuclideanSpace.single 0 (δ / 2), ?_, ?_, ?_⟩, rfl⟩
    · have hx0 : (EuclideanSpace.single (0 : Fin 1) (1 - δ / 2)) 0 = 1 - δ / 2 := by simp
      rw [unitInterval_mem_iff, hx0]
      have hd : 0 < δ := hδ0
      constructor <;> linarith
    · have hy0 : (EuclideanSpace.single (0 : Fin 1) (δ / 2)) 0 = δ / 2 := by simp
      rw [unitInterval_mem_iff, hy0]
      have hd : 0 < δ := hδ0
      constructor <;> linarith
    · intro h
      have hx0 : (EuclideanSpace.single (0 : Fin 1) (1 - δ / 2)) 0 = 1 - δ / 2 := by simp
      have hy0 : (EuclideanSpace.single (0 : Fin 1) (δ / 2)) 0 = δ / 2 := by simp
      have h' := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h
      rw [hx0, hy0] at h'
      linarith
    · rw [eq_comm]
      have hx0 : (EuclideanSpace.single (0 : Fin 1) (1 - δ / 2)) 0 = 1 - δ / 2 := by simp
      have hy0 : (EuclideanSpace.single (0 : Fin 1) (δ / 2)) 0 = δ / 2 := by simp
      simp only [hx0, hy0]
      have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (1 - δ / 2) -
          EuclideanSpace.single (0 : Fin 1) (δ / 2)‖ = |1 - δ / 2 - δ / 2| := by
        rw [unitInterval_norm_sub]
        simp
      rw [hnorm, show (1 - δ / 2) - δ / 2 = 1 - δ by ring]
      have hpos : 0 < 1 - δ := by linarith
      rw [abs_of_pos hpos, div_rpow_half_self hpos.le]

/-- **`x ∈ C^{0,1/2}((0,1))`**。 -/
theorem holderOn_unitInterval_id :
    HolderOn unitIntervalU (1 / 2) (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
  holderOn_of_holderSeminorm_lt_top (by rw [holderSeminorm_unitInterval_id]; norm_num)

/-! ### `u₂(x) = √x + x` 的半范数 `= 2` -/

/-- **`[√x + x]_{C^{0,1/2}((0,1))} = 2`**（`section-01.tex:280`）。 -/
theorem holderSeminorm_unitInterval_sqrt_add :
    holderSeminorm unitIntervalU (1 / 2)
      (fun x : EuclideanSpace ℝ (Fin 1) => Real.sqrt (x 0) + x 0) = 2 := by
  rw [holderSeminorm_eq_sSup]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro b ⟨r, ⟨x, hx, y, hy, hxy, hr⟩, rfl⟩
    have hle : r ≤ 2 := by
      rw [hr, unitInterval_norm_sub]
      rw [unitInterval_mem_iff] at hx hy
      have hnum : |Real.sqrt (x 0) + x 0 - (Real.sqrt (y 0) + y 0)|
          ≤ Real.sqrt |x 0 - y 0| + |x 0 - y 0| := by
        have h1 : Real.sqrt (x 0) + x 0 - (Real.sqrt (y 0) + y 0)
            = (Real.sqrt (x 0) - Real.sqrt (y 0)) + (x 0 - y 0) := by ring
        rw [h1]
        exact le_trans (abs_add_le _ _)
          (add_le_add (abs_sqrt_sub_sqrt_le hx.1.le hy.1.le) le_rfl)
      rcases eq_or_lt_of_le (abs_nonneg (x 0 - y 0)) with h0 | hpos
      · rw [← h0]; simp
      · have ht1 : |x 0 - y 0| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
        have hden : 0 < |x 0 - y 0| ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
        calc |Real.sqrt (x 0) + x 0 - (Real.sqrt (y 0) + y 0)| / |x 0 - y 0| ^ (1 / 2 : ℝ)
            ≤ (Real.sqrt |x 0 - y 0| + |x 0 - y 0|) / |x 0 - y 0| ^ (1 / 2 : ℝ) :=
              div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (abs_nonneg _) _)
          _ = (|x 0 - y 0| ^ (1 / 2 : ℝ) + |x 0 - y 0|) / |x 0 - y 0| ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow]
          _ = 1 + |x 0 - y 0| ^ (1 / 2 : ℝ) := by
              rw [add_div, div_self (ne_of_gt hden), div_rpow_half_self hpos.le]
          _ ≤ 1 + 1 := by
              have hle' := Real.rpow_le_rpow hpos.le ht1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
              rw [Real.one_rpow] at hle'
              linarith
          _ = 2 := by norm_num
    calc ENNReal.ofReal r ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hle
      _ = 2 := by norm_num
  · -- 下界：`x = 1 - δ/2`、`y = δ/2` 的比值 `→ 2`
    set f : ℝ → ℝ := fun δ =>
      (Real.sqrt (1 - δ / 2) - Real.sqrt (δ / 2) + (1 - δ)) / (1 - δ) ^ (1 / 2 : ℝ) with hf
    have hcont : ContinuousAt f 0 := by
      have h1 : ContinuousAt (fun δ : ℝ => Real.sqrt (1 - δ / 2)) 0 := by fun_prop
      have h2 : ContinuousAt (fun δ : ℝ => Real.sqrt (δ / 2)) 0 := by fun_prop
      have h3 : ContinuousAt (fun δ : ℝ => (1 - δ)) 0 := by fun_prop
      have h4 : ContinuousAt (fun y : ℝ => y ^ (1 / 2 : ℝ)) ((fun δ : ℝ => 1 - δ) 0) :=
        Real.continuousAt_rpow_const ((fun δ : ℝ => 1 - δ) 0) (1 / 2 : ℝ) (Or.inl (by norm_num))
      have h5 : ContinuousAt (fun δ : ℝ => (1 - δ) ^ (1 / 2 : ℝ)) 0 := by
        have h := h4.comp h3
        simpa [Function.comp_def] using h
      have h6 : ((fun δ : ℝ => (1 - δ) ^ (1 / 2 : ℝ)) 0) ≠ 0 := by simp
      exact ((h1.sub h2).add h3).div h5 h6
    have hlim0 : Tendsto f (𝓝 0) (𝓝 2) := by
      rw [ContinuousAt] at hcont
      have h2 : f 0 = 2 := by
        simp only [hf]
        norm_num
      rwa [h2] at hcont
    have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal (f δ)) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
      have h5 : Tendsto (fun δ : ℝ => ENNReal.ofReal (f δ)) (𝓝 0) (𝓝 (ENNReal.ofReal 2)) :=
        (ENNReal.continuous_ofReal.tendsto (2 : ℝ)).comp hlim0
      have h6 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h6]
      exact h5.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with δ hδ0 hδ1
    have hd : 0 < δ := hδ0
    refine le_sSup ⟨f δ, ⟨EuclideanSpace.single 0 (1 - δ / 2), ?_,
      EuclideanSpace.single 0 (δ / 2), ?_, ?_, ?_⟩, rfl⟩
    · have hx0 : (EuclideanSpace.single (0 : Fin 1) (1 - δ / 2)) 0 = 1 - δ / 2 := by simp
      rw [unitInterval_mem_iff, hx0]
      constructor <;> linarith
    · have hy0 : (EuclideanSpace.single (0 : Fin 1) (δ / 2)) 0 = δ / 2 := by simp
      rw [unitInterval_mem_iff, hy0]
      constructor <;> linarith
    · intro h
      have hx0 : (EuclideanSpace.single (0 : Fin 1) (1 - δ / 2)) 0 = 1 - δ / 2 := by simp
      have hy0 : (EuclideanSpace.single (0 : Fin 1) (δ / 2)) 0 = δ / 2 := by simp
      have h' := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h
      rw [hx0, hy0] at h'
      linarith
    · rw [eq_comm]
      have hx0 : (EuclideanSpace.single (0 : Fin 1) (1 - δ / 2)) 0 = 1 - δ / 2 := by simp
      have hy0 : (EuclideanSpace.single (0 : Fin 1) (δ / 2)) 0 = δ / 2 := by simp
      simp only [hx0, hy0]
      have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (1 - δ / 2) -
          EuclideanSpace.single (0 : Fin 1) (δ / 2)‖ = |1 - δ / 2 - δ / 2| := by
        rw [unitInterval_norm_sub]
        simp
      rw [hnorm, show (1 - δ / 2) - δ / 2 = 1 - δ by ring]
      have hpos : 0 < 1 - δ := by linarith
      have hAB : 0 < (Real.sqrt (1 - δ / 2) + (1 - δ / 2)) - (Real.sqrt (δ / 2) + δ / 2) := by
        have h1 : Real.sqrt (δ / 2) ≤ Real.sqrt (1 - δ / 2) := by
          refine Real.sqrt_le_sqrt ?_
          linarith
        nlinarith [Real.sqrt_nonneg (δ / 2), Real.sqrt_nonneg (1 - δ / 2)]
      rw [abs_of_pos hpos, abs_of_pos hAB]
      rw [show (Real.sqrt (1 - δ / 2) + (1 - δ / 2)) - (Real.sqrt (δ / 2) + δ / 2)
          = Real.sqrt (1 - δ / 2) - Real.sqrt (δ / 2) + (1 - δ) by ring]

/-- **`√x + x ∈ C^{0,1/2}((0,1))`**。 -/
theorem holderOn_unitInterval_sqrt_add :
    HolderOn unitIntervalU (1 / 2)
      (fun x : EuclideanSpace ℝ (Fin 1) => Real.sqrt (x 0) + x 0) :=
  holderOn_of_holderSeminorm_lt_top
    (by rw [holderSeminorm_unitInterval_sqrt_add]; norm_num)

end LeanProject.PDE
