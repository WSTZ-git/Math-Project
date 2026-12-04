import MathNote.PDE.Trace.TraceLayer8

/-!
# `traceOperatorCore_kernel` 的 `⇐` 方向：加强层估计除以 `δ^p`

本文件处理三项分解中的**第三项** `(∂ᵢζ_δ) a`：由 `|∂ᵢζ_δ| ≤ L_τ/δ`，
`∫_U |(∂ᵢζ) a|^q ≤ (L_τ/δ)^q ∫_{U ∩ {d<3δ}} |a|^q`，再用全局边界层估计
（`trace_lintegral_layer_le`，参数取 `3δ`）得

`∫_{U∩{d<3δ}}|a|^q ≤ Σ_j 2^{q-1}[ (1+L_j)3δ·c·ε^q + ((1+L_j)3δ)^q (m+1)^{q-1} J ]`

（`ε^q = ∫_{∂U}|a|^q dσ`、`J = ∫_{U∩{d<Δ}} Σ_k|∂_k a|^q`）。乘以 `(L_τ/δ)^q` 后：

* 第一项 `≤ Σ_j 2^{q-1} c (L_τ^q 3(1+L_j)) · δ`（用 `δ^{1-q} ε^q ≤ δ`）；
* 第二项 `= Σ_j 2^{q-1} ((L_τ 3(1+L_j))^q) (m+1)^{q-1} · J`。

于是整个第三项被 `K₁ · ofReal δ + K₂ · J` 控制，`K₁`、`K₂` 是与 `δ` 无关的有限常数，
从而随 `δ → 0`、`J → 0` 而趋于零。这正是「加强层估计 ÷ `δ^p`」的定量形式。

## 本文件内容

1. 实变量 `rpow` 恒等式：`(a/δ)^q = a^q δ^{-q}`、`δ^{-q} δ = δ^{1-q}`，以及两条系数不等式；
2. 常数 `traceTwoConst`、`traceK1`、`traceK2`（有限性）；
3. `trace_deriv_boundary_term_le` / `trace_deriv_interior_term_le`：两条系数估计；
4. `trace_lintegral_cutoff_deriv_le`：`∫_U |(∂ᵢζ_δ) a|^q ≤ K₁ · ofReal δ + K₂ · J`。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal NNReal Pointwise BigOperators

namespace LeanProject.PDE

variable {m : ℕ}

/-! ## 一、实变量 `rpow` 恒等式 -/

/-- `(a/δ)^q = a^q · δ^{-q}`。 -/
theorem trace_div_rpow {a δ q : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    (a / δ) ^ q = a ^ q * δ ^ (-q) := by
  rw [Real.div_rpow ha hδ.le, Real.rpow_neg hδ.le, div_eq_mul_inv]

/-- `δ^{-q} · δ = δ^{1-q}`（`δ > 0`）。 -/
theorem trace_rpow_neg_mul_self {δ q : ℝ} (hδ : 0 < δ) : δ ^ (-q) * δ = δ ^ (1 - q) := by
  have h := Real.rpow_add hδ (-q) 1
  rw [Real.rpow_one] at h
  rw [← h]
  ring_nf

/-- **系数不等式（边界项）**：
`(L_τ/δ)^q · ((1+L)3δ) · ε^q ≤ L_τ^q · 3(1+L) · δ`（`0 ≤ ε ≤ δ`、`q ≥ 0`）。 -/
theorem trace_deriv_layer_term_one_le {Lτ L δ ε q : ℝ} (hLτ : 0 ≤ Lτ) (hL : 0 ≤ L)
    (hδ : 0 < δ) (hq : 0 ≤ q) (hε0 : 0 ≤ ε) (hεδ : ε ≤ δ) :
    (Lτ / δ) ^ q * ((1 + L) * (3 * δ)) * ε ^ q ≤ Lτ ^ q * (3 * (1 + L)) * δ := by
  have hK : 0 ≤ Lτ ^ q * (3 * (1 + L)) := by positivity
  have hbase : (Lτ / δ) ^ q * ((1 + L) * (3 * δ)) * ε ^ q
      = Lτ ^ q * (3 * (1 + L)) * (δ ^ (-q) * δ) * ε ^ q := by
    rw [trace_div_rpow hLτ hδ]
    ring
  rw [hbase, trace_rpow_neg_mul_self hδ]
  have h1 := trace_rpow_one_sub_mul_rpow_le hq hδ hε0 hεδ
  calc Lτ ^ q * (3 * (1 + L)) * δ ^ (1 - q) * ε ^ q
      = Lτ ^ q * (3 * (1 + L)) * (δ ^ (1 - q) * ε ^ q) := by ring
    _ ≤ Lτ ^ q * (3 * (1 + L)) * δ := mul_le_mul_of_nonneg_left h1 hK

/-- **系数恒等式（内部项）**：`(L_τ/δ)^q · ((1+L)3δ)^q = (L_τ · 3(1+L))^q`。 -/
theorem trace_deriv_layer_term_two_eq {Lτ L δ q : ℝ} (hLτ : 0 ≤ Lτ) (hL : 0 ≤ L)
    (hδ : 0 < δ) :
    (Lτ / δ) ^ q * ((1 + L) * (3 * δ)) ^ q = (Lτ * (3 * (1 + L))) ^ q := by
  rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ Lτ / δ)
    (by positivity : (0 : ℝ) ≤ (1 + L) * (3 * δ))]
  congr 1
  field_simp

/-! ## 二、常数 `K₁`、`K₂` -/

/-- 系数 `2^{q-1}`。 -/
noncomputable def traceTwoConst (p : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (2 ^ (p.toReal - 1))

theorem traceTwoConst_lt_top (p : ℝ≥0∞) : traceTwoConst p < ⊤ := ENNReal.ofReal_lt_top

/-- 第三项估计中 `ofReal δ` 的系数。 -/
noncomputable def traceK1 {m : ℕ} {U : Set (traceRn (m + 1))} (C : traceChartCover U)
    (L : C.ι → ℝ≥0) (Lτ : ℝ≥0) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ j : C.ι, traceTwoConst p * traceHausdorffFactor m *
    ENNReal.ofReal ((Lτ : ℝ) ^ p.toReal * (3 * (1 + (L j : ℝ))))

/-- 第三项估计中 `J` 的系数。 -/
noncomputable def traceK2 {m : ℕ} {U : Set (traceRn (m + 1))} (C : traceChartCover U)
    (L : C.ι → ℝ≥0) (Lτ : ℝ≥0) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ j : C.ι, traceTwoConst p *
    ENNReal.ofReal (((Lτ : ℝ) * (3 * (1 + (L j : ℝ)))) ^ p.toReal) *
    (((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1))

theorem traceK1_lt_top {U : Set (traceRn (m + 1))} (C : traceChartCover U)
    (L : C.ι → ℝ≥0) (Lτ : ℝ≥0) (p : ℝ≥0∞) : traceK1 C L Lτ p < ⊤ := by
  rw [traceK1, ENNReal.sum_lt_top]
  intro j _
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (traceTwoConst_lt_top p)
    (traceHausdorffFactor_ne_top m).lt_top) ENNReal.ofReal_lt_top

theorem traceK2_lt_top {U : Set (traceRn (m + 1))} (C : traceChartCover U)
    (L : C.ι → ℝ≥0) (Lτ : ℝ≥0) (p : ℝ≥0∞) (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    traceK2 C L Lτ p < ⊤ := by
  have hq : 0 ≤ p.toReal - 1 := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simp only [ENNReal.toReal_one] at h1
    linarith
  rw [traceK2, ENNReal.sum_lt_top]
  intro j _
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (traceTwoConst_lt_top p)
    ENNReal.ofReal_lt_top) (ENNReal.rpow_lt_top_of_nonneg hq (by simp))

/-! ## 三、两条系数估计 -/

/-- **边界项的系数估计**：`(L_τ/δ)^q · (B · (c · E)) ≤ c · ofReal(L_τ^q·3(1+L)) · ofReal δ`，
其中 `B = ofReal((1+L)3δ)`、`E = ofReal(ε^q)`。 -/
theorem trace_deriv_boundary_term_le {Lτ L δ ε q : ℝ} (hLτ : 0 ≤ Lτ) (hL : 0 ≤ L)
    (hδ : 0 < δ) (hq : 0 ≤ q) (hε0 : 0 ≤ ε) (hεδ : ε ≤ δ) {c : ℝ≥0∞} :
    ENNReal.ofReal ((Lτ / δ) ^ q) *
        (ENNReal.ofReal ((1 + L) * (3 * δ)) * (c * ENNReal.ofReal (ε ^ q)))
      ≤ c * ENNReal.ofReal (Lτ ^ q * (3 * (1 + L))) * ENNReal.ofReal δ := by
  have hreal := trace_deriv_layer_term_one_le hLτ hL hδ hq hε0 hεδ
  have hABE : ENNReal.ofReal ((Lτ / δ) ^ q) * ENNReal.ofReal ((1 + L) * (3 * δ))
        * ENNReal.ofReal (ε ^ q)
      = ENNReal.ofReal ((Lτ / δ) ^ q * ((1 + L) * (3 * δ)) * ε ^ q) := by
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (Lτ / δ) ^ q),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (Lτ / δ) ^ q * ((1 + L) * (3 * δ)))]
  have hstep : ENNReal.ofReal ((Lτ / δ) ^ q) *
        (ENNReal.ofReal ((1 + L) * (3 * δ)) * (c * ENNReal.ofReal (ε ^ q)))
      = c * (ENNReal.ofReal ((Lτ / δ) ^ q) * ENNReal.ofReal ((1 + L) * (3 * δ))
          * ENNReal.ofReal (ε ^ q)) := by
    ac_rfl
  rw [hstep, hABE]
  calc c * ENNReal.ofReal ((Lτ / δ) ^ q * ((1 + L) * (3 * δ)) * ε ^ q)
      ≤ c * ENNReal.ofReal (Lτ ^ q * (3 * (1 + L)) * δ) :=
        mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hreal) bot_le
    _ = c * ENNReal.ofReal (Lτ ^ q * (3 * (1 + L))) * ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Lτ ^ q * (3 * (1 + L)))]
        ac_rfl

/-- **内部项的系数估计**：
`(L_τ/δ)^q · (F · (D · J)) ≤ ofReal((L_τ·3(1+L))^q) · D · J`，
其中 `F = ofReal(((1+L)3δ)^q)`。 -/
theorem trace_deriv_interior_term_le {Lτ L δ q : ℝ} (hLτ : 0 ≤ Lτ) (hL : 0 ≤ L)
    (hδ : 0 < δ) {D J : ℝ≥0∞} :
    ENNReal.ofReal ((Lτ / δ) ^ q) *
        (ENNReal.ofReal (((1 + L) * (3 * δ)) ^ q) * (D * J))
      ≤ ENNReal.ofReal ((Lτ * (3 * (1 + L))) ^ q) * (D * J) := by
  have hreal := trace_deriv_layer_term_two_eq (q := q) (Lτ := Lτ) (L := L) hLτ hL hδ
  have hAF : ENNReal.ofReal ((Lτ / δ) ^ q) * ENNReal.ofReal (((1 + L) * (3 * δ)) ^ q)
      = ENNReal.ofReal ((Lτ / δ) ^ q * ((1 + L) * (3 * δ)) ^ q) := by
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (Lτ / δ) ^ q)]
  have hstep : ENNReal.ofReal ((Lτ / δ) ^ q) *
        (ENNReal.ofReal (((1 + L) * (3 * δ)) ^ q) * (D * J))
      = (ENNReal.ofReal ((Lτ / δ) ^ q) * ENNReal.ofReal (((1 + L) * (3 * δ)) ^ q)) * (D * J) := by
    ac_rfl
  rw [hstep, hAF, hreal]

/-! ## 四、第三项的总估计 -/

set_option maxHeartbeats 3000000 in
/-- **第三项（`(∂ᵢζ_δ) a`）的总估计**。

设 `C` 是 `∂U` 的有限拉平覆盖，`L_j` 是第 `j` 张卡拉平函数的 Lipschitz 常数，
`δ > 0` 满足几何条件 `(2+L_j)·3δ ≤ r_j/4`，`Δ ≥ (1+L_j)·3δ`，`a` 是 `C¹` 函数，
`ε^q = ∫_{∂U}|a|^q dσ` 且 `0 ≤ ε ≤ δ`。则

`∫_U |(∂ᵢζ_δ) a|^q ≤ K₁ · δ + K₂ · ∫_{U ∩ {d<Δ}} Σ_k|∂_k a|^q`，

其中 `K₁`、`K₂` 是与 `δ`（以及 `a`、`ε`）**无关**的有限常数。

证明：先由 `|∂ᵢζ_δ| ≤ L_τ/δ` 得 `(L_τ/δ)^q ∫_{U∩{d<3δ}}|a|^q`，再用全局边界层估计
（参数 `3δ`）展开，最后逐卡用 `trace_deriv_boundary_term_le`（`δ^{1-q}ε^q ≤ δ`）与
`trace_deriv_interior_term_le`（`(L_τ/δ)^q((1+L)3δ)^q = (L_τ 3(1+L))^q`）。 -/
theorem trace_lintegral_cutoff_deriv_le {U : Set (traceRn (m + 1))} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hptop : p ≠ ⊤) (C : traceChartCover U) (hU : IsOpen U) (hUc : Uᶜ.Nonempty)
    (L : C.ι → ℝ≥0)
    (hL : ∀ j, LipschitzOnWith (L j) (C.f j)
      (Metric.closedBall (0 : traceRn (m + 1)) (‖C.e j (C.x j)‖ + C.r j)))
    {Lτ : ℝ≥0} (hLτ : LipschitzWith Lτ Real.smoothTransition) (i : Fin (m + 1))
    {δ Δ : ℝ} (hδ : 0 < δ) (hδL : ∀ j, (2 + (L j : ℝ)) * (3 * δ) ≤ C.r j / 4)
    (hΔ : ∀ j, (1 + (L j : ℝ)) * (3 * δ) ≤ Δ)
    {a : traceRn (m + 1) → ℝ} (ha : ContDiff ℝ 1 a) {ε : ℝ} (hε0 : 0 ≤ ε) (hεδ : ε ≤ δ)
    (hBmass : (∫⁻ z in frontier U, ENNReal.ofReal |a z| ^ p.toReal ∂(traceSurfaceMeasure U))
      = ENNReal.ofReal (ε ^ p.toReal)) :
    (∫⁻ x in U, ENNReal.ofReal |iterDeriv (traceCutoff U δ hδ) [i] x * a x| ^ p.toReal)
      ≤ traceK1 C L Lτ p * ENNReal.ofReal δ
        + traceK2 C L Lτ p *
            (∫⁻ z in U ∩ {z : traceRn (m + 1) | traceBndDist U z < Δ}, traceJetDensity p a z) := by
  classical
  have hq : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hδ3 : (0 : ℝ) < 3 * δ := by linarith
  have hLτ0 : (0 : ℝ) ≤ (Lτ : ℝ) := Lτ.coe_nonneg
  set J : ℝ≥0∞ := ∫⁻ z in U ∩ {z : traceRn (m + 1) | traceBndDist U z < Δ},
    traceJetDensity p a z with hJ
  -- 层估计（参数取 `3δ`）
  have hlayer : (∫⁻ z in U ∩ {z : traceRn (m + 1) | traceBndDist U z < 3 * δ},
        ENNReal.ofReal |a z| ^ p.toReal)
      ≤ ∑ j : C.ι, traceTwoConst p * (ENNReal.ofReal ((1 + (L j : ℝ)) * (3 * δ)) * (traceHausdorffFactor m * ENNReal.ofReal (ε ^ p.toReal)) + ENNReal.ofReal (((1 + (L j : ℝ)) * (3 * δ)) ^ p.toReal) * ((((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1)) * J)) := by
    have h := trace_lintegral_layer_le (p := p) hp hptop C hU hUc L hL ha hδ3 hδL hΔ
    rw [hBmass] at h
    simpa only [traceTwoConst, hJ] using h
  -- 基础界
  have hbase := trace_lintegral_cutoff_deriv_mul_le (p := p) hp0 hptop hU hδ hLτ i (y := a)
  -- 逐卡
  have hj : ∀ j : C.ι,
      ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) * (traceTwoConst p * (ENNReal.ofReal ((1 + (L j : ℝ)) * (3 * δ)) * (traceHausdorffFactor m * ENNReal.ofReal (ε ^ p.toReal)) + ENNReal.ofReal (((1 + (L j : ℝ)) * (3 * δ)) ^ p.toReal) * ((((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1)) * J)))
      ≤ (traceTwoConst p * traceHausdorffFactor m * ENNReal.ofReal ((Lτ : ℝ) ^ p.toReal * (3 * (1 + (L j : ℝ))))) * ENNReal.ofReal δ + (traceTwoConst p * ENNReal.ofReal (((Lτ : ℝ) * (3 * (1 + (L j : ℝ)))) ^ p.toReal) * (((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1))) * J := by
    intro j
    have hLj : (0 : ℝ) ≤ (L j : ℝ) := (L j).coe_nonneg
    have hP := trace_deriv_boundary_term_le (q := p.toReal) (c := traceHausdorffFactor m)
      (Lτ := (Lτ : ℝ)) (L := (L j : ℝ)) hLτ0 hLj hδ hq hε0 hεδ
    have hQ := trace_deriv_interior_term_le (q := p.toReal)
      (D := (((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1))) (J := J) (Lτ := (Lτ : ℝ)) (L := (L j : ℝ)) hLτ0 hLj hδ
    have e1 : ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) * (traceTwoConst p * (ENNReal.ofReal ((1 + (L j : ℝ)) * (3 * δ)) * (traceHausdorffFactor m * ENNReal.ofReal (ε ^ p.toReal)) + ENNReal.ofReal (((1 + (L j : ℝ)) * (3 * δ)) ^ p.toReal) * ((((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1)) * J))) = traceTwoConst p * (ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) * (ENNReal.ofReal ((1 + (L j : ℝ)) * (3 * δ)) * (traceHausdorffFactor m * ENNReal.ofReal (ε ^ p.toReal))) + ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) * (ENNReal.ofReal (((1 + (L j : ℝ)) * (3 * δ)) ^ p.toReal) * ((((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1)) * J))) := by
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal)) (traceTwoConst p), mul_assoc, mul_add, mul_add]
    have e2 : traceTwoConst p * (traceHausdorffFactor m * ENNReal.ofReal ((Lτ : ℝ) ^ p.toReal * (3 * (1 + (L j : ℝ)))) * ENNReal.ofReal δ)
        = (traceTwoConst p * traceHausdorffFactor m * ENNReal.ofReal ((Lτ : ℝ) ^ p.toReal * (3 * (1 + (L j : ℝ))))) * ENNReal.ofReal δ := by
      rw [← mul_assoc, ← mul_assoc]
    have e3 : traceTwoConst p * (ENNReal.ofReal (((Lτ : ℝ) * (3 * (1 + (L j : ℝ)))) ^ p.toReal) * ((((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1)) * J)) = (traceTwoConst p * ENNReal.ofReal (((Lτ : ℝ) * (3 * (1 + (L j : ℝ)))) ^ p.toReal) * (((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1))) * J := by
      rw [← mul_assoc, ← mul_assoc]
    calc ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) * (traceTwoConst p * (ENNReal.ofReal ((1 + (L j : ℝ)) * (3 * δ)) * (traceHausdorffFactor m * ENNReal.ofReal (ε ^ p.toReal)) + ENNReal.ofReal (((1 + (L j : ℝ)) * (3 * δ)) ^ p.toReal) * ((((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1)) * J)))
        = traceTwoConst p * (ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) * (ENNReal.ofReal ((1 + (L j : ℝ)) * (3 * δ)) * (traceHausdorffFactor m * ENNReal.ofReal (ε ^ p.toReal))) + ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) * (ENNReal.ofReal (((1 + (L j : ℝ)) * (3 * δ)) ^ p.toReal) * ((((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1)) * J))) := e1
      _ = traceTwoConst p * (ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) * (ENNReal.ofReal ((1 + (L j : ℝ)) * (3 * δ)) * (traceHausdorffFactor m * ENNReal.ofReal (ε ^ p.toReal)))) + traceTwoConst p * (ENNReal.ofReal (((Lτ : ℝ) / δ) ^ p.toReal) * (ENNReal.ofReal (((1 + (L j : ℝ)) * (3 * δ)) ^ p.toReal) * ((((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1)) * J))) := mul_add _ _ _
      _ ≤ traceTwoConst p * (traceHausdorffFactor m * ENNReal.ofReal ((Lτ : ℝ) ^ p.toReal * (3 * (1 + (L j : ℝ)))) * ENNReal.ofReal δ) + traceTwoConst p * (ENNReal.ofReal (((Lτ : ℝ) * (3 * (1 + (L j : ℝ)))) ^ p.toReal) * ((((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1)) * J)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left hP bot_le
          · exact mul_le_mul_of_nonneg_left hQ bot_le
      _ = (traceTwoConst p * traceHausdorffFactor m * ENNReal.ofReal ((Lτ : ℝ) ^ p.toReal * (3 * (1 + (L j : ℝ))))) * ENNReal.ofReal δ + (traceTwoConst p * ENNReal.ofReal (((Lτ : ℝ) * (3 * (1 + (L j : ℝ)))) ^ p.toReal) * (((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1))) * J := by
          rw [e2, e3]
  refine hbase.trans ?_
  refine (mul_le_mul_of_nonneg_left hlayer bot_le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  exact le_of_eq (by simp only [traceK1, traceK2])

end LeanProject.PDE
