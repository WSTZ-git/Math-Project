import MathNote.PDE.WeakDeriv.Ch05DensePole
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.Tools.LpComplete

/-!
# `example:ch05-稠密点奇异`（一）：级数解的 `L^p` 归属与奇点集的零测性

对应 LaTeX：`Chapter-05/section-02.tex:1038`–`1280`，
`\label{example:ch05-稠密点奇异}`。

## 数学设定

`U ⊆ B⁰(0,1)` 可测、`{r_k}_{k≥1} ⊆ U` 可数稠密、`α > 0`、`1 ≤ p < ∞` 且 `α p < n`。

* `f_k(x) := ‖x - r_k‖^{-α}`（在 `x = r_k` 处按 `Real.rpow` 的约定取 `0`，与原文一致）；
* `u_m := ∑_{k≤m} 2^{-k} f_k`（即本文件的 `polePartial`）；
* `w := ⨆_m ofReal (u_m)`（本文件的 `poleSup`，对应原文的 `lim_m u_m ∈ [0,+∞]`）；
* `N := {r_k} ∪ {x ∈ U : w(x) = +∞}`（本文件的 `poleNullSet`）。

## 本块（5a）的内容

证明 `volume N = 0`。路线与原文一致：

1. 平移不变性 + 单调性把 `∫_U ‖f_k‖^p` 压到 `∫_{B⁰(0,2)} ‖y‖^{-αp}`（与 `k` 无关的常数 `C`）；
2. 有限和的 Minkowski 不等式（`eLpNorm_sum_le`）给 `‖u_m‖_{L^p(U)} ≤ 2·C^{1/p}`；
3. Beppo Levi（`lintegral_iSup`）给 `∫_U w^p = ⨆_m ∫_U u_m^p ≤ (2 C^{1/p})^p < ∞`；
4. 于是 `w < +∞` 几乎处处，`{x ∈ U : w(x) = +∞}` 零测；`{r_k}` 可数故零测。

## 与原文的偏差（有意为之）

* 原文 `:1074`–`1086` 显式算出常数
  `C_0 = (n α(n) 2^{n-αp}/(n-αp))^{1/p}`。本形式化**不显式计算**该常数：
  只需它与 `k` 无关且有限，故直接取 `C := ∫_{B⁰(0,2)} ‖y‖^{-αp}`。
* 原文验证的是 `p` 有限情形。本块同样要求 `p ≠ ⊤`（`p = ⊤` 分支见文末 `TODO`）。

## 原文三处错误

见 `Ch05DensePole.lean` 文件头的逐条记录（`:1176` 缺负号、`:1274` 半径应为 `ρ/n`、
`:1276` 极限写法）。本文件不复述。

## 后续内容（5b–5d）与主定理

本文件在 5a 之后继续给出：

* 5b `poleU_unboundedOn`：`u` 在 `U` 的每个非空开子集上无界（原文 `:1258`–`:1278`）；
* 5c `memLp_poleU`：`u ∈ L^p(U)`（原文 `:1120`）；
* 5d 步骤 1–3 `extHasWeakDerivOn_poleF_poleG` / `memLp_poleG`：`D_i f_k = g_{k,i}`；
* 5d 步骤 4 `extHasWeakDerivOn_polePartial_poleVPartial`：`D_i u_m = v_{m,i}`；
* 5d 步骤 5–6 `eLpNorm_poleVPartial_sub_le` / `exists_memLp_tendsto_poleVPartial`：
  尾部 Cauchy 估计与 `L^p` 极限 `v`；
* 5d 步骤 7 `extHasWeakDerivOn_poleU`：`∫_U u D_iφ = -∫_U v φ`（过极限）；
* 5d 步骤 8 `extMemWkpOnLoc_poleU`：`u ∈ W^{1,p}_{loc}(U)`；
* 收尾 `example_ch05_densePole`：`u ∈ W^{1,p}_{loc}(U)` **且** `u` 在每个非空开子集上无界。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 2000000

/-! ## 基本对象 -/

/-- 极点核 `f_k(x) = ‖x - r_k‖^{-α}`。

在 `x = r_k` 处 `‖x - r_k‖ = 0`，而 `Real.rpow` 在底数 `0`、指数非零时取 `0`，
故 `f_k(r_k) = 0`，与原文 `:1055`–`1059` 的分段定义一致。 -/
noncomputable def poleF (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => ‖x - r k‖ ^ (-α)

/-- 级数的第 `k` 项：`2^{-k} f_k`。 -/
noncomputable def poleTerm (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => (1 / 2 : ℝ) ^ k * poleF r α k x

/-- 部分和 `u_m = ∑_{k≤m} 2^{-k} f_k`（原文 `:1063`）。 -/
noncomputable def polePartial (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m : ℕ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  ∑ k ∈ Finset.range (m + 1), poleTerm r α k

/-- `w := ⨆_m u_m`，取值于 `ℝ≥0∞`（原文 `:1099` 的 `lim_m u_m ∈ [0,+∞]`）。

用 `⨆` 而不是 `Tendsto`：`u_m` 单调递增，取上确界与取极限等价，而上确界
在 `ℝ≥0∞` 里无需任何收敛性假设。 -/
noncomputable def poleSup (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
  fun x => ⨆ m, ENNReal.ofReal (polePartial r α m x)

/-- `N := {r_k : k} ∪ {x ∈ U : w(x) = +∞}`（原文 `:1109`–`1111`）。 -/
def poleNullSet (U : Set (EuclideanSpace ℝ (Fin n)))
    (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range r ∪ ({x | poleSup r α x = ⊤} ∩ U)

/-! ## 逐点性质 -/

theorem poleF_nonneg (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ poleF r α k x :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem poleTerm_nonneg (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ poleTerm r α k x :=
  mul_nonneg (by positivity) (poleF_nonneg r α k x)

theorem polePartial_eq_sum (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polePartial r α m x
      = ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k * poleF r α k x := by
  simp only [polePartial, poleTerm, Finset.sum_apply]

theorem polePartial_nonneg (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ polePartial r α m x := by
  rw [polePartial_eq_sum]
  exact Finset.sum_nonneg fun k _ => poleTerm_nonneg r α k x

theorem polePartial_mono (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Monotone (polePartial r α) := by
  intro m m' hmm' x
  rw [polePartial_eq_sum, polePartial_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact Finset.range_subset_range.mpr (by omega)
  · intro k _ _; exact poleTerm_nonneg r α k x

/-- 每个单项被部分和从下方控制（`m` 项落在 `range (m+1)` 内）。 -/
theorem poleTerm_le_polePartial (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : poleTerm r α m x ≤ polePartial r α m x := by
  rw [polePartial_eq_sum]
  exact Finset.single_le_sum (f := fun k => (1 / 2 : ℝ) ^ k * poleF r α k x)
    (fun k _ => poleTerm_nonneg r α k x) (Finset.mem_range.mpr (by omega))

/-- 部分和被 `w` 从下方控制。 -/
theorem ofReal_polePartial_le_poleSup (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (polePartial r α m x) ≤ poleSup r α x :=
  le_iSup (fun m => ENNReal.ofReal (polePartial r α m x)) m

/-- 单项被 `w` 从下方控制：`2^{-m} f_m ≤ w`。 -/
theorem ofReal_poleTerm_le_poleSup (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (poleTerm r α m x) ≤ poleSup r α x :=
  (ENNReal.ofReal_le_ofReal (poleTerm_le_polePartial r α m x)).trans
    (ofReal_polePartial_le_poleSup r α m x)

/-! ## 可测性 -/

theorem measurable_poleF (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (k : ℕ) :
    Measurable (poleF r α k) := by
  unfold poleF
  measurability

theorem measurable_polePartial (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m : ℕ) :
    Measurable (polePartial r α m) := by
  have h : polePartial r α m
      = fun x => ∑ k ∈ Finset.range (m + 1), poleTerm r α k x := by
    funext x
    simp only [polePartial, Finset.sum_apply]
  rw [h]
  exact Finset.measurable_sum _ (f := poleTerm r α) fun k _ =>
    measurable_const.mul (measurable_poleF r α k)

theorem measurable_poleSup (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Measurable (poleSup r α) := by
  unfold poleSup
  exact Measurable.iSup fun m =>
    ENNReal.measurable_ofReal.comp (measurable_polePartial r α m)

/-! ## 工具：球的平移不变性与径向幂函数的可积性 -/

/-- 球上「减去中心」的平移：`∫_{B(a,R)} G(x-a) = ∫_{B(0,R)} G`。 -/
theorem lintegral_ball_sub_right (R : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ x in Metric.ball a R, G (x - a) = ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, G y := by
  rw [← lintegral_indicator measurableSet_ball (fun x => G (x - a))]
  rw [← lintegral_indicator measurableSet_ball G]
  rw [← lintegral_sub_right_eq_self
    (fun y => (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator G y) a]
  refine lintegral_congr fun x => ?_
  simp only [Set.indicator, Metric.mem_ball, dist_eq_norm, sub_zero]

/-- `‖x‖^β` 在任意半径的球上可积（`β > -n`，`n ≥ 1`）。

`integrableOn_ball_norm_rpow`（`SobolevBasic.lean:605`）只覆盖单位球；这里把半径放开。 -/
theorem integrableOn_ball_norm_rpow' {β : ℝ} (hn : 1 ≤ n) (hβ : -(n : ℝ) < β) (R : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ β)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) volume := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  refine integrableOn_ball_of_norm_le_rpow (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
    (f := fun x => ‖x‖ ^ β) (C := 1) (α := -β) (r := R) ?_ ?_ ?_ ?_
  · rw [hfin]; exact hn
  · rw [hfin]; linarith
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul,
      show -(-β) = β by ring]
  · exact (by measurability : Measurable fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ β)
      |>.aestronglyMeasurable

/-- 几何级数的部分和：`∑_{k<n} (1/2)^k = 2 - 2·(1/2)^n`。 -/
theorem geom_half_eq (m : ℕ) :
    ∑ k ∈ Finset.range m, ((1 : ℝ) / 2) ^ k = 2 - 2 * ((1 : ℝ) / 2) ^ m := by
  induction m with
  | zero => simp
  | succ p ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

/-- `∑_{k<n} (1/2)^k ≤ 2`。 -/
theorem geom_half_sum_le_two (m : ℕ) :
    ∑ k ∈ Finset.range m, ((1 : ℝ) / 2) ^ k ≤ 2 := by
  rw [geom_half_eq]
  have : (0 : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ m := by positivity
  linarith

/-! ## 单项的 `L^p` 估计 -/

/-- `∫_U ‖f_k‖^s` 被与 `k` 无关的常数控制（`s = p.toReal`）。

原文 `:1072`–`1087` 对 `p` 的情形：平移 `y = x - r_k` 把 `U` 送进 `B⁰(0,2)`，
再用极坐标算 `∫_{B⁰(0,2)} ‖y‖^{-αp}`。这里「极坐标」换成
`integrableOn_ball_of_norm_le_rpow`（一般 `β > -n` 即可积）。 -/
theorem lintegral_poleF_rpow_le {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α s : ℝ} (hs : 0 < s)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (k : ℕ) :
    ∫⁻ x in U, ‖poleF r α k x‖ₑ ^ s
      ≤ ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
          ENNReal.ofReal (‖y‖ ^ (-α * s)) := by
  have hUball : U ⊆ Metric.ball (r k) 2 := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖x‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hU hx
    have h2 : ‖r k‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hU (hr k)
    calc ‖x - r k‖ ≤ ‖x‖ + ‖r k‖ := norm_sub_le x (r k)
      _ < 2 := by linarith
  have hpt : ∀ x, ‖poleF r α k x‖ₑ ^ s = ENNReal.ofReal (‖x - r k‖ ^ (-α * s)) := by
    intro x
    have h1 : ‖poleF r α k x‖ₑ = ENNReal.ofReal (‖x - r k‖ ^ (-α)) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (poleF_nonneg r α k x)]
      rfl
    rw [h1, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg (x - r k)) _) hs.le,
      ← Real.rpow_mul (norm_nonneg (x - r k))]
  calc ∫⁻ x in U, ‖poleF r α k x‖ₑ ^ s
      = ∫⁻ x in U, ENNReal.ofReal (‖x - r k‖ ^ (-α * s)) := lintegral_congr hpt
    _ ≤ ∫⁻ x in Metric.ball (r k) 2, ENNReal.ofReal (‖x - r k‖ ^ (-α * s)) :=
        lintegral_mono_set hUball
    _ = ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
          ENNReal.ofReal (‖y‖ ^ (-α * s)) :=
        lintegral_ball_sub_right 2 (r k) (fun y => ENNReal.ofReal (‖y‖ ^ (-α * s)))

/-- 常数 `C := ∫_{B⁰(0,2)} ‖y‖^{-αs}` 有限。 -/
theorem lintegral_ball_ofReal_norm_rpow_lt_top {α s : ℝ} (hn : 1 ≤ n) (hαs : α * s < (n : ℝ)) :
    (∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
        ENNReal.ofReal (‖y‖ ^ (-α * s))) < ⊤ := by
  have hβ : -(n : ℝ) < -α * s := by linarith
  have hInt : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ (-α * s))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) volume :=
    integrableOn_ball_norm_rpow' hn hβ 2
  exact Integrable.lintegral_lt_top hInt

/-! ## 上确界的 `s` 次幂与积分交换 -/

/-- `(⨆ a_i)^s = ⨆ (a_i)^s`（`s > 0`）。 -/
theorem ENNReal_rpow_iSup {ι : Type*} {a : ι → ℝ≥0∞} {s : ℝ} (hs : 0 < s) :
    (⨆ i, a i) ^ s = ⨆ i, (a i) ^ s := by
  refine le_antisymm ?_ ?_
  · have h1 : (⨆ i, a i) ≤ (⨆ i, (a i) ^ s) ^ (1 / s) := by
      refine iSup_le fun i => ?_
      calc a i = ((a i) ^ s) ^ (1 / s) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one]
        _ ≤ (⨆ i, (a i) ^ s) ^ (1 / s) :=
            ENNReal.rpow_le_rpow (le_iSup (fun i => (a i) ^ s) i) (by positivity)
    calc (⨆ i, a i) ^ s ≤ ((⨆ i, (a i) ^ s) ^ (1 / s)) ^ s :=
          ENNReal.rpow_le_rpow h1 hs.le
      _ = ⨆ i, (a i) ^ s := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one]
  · exact iSup_le fun i => ENNReal.rpow_le_rpow (le_iSup a i) hs.le

/-- `eLpNorm` 的 `s` 次幂等于 `∫⁻ ‖f‖^s`（`s = p.toReal`，`p` 有限非零）。 -/
theorem rpow_eLpNorm_eq_lintegral {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞} {s : ℝ}
    (hs : 0 < s) (hsp : s = p.toReal) (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    (hf : AEStronglyMeasurable f (volume.restrict U)) :
    (eLpNorm f p (volume.restrict U)) ^ s = ∫⁻ x in U, ‖f x‖ₑ ^ s := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf, ← hsp, ← ENNReal.rpow_mul,
    one_div_mul_cancel hs.ne', ENNReal.rpow_one]

/-- 单项的 `eLpNorm` 界：由 `∫⁻ ‖f_k‖^s ≤ C` 得 `‖f_k‖_{L^p} ≤ C^{1/s}`。 -/
theorem eLpNorm_poleF_le {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞} {s : ℝ} {C : ℝ≥0∞}
    (hs : 0 < s) (hsp : s = p.toReal) (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    (hC : ∀ k, ∫⁻ x in U, ‖poleF r α k x‖ₑ ^ s ≤ C) (k : ℕ) :
    eLpNorm (poleF r α k) p (volume.restrict U) ≤ C ^ (1 / s) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
    (measurable_poleF r α k).aestronglyMeasurable, ← hsp]
  exact ENNReal.rpow_le_rpow (hC k) (by positivity)

/-- 部分和的 `eLpNorm` 界（Minkowski 不等式，原文 `:1088`–`1095`）。 -/
theorem eLpNorm_polePartial_le {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {K : ℝ≥0∞}
    (hK : ∀ k, eLpNorm (poleF r α k) p (volume.restrict U) ≤ K) (m : ℕ) :
    eLpNorm (polePartial r α m) p (volume.restrict U) ≤ ENNReal.ofReal 2 * K := by
  classical
  have hEq : polePartial r α m = ∑ k ∈ Finset.range (m + 1), poleTerm r α k := rfl
  rw [hEq]
  refine (eLpNorm_sum_le (p := p) (μ := volume.restrict U)
    (s := Finset.range (m + 1)) (f := poleTerm r α) hp).trans ?_
  calc ∑ k ∈ Finset.range (m + 1), eLpNorm (poleTerm r α k) p (volume.restrict U)
      = ∑ k ∈ Finset.range (m + 1),
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * eLpNorm (poleF r α k) p (volume.restrict U) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show poleTerm r α k = ((1 / 2 : ℝ) ^ k) • (poleF r α k) from rfl,
          eLpNorm_const_smul]
        congr 1
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k)]
    _ ≤ ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * K :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_right (hK k) (ENNReal.ofReal ((1 / 2 : ℝ) ^ k))
    _ = (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) * K := by
        rw [Finset.sum_mul]
    _ ≤ ENNReal.ofReal 2 * K := by
        have h : (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k))
            ≤ ENNReal.ofReal 2 := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
          exact ENNReal.ofReal_le_ofReal (geom_half_sum_le_two (m + 1))
        calc (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) * K
            = K * (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) :=
              mul_comm _ _
          _ ≤ K * ENNReal.ofReal 2 := mul_le_mul_right h K
          _ = ENNReal.ofReal 2 * K := mul_comm _ _

/-- Beppo Levi：`∫_U w^s = ⨆_m ∫_U u_m^s`（原文 `:1101`–`1106`）。 -/
theorem lintegral_poleSup_rpow {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α s : ℝ} (hs : 0 < s) :
    ∫⁻ x in U, (poleSup r α x) ^ s
      = ⨆ m, ∫⁻ x in U, ENNReal.ofReal (polePartial r α m x) ^ s := by
  have hcongr : (fun x => (poleSup r α x) ^ s)
      = fun x => ⨆ m, ENNReal.ofReal (polePartial r α m x) ^ s := by
    funext x
    rw [poleSup, ENNReal_rpow_iSup hs]
  rw [hcongr, lintegral_iSup]
  · intro m
    exact ENNReal.continuous_rpow_const.measurable.comp
      (ENNReal.measurable_ofReal.comp (measurable_polePartial r α m))
  · intro m m' hmm' x
    exact ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (polePartial_mono r α hmm' x)) hs.le

/-- **5a 的核心估计**：`∫_U w^s < ⊤`（`s = p.toReal`）。

即原文 `:1103`–`1105` 的 `∫_U w^p ≤ C_0^p < ∞`，但常数的具体值不重要。 -/
theorem lintegral_poleSup_rpow_lt_top {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞} {s : ℝ}
    (hs : 0 < s) (hsp : s = p.toReal) (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hα : 0 < α) (hαs : α * s < (n : ℝ)) :
    ∫⁻ x in U, (poleSup r α x) ^ s < ⊤ := by
  have hp0 : p ≠ 0 := by rintro rfl; exact absurd hp (not_le.mpr zero_lt_one)
  have hn : 1 ≤ n := by
    have h0 : (0 : ℝ) < (n : ℝ) := by
      have hpos : (0 : ℝ) < α * s := mul_pos hα hs
      linarith
    have h0' : 0 < n := by exact_mod_cast h0
    omega
  set C : ℝ≥0∞ := ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
      ENNReal.ofReal (‖y‖ ^ (-α * s)) with hC
  have hC_lt : C < ⊤ := lintegral_ball_ofReal_norm_rpow_lt_top hn hαs
  have hFk : ∀ k, ∫⁻ x in U, ‖poleF r α k x‖ₑ ^ s ≤ C := fun k =>
    lintegral_poleF_rpow_le hs hU hr k
  have hK : ∀ k, eLpNorm (poleF r α k) p (volume.restrict U) ≤ C ^ (1 / s) :=
    fun k => eLpNorm_poleF_le hs hsp hp0 hp_top hFk k
  have hUm : ∀ m, eLpNorm (polePartial r α m) p (volume.restrict U)
      ≤ ENNReal.ofReal 2 * C ^ (1 / s) := fun m =>
    eLpNorm_polePartial_le (p := p) hp hK m
  rw [lintegral_poleSup_rpow (r := r) (α := α) (s := s) hs]
  have hstep : ∀ m, ∫⁻ x in U, ENNReal.ofReal (polePartial r α m x) ^ s
      = (eLpNorm (polePartial r α m) p (volume.restrict U)) ^ s := by
    intro m
    rw [rpow_eLpNorm_eq_lintegral (U := U) hs hsp hp0 hp_top
      (measurable_polePartial r α m).aestronglyMeasurable]
    exact lintegral_congr fun x => by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (polePartial_nonneg r α m x)]
  have hbdd : (⨆ m, ∫⁻ x in U, ENNReal.ofReal (polePartial r α m x) ^ s)
      ≤ (ENNReal.ofReal 2 * C ^ (1 / s)) ^ s := by
    refine iSup_le fun m => ?_
    rw [hstep m]
    exact ENNReal.rpow_le_rpow (hUm m) hs.le
  refine lt_of_le_of_lt hbdd (ENNReal.rpow_lt_top_of_nonneg hs.le ?_)
  refine ENNReal.mul_ne_top (by simp) ?_
  exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) hC_lt.ne).ne

/-! ## `volume N = 0` -/

/-- 奇异集合 `{x ∈ U : w(x) = +∞}` 零测（原文 `:1107`–`1120` 的前半）。 -/
theorem volume_poleSup_eq_top_inter_eq_zero {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUmeas : MeasurableSet U) {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hαp : α * p.toReal < (n : ℝ)) :
    volume ({x | poleSup r α x = ⊤} ∩ U) = 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; exact absurd hp (not_le.mpr zero_lt_one)
  have hs : 0 < p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp
    simpa using lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) h1
  have hlin : ∫⁻ x in U, (poleSup r α x) ^ p.toReal < ⊤ :=
    lintegral_poleSup_rpow_lt_top (p := p) (s := p.toReal) hs rfl hp hp_top hU hr hα hαp
  have hae : ∀ᵐ x ∂(volume.restrict U), poleSup r α x < ⊤ := by
    have h1 : ∀ᵐ x ∂(volume.restrict U), (poleSup r α x) ^ p.toReal < ⊤ :=
      ae_lt_top (ENNReal.continuous_rpow_const.measurable.comp (measurable_poleSup r α)) hlin.ne
    filter_upwards [h1] with x hx
    by_contra hcon
    rw [not_lt] at hcon
    have htop : poleSup r α x = ⊤ := top_le_iff.mp hcon
    exact hx.ne (by rw [htop]; exact ENNReal.rpow_eq_top_iff.mpr (Or.inr ⟨rfl, hs⟩))
  rw [← Measure.restrict_apply' hUmeas]
  have h := ae_iff.mp hae
  have hset : {x : EuclideanSpace ℝ (Fin n) | ¬ poleSup r α x < ⊤}
      = {x : EuclideanSpace ℝ (Fin n) | poleSup r α x = ⊤} := by
    ext x
    show (¬ poleSup r α x < ⊤) ↔ poleSup r α x = ⊤
    exact ⟨fun hx => top_le_iff.mp (not_lt.mp hx), fun hx => by
      rw [hx]; exact not_lt.mpr le_top⟩
  rw [hset] at h
  exact h

/-- **5a 主结论**：`volume N = 0`（原文 `:1109`–`1112`）。

`N = {r_k : k} ∪ {x ∈ U : w(x) = +∞}`：前者可数故零测，后者由
`volume_poleSup_eq_top_inter_eq_zero` 零测。 -/
theorem volume_poleNullSet_eq_zero [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUmeas : MeasurableSet U) {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hαp : α * p.toReal < (n : ℝ)) :
    volume (poleNullSet U r α) = 0 := by
  have h1 : volume (Set.range r) = 0 :=
    Set.Countable.measure_zero (Set.countable_range r) volume
  have h2 : volume ({x | poleSup r α x = ⊤} ∩ U) = 0 :=
    volume_poleSup_eq_top_inter_eq_zero hUmeas hU hr hα hp hp_top hαp
  have hun : poleNullSet U r α = Set.range r ∪ ({x | poleSup r α x = ⊤} ∩ U) := rfl
  rw [hun]
  exact measure_union_null h1 h2

/-! ## 5b：代表元与「每个非空开子集上无界」 -/

/-- 截断代表元 `u`：在 `N` 上取 `0`，在 `N` 外取 `w` 的实数化（原文 `:1113`–`1118`）。 -/
noncomputable def poleU (U : Set (EuclideanSpace ℝ (Fin n)))
    (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ := by
  classical
  exact fun x => if x ∈ poleNullSet U r α then 0 else (poleSup r α x).toReal

theorem poleU_of_notMem {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ poleNullSet U r α) :
    poleU U r α x = (poleSup r α x).toReal := by
  classical
  simp only [poleU, if_neg hx]

theorem measurableSet_poleNullSet {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUmeas : MeasurableSet U) (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    MeasurableSet (poleNullSet U r α) := by
  refine (Set.countable_range r).measurableSet.union ?_
  exact ((measurable_poleSup r α) (measurableSet_singleton ⊤)).inter hUmeas

theorem measurable_poleU {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUmeas : MeasurableSet U) (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Measurable (poleU U r α) := by
  unfold poleU
  exact Measurable.ite (measurableSet_poleNullSet hUmeas r α) measurable_const
    (ENNReal.measurable_toReal.comp (measurable_poleSup r α))

/-- `N` 在 `volume.restrict U` 下几乎处处被避开。 -/
theorem ae_notMem_poleNullSet [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUmeas : MeasurableSet U) {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hαp : α * p.toReal < (n : ℝ)) :
    ∀ᵐ x ∂(volume.restrict U), x ∉ poleNullSet U r α := by
  refine ae_iff.mpr ?_
  have hset : {a : EuclideanSpace ℝ (Fin n) | ¬ a ∉ poleNullSet U r α}
      = poleNullSet U r α := by
    ext x
    simp
  rw [hset, Measure.restrict_apply' hUmeas]
  exact measure_mono_null Set.inter_subset_left
    (volume_poleNullSet_eq_zero hUmeas hU hr hα hp hp_top hαp)

/-- `w` 在 `volume.restrict U` 下几乎处处有限。 -/
theorem ae_lt_top_poleSup {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUmeas : MeasurableSet U) {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hαp : α * p.toReal < (n : ℝ)) :
    ∀ᵐ x ∂(volume.restrict U), poleSup r α x < ⊤ := by
  rw [ae_iff]
  have hset : {x : EuclideanSpace ℝ (Fin n) | ¬ poleSup r α x < ⊤}
      = {x : EuclideanSpace ℝ (Fin n) | poleSup r α x = ⊤} := by
    ext x
    show (¬ poleSup r α x < ⊤) ↔ poleSup r α x = ⊤
    exact ⟨fun hx => top_le_iff.mp (not_lt.mp hx), fun hx => by
      rw [hx]; exact not_lt.mpr le_top⟩
  rw [hset, Measure.restrict_apply' hUmeas]
  exact volume_poleSup_eq_top_inter_eq_zero hUmeas hU hr hα hp hp_top hαp

/-- `u` 与 `w` 的实数化几乎处处一致。 -/
theorem poleU_ofReal_ae {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUmeas : MeasurableSet U) {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hN : ∀ᵐ x ∂(volume.restrict U), x ∉ poleNullSet U r α)
    (hS : ∀ᵐ x ∂(volume.restrict U), poleSup r α x < ⊤) :
    ∀ᵐ x ∂(volume.restrict U), ENNReal.ofReal (poleU U r α x) = poleSup r α x := by
  filter_upwards [hN, hS] with x hxN hxS
  rw [poleU_of_notMem hxN, ENNReal.ofReal_toReal hxS.ne]

/-- 代表元 `u` 非负。 -/
theorem poleU_nonneg (U : Set (EuclideanSpace ℝ (Fin n)))
    (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ poleU U r α x := by
  classical
  unfold poleU
  split_ifs with h
  · exact le_refl 0
  · exact ENNReal.toReal_nonneg

/-- **5b 主结论**：`u` 在 `U` 的每个非空开子集上无界（原文 `:1258`–`1278`）。 -/
theorem poleU_unboundedOn [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUmeas : MeasurableSet U) {r : ℕ → EuclideanSpace ℝ (Fin n)}
    (hdense : ∀ x ∈ U, ∀ ε > 0, ∃ k, dist (r k) x < ε)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hαp : α * p.toReal < (n : ℝ)) :
    ∀ (V : Set (EuclideanSpace ℝ (Fin n))), IsOpen V → V ⊆ U → V.Nonempty →
      ∀ M : ℝ, ∃ x ∈ V, M < poleU U r α x := by
  have hN : volume (poleNullSet U r α) = 0 :=
    volume_poleNullSet_eq_zero hUmeas hU hr hα hp hp_top hαp
  refine unboundedOn_of_null_pole_dense (n := n) (U := U) (r := r)
    (N := poleNullSet U r α) (u := poleU U r α) (c := fun m => (1 / 2 : ℝ) ^ m)
    (α := α) hdense hN ?_ ?_ hα ?_
  · intro k
    exact Set.mem_union_left _ (Set.mem_range_self k)
  · intro m
    positivity
  · intro x hxU hxN m
    have hxS : poleSup r α x ≠ ⊤ := by
      intro hcon
      exact hxN (Set.mem_union_right _ (Set.mem_inter hcon hxU))
    have hle : ENNReal.ofReal (poleTerm r α m x) ≤ poleSup r α x :=
      ofReal_poleTerm_le_poleSup r α m x
    have h1 : poleTerm r α m x ≤ (poleSup r α x).toReal := by
      have h2 := ENNReal.toReal_mono hxS hle
      rwa [ENNReal.toReal_ofReal (poleTerm_nonneg r α m x)] at h2
    have hval : poleTerm r α m x = (1 / 2 : ℝ) ^ m * dist x (r m) ^ (-α) := by
      simp only [poleTerm, poleF, dist_eq_norm]
    rw [poleU_of_notMem hxN, ← hval]
    exact h1

/-! ## 5c：`u ∈ L^p` -/

/-- **5c-1**：代表元 `u` 属于 `L^p(U)`（原文 `:1120`）。 -/
theorem memLp_poleU [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUmeas : MeasurableSet U) {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hαp : α * p.toReal < (n : ℝ)) :
    MemLp (poleU U r α) p (volume.restrict U) := by
  have hp0 : p ≠ 0 := by rintro rfl; exact absurd hp (not_le.mpr zero_lt_one)
  have hs : 0 < p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp
    simpa using lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) h1
  have haep := poleU_ofReal_ae hUmeas
    (ae_notMem_poleNullSet hUmeas hU hr hα hp hp_top hαp)
    (ae_lt_top_poleSup hUmeas hU hr hα hp hp_top hαp)
  have hlin : ∫⁻ x in U, (poleSup r α x) ^ p.toReal < ⊤ :=
    lintegral_poleSup_rpow_lt_top (p := p) (s := p.toReal) hs rfl hp hp_top hU hr hα hαp
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top
      (measurable_poleU hUmeas r α).aestronglyMeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlin
  filter_upwards [haep] with x hx
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (poleU_nonneg U r α x), ← hx]

/-! ## 5d-(i)：把 `radial_hasWeakDeriv` 的假设放宽到 `α + 1 < n` -/

/-- **径向奇异函数的弱导数（`α + 1 < n` 版本）**：`∇(‖x‖^{-α}) = -α ‖x‖^{-α-2} x`。

`SobolevBasic.lean:440` 的 `radial_hasWeakDeriv` 假设 `α < n/2 - 1`，这只是 `p = 2` 时的
`(α+1)p < n`。但 `HasWeakDeriv` 与 `p` 无关，而原证明体只在开头由该假设推出
`α + 1 < n`（`hα1n`），其余部分只用到 `hα1n` 与 `-n < -α`。因此整段证明可按更弱的
假设 `α + 1 < n` 重放。本文件不改 `SobolevBasic.lean`（它被其他线路依赖）。 -/
theorem radial_hasWeakDeriv_of_lt [NeZero n] {α : ℝ} (hα : 0 < α)
    (hα1 : α + 1 < (n : ℝ)) (i : Fin n) :
    HasWeakDeriv (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α))
      (fun x => -α * ‖x‖ ^ (-α - 2) * x i) i := by
  have hα1n : α + 1 < (n : ℝ) := hα1
  have hαn : -(n : ℝ) < -α := by linarith
  have hlocu : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α)) volume :=
    locallyIntegrable_norm_rpow (n := n) hαn
  have hlocg : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) => -α * ‖x‖ ^ (-α - 2) * x i)
      volume := locallyIntegrable_grad_norm_rpow (n := n) hα hα1n i
  have hlocb : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) => α * ‖x‖ ^ (-α - 1))
      volume := by
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    refine locallyIntegrable_of_norm_le_rpow (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
      (f := fun x => α * ‖x‖ ^ (-α - 1)) (C := α) (α := α + 1) ?_ ?_ ?_ ?_
    · rw [hfin]; exact hn1
    · rw [hfin]; exact hα1n
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ α * ‖x‖ ^ (-α - 1))]
      have hexp : (-(α + 1) : ℝ) = -α - 1 := by ring
      rw [hexp]
    · have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => α * ‖x‖ ^ (-α - 1)) := by
        measurability
      exact hm.aestronglyMeasurable
  refine ⟨hlocu, hlocg, ?_⟩
  intro φ hφ hc
  classical
  -- 检验函数的坐标导数
  have hφd_cont : Continuous
      (fun x : EuclideanSpace ℝ (Fin n) => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    continuous_fderiv_apply hφ _
  have hφd_supp : HasCompactSupport
      (fun x : EuclideanSpace ℝ (Fin n) => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    hasCompactSupport_fderiv_apply hc _
  -- 支配函数可积
  have hint_u : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖x‖ ^ (-α) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
    simpa only [smul_eq_mul] using
      hlocu.integrable_smul_right_of_hasCompactSupport hφd_cont hφd_supp
  have hint_b1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖x‖ ^ (-α) * |(fderiv ℝ φ x) (EuclideanSpace.single i 1)|) := by
    refine hint_u.abs.congr ?_
    filter_upwards with x
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  have hint_g : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (α * ‖x‖ ^ (-α - 1)) * φ x) := by
    simpa only [smul_eq_mul] using
      hlocb.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
  have hint_b2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (α * ‖x‖ ^ (-α - 1)) * |φ x|) := by
    refine hint_g.abs.congr ?_
    filter_upwards with x
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ α * ‖x‖ ^ (-α - 1))]
  -- 几乎处处 `x ≠ 0`
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp
  -- 核关于 `ε` 的连续性
  have hcontKer : ∀ ε : ℝ, 0 < ε → Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2)) := by
    intro ε hε
    rw [continuous_iff_continuousAt]
    intro x
    have hb : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 + ε ^ 2) x := by
      fun_prop
    exact hb.rpow_const (Or.inl (by positivity))
  have hcontKer' : ∀ ε : ℝ, 0 < ε → Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      (-α / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1) * (2 * x i)) := by
    intro ε hε
    rw [continuous_iff_continuousAt]
    intro x
    have hb : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 + ε ^ 2) x := by
      fun_prop
    have hr : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) =>
        (‖y‖ ^ 2 + ε ^ 2) ^ (-α / 2 - 1)) x :=
      hb.rpow_const (Or.inl (by positivity))
    have hxi : Continuous (fun y : EuclideanSpace ℝ (Fin n) => (2 : ℝ) * y i) := by fun_prop
    exact ((continuousAt_const.mul hr).mul hxi.continuousAt)
  -- 序列
  set e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with he
  have hepos : ∀ k, 0 < e k := by
    intro k
    simp only [he]
    positivity
  have he0 : Filter.Tendsto e Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [he] using h1
  -- 左端收敛
  have hL : Filter.Tendsto (fun k : ℕ => ∫ x, (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2) *
      (fderiv ℝ φ x) (EuclideanSpace.single i 1)) Filter.atTop
      (𝓝 (∫ x, ‖x‖ ^ (-α) * (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
    refine tendsto_integral_of_dominated_convergence (μ := volume)
      (fun x => ‖x‖ ^ (-α) * |(fderiv ℝ φ x) (EuclideanSpace.single i 1)|)
      (fun k => (hcontKer (e k) (hepos k)).aestronglyMeasurable.mul hφd_cont.aestronglyMeasurable)
      hint_b1 (fun k => ?_) ?_
    · filter_upwards [hae] with x hx
      have hle : (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2) ≤ ‖x‖ ^ (-α) := by
        have hmono : (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2) ≤ (‖x‖ ^ 2) ^ (-α / 2) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos (norm_pos_iff.mpr hx) 2)
            (by nlinarith [sq_nonneg (e k)]) (by linarith)
        rwa [norm_sq_rpow_eq, show 2 * (-α / 2) = -α by ring] at hmono
      have hnn : (0 : ℝ) ≤ (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2) :=
        Real.rpow_nonneg (by positivity) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    · filter_upwards [hae] with x hx
      have h1 : Filter.Tendsto (fun k : ℕ => (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2)) Filter.atTop
          (𝓝 (‖x‖ ^ (-α))) :=
        (tendsto_radial_smooth (n := n) hx).comp he0
      exact h1.mul tendsto_const_nhds
  -- 右端收敛
  have hR : Filter.Tendsto (fun k : ℕ => ∫ x, ((-α / 2) * (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2 - 1)
      * (2 * x i)) * φ x) Filter.atTop
      (𝓝 (∫ x, (-α * ‖x‖ ^ (-α - 2) * x i) * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (μ := volume)
      (fun x => (α * ‖x‖ ^ (-α - 1)) * |φ x|)
      (fun k => (hcontKer' (e k) (hepos k)).aestronglyMeasurable.mul
        hφ.continuous.aestronglyMeasurable)
      hint_b2 (fun k => ?_) ?_
    · filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_iterDeriv_radial_le (n := n) hα (hepos k) i x) (le_refl _)
        (abs_nonneg _) (by positivity)
    · filter_upwards [hae] with x hx
      have h1 : Filter.Tendsto (fun k : ℕ =>
          (-α / 2) * (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2 - 1) * (2 * x i)) Filter.atTop
          (𝓝 (-α * ‖x‖ ^ (-α - 2) * x i)) :=
        (tendsto_iterDeriv_radial (n := n) i hx).comp he0
      exact h1.mul tendsto_const_nhds
  -- 每个 `ε` 的弱导数恒等式
  have hkey : ∀ k : ℕ, (∫ x, (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2) *
      (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      = -∫ x, (((-α / 2) * (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2 - 1) * (2 * x i)) * φ x) := by
    intro k
    have hwd := hasWeakDeriv_of_contDiff (contDiff_radial_smooth (n := n) (α := α) (hepos k)) i
    have h := hwd.integral_eq_neg hφ hc
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) =>
          (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) =>
            (‖y‖ ^ 2 + (e k) ^ 2) ^ (-α / 2)) x) (EuclideanSpace.single i 1) * φ x)
        = fun x => ((-α / 2) * (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2 - 1) * (2 * x i)) * φ x := by
      funext x
      rw [show (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) =>
            (‖y‖ ^ 2 + (e k) ^ 2) ^ (-α / 2)) x) (EuclideanSpace.single i 1)
          = iterDeriv (fun y : EuclideanSpace ℝ (Fin n) =>
            (‖y‖ ^ 2 + (e k) ^ 2) ^ (-α / 2)) [i] x from rfl,
        iterDeriv_radial_smooth (hepos k) i x]
    rw [hfun] at h
    exact h
  have hEq : (fun k : ℕ => -∫ x, (((-α / 2) * (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2 - 1)
      * (2 * x i)) * φ x))
      = fun k : ℕ => ∫ x, (‖x‖ ^ 2 + (e k) ^ 2) ^ (-α / 2) *
          (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    funext k
    rw [hkey k]
  rw [← hEq] at hL
  exact tendsto_nhds_unique hL hR.neg

/-! ## 5d-(ii)：局部弱导数与平移

目标层是 `extHasWeakDerivOn`（`Extension.lean:4913`），其定义**不含** `LocallyIntegrable`
要求：`∀ φ, ContDiff ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
∫ u ∂ᵢφ = -∫ g φ`。因此平移引理只需积分恒等式，无需 local integrability 的平移
（mathlib 中没有 `LocallyIntegrable.comp_sub_right`，全局版本会卡住）。 -/

/-- 平移后支撑的变换：`tsupport (φ ∘ (·+a)) = (·-a) '' tsupport φ`。

手证而非猜名字：`(·-a)` 与 `(·+a)` 互为连续逆，两侧用闭包刻画。 -/
theorem tsupport_comp_add_right {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (a : EuclideanSpace ℝ (Fin n)) :
    tsupport (fun z : EuclideanSpace ℝ (Fin n) => φ (z + a))
      = (fun z : EuclideanSpace ℝ (Fin n) => z - a) '' tsupport φ := by
  have hsupp : Function.support (fun z : EuclideanSpace ℝ (Fin n) => φ (z + a))
      = (fun z : EuclideanSpace ℝ (Fin n) => z - a) '' Function.support φ := by
    ext z
    simp only [Function.mem_support, Set.mem_image]
    constructor
    · intro hz; exact ⟨z + a, hz, by abel⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  have hpre : (fun z : EuclideanSpace ℝ (Fin n) => z - a) '' Function.support φ
      = (fun z : EuclideanSpace ℝ (Fin n) => z + a) ⁻¹' Function.support φ := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hz; exact ⟨z + a, hz, by abel⟩
  have hcl : (fun z : EuclideanSpace ℝ (Fin n) => z - a) '' closure (Function.support φ)
      = (fun z : EuclideanSpace ℝ (Fin n) => z + a) ⁻¹' closure (Function.support φ) := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hz; exact ⟨z + a, hz, by abel⟩
  rw [tsupport, hsupp, hpre, tsupport]
  refine subset_antisymm ?_ ?_
  · -- `closure P ⊆ Q`，把 `Q` 换成闭的 `(·+a) ⁻¹' closure s`
    rw [hcl]
    exact closure_minimal (fun z hz => subset_closure hz) (isClosed_closure.preimage (by fun_prop))
  · -- `Q ⊆ closure P`，连续像的闭包包含
    have h := image_closure_subset_closure_image
      (f := fun z : EuclideanSpace ℝ (Fin n) => z - a)
      (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin n) => z - a)
      (s := Function.support φ)
    rw [hpre] at h
    exact h

/-- 平移后试验函数的紧支撑。 -/
theorem hasCompactSupport_comp_add_right {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : HasCompactSupport φ) (a : EuclideanSpace ℝ (Fin n)) :
    HasCompactSupport (fun z => φ (z + a)) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun z => z + a
      invFun := fun z => z - a
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h := hc.comp_homeomorph e
  simpa [e, Function.comp_def] using h

/-- **局部弱导数的平移不变性**：`u` 在 `Ω - a` 上的局部弱导数，平移后给出
`u (· - a)` 在 `Ω` 上的局部弱导数。 -/
theorem extHasWeakDerivOn_comp_sub_right {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n} {a : EuclideanSpace ℝ (Fin n)}
    (h : extHasWeakDerivOn u g ((fun y : EuclideanSpace ℝ (Fin n) => y - a) '' Ω) i) :
    extHasWeakDerivOn (fun x => u (x - a)) (fun x => g (x - a)) Ω i := by
  intro φ hφ hc hsub
  have hψc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => φ (y + a)) :=
    hφ.comp (by fun_prop)
  have hψs : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) => φ (y + a)) :=
    hasCompactSupport_comp_add_right hc a
  have hψsub : tsupport (fun y : EuclideanSpace ℝ (Fin n) => φ (y + a))
      ⊆ (fun y : EuclideanSpace ℝ (Fin n) => y - a) '' Ω := by
    rw [tsupport_comp_add_right a]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, hsub hw, rfl⟩
  have hkey := h (fun y => φ (y + a)) hψc hψs hψsub
  -- 链式法则：`∂ᵢ(φ ∘ (·+a)) y = ∂ᵢφ (y+a)`
  have hderiv : ∀ y : EuclideanSpace ℝ (Fin n),
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => φ (z + a)) y)
          (EuclideanSpace.single i 1)
        = (fderiv ℝ φ (y + a)) (EuclideanSpace.single i 1) := by
    intro y
    have hgc : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => z + a) y
        = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      have h1 := fderiv_add_const (𝕜 := ℝ) (f := id) (x := y) (c := a)
      simpa using h1
    have h2 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => φ (z + a)) y
        = (fderiv ℝ φ (y + a)).comp
            (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => z + a) y) :=
      fderiv_comp y (hφ.differentiable (by simp)).differentiableAt (by fun_prop)
    rw [h2, hgc]
    simp
  -- 两端换元 `x ↦ x - a`
  have hL : ∫ x, u (x - a) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ y, u y * (fderiv ℝ (fun z => φ (z + a)) y) (EuclideanSpace.single i 1) := by
    rw [← integral_sub_right_eq_self
      (fun y => u y * (fderiv ℝ (fun z => φ (z + a)) y) (EuclideanSpace.single i 1)) a]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [hderiv (x - a), show x - a + a = x from by abel]
  have hR : ∫ x, g (x - a) * φ x
      = ∫ y, g y * (fun z => φ (z + a)) y := by
    rw [← integral_sub_right_eq_self (fun y => g y * φ (y + a)) a]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [show x - a + a = x from by abel]
  rw [hL, hR]
  exact hkey

/-! ## 5d-(iii)：`u_m → u` 于 `L^p(U)`

原文 `:1122`–`:1134`：在 `U ∖ N` 上 `0 ≤ u_m ≤ u`、`u_m → u`、`|u - u_m|^p ≤ u^p`，
由控制收敛定理得 `‖u_m - u‖_{L^p} → 0`。

这里用的收敛定理是 `tendsto_lintegral_of_dominated_convergence'`
（`ℝ≥0∞` 值，无需转实值）。 -/

/-- 部分和被代表元从下方控制（几乎处处，逐 `m`）。 -/
theorem ae_polePartial_le_poleU [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUmeas : MeasurableSet U) {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hαp : α * p.toReal < (n : ℝ)) :
    ∀ᵐ x ∂(volume.restrict U), ∀ m, polePartial r α m x ≤ poleU U r α x := by
  have hN := ae_notMem_poleNullSet hUmeas hU hr hα hp hp_top hαp
  have hS := ae_lt_top_poleSup hUmeas hU hr hα hp hp_top hαp
  filter_upwards [hN, hS] with x hxN hxS m
  rw [poleU_of_notMem hxN]
  have hle : ENNReal.ofReal (polePartial r α m x) ≤ poleSup r α x :=
    ofReal_polePartial_le_poleSup r α m x
  have h2 := ENNReal.toReal_mono hxS.ne hle
  rwa [ENNReal.toReal_ofReal (polePartial_nonneg r α m x)] at h2

/-- 部分和逐点收敛到代表元（几乎处处）。 -/
theorem tendsto_polePartial_ae [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUmeas : MeasurableSet U) {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hαp : α * p.toReal < (n : ℝ)) :
    ∀ᵐ x ∂(volume.restrict U),
      Tendsto (fun m => polePartial r α m x) atTop (𝓝 (poleU U r α x)) := by
  have hN := ae_notMem_poleNullSet hUmeas hU hr hα hp hp_top hαp
  have hS := ae_lt_top_poleSup hUmeas hU hr hα hp hp_top hαp
  filter_upwards [hN, hS] with x hxN hxS
  rw [poleU_of_notMem hxN]
  have hmono : Monotone (fun m => ENNReal.ofReal (polePartial r α m x)) :=
    fun m m' hmm' => ENNReal.ofReal_le_ofReal (polePartial_mono r α hmm' x)
  have hbdd : BddAbove (Set.range fun m => ENNReal.ofReal (polePartial r α m x)) :=
    ⟨poleSup r α x, by rintro _ ⟨m, rfl⟩; exact ofReal_polePartial_le_poleSup r α m x⟩
  have h1 : Tendsto (fun m => ENNReal.ofReal (polePartial r α m x)) atTop
      (𝓝 (poleSup r α x)) := by
    have h := tendsto_atTop_ciSup hmono hbdd
    simpa only [poleSup] using h
  have h2 : Tendsto (fun m => ENNReal.toReal (ENNReal.ofReal (polePartial r α m x))) atTop
      (𝓝 (ENNReal.toReal (poleSup r α x))) :=
    (ENNReal.continuousAt_toReal hxS.ne).tendsto.comp h1
  have h3 : (fun m => ENNReal.toReal (ENNReal.ofReal (polePartial r α m x)))
      = fun m => polePartial r α m x := by
    funext m
    exact ENNReal.toReal_ofReal (polePartial_nonneg r α m x)
  rw [h3] at h2
  exact h2

/-- **5c-2 / 5d-(iii)**：`u_m → u` 于 `L^p(U)`（`p` 有限）。 -/
theorem tendsto_eLpNorm_polePartial_sub_poleU [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUmeas : MeasurableSet U) {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hαp : α * p.toReal < (n : ℝ)) :
    Tendsto (fun m => eLpNorm (polePartial r α m - poleU U r α) p (volume.restrict U))
      atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := by rintro rfl; exact absurd hp (not_le.mpr zero_lt_one)
  have hs : 0 < p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp
    simpa using lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) h1
  have hlin : ∫⁻ x in U, (poleSup r α x) ^ p.toReal < ⊤ :=
    lintegral_poleSup_rpow_lt_top (p := p) (s := p.toReal) hs rfl hp hp_top hU hr hα hαp
  have hN := ae_notMem_poleNullSet hUmeas hU hr hα hp hp_top hαp
  have hS := ae_lt_top_poleSup hUmeas hU hr hα hp hp_top hαp
  have hle := ae_polePartial_le_poleU hUmeas hU hr hα hp hp_top hαp
  have hconv := tendsto_polePartial_ae hUmeas hU hr hα hp hp_top hαp
  have haep := poleU_ofReal_ae hUmeas hN hS
  -- 控制函数与逐点收敛
  set F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun m x => ENNReal.ofReal (poleU U r α x - polePartial r α m x) ^ p.toReal with hF
  have hFmeas : ∀ m, AEMeasurable (F m) (volume.restrict U) := by
    intro m
    have hm : Measurable (poleU U r α - polePartial r α m) :=
      (measurable_poleU hUmeas r α).sub (measurable_polePartial r α m)
    exact ((ENNReal.continuous_rpow_const.measurable.comp
      (ENNReal.measurable_ofReal.comp hm))).aemeasurable
  have hFle : ∀ m, F m ≤ᵐ[volume.restrict U]
      fun x => (poleSup r α x) ^ p.toReal := by
    intro m
    filter_upwards [hle, haep] with x hx hxof
    simp only [hF]
    refine ENNReal.rpow_le_rpow ?_ hs.le
    calc ENNReal.ofReal (poleU U r α x - polePartial r α m x)
        ≤ ENNReal.ofReal (poleU U r α x) :=
          ENNReal.ofReal_le_ofReal (by linarith [hx m, polePartial_nonneg r α m x])
      _ = poleSup r α x := hxof
  have hFconv : ∀ᵐ x ∂(volume.restrict U), Tendsto (fun m => F m x) atTop (𝓝 0) := by
    filter_upwards [hconv] with x hxc
    have h1 : Tendsto (fun m => poleU U r α x - polePartial r α m x) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := poleU U r α x)).sub hxc
      simpa using h
    have h2 : Tendsto (fun m => ENNReal.ofReal (poleU U r α x - polePartial r α m x))
        atTop (𝓝 0) := by
      have h := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp h1
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h
    have h3 := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto (0 : ℝ≥0∞) |>.comp h2
    simpa only [Function.comp_def, hF, ENNReal.zero_rpow_of_pos hs] using h3
  -- 控制收敛
  have hDCT : Tendsto (fun m => ∫⁻ x, F m x ∂(volume.restrict U)) atTop
      (𝓝 (∫⁻ x, (0 : ℝ≥0∞) ∂(volume.restrict U))) :=
    tendsto_lintegral_of_dominated_convergence' (fun x => (poleSup r α x) ^ p.toReal)
      hFmeas hFle hlin.ne hFconv
  have hDCT0 : Tendsto (fun m => ∫⁻ x, F m x ∂(volume.restrict U)) atTop (𝓝 0) := by
    simpa using hDCT
  -- 把 `∫⁻ F m` 换成 `(eLpNorm)^s`
  have hstep : ∀ m, (eLpNorm (polePartial r α m - poleU U r α) p (volume.restrict U))
        ^ p.toReal = ∫⁻ x, F m x ∂(volume.restrict U) := by
    intro m
    rw [rpow_eLpNorm_eq_lintegral (U := U) hs rfl hp0 hp_top
      ((measurable_polePartial r α m).sub (measurable_poleU hUmeas r α)).aestronglyMeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hle] with x hx
    simp only [Pi.sub_apply, hF, Real.eNorm_eq_ofReal_abs,
      abs_of_nonpos (sub_nonpos.mpr (hx m)), neg_sub]
  have hA : Tendsto (fun m => (eLpNorm (polePartial r α m - poleU U r α) p
      (volume.restrict U)) ^ p.toReal) atTop (𝓝 0) := by
    simpa only [hstep] using hDCT0
  -- 开 `s` 次方
  have hlast : Tendsto (fun m => ((eLpNorm (polePartial r α m - poleU U r α) p
      (volume.restrict U)) ^ p.toReal) ^ (1 / p.toReal)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto (0 : ℝ≥0∞) |>.comp hA
    simpa only [Function.comp_def,
      ENNReal.zero_rpow_of_pos (by positivity : (0:ℝ) < 1 / p.toReal)] using h
  have hpow : ∀ m, eLpNorm (polePartial r α m - poleU U r α) p (volume.restrict U)
      = ((eLpNorm (polePartial r α m - poleU U r α) p (volume.restrict U)) ^ p.toReal)
          ^ (1 / p.toReal) := by
    intro m
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one]
  exact Tendsto.congr' (Filter.Eventually.of_forall fun m => (hpow m).symm) hlast

/-! ## 5d-(iv) 步骤 1–3：梯度核 `g_k` 的定义、`L^p` 归属与弱导数

原文 `:1136`–`:1201`：`g_k(x) := -α (x - r_k)/|x - r_k|^{α+2}`，并验证
`D_i f_k = g_{k,i}`（弱意义）与 `‖g_k‖_{L^p(U)} ≤ C₁`。

注意这里出现**比 5a–5c 更强**的假设 `(α + 1) p < n`（原文的 `(α+1)p < n`）：
`f_k` 的 `L^p` 归属只要 `α p < n`，而 `g_k` 的 `L^p` 归属要 `(α+1) p < n`。 -/

/-- 梯度核 `g_k(x) = -α (x - r_k) ‖x - r_k‖^{-α-2}`（第 `i` 个分量）。

即 `radial_hasWeakDeriv_of_lt` 中弱导数在 `x - r_k` 处的取值。 -/
noncomputable def poleG (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (k : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => -α * ‖x - r k‖ ^ (-α - 2) * (x - r k) i

/-- `U ⊆ B⁰(r_k, 2)`（`U ⊆ B⁰(0,1)` 且 `r_k ∈ U`）。 -/
theorem subset_ball_pole [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)}
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U) (k : ℕ) :
    U ⊆ Metric.ball (r k) 2 := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : ‖x‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hU hx
  have h2 : ‖r k‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hU (hr k)
  calc ‖x - r k‖ ≤ ‖x‖ + ‖r k‖ := norm_sub_le x (r k)
    _ < 2 := by linarith

/-- **`g_k` 的 `L^p` 估计**：`∫_U ‖g_k‖^s` 被与 `k` 无关的常数控制。

原文 `:1186`–`:1201`。用 `‖g_k(x)‖ ≤ α ‖x - r_k‖^{-α-1}`（`norm_grad_norm_rpow_le`）
+ 平移不变性，把 `∫_U` 压到 `∫_{B⁰(0,2)}`。 -/
theorem lintegral_poleG_rpow_le [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (k : ℕ) (i : Fin n) :
    ∫⁻ x in U, ‖poleG r α k i x‖ₑ ^ s
      ≤ ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
          ENNReal.ofReal ((α * ‖y‖ ^ (-α - 1)) ^ s) := by
  have hUball := subset_ball_pole hU hr k
  have hpt : ∀ x, ‖poleG r α k i x‖ₑ ^ s
      = ENNReal.ofReal (‖poleG r α k i x‖ ^ s) := by
    intro x
    have h1 : ‖poleG r α k i x‖ₑ = ENNReal.ofReal ‖poleG r α k i x‖ := by
      rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
    rw [h1, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (poleG r α k i x)) hs.le]
  have hbd : ∀ x, ‖poleG r α k i x‖ ≤ α * ‖x - r k‖ ^ (-α - 1) :=
    fun x => norm_grad_norm_rpow_le (n := n) hα i (x - r k)
  have halg : ∀ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal ((α * ‖y‖ ^ (-α - 1)) ^ s)
        = ENNReal.ofReal (α ^ s) * ENNReal.ofReal (‖y‖ ^ ((-α - 1) * s)) := by
    intro y
    have h1 : (α * ‖y‖ ^ (-α - 1)) ^ s = α ^ s * ‖y‖ ^ ((-α - 1) * s) := by
      rw [Real.mul_rpow hα.le (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _)]
    rw [h1, ENNReal.ofReal_mul (Real.rpow_nonneg hα.le s)]
  calc ∫⁻ x in U, ‖poleG r α k i x‖ₑ ^ s
      = ∫⁻ x in U, ENNReal.ofReal (‖poleG r α k i x‖ ^ s) := lintegral_congr hpt
    _ ≤ ∫⁻ x in U, ENNReal.ofReal ((α * ‖x - r k‖ ^ (-α - 1)) ^ s) := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        exact Real.rpow_le_rpow (norm_nonneg _) (hbd x) hs.le
    _ ≤ ∫⁻ x in Metric.ball (r k) 2,
          ENNReal.ofReal ((α * ‖x - r k‖ ^ (-α - 1)) ^ s) := lintegral_mono_set hUball
    _ = ∫⁻ x in Metric.ball (r k) 2,
          ENNReal.ofReal (α ^ s) * ENNReal.ofReal (‖x - r k‖ ^ ((-α - 1) * s)) :=
        lintegral_congr fun x => halg (x - r k)
    _ = ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
          ENNReal.ofReal (α ^ s) * ENNReal.ofReal (‖y‖ ^ ((-α - 1) * s)) :=
        lintegral_ball_sub_right 2 (r k)
          (fun y => ENNReal.ofReal (α ^ s) * ENNReal.ofReal (‖y‖ ^ ((-α - 1) * s)))
    _ = ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
          ENNReal.ofReal ((α * ‖y‖ ^ (-α - 1)) ^ s) :=
        (lintegral_congr fun y => halg y).symm

/-- 上式右端有限（需 `(α+1) s < n`）。 -/
theorem lintegral_ball_ofReal_poleG_lt_top [NeZero n] {α s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hαs : (α + 1) * s < (n : ℝ)) :
    (∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
        ENNReal.ofReal ((α * ‖y‖ ^ (-α - 1)) ^ s)) < ⊤ := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hβ : -(n : ℝ) < (-α - 1) * s := by nlinarith
  have hInt : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ ((-α - 1) * s))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) volume :=
    integrableOn_ball_norm_rpow' hn hβ 2
  have hInt2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) => (α * ‖y‖ ^ (-α - 1)) ^ s)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2)) := by
    have hbase : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        α ^ s * ‖y‖ ^ ((-α - 1) * s))
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2)) :=
      hInt.const_mul (α ^ s)
    refine hbase.congr ?_
    filter_upwards with y
    have h1 : (α * ‖y‖ ^ (-α - 1)) ^ s = α ^ s * ‖y‖ ^ ((-α - 1) * s) := by
      rw [Real.mul_rpow hα.le (Real.rpow_nonneg (norm_nonneg y) _),
        ← Real.rpow_mul (norm_nonneg y)]
    rw [h1]
  exact Integrable.lintegral_lt_top hInt2

/-- **5d-(iv) 步骤 2**：`g_k ∈ L^p(U)`（需 `(α+1) p < n`）。 -/
theorem memLp_poleG [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hαp : (α + 1) * p.toReal < (n : ℝ)) (k : ℕ) (i : Fin n) :
    MemLp (poleG r α k i) p (volume.restrict U) := by
  have hp0 : p ≠ 0 := by rintro rfl; exact absurd hp (not_le.mpr zero_lt_one)
  have hs : 0 < p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp
    simpa using lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) h1
  have hlt : (∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
      ENNReal.ofReal ((α * ‖y‖ ^ (-α - 1)) ^ p.toReal)) < ⊤ :=
    lintegral_ball_ofReal_poleG_lt_top hα hs hαp
  have hm : Measurable (poleG r α k i) := by
    unfold poleG
    measurability
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top hm.aestronglyMeasurable]
  exact lt_of_le_of_lt (lintegral_poleG_rpow_le hα hs hU hr k i) hlt

/-- **5d-(iv) 步骤 3**：`g_{k,i}` 是 `f_k` 在 `U` 上的局部弱偏导数。

由 `radial_hasWeakDeriv_of_lt`（(i)）在 `univ` 上成立，收窄到 `(·-r_k) '' U`，
再用平移不变性（(ii)）拉回 `U`。 -/
theorem extHasWeakDerivOn_poleF_poleG [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : 0 < α) (hα1 : α + 1 < (n : ℝ))
    (k : ℕ) (i : Fin n) :
    extHasWeakDerivOn (poleF r α k) (poleG r α k i) U i := by
  have h0 : extHasWeakDerivOn (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ (-α))
      (fun y : EuclideanSpace ℝ (Fin n) => -α * ‖y‖ ^ (-α - 2) * y i) Set.univ i :=
    extHasWeakDerivOn.of_hasWeakDeriv (radial_hasWeakDeriv_of_lt hα hα1 i)
  have h1 : extHasWeakDerivOn (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ (-α))
      (fun y : EuclideanSpace ℝ (Fin n) => -α * ‖y‖ ^ (-α - 2) * y i)
      ((fun y : EuclideanSpace ℝ (Fin n) => y - r k) '' U) i :=
    h0.mono (Set.subset_univ _)
  have h2 := extHasWeakDerivOn_comp_sub_right (u := fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ (-α))
    (g := fun y : EuclideanSpace ℝ (Fin n) => -α * ‖y‖ ^ (-α - 2) * y i)
    (Ω := U) (a := r k) (i := i) h1
  exact h2

/-- **5d-(iv) 步骤 4 的前置**：`f_k ∈ L^p(U)`（需 `α p < n`）。

5a 已证 `∫⁻ ‖f_k‖^s ≤ C`，这里换成 `MemLp` 形状（步骤 4 的线性性要用）。 -/
theorem memLp_poleF [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hαp : α * p.toReal < (n : ℝ)) (k : ℕ) :
    MemLp (poleF r α k) p (volume.restrict U) := by
  have hp0 : p ≠ 0 := by rintro rfl; exact absurd hp (not_le.mpr zero_lt_one)
  have hs : 0 < p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp
    simpa using lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) h1
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hlt : (∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
      ENNReal.ofReal (‖y‖ ^ (-α * p.toReal))) < ⊤ :=
    lintegral_ball_ofReal_norm_rpow_lt_top hn hαp
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top
      (measurable_poleF r α k).aestronglyMeasurable]
  exact lt_of_le_of_lt (lintegral_poleF_rpow_le hs hU hr k) hlt

/-- `f_k` 在 `U` 上的局部可积性（用于步骤 4 的 `extHasWeakDerivOn` 线性性）。 -/
theorem ext_locallyIntegrableOn_poleF [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hαp : α * p.toReal < (n : ℝ)) (k : ℕ) :
    LocallyIntegrableOn (poleF r α k) U volume :=
  ext_locallyIntegrableOn_of_memLp (memLp_poleF hp hp_top hU hr hαp k) hp

/-- `g_k` 在 `U` 上的局部可积性。 -/
theorem ext_locallyIntegrableOn_poleG [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hαp : (α + 1) * p.toReal < (n : ℝ)) (k : ℕ) (i : Fin n) :
    LocallyIntegrableOn (poleG r α k i) U volume :=
  ext_locallyIntegrableOn_of_memLp (memLp_poleG hα hp hp_top hU hr hαp k i) hp

/-! ## 5d-(iv) 步骤 4：部分和的线性性

原文 `:1202`–`:1207`：由弱导数的线性性，`u_m ∈ W^{1,p}(U)` 且 `D u_m = v_m`。

`integral_finset_sum` / `lintegral_finset_sum` 在本版 mathlib 都**不存在**，
所以这里不用「逐项积分再求和」，而是直接对 `Finset` 归纳，用
`extHasWeakDerivOn.add`（它自带积分线性性）+ 基例 `hasWeakDeriv_zero`。 -/

/-- 梯度部分和 `v_m = ∑_{k≤m} 2^{-k} g_k`（第 `i` 个分量，原文 `:1204`）。 -/
noncomputable def poleVPartial (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m : ℕ)
    (i : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ :=
  ∑ k ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ k) • poleG r α k i

/-- `u_m` 写成加权和（供线性性使用）。 -/
theorem polePartial_eq_weighted_sum (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m : ℕ) :
    polePartial r α m
      = ∑ k ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ k) • poleF r α k := by
  funext x
  simp only [polePartial, poleTerm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- `LocallyIntegrableOn` 对 `Finset` 求和封闭。 -/
theorem ext_locallyIntegrableOn_finset_sum {U : Set (EuclideanSpace ℝ (Fin n))}
    {s : Finset ℕ} {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ k ∈ s, LocallyIntegrableOn (f k) U volume) :
    LocallyIntegrableOn (∑ k ∈ s, f k) U volume := by
  classical
  revert h
  refine Finset.induction ?_ ?_ s
  · intro _
    have h0 : LocallyIntegrableOn (0 : EuclideanSpace ℝ (Fin n) → ℝ) U volume :=
      ext_locallyIntegrableOn_of_memLp (p := 1)
        (by simp : MemLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 1 (volume.restrict U)) le_rfl
    simpa using h0
  · intro a s ha ih h
    have hma : ∀ k, k ∈ s → k ∈ insert a s := fun k hk => Finset.mem_insert.mpr (Or.inr hk)
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (hma k hk))

/-- **局部弱导数对 `Finset` 求和封闭**（步骤 4 的核心，绕开缺失的 `integral_finset_sum`）。 -/
theorem extHasWeakDerivOn_finset_sum {U : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n}
    {s : Finset ℕ} {f g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hLIu : ∀ k ∈ s, LocallyIntegrableOn (f k) U volume)
    (hLIg : ∀ k ∈ s, LocallyIntegrableOn (g k) U volume)
    (h : ∀ k ∈ s, extHasWeakDerivOn (f k) (g k) U i) :
    extHasWeakDerivOn (∑ k ∈ s, f k) (∑ k ∈ s, g k) U i := by
  classical
  revert hLIu hLIg h
  refine Finset.induction ?_ ?_ s
  · intro _ _ _
    simpa using (extHasWeakDerivOn.of_hasWeakDeriv (hasWeakDeriv_zero (n := n) i) :
      extHasWeakDerivOn (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 U i)
  · intro a s ha ih hLIu hLIg h
    have hma : ∀ k, k ∈ s → k ∈ insert a s := fun k hk => Finset.mem_insert.mpr (Or.inr hk)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact extHasWeakDerivOn.add (hLIu a (Finset.mem_insert_self a s))
      (ext_locallyIntegrableOn_finset_sum fun k hk => hLIu k (hma k hk))
      (hLIg a (Finset.mem_insert_self a s))
      (ext_locallyIntegrableOn_finset_sum fun k hk => hLIg k (hma k hk))
      (h a (Finset.mem_insert_self a s))
      (ih (fun k hk => hLIu k (hma k hk)) (fun k hk => hLIg k (hma k hk))
        fun k hk => h k (hma k hk))

/-- **5d-(iv) 步骤 4 收尾**：`D_i u_m = v_{m,i}` 在 `U` 上的局部弱导数意义下成立
（原文 `:1202`–`:1207`）。 -/
theorem extHasWeakDerivOn_polePartial_poleVPartial [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {p : ℝ≥0∞}
    (hα : 0 < α) (hα1 : α + 1 < (n : ℝ)) (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hαp : (α + 1) * p.toReal < (n : ℝ)) (m : ℕ) (i : Fin n) :
    extHasWeakDerivOn (polePartial r α m) (poleVPartial r α m i) U i := by
  have hpF : α * p.toReal < (n : ℝ) := by nlinarith
  have hLIu : ∀ k ∈ Finset.range (m + 1),
      LocallyIntegrableOn (((1 / 2 : ℝ) ^ k) • poleF r α k) U volume :=
    fun k _ => (ext_locallyIntegrableOn_poleF hp hp_top hU hr hpF k).smul _
  have hLIg : ∀ k ∈ Finset.range (m + 1),
      LocallyIntegrableOn (((1 / 2 : ℝ) ^ k) • poleG r α k i) U volume :=
    fun k _ => (ext_locallyIntegrableOn_poleG hα hp hp_top hU hr hαp k i).smul _
  have hstep : ∀ k ∈ Finset.range (m + 1),
      extHasWeakDerivOn (((1 / 2 : ℝ) ^ k) • poleF r α k)
        (((1 / 2 : ℝ) ^ k) • poleG r α k i) U i := by
    intro k _
    exact extHasWeakDerivOn.const_mul ((1 / 2 : ℝ) ^ k)
      (ext_locallyIntegrableOn_poleF hp hp_top hU hr hpF k)
      (ext_locallyIntegrableOn_poleG hα hp hp_top hU hr hαp k i)
      (extHasWeakDerivOn_poleF_poleG hα hα1 k i)
  have hmain := extHasWeakDerivOn_finset_sum (s := Finset.range (m + 1)) hLIu hLIg hstep
  rw [polePartial_eq_weighted_sum]
  exact hmain

/-! ## 5d-(iv) 步骤 5 的砖块：`g_k` 的一致 `L^p` 界与尾部拆分 -/

theorem measurable_poleG (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (k : ℕ) (i : Fin n) :
    Measurable (poleG r α k i) := by
  unfold poleG
  measurability

/-- `g_k` 的 `L^p` 界与 `k` 无关：由 `∫⁻ ‖g_k‖^s ≤ C` 得 `‖g_k‖_{L^p} ≤ C^{1/s}`。 -/
theorem eLpNorm_poleG_le [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞} {s : ℝ} {C : ℝ≥0∞}
    (hs : 0 < s) (hsp : s = p.toReal) (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    (k : ℕ) (i : Fin n)
    (hC : ∀ j, ∫⁻ x in U, ‖poleG r α j i x‖ₑ ^ s ≤ C) :
    eLpNorm (poleG r α k i) p (volume.restrict U) ≤ C ^ (1 / s) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
    (measurable_poleG r α k i).aestronglyMeasurable, ← hsp]
  exact ENNReal.rpow_le_rpow (hC k) (by positivity)

/-- 级数的尾部 `∑_{m<k≤m+N} 2^{-k} g_k`（第 `i` 分量）。 -/
noncomputable def poleVTail (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m N : ℕ)
    (i : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ :=
  ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ (m + 1 + k)) • poleG r α (m + 1 + k) i

/-- `v_{m+N} = v_m + 尾部`（`Finset.sum_range_add` 的直接推论）。 -/
theorem poleVPartial_eq_add_tail (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m N : ℕ)
    (i : Fin n) :
    poleVPartial r α (m + N) i = poleVPartial r α m i + poleVTail r α m N i := by
  have hmn : m + N + 1 = (m + 1) + N := by omega
  simp only [poleVPartial, poleVTail, hmn, Finset.sum_range_add]

/-- 尾部的 `eLpNorm` 被几何级数控制（与 `N` 无关）。 -/
theorem eLpNorm_poleVTail_le [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {K : ℝ≥0∞}
    (i : Fin n) (m N : ℕ)
    (hK : ∀ k, eLpNorm (poleG r α k i) p (volume.restrict U) ≤ K) :
    eLpNorm (poleVTail r α m N i) p (volume.restrict U)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * K := by
  classical
  have hsingle : ∀ k, eLpNorm (((1 / 2 : ℝ) ^ (m + 1 + k)) • poleG r α (m + 1 + k) i) p
      (volume.restrict U)
      = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k))
          * eLpNorm (poleG r α (m + 1 + k) i) p (volume.restrict U) := by
    intro k
    rw [eLpNorm_const_smul]
    congr 1
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (m + 1 + k))]
  have hsum : ∑ k ∈ Finset.range N,
        eLpNorm (((1 / 2 : ℝ) ^ (m + 1 + k)) • poleG r α (m + 1 + k) i) p (volume.restrict U)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * K := by
    calc ∑ k ∈ Finset.range N,
          eLpNorm (((1 / 2 : ℝ) ^ (m + 1 + k)) • poleG r α (m + 1 + k) i) p (volume.restrict U)
        = ∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k))
            * eLpNorm (poleG r α (m + 1 + k) i) p (volume.restrict U) :=
          Finset.sum_congr rfl fun k _ => hsingle k
      _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k)) * K :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_right (hK (m + 1 + k)) (ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k)))
      _ = (∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k))) * K :=
          (Finset.sum_mul ..).symm
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * K := by
          have hle : (∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k)))
              ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpw : ∀ k, ((1 : ℝ) / 2) ^ (m + 1 + k)
                = ((1 : ℝ) / 2) ^ (m + 1) * ((1 : ℝ) / 2) ^ k := by
              intro k
              rw [pow_add]
            simp only [hpw]
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (geom_half_sum_le_two N) (by positivity)
          calc (∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k))) * K
              = K * (∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1 + k))) :=
                mul_comm _ _
            _ ≤ K * ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) := mul_le_mul_right hle K
            _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * K := mul_comm _ _
  calc eLpNorm (poleVTail r α m N i) p (volume.restrict U)
      ≤ ∑ k ∈ Finset.range N,
          eLpNorm (((1 / 2 : ℝ) ^ (m + 1 + k)) • poleG r α (m + 1 + k) i) p
            (volume.restrict U) :=
        eLpNorm_sum_le (p := p) (μ := volume.restrict U) (s := Finset.range N)
          (f := fun k => ((1 / 2 : ℝ) ^ (m + 1 + k)) • poleG r α (m + 1 + k) i) hp
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * K := hsum

/-- **5d-(iv) 步骤 5 收尾**：`m ≤ n` 时 `‖v_n - v_m‖_{L^p} ≤ 2^{-(m+1)}·2·K`。

原文 `:1208`–`:1216` 的 Cauchy 估计（把尾部 `v_n - v_m` 用 `poleVPartial_eq_add_tail` 分离）。 -/
theorem eLpNorm_poleVPartial_sub_le [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {K : ℝ≥0∞}
    (i : Fin n) (hK : ∀ k, eLpNorm (poleG r α k i) p (volume.restrict U) ≤ K)
    {m n : ℕ} (hmn : m ≤ n) :
    eLpNorm (poleVPartial r α n i - poleVPartial r α m i) p (volume.restrict U)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * K := by
  have hN : n = m + (n - m) := by omega
  rw [hN, poleVPartial_eq_add_tail, add_sub_cancel_left]
  exact eLpNorm_poleVTail_le (U := U) hp i m (n - m) hK

/-- **5d-(iv) 步骤 6 的前半**：`‖v_m‖_{L^p} ≤ 2K`（与 `m` 无关）。

与 `eLpNorm_polePartial_le` 同款：`eLpNorm_sum_le` + `eLpNorm_const_smul` + 几何级数。 -/
theorem eLpNorm_poleVPartial_le [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {K : ℝ≥0∞}
    (i : Fin n) (hK : ∀ k, eLpNorm (poleG r α k i) p (volume.restrict U) ≤ K) (m : ℕ) :
    eLpNorm (poleVPartial r α m i) p (volume.restrict U) ≤ ENNReal.ofReal 2 * K := by
  classical
  have hEq : poleVPartial r α m i
      = ∑ k ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ k) • poleG r α k i := rfl
  rw [hEq]
  refine (eLpNorm_sum_le (p := p) (μ := volume.restrict U)
    (s := Finset.range (m + 1)) (f := fun k => ((1 / 2 : ℝ) ^ k) • poleG r α k i) hp).trans ?_
  calc ∑ k ∈ Finset.range (m + 1),
        eLpNorm (((1 / 2 : ℝ) ^ k) • poleG r α k i) p (volume.restrict U)
      = ∑ k ∈ Finset.range (m + 1),
          ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * eLpNorm (poleG r α k i) p (volume.restrict U) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [eLpNorm_const_smul]
        congr 1
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k)]
    _ ≤ ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * K :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_right (hK k) (ENNReal.ofReal ((1 / 2 : ℝ) ^ k))
    _ = (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) * K :=
        (Finset.sum_mul ..).symm
    _ ≤ ENNReal.ofReal 2 * K := by
        have hle : (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k))
            ≤ ENNReal.ofReal 2 := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
          exact ENNReal.ofReal_le_ofReal (geom_half_sum_le_two (m + 1))
        calc (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) * K
            = K * (∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) :=
              mul_comm _ _
          _ ≤ K * ENNReal.ofReal 2 := mul_le_mul_right hle K
          _ = ENNReal.ofReal 2 * K := mul_comm _ _

/-- **5d-(iv) 步骤 6**：`v_m ∈ L^p(U)`（`LpComplete` 的前提）。 -/
theorem memLp_poleVPartial [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {K : ℝ≥0∞}
    (i : Fin n) (hK : ∀ k, eLpNorm (poleG r α k i) p (volume.restrict U) ≤ K)
    (hKtop : K < ⊤) (m : ℕ) :
    MemLp (poleVPartial r α m i) p (volume.restrict U) := by
  rw [memLp_iff]
  exact lt_of_le_of_lt (eLpNorm_poleVPartial_le hp i hK m)
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (by simp) hKtop.ne))

/-! ## 5d-(iv) 步骤 6 收尾：Cauchy 列在 `L^p(U)` 中收敛 -/

/-- 一致界常数 `K := (∫_{B⁰(0,2)} (α ‖y‖^{-α-1})^p)^{1/p}`（原文 `:1186`–`:1201`）。

它只依赖 `α`、`p`、`n`，与 `k`、`i` 无关，故可作步骤 5–6 的统一界。 -/
noncomputable def poleK (α : ℝ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
    ENNReal.ofReal ((α * ‖y‖ ^ (-α - 1)) ^ p.toReal)) ^ (1 / p.toReal)

/-- `poleK` 有限（需 `(α+1) p < n`）。 -/
theorem poleK_lt_top [NeZero n] {α : ℝ} {p : ℝ≥0∞} (hα : 0 < α) (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) (hαp : (α + 1) * p.toReal < (n : ℝ)) : poleK (n := n) α p < ⊤ := by
  have hs : 0 < p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp
    simpa using lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) h1
  have hexp : (0 : ℝ) < 1 / p.toReal := by positivity
  unfold poleK
  rw [ENNReal.rpow_lt_top_iff_of_pos hexp]
  exact lintegral_ball_ofReal_poleG_lt_top hα hs hαp

/-- **步骤 5 的统一界**：`‖g_k‖_{L^p(U)} ≤ poleK`，与 `k`、`i` 无关。 -/
theorem eLpNorm_poleG_le_poleK [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞} (hα : 0 < α) (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hr : ∀ k, r k ∈ U) (k : ℕ) (i : Fin n) :
    eLpNorm (poleG r α k i) p (volume.restrict U) ≤ poleK (n := n) α p := by
  have hp0 : p ≠ 0 := by rintro rfl; exact absurd hp (not_le.mpr zero_lt_one)
  have hs : 0 < p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp
    simpa using lt_of_lt_of_le (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) h1
  exact eLpNorm_poleG_le (U := U) (r := r) (α := α) (s := p.toReal)
    (C := ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2,
      ENNReal.ofReal ((α * ‖y‖ ^ (-α - 1)) ^ p.toReal))
    hs rfl hp0 hp_top k i (fun j => lintegral_poleG_rpow_le hα hs hU hr j i)

/-- **5d-(iv) 步骤 6 收尾**：`v_m = D_i u_m` 在 `L^p(U)` 中收敛到某个 `v ∈ L^p(U)`
（原文 `:1209`–`:1221` 的 Cauchy 估计 + `L^p` 完备性）。

`LpComplete` 的引理要求 `eLpNorm (v_m - v_n)` 的 Cauchy 条件，而
`eLpNorm_poleVPartial_sub_le` 给的是 `v_n - v_m`（`m ≤ n`）：差一个符号，
用 `(-1) •` 把 `eLpNorm` 在该伸缩下的不变性接上（**不能**用 `eLpNorm_congr_ae`，
因为 `v_m - v_n` 与 `v_n - v_m` 不 a.e. 相等）。 -/
theorem exists_memLp_tendsto_poleVPartial [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {p : ℝ≥0∞} (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hαp1 : (α + 1) * p.toReal < (n : ℝ)) (i : Fin n) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, MemLp v p (volume.restrict U) ∧
      Tendsto (fun m => eLpNorm (poleVPartial r α m i - v) p (volume.restrict U))
        atTop (𝓝 0) := by
  have hK : ∀ k, eLpNorm (poleG r α k i) p (volume.restrict U) ≤ poleK (n := n) α p :=
    fun k => eLpNorm_poleG_le_poleK hα hp hp_top hU hr k i
  have hKtop : poleK (n := n) α p < ⊤ := poleK_lt_top hα hp hp_top hαp1
  refine exists_memLp_tendsto_eLpNorm_of_cauchy_ae (μ := volume.restrict U) hp
    (fun m => memLp_poleVPartial (U := U) hp i hK hKtop m) ?_
  -- 尾项 `2^{-(m+1)}·2·K → 0`
  have htail : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2)
      * poleK (n := n) α p) atTop (𝓝 0) := by
    have hgeo : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpow : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat (f := fun m : ℕ => (1 / 2 : ℝ) ^ m) 1).mpr hgeo
    have hreal : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1) * 2
        * (poleK (n := n) α p).toReal) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1) * 2) atTop (𝓝 0) := by
        simpa using hpow.mul_const 2
      simpa using h2.mul_const (poleK (n := n) α p).toReal
    have hEq : (fun m : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2)
          * poleK (n := n) α p)
        = fun m : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2
          * (poleK (n := n) α p).toReal) := by
      funext m
      rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) * 2 by positivity),
        ENNReal.ofReal_toReal hKtop.ne]
    rw [hEq]
    exact ENNReal.tendsto_ofReal hreal
  -- 符号换向：`eLpNorm (v_m - v_n) = eLpNorm (v_n - v_m)`
  have hswap : ∀ a b : EuclideanSpace ℝ (Fin n) → ℝ,
      eLpNorm (a - b) p (volume.restrict U) = eLpNorm (b - a) p (volume.restrict U) := by
    intro a b
    rw [show b - a = (-1 : ℝ) • (a - b) from by
          funext x
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring,
      eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
    norm_num
  intro ε hε
  have hε0 : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hev : ∀ᶠ m : ℕ in atTop,
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1) * 2) * poleK (n := n) α p < ENNReal.ofReal ε :=
    htail.eventually (isOpen_Iio.mem_nhds hε0)
  filter_upwards [hev] with m hm
  filter_upwards [hev] with n hn
  rcases le_total m n with hmn | hnm
  · refine lt_of_le_of_lt ?_ hm
    rw [hswap]
    exact eLpNorm_poleVPartial_sub_le (U := U) hp i hK hmn
  · exact lt_of_le_of_lt (eLpNorm_poleVPartial_sub_le (U := U) hp i hK hnm) hn

/-! ## 5d-(iv) 步骤 7：过极限的弱导数恒等式 -/

/-- 在 `tsupport` 之外，`fderiv` 沿固定方向的取值为 `0`（故导数与 `φ` 同支撑）。 -/
theorem pole_fderiv_eq_zero_of_notMem_tsupport {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin n) (hx : x ∉ tsupport φ) :
    (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
  have hnhds : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [hnhds.fderiv_eq]
  simp

/-- `v_m` 是有限个可测函数的线性和，故可测。 -/
theorem measurable_poleVPartial (r : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℝ) (m : ℕ)
    (i : Fin n) : Measurable (poleVPartial r α m i) := by
  have hEq : poleVPartial r α m i
      = fun a : EuclideanSpace ℝ (Fin n) =>
          ∑ k ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ k • poleG r α k i) a := by
    funext a
    simp only [poleVPartial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hEq]
  exact Finset.measurable_sum _ (fun k _ => (measurable_poleG r α k i).const_smul _)

/-- **5d-(iv) 步骤 7**：过极限，`v` 是 `u` 在 `U` 上的第 `i` 个弱偏导数
（原文 `:1223`–`:1252`）。

与原文 `:1229`–`:1246` 的**证明路线**差异（结论相同）：原文引入 `p` 的共轭指数 `q`
（`p = 1` 时 `q = ∞`）用 Hölder 不等式分别估计 `‖u_m - u‖_{L^p}‖D_iφ‖_{L^q}` 与
`‖v_m - v‖_{L^p}‖φ‖_{L^q}`；本形式化改用「`U ⊆ B⁰(0,1)` 故 `volume U < ∞`，
`L^p(U) ⊆ L^1(U)`」，对 `p = 1` 与 `p > 1` 统一处理，不需要引入 `q`。

* `u` 侧：`u_m → u` 于 `L^p(U)`、`u_m ≤ u` a.e.、`u_m ≥ 0`，故
  `tendsto_integral_of_dominated_convergence`（控制函数 `‖∂ᵢφ‖_∞ · u`）给出
  `∫_U u_m ∂ᵢφ → ∫_U u ∂ᵢφ`；
* `v` 侧：`v_m → v` 于 `L^p(U)`，有限测度上 `L^p ⊆ L^1`，加上 `|φ| ≤ ‖φ‖_∞` 得
  `∫_U v_m φ → ∫_U v φ`；
* 每个 `m` 有 `∫_U u_m ∂ᵢφ = -∫_U v_m φ`（步骤 4），两边取极限即得。 -/
theorem extHasWeakDerivOn_poleU [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hUmeas : MeasurableSet U)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hαp1 : (α + 1) * p.toReal < (n : ℝ))
    (i : Fin n) {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemLp v p (volume.restrict U))
    (hconv : Tendsto (fun m => eLpNorm (poleVPartial r α m i - v) p (volume.restrict U))
      atTop (𝓝 0)) :
    extHasWeakDerivOn (poleU U r α) v U i := by
  intro φ hφ hc hsub
  classical
  -- ## 基本事实
  have hp1 : (1 : ℝ) ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp
    simpa using h1
  have hαp : α * p.toReal < (n : ℝ) := by nlinarith
  have hα1 : α + 1 < (n : ℝ) := by
    have h2 : α + 1 ≤ (α + 1) * p.toReal := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ α + 1) hp1
    linarith
  -- `volume.restrict U` 是有限测度（`U ⊆ B⁰(0,1)`）
  have hUvol : volume U < ⊤ :=
    lt_of_le_of_lt (measure_mono (hU.trans Metric.ball_subset_closedBall))
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUvol.ne
  -- ## 试验函数的偏导数 `ψ = ∂ᵢφ`
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1) with hψdef
  have hψzero : ∀ x, x ∉ U → ψ x = 0 := by
    intro x hx
    rw [hψdef]
    exact pole_fderiv_eq_zero_of_notMem_tsupport (φ := φ) (x := x) i (fun h => hx (hsub h))
  have hψcont : Continuous ψ := by
    rw [hψdef]
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcomp : IsCompact (tsupport φ) := hc
  -- `ψ` 与 `φ` 的一致界
  obtain ⟨C, _hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖ψ x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hψcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport φ
    · exact le_trans (hC x hx) (le_max_left _ _)
    · rw [show ψ x = 0 from
          pole_fderiv_eq_zero_of_notMem_tsupport (φ := φ) (x := x) i hx, norm_zero]
      exact le_max_right _ _
  obtain ⟨Cφ, _hCφ0, hCφ⟩ : ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ x, ‖φ x‖ ≤ Cφ := by
    obtain ⟨Cφ, hCφ⟩ := hcomp.exists_bound_of_continuousOn hφ.continuous.continuousOn
    refine ⟨max Cφ 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport φ
    · exact le_trans (hCφ x hx) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (f := φ) hx, norm_zero]
      exact le_max_right _ _
  -- ## 全空间积分与 `U` 上积分的对接（被积函数在 `U` 外为 `0`）
  have hswap_int : ∀ F : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, x ∉ U → F x = 0) →
      ∫ x, F x = ∫ x in U, F x := by
    intro F hF
    rw [← integral_indicator hUmeas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hF x hx]
  -- ## `u` 侧：控制收敛
  have hu_memLp : MemLp (poleU U r α) p (volume.restrict U) :=
    memLp_poleU hUmeas hU hr hα hp hp_top hαp
  have hu_int : Integrable (poleU U r α) (volume.restrict U) :=
    memLp_one_iff_integrable.mp (hu_memLp.mono_exponent hp)
  have hbound_u : ∀ m, ∀ᵐ x ∂(volume.restrict U),
      ‖polePartial r α m x * ψ x‖ ≤ C * poleU U r α x := by
    intro m
    filter_upwards [ae_polePartial_le_poleU hUmeas hU hr hα hp hp_top hαp] with x hx
    calc ‖polePartial r α m x * ψ x‖
        = polePartial r α m x * ‖ψ x‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (polePartial_nonneg r α m x)]
      _ ≤ poleU U r α x * C :=
          mul_le_mul (hx m) (hC x) (norm_nonneg _) (poleU_nonneg U r α x)
      _ = C * poleU U r α x := mul_comm _ _
  have hconv_u : ∀ᵐ x ∂(volume.restrict U),
      Tendsto (fun m => polePartial r α m x * ψ x) atTop (𝓝 (poleU U r α x * ψ x)) := by
    filter_upwards [tendsto_polePartial_ae hUmeas hU hr hα hp hp_top hαp] with x hx
    exact hx.mul_const (ψ x)
  have hmeas_u : ∀ m, AEStronglyMeasurable (fun x => polePartial r α m x * ψ x)
      (volume.restrict U) := fun m =>
    ((measurable_polePartial r α m).mul hψcont.measurable).aestronglyMeasurable
  have hu_tendsto : Tendsto (fun m => ∫ x in U, polePartial r α m x * ψ x) atTop
      (𝓝 (∫ x in U, poleU U r α x * ψ x)) :=
    tendsto_integral_of_dominated_convergence (μ := volume.restrict U)
      (F := fun m x => polePartial r α m x * ψ x) (f := fun x => poleU U r α x * ψ x)
      (fun x => C * poleU U r α x) hmeas_u (hu_int.const_mul C) hbound_u hconv_u
  -- ## `v` 侧：`L^p` 收敛 ⟹ `L^1` 收敛 ⟹ 积分收敛
  have hK : ∀ k, eLpNorm (poleG r α k i) p (volume.restrict U) ≤ poleK (n := n) α p :=
    fun k => eLpNorm_poleG_le_poleK hα hp hp_top hU hr k i
  have hKtop : poleK (n := n) α p < ⊤ := poleK_lt_top hα hp hp_top hαp1
  have hvm_memLp : ∀ m, MemLp (poleVPartial r α m i) p (volume.restrict U) :=
    fun m => memLp_poleVPartial (U := U) hp i hK hKtop m
  have hg_memLp : ∀ m, MemLp (poleVPartial r α m i - v) p (volume.restrict U) :=
    fun m => (hvm_memLp m).sub hv
  have hg_int : ∀ m, Integrable (poleVPartial r α m i - v) (volume.restrict U) :=
    fun m => memLp_one_iff_integrable.mp ((hg_memLp m).mono_exponent hp)
  -- 常数 `μ(U)^{1 - 1/p}` 及其有限性
  have hexp0 : (0 : ℝ) ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    have h : 1 / p.toReal ≤ 1 / (1 : ℝ) := one_div_le_one_div_of_le (by norm_num) hp1
    simp only [ENNReal.toReal_one, div_one]
    linarith
  have hCsttop : (volume.restrict U) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) < ⊤ := by
    have hμ : (volume.restrict U) Set.univ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact hUvol.ne
    exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hexp0 hμ)
  have hL1 : ∀ m, eLpNorm (poleVPartial r α m i - v) 1 (volume.restrict U)
      ≤ eLpNorm (poleVPartial r α m i - v) p (volume.restrict U)
        * (volume.restrict U) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
    fun m => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := p) hp
      (hg_memLp m).aestronglyMeasurable
  -- `∫ ‖v_m - v‖ → 0`
  have hpt_eNorm : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      ENNReal.ofReal ‖poleVPartial r α m i x - v x‖ = ‖poleVPartial r α m i x - v x‖ₑ := by
    intro m x
    rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  have hint_eq : ∀ m, ∫ x in U, ‖poleVPartial r α m i x - v x‖
      = (eLpNorm (poleVPartial r α m i - v) 1 (volume.restrict U)).toReal := by
    intro m
    have h1 : ∫ x in U, ‖poleVPartial r α m i x - v x‖
        = (∫⁻ x, ENNReal.ofReal ‖poleVPartial r α m i x - v x‖
            ∂(volume.restrict U)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => norm_nonneg _)
        ((hg_memLp m).aestronglyMeasurable.norm)
    rw [h1, eLpNorm_one_eq_lintegral_eNorm (hg_memLp m).aestronglyMeasurable]
    exact congrArg ENNReal.toReal (lintegral_congr fun x => hpt_eNorm m x)
  have hint_le : ∀ m, ∫ x in U, ‖poleVPartial r α m i x - v x‖
      ≤ (eLpNorm (poleVPartial r α m i - v) p (volume.restrict U)).toReal
        * ((volume.restrict U) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal := by
    intro m
    rw [hint_eq m]
    calc (eLpNorm (poleVPartial r α m i - v) 1 (volume.restrict U)).toReal
        ≤ (eLpNorm (poleVPartial r α m i - v) p (volume.restrict U)
            * (volume.restrict U) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.mul_ne_top (hg_memLp m).eLpNorm_lt_top.ne hCsttop.ne) (hL1 m)
      _ = (eLpNorm (poleVPartial r α m i - v) p (volume.restrict U)).toReal
            * ((volume.restrict U) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal :=
          ENNReal.toReal_mul
  have hint_tendsto : Tendsto (fun m => ∫ x in U, ‖poleVPartial r α m i x - v x‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => integral_nonneg fun x => norm_nonneg _) (fun m => hint_le m) ?_
    have htoReal : Tendsto
        (fun m => (eLpNorm (poleVPartial r α m i - v) p (volume.restrict U)).toReal)
        atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hconv
      simpa [Function.comp_def] using h
    simpa using htoReal.mul_const
      ((volume.restrict U) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal
  -- ## `∫ v_m φ → ∫ v φ`
  have hIvm : ∀ m, Integrable (fun x => poleVPartial r α m i x * φ x) (volume.restrict U) := by
    intro m
    have hint : Integrable (fun x => poleVPartial r α m i x) (volume.restrict U) :=
      memLp_one_iff_integrable.mp ((hvm_memLp m).mono_exponent hp)
    refine (hint.norm.const_mul Cφ).mono' ?_ ?_
    · exact ((measurable_poleVPartial r α m i).mul hφ.continuous.measurable).aestronglyMeasurable
    · filter_upwards with x
      calc ‖poleVPartial r α m i x * φ x‖ = ‖poleVPartial r α m i x‖ * ‖φ x‖ := norm_mul _ _
        _ ≤ ‖poleVPartial r α m i x‖ * Cφ := mul_le_mul_of_nonneg_left (hCφ x) (norm_nonneg _)
        _ = Cφ * ‖poleVPartial r α m i x‖ := mul_comm _ _
  have hIv : Integrable (fun x => v x * φ x) (volume.restrict U) := by
    refine ((memLp_one_iff_integrable.mp (hv.mono_exponent hp)).norm.const_mul Cφ).mono' ?_ ?_
    · exact (hv.aestronglyMeasurable.mul hφ.continuous.measurable.aestronglyMeasurable)
    · filter_upwards with x
      calc ‖v x * φ x‖ = ‖v x‖ * ‖φ x‖ := norm_mul _ _
        _ ≤ ‖v x‖ * Cφ := mul_le_mul_of_nonneg_left (hCφ x) (norm_nonneg _)
        _ = Cφ * ‖v x‖ := mul_comm _ _
  have hdiff_bound : ∀ m, ‖(∫ x in U, poleVPartial r α m i x * φ x)
      - (∫ x in U, v x * φ x)‖
      ≤ Cφ * ∫ x in U, ‖poleVPartial r α m i x - v x‖ := by
    intro m
    have hsub : (∫ x in U, poleVPartial r α m i x * φ x) - (∫ x in U, v x * φ x)
        = ∫ x in U, (poleVPartial r α m i x * φ x - v x * φ x) :=
      (integral_sub (hIvm m) hIv).symm
    rw [hsub]
    calc ‖∫ x in U, (poleVPartial r α m i x * φ x - v x * φ x)‖
        ≤ ∫ x in U, ‖poleVPartial r α m i x * φ x - v x * φ x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in U, Cφ * ‖poleVPartial r α m i x - v x‖ := by
          refine integral_mono_ae ((hIvm m).sub hIv).norm ((hg_int m).norm.const_mul Cφ) ?_
          filter_upwards with x
          rw [show poleVPartial r α m i x * φ x - v x * φ x
              = (poleVPartial r α m i x - v x) * φ x by ring, norm_mul]
          calc ‖poleVPartial r α m i x - v x‖ * ‖φ x‖
              ≤ ‖poleVPartial r α m i x - v x‖ * Cφ :=
                mul_le_mul_of_nonneg_left (hCφ x) (norm_nonneg _)
            _ = Cφ * ‖poleVPartial r α m i x - v x‖ := mul_comm _ _
      _ = Cφ * ∫ x in U, ‖poleVPartial r α m i x - v x‖ := integral_const_mul Cφ _
  have hnorm_tendsto : Tendsto (fun m => ‖(∫ x in U, poleVPartial r α m i x * φ x)
      - (∫ x in U, v x * φ x)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => hdiff_bound m) ?_
    simpa using hint_tendsto.const_mul Cφ
  have hv_tendsto : Tendsto (fun m => ∫ x in U, poleVPartial r α m i x * φ x) atTop
      (𝓝 (∫ x in U, v x * φ x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hnorm_tendsto
  -- ## 每个 `m` 的弱导数恒等式搬到 `U` 上
  have hstep : ∀ m, (∫ x in U, polePartial r α m x * ψ x)
      = -(∫ x in U, poleVPartial r α m i x * φ x) := by
    intro m
    have h := extHasWeakDerivOn_polePartial_poleVPartial (U := U) (r := r) (α := α) (p := p)
      hα hα1 hp hp_top hU hr hαp1 m i φ hφ hc hsub
    have h1 : ∫ x, polePartial r α m x * ψ x = ∫ x in U, polePartial r α m x * ψ x :=
      hswap_int _ (fun x hx => by rw [hψzero x hx, mul_zero])
    have h2 : ∫ x, poleVPartial r α m i x * φ x
        = ∫ x in U, poleVPartial r α m i x * φ x :=
      hswap_int _ (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (hsub h)), mul_zero])
    rw [← h1, ← h2]
    exact h
  -- ## 收尾：两条极限对齐
  rw [hswap_int (fun x => poleU U r α x * ψ x) (fun x hx => by rw [hψzero x hx, mul_zero]),
    hswap_int (fun x => v x * φ x) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (hsub h)), mul_zero])]
  refine tendsto_nhds_unique hu_tendsto ?_
  refine (hv_tendsto.neg).congr' (Filter.Eventually.of_forall fun m => ?_)
  exact (hstep m).symm

/-! ## 5d-(iv) 步骤 8：`u ∈ W^{1,p}_{loc}(U)`（主结论） -/

/-- **5d-(iv) 步骤 8**：`u = poleU` 属于局部 Sobolev 空间 `W^{1,p}_{loc}(U)`
（原文 `:1253`–`:1256` 的结论 `u ∈ W^{1,p}(U)`，本库用局部层 `extMemWkpOnLoc` 陈述）。

`is = []` 给 `⟨u, rfl, memLp_poleU⟩`；`is = [i]` 给
`⟨v, ⟨u, rfl, extHasWeakDerivOn_poleU⟩, hv⟩`（`v` 由步骤 6 取得，弱导数恒等式由步骤 7 取得）。 -/
theorem extMemWkpOnLoc_poleU [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℝ} {p : ℝ≥0∞}
    (hUmeas : MeasurableSet U)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hαp1 : (α + 1) * p.toReal < (n : ℝ)) :
    extMemWkpOnLoc p 1 U (poleU U r α) := by
  have hp1 : (1 : ℝ) ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp
    simpa using h1
  have hαp : α * p.toReal < (n : ℝ) := by nlinarith
  refine extMemWkpOnLoc_one (memLp_poleU hUmeas hU hr hα hp hp_top hαp) ?_
  intro i
  obtain ⟨v, hv, hconv⟩ := exists_memLp_tendsto_poleVPartial hα hp hp_top hU hr hαp1 i
  exact ⟨v, extHasWeakDerivOn_poleU hUmeas hU hr hα hp hp_top hαp1 i hv hconv, hv⟩

/-- **`\label{example:ch05-稠密点奇异}` 收尾**：稠密极点型奇异函数
`u(x) = ∑_{k≥1} 2^{-k} ‖x - r_k‖^{-α}` 满足

* `u ∈ W^{1,p}_{loc}(U)`（步骤 8）；
* `u` 在 `U` 的每个非空开子集上无界（5b，`poleU_unboundedOn`）。 -/
theorem example_ch05_densePole [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℕ → EuclideanSpace ℝ (Fin n)}
    (hUmeas : MeasurableSet U)
    (hdense : ∀ x ∈ U, ∀ ε > 0, ∃ k, dist (r k) x < ε)
    (hU : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) (hr : ∀ k, r k ∈ U)
    {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hαp1 : (α + 1) * p.toReal < (n : ℝ)) :
    extMemWkpOnLoc p 1 U (poleU U r α) ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))), IsOpen V → V ⊆ U → V.Nonempty →
        ∀ M : ℝ, ∃ x ∈ V, M < poleU U r α x := by
  have hp1 : (1 : ℝ) ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp
    simpa using h1
  have hαp : α * p.toReal < (n : ℝ) := by nlinarith
  exact ⟨extMemWkpOnLoc_poleU hUmeas hU hr hα hp hp_top hαp1,
    poleU_unboundedOn hUmeas hdense hU hr hα hp hp_top hαp⟩

end LeanProject.PDE
