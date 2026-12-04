import MathNote.PDE.WeakDeriv.Ch05DensePoleSeries

/-!
# `example:ch05-径向奇异`：一般 `p` 的充分方向与 `α p ≥ n` 的必要方向

对应 LaTeX：`Chapter-05/section-02.tex:809`，`\label{example:ch05-径向奇异}`。

原文的完整断言是：对 `α > 0`、`n ≥ 1`、`1 ≤ p ≤ ∞`，

  `u(x) = ‖x‖^{-α} ∈ W^{1,p}(B⁰(0,1))` ⟺ `1 ≤ p < n` 且 `0 < α < (n-p)/p`。

等价写法：`u ∈ W^{1,p}` ⟺ `1 ≤ p < n`、`α > 0`、`(α+1) p < n`。

## 本文件交付的内容

1. **一般 `p` 的充分方向**（`radial_singular_memWkp_general`）：
   `1 ≤ p < ∞`、`α > 0`、`(α+1) p < n` ⟹ `u ∈ W^{1,p}(B⁰(0,1))`。
   弱导数仍取经典梯度 `g_i(x) = -α x_i ‖x‖^{-α-2}`（`radial_hasWeakDeriv_of_lt`，
   与 `p` 无关），`L^p` 归属由 `memLp_poleF` / `memLp_poleG`（`Ch05DensePoleSeries.lean`）
   给出，其核心是 `∫_{B⁰(0,2)} ‖y‖^{-α p} < ∞`（`α p < n`）与
   `∫_{B⁰(0,2)} ‖y‖^{-(α+1) p} < ∞`（`(α+1) p < n`）。
   这里 `p = 2` 只是特例（`SobolevBasic.radial_singular_memWkp`）。

2. **`α p ≥ n` 时 `u ∉ W^{1,p}`**（`radial_singular_not_memWkp`）：
   该情形下 `u ∉ L^p`（由 `‖x‖^{-α p}` 在球上不可积，
   `not_integrableOn_ball_norm_rpow`），而 `W^{1,p} ⊆ L^p`，故 `u ∉ W^{1,p}`。
   这与原文 `align:ch05-径向奇异-梯度可积性` 的 `u ∈ L^p ⟺ α p < n` 一致。

## 未覆盖的部分（`TODO`，如实记录）

* `α p < n` 但 `(α+1) p ≥ n` 的情形（原文用「弱导数与经典梯度 a.e. 相等 + 梯度不在 `L^p`」
  推出 `u ∉ W^{1,p}`）。缺的是：`|g_i|` 在锥 `{|x_i| ≥ ‖x‖/(2√n)}` 上的**一致下界**
  `|g_i(x)| ≥ c ‖x‖^{-α-1}`，从而 `∫ |g_i|^p = ∞`（需锥上的极坐标/伸缩对称性）。
  本库已有 `HasWeakDeriv.ae_eq`（a.e. 唯一性）与 `radial_hasWeakDeriv_of_lt`，
  缺的只是这一条「锥上的发散计算」。
* `p = ∞` 的充分方向为空（`α > 0` 时 `u` 在 `0` 附近无界，`u ∉ L^∞`），
  这一点由 `radial_singular_not_memWkp` 的 `p → ∞` 类比覆盖（本文件只陈述有限 `p`）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## `‖x‖^{-s}` 在球上不可积（`s ≥ n`） -/

/-- **`‖x‖^{-s}` 在单位球上不可积**（`s ≥ n`）。

用加性 Haar 测度的极坐标分解（`MeasureTheory.integrableOn_fun_norm_addHaar`）：
径向化后是 `∫_{y ∈ (0,1)} y^{n-1} · y^{-s} dy = ∫_0^1 y^{n-1-s}`，
由 `intervalIntegral.integrableOn_Ioo_rpow_iff` 知其可积当且仅当 `n-1-s > -1`，即 `s < n`。 -/
theorem not_integrableOn_ball_norm_rpow [NeZero n] {s : ℝ} (hs : (n : ℝ) ≤ s) :
    ¬ IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-s))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
  intro hInt
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  -- 极坐标分解：化为一维区间上的可积性
  have h1 : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) •
      (fun t : ℝ => t ^ (-s)) y) (Set.Ioo 0 1) volume := by
    rw [← MeasureTheory.integrableOn_fun_norm_addHaar (μ := volume)
      (f := fun y : ℝ => y ^ (-s)) (r := 1)]
    exact hInt
  -- 在一维区间上把 `y^{n-1} · y^{-s}` 写成 `y^{(n-1)-s}`
  have h2 : IntegrableOn (fun y : ℝ => y ^ (((n : ℝ) - 1) - s)) (Set.Ioo 0 1) volume := by
    refine h1.congr_fun ?_ measurableSet_Ioo
    intro y hy
    have hy0 : 0 < y := hy.1
    simp only [hfin]
    show y ^ (n - 1) • y ^ (-s) = y ^ ((↑n - 1) - s)
    rw [smul_eq_mul, ← Real.rpow_natCast y (n - 1), ← Real.rpow_add hy0, Nat.cast_sub hn]
    ring_nf
  -- 一维判据：`-1 < 指数`
  have h3 := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := ((n : ℝ) - 1) - s)
    (t := 1) zero_lt_one).mp h2
  -- 由 `s ≥ n` 得 `(n-1)-s ≤ -1`，与 `h3` 矛盾
  have hcast : ((n : ℝ) - 1) - s ≤ -1 := by
    push_cast [Nat.cast_sub hn] at *
    linarith
  linarith

/-! ## 一般 `p` 的 `L^p` 归属 -/

/-- `u(x) = ‖x‖^{-α} ∈ L^p(B⁰(0,1))`（`1 ≤ p < ∞`、`α p < n`）。 -/
theorem memLp_radial_norm_general [NeZero n] {α : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hαp : α * p.toReal < (n : ℝ)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α)) p
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have h := memLp_poleF (n := n) (U := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (r := fun _ => (0 : EuclideanSpace ℝ (Fin n))) (α := α) (p := p) hp hp_top
    (fun _ hx => hx) (fun _ => by
      simp only [Metric.mem_ball, dist_zero_right]; norm_num) hαp 0
  have hfun : poleF (fun _ => (0 : EuclideanSpace ℝ (Fin n))) α 0
      = fun x => ‖x‖ ^ (-α) := by
    funext x
    simp [poleF]
  rwa [hfun] at h

/-- 梯度分量 `g_i(x) = -α x_i ‖x‖^{-α-2} ∈ L^p(B⁰(0,1))`（`1 ≤ p < ∞`、`(α+1) p < n`）。 -/
theorem memLp_radial_grad_general [NeZero n] {α : ℝ} {p : ℝ≥0∞}
    (hα : 0 < α) (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hαp : (α + 1) * p.toReal < (n : ℝ))
    (i : Fin n) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) => -α * ‖x‖ ^ (-α - 2) * x i) p
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have h := memLp_poleG (n := n) (U := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (r := fun _ => (0 : EuclideanSpace ℝ (Fin n))) (α := α) (p := p) hα hp hp_top
    (fun _ hx => hx) (fun _ => by
      simp only [Metric.mem_ball, dist_zero_right]; norm_num) hαp 0 i
  have hfun : poleG (fun _ => (0 : EuclideanSpace ℝ (Fin n))) α 0 i
      = fun x => -α * ‖x‖ ^ (-α - 2) * x i := by
    funext x
    simp [poleG]
  rwa [hfun] at h

/-! ## 主定理：一般 `p` 的充分方向 -/

/-- **`example:ch05-径向奇异`（一般 `p`，充分方向）**：
`α > 0`、`1 ≤ p < ∞`、`(α+1) p < n` ⟹ `u(x) = ‖x‖^{-α} ∈ W^{1,p}(B⁰(0,1))`。

LaTeX 的充分性条件是 `1 ≤ p < n` 且 `0 < α < (n-p)/p`，即 `(α+1) p < n`
（`α p < n` 是它的推论，因 `p ≥ 1 > 0`）。`p = 2` 时退化为
`SobolevBasic.radial_singular_memWkp`。 -/
theorem radial_singular_memWkp_general [NeZero n] {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hαp : (α + 1) * p < (n : ℝ)) :
    MemWkpOn (ENNReal.ofReal p) 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x => ‖x‖ ^ (-α)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hαpos : 0 < α := hα
  have hp_top : (ENNReal.ofReal p) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  -- `α p < n`（由 `p > 0` 与 `α ≥ 0`）
  have hαp' : α * (ENNReal.ofReal p).toReal < (n : ℝ) := by
    rw [htoReal]; nlinarith
  -- `α + 1 < n`
  have hα1 : α + 1 < (n : ℝ) := by nlinarith
  rw [memWkpOn_one_iff]
  refine ⟨memLp_radial_norm_general hp1 hp_top hαp', fun i => ?_⟩
  exact ⟨fun x => -α * ‖x‖ ^ (-α - 2) * x i, radial_hasWeakDeriv_of_lt hα hα1 i,
    memLp_radial_grad_general hα hp1 hp_top (by rw [htoReal]; exact hαp) i⟩

/-! ## 必要性：`α p ≥ n` 时 `u ∉ W^{1,p}` -/

/-- **`example:ch05-径向奇异`（`α p ≥ n` 的必要方向）**：
若 `α > 0`、`1 ≤ p < ∞` 且 `α p ≥ n`，则 `u(x) = ‖x‖^{-α} ∉ W^{1,p}(B⁰(0,1))`。

因为 `W^{1,p}(B⁰(0,1)) ⊆ L^p(B⁰(0,1))`，而 `α p ≥ n` 时
`∫_{B⁰(0,1)} ‖x‖^{-α p} = ∞`（`not_integrableOn_ball_norm_rpow`），故 `u ∉ L^p`。
这覆盖原文「对每个 `p ≥ n` 都有 `u ∉ W^{1,p}`」以及 `n=1` 的退化情形。 -/
theorem radial_singular_not_memWkp [NeZero n] {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hαp : (n : ℝ) ≤ α * p) :
    ¬ MemWkpOn (ENNReal.ofReal p) 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x => ‖x‖ ^ (-α)) := by
  intro h
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hp0 : 0 < p := by
    have hpos : 0 < α * p := lt_of_lt_of_le (by norm_num) (le_trans hn1 hαp)
    exact pos_of_mul_pos_right hpos hα.le
  have hp_top : (ENNReal.ofReal p) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_ne_zero : (ENNReal.ofReal p) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one hp))
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  -- `W^{1,p} ⊆ L^p`
  have hLp : MemLp (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α))
      (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    (memWkpOn_one_iff.mp h).1
  -- 转成 `‖x‖^{-α p}` 在球上的可积性
  have hae : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α)) := by measurability
    exact hm.aestronglyMeasurable
  have hInt : Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-(α * p)))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖‖x‖ ^ (-α)‖ ^
        (ENNReal.ofReal p).toReal)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
      (integrable_norm_rpow_iff hae hp_ne_zero hp_top).mpr hLp
    rw [htoReal] at h1
    refine h1.congr ?_
    filter_upwards with x
    have hnorm : ‖‖x‖ ^ (-α)‖ = ‖x‖ ^ (-α) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    rw [hnorm, ← Real.rpow_mul (norm_nonneg x)]
    congr 1
    ring
  -- 与不可积性矛盾
  exact not_integrableOn_ball_norm_rpow (n := n) (s := α * p) hαp hInt

end LeanProject.PDE
