import MathNote.PDE.Trace.TraceACL

/-!
# 带边界值的板层估计（迹核刻画 `⇐` 方向的分析核心）

## 用途

`TraceKernel.lean` 中 `traceOperatorCore_kernel` 的 `⇐` 方向（`k = 1`）要证
`tr u = 0 ⟹ u ∈ W^{1,p}_0(U)`。采用「光滑逼近 + 边界截断」路线时，唯一非平凡的
分析输入是**边界层估计**：对光滑 `v`，

`∫_{U ∩ {dist(·,∂U) < δ}} |v|^p ≤ C (δ ‖tr v‖^p_{L^p(σ)} + δ^p ∫_{U ∩ {dist < Cδ}} |∇v|^p)`。

右端的 `δ ‖tr v‖^p` 一项正是「边界值」出现的位置：截断误差 `|v ∇ζ_δ|^p` 只有 `C/δ^p`
的损失，故必须把边界层质量按 `δ^p` 压住；而边界层内的 `v` 由「边界值 + 法向积分」控制，
于是出现 `δ ‖tr v‖^p` 与 `δ^p ∫|∇v|^p` 两项。本文件给出这一步的**一元与参数化形式**
（带边界值项），几何覆盖部分不在此文件。

## 本文件内容

* `trace_layer_one_dim_trace_real`：一元估计（实形式）
  `∫_a^{a+δ} |G|^q ≤ 2^{q-1} (δ |G a|^q + δ^q ∫_a^{a+δ} |G'|^q)`；
  与 `TraceLayer.trace_layer_one_dim_real` 的区别是**不要求** `G a = 0`，边界值单独成项。
* `trace_layer_one_dim_trace`：上式在 `ℝ≥0∞` 中的形式（`q = p.toReal`）。
* `trace_layer_param_le_trace`：沿保测参数化 `Φ` 的逐切片版本，即
  `∫_{Φ '' (T × (0,δ))} |g|^p ≤ 2^{p-1} (δ ∫_T |g(Φ(t,0))|^p + δ^p ∫_{Φ '' (T × (0,δ))} |W|^p)`；
* `trace_layer_chart_le_trace`：`Φ = traceChartParam i e` 的特例（参数化假设自动填充）。
-/

namespace LeanProject.PDE

open MeasureTheory Measure Filter
open scoped Topology ENNReal NNReal Pointwise

variable {m : ℕ}

/-! ## 一元估计（带边界值项） -/

/-- **两点的 `q` 次幂和不等式**：`q ≥ 1`、`x, y ≥ 0` 时
`(x + y)^q ≤ 2^{q-1} (x^q + y^q)`。由 `ℝ≥0` 中的 `NNReal.rpow_add_le_mul_rpow_add_rpow` 提升。 -/
theorem trace_two_add_rpow_le {q : ℝ} (hq : 1 ≤ q) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ q ≤ 2 ^ (q - 1) * (x ^ q + y ^ q) := by
  have h2 := NNReal.rpow_add_le_mul_rpow_add_rpow (Real.toNNReal x) (Real.toNNReal y)
    (p := q) hq
  have hx' : ((Real.toNNReal x : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx
  have hy' : ((Real.toNNReal y : ℝ≥0) : ℝ) = y := Real.coe_toNNReal y hy
  have h3 : (((Real.toNNReal x + Real.toNNReal y : ℝ≥0) ^ q : ℝ≥0) : ℝ)
      ≤ ((((2 : ℝ≥0) ^ (q - 1) *
          ((Real.toNNReal x) ^ q + (Real.toNNReal y) ^ q) : ℝ≥0)) : ℝ) := by
    exact_mod_cast h2
  simpa [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat, hx', hy']
    using h3

/-- **一元板层估计（带边界值项，实形式）**：`q ≥ 1`、`0 < δ`，`G` 在 `[a, a+δ]` 上
绝对连续，`|G'|^q` 在 `(a, a+δ)` 上可积，则

`∫_a^{a+δ} |G|^q ≤ 2^{q-1} (δ |G a|^q + δ^q ∫_a^{a+δ} |G'|^q)`。

与 `trace_layer_one_dim_real` 相比不要求 `G a = 0`：零点信息换成边界值 `|G a|^q` 一项，
其余完全平行（逐点 `|G s| ≤ |G a| + A`，`A = ∫|G'|`，再积分并用幂平均）。 -/
theorem trace_layer_one_dim_trace_real {q : ℝ} (hq : 1 ≤ q) {G : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hac : AbsolutelyContinuousOnInterval G a (a + δ))
    (hLq : IntegrableOn (fun s => |deriv G s| ^ q) (Set.Ioo a (a + δ)) volume) :
    ∫ s in a..(a + δ), |G s| ^ q
      ≤ 2 ^ (q - 1) * (δ * |G a| ^ q + δ ^ q * ∫ s in a..(a + δ), |deriv G s| ^ q) := by
  have hbal : a ≤ a + δ := by linarith
  have hq0 : 0 ≤ q := le_trans zero_le_one hq
  set A : ℝ := ∫ t in a..(a + δ), |deriv G t| with hA
  set B : ℝ := ∫ t in a..(a + δ), |deriv G t| ^ q with hB
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hbal fun t _ => abs_nonneg _
  have hderiv_int : IntegrableOn (fun t => |deriv G t|) (Set.Ioo a (a + δ)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hbal]
    exact IntervalIntegrable.abs hac.intervalIntegrable_deriv
  -- 幂平均：`A^q ≤ δ^{q-1} B`
  have hmean : A ^ q ≤ δ ^ (q - 1) * B := by
    have h := trace_rpow_integral_le_integral_rpow (q := q) hq
      (f := fun t => |deriv G t|) (fun t => abs_nonneg _) (show a < a + δ by linarith)
      hderiv_int hLq
    rwa [show a + δ - a = δ by ring] at h
  -- 逐点界
  have hK : ∀ s ∈ Set.Ioo a (a + δ),
      |G s| ^ q ≤ 2 ^ (q - 1) * (|G a| ^ q + δ ^ (q - 1) * B) := by
    intro s hs
    have hGs : G s - G a = ∫ t in a..s, deriv G t := by
      rw [trace_ac_integral_deriv_sub hbal hac hs.1.le hs.2.le]
    have habs : |G s - G a| ≤ A := by
      rw [hGs]
      refine (intervalIntegral.abs_integral_le_integral_abs hs.1.le).trans ?_
      refine intervalIntegral.integral_mono_interval le_rfl hs.1.le hs.2.le
        (ae_of_all _ fun t => abs_nonneg (deriv G t)) ?_
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hbal]
      exact hderiv_int
    have htri : |G s| ≤ |G a| + A := by
      calc |G s| = |G a + (G s - G a)| := by rw [add_sub_cancel]
        _ ≤ |G a| + |G s - G a| := abs_add_le _ _
        _ ≤ |G a| + A := by linarith
    calc |G s| ^ q ≤ (|G a| + A) ^ q := Real.rpow_le_rpow (abs_nonneg _) htri hq0
      _ ≤ 2 ^ (q - 1) * (|G a| ^ q + A ^ q) :=
          trace_two_add_rpow_le hq (abs_nonneg _) hA0
      _ ≤ 2 ^ (q - 1) * (|G a| ^ q + δ ^ (q - 1) * B) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
          linarith [hmean]
  -- 积分
  have hGint : IntervalIntegrable (fun s => |G s| ^ q) volume a (a + δ) :=
    ((Real.continuous_rpow_const (q := q)).comp_continuousOn hac.continuousOn.abs
      ).intervalIntegrable
  have hmono : ∫ s in a..(a + δ), |G s| ^ q
      ≤ ∫ s in a..(a + δ), (fun _ => 2 ^ (q - 1) * (|G a| ^ q + δ ^ (q - 1) * B)) s :=
    intervalIntegral.integral_mono_on_of_le_Ioo hbal hGint intervalIntegrable_const hK
  have hconst : ∫ s in a..(a + δ),
      (fun _ => 2 ^ (q - 1) * (|G a| ^ q + δ ^ (q - 1) * B)) s
      = (2 ^ (q - 1) * (|G a| ^ q + δ ^ (q - 1) * B)) * δ := by
    rw [intervalIntegral.integral_const]
    ring
  have hpow : δ ^ (q - 1) * δ = δ ^ q := by
    rw [← Real.rpow_add_one hδ.ne']
    ring_nf
  have hexp : (2 ^ (q - 1) * (|G a| ^ q + δ ^ (q - 1) * B)) * δ
      = 2 ^ (q - 1) * (δ * |G a| ^ q + δ ^ q * B) := by
    have h1 : δ ^ (q - 1) * B * δ = δ ^ q * B := by
      rw [mul_assoc, mul_comm B δ, ← mul_assoc, hpow]
    have h2 : (|G a| ^ q + δ ^ (q - 1) * B) * δ = δ * |G a| ^ q + δ ^ q * B := by
      rw [add_mul, mul_comm (|G a| ^ q) δ, h1]
    rw [mul_assoc, h2]
  have hmain : ∫ s in a..(a + δ), |G s| ^ q
      ≤ (2 ^ (q - 1) * (|G a| ^ q + δ ^ (q - 1) * B)) * δ := by
    rw [← hconst]
    exact hmono
  calc ∫ s in a..(a + δ), |G s| ^ q
      ≤ (2 ^ (q - 1) * (|G a| ^ q + δ ^ (q - 1) * B)) * δ := hmain
    _ = 2 ^ (q - 1) * (δ * |G a| ^ q + δ ^ q * B) := hexp

/-- **一元板层估计（带边界值项，`ℝ≥0∞` 形式）**：`1 ≤ p < ∞`、`0 < δ`，`G` 在
`[a, a+δ]` 上绝对连续，则

`∫⁻_{s ∈ (a,a+δ)} |G s|^p ≤ 2^{p-1} (δ |G a|^p + δ^p ∫⁻_{s ∈ (a,a+δ)} |G' s|^p)`。 -/
theorem trace_layer_one_dim_trace {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {G : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hac : AbsolutelyContinuousOnInterval G a (a + δ))
    (hLq : IntegrableOn (fun s => |deriv G s| ^ p.toReal) (Set.Ioo a (a + δ)) volume) :
    ∫⁻ s in Set.Ioo a (a + δ), ENNReal.ofReal |G s| ^ p.toReal
      ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
        (ENNReal.ofReal δ * ENNReal.ofReal |G a| ^ p.toReal
          + ENNReal.ofReal (δ ^ p.toReal) *
            ∫⁻ s in Set.Ioo a (a + δ), ENNReal.ofReal |deriv G s| ^ p.toReal) := by
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hq0 : 0 ≤ p.toReal := le_trans zero_le_one hq1
  have hbal : a ≤ a + δ := by linarith
  have hGnonneg : ∀ s, 0 ≤ |G s| ^ p.toReal := fun s => Real.rpow_nonneg (abs_nonneg _) _
  have hcont : ContinuousOn G (Set.Icc a (a + δ)) := by
    have h := hac.continuousOn
    rwa [Set.uIcc_of_le hbal] at h
  have hGint : IntegrableOn (fun s => |G s| ^ p.toReal) (Set.Ioo a (a + δ)) volume :=
    ((Real.continuous_rpow_const (q := p.toReal)).comp_continuousOn hcont.abs
      ).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self
  have hL : ∫⁻ s in Set.Ioo a (a + δ), ENNReal.ofReal |G s| ^ p.toReal
      = ENNReal.ofReal (∫ s in a..(a + δ), |G s| ^ p.toReal) := by
    have hcongr : ∫⁻ s in Set.Ioo a (a + δ), ENNReal.ofReal |G s| ^ p.toReal
        = ∫⁻ s in Set.Ioo a (a + δ), ENNReal.ofReal (|G s| ^ p.toReal) := by
      refine lintegral_congr fun s => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hGint (ae_of_all _ hGnonneg)]
    congr 1
    rw [intervalIntegral.integral_of_le hbal, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hR : ∫⁻ s in Set.Ioo a (a + δ), ENNReal.ofReal |deriv G s| ^ p.toReal
      = ENNReal.ofReal (∫ s in a..(a + δ), |deriv G s| ^ p.toReal) := by
    have hcongr : ∫⁻ s in Set.Ioo a (a + δ), ENNReal.ofReal |deriv G s| ^ p.toReal
        = ∫⁻ s in Set.Ioo a (a + δ), ENNReal.ofReal (|deriv G s| ^ p.toReal) := by
      refine lintegral_congr fun s => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hLq
      (ae_of_all _ fun s => Real.rpow_nonneg (abs_nonneg (deriv G s)) _)]
    congr 1
    rw [intervalIntegral.integral_of_le hbal, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hL, hR]
  have hreal := trace_layer_one_dim_trace_real (q := p.toReal) hq1 hδ hac hLq
  have hInt0 : 0 ≤ ∫ s in a..(a + δ), |deriv G s| ^ p.toReal :=
    intervalIntegral.integral_nonneg hbal fun s _ => Real.rpow_nonneg (abs_nonneg _) _
  have hmul1 : ENNReal.ofReal (δ * |G a| ^ p.toReal)
      = ENNReal.ofReal δ * ENNReal.ofReal |G a| ^ p.toReal := by
    rw [ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
  have hmul2 : ENNReal.ofReal (δ ^ p.toReal * ∫ s in a..(a + δ), |deriv G s| ^ p.toReal)
      = ENNReal.ofReal (δ ^ p.toReal) *
        ENNReal.ofReal (∫ s in a..(a + δ), |deriv G s| ^ p.toReal) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _)]
  have hadd : ENNReal.ofReal
        (δ * |G a| ^ p.toReal + δ ^ p.toReal * ∫ s in a..(a + δ), |deriv G s| ^ p.toReal)
      = ENNReal.ofReal (δ * |G a| ^ p.toReal)
        + ENNReal.ofReal (δ ^ p.toReal * ∫ s in a..(a + δ), |deriv G s| ^ p.toReal) :=
    ENNReal.ofReal_add (mul_nonneg hδ.le (Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg (Real.rpow_nonneg hδ.le _) hInt0)
  have hRHSeq : ENNReal.ofReal (2 ^ (p.toReal - 1) *
        (δ * |G a| ^ p.toReal
          + δ ^ p.toReal * ∫ s in a..(a + δ), |deriv G s| ^ p.toReal))
      = ENNReal.ofReal (2 ^ (p.toReal - 1)) *
        (ENNReal.ofReal δ * ENNReal.ofReal |G a| ^ p.toReal
          + ENNReal.ofReal (δ ^ p.toReal) *
            ENNReal.ofReal (∫ s in a..(a + δ), |deriv G s| ^ p.toReal)) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    congr 1
    rw [hadd, hmul1, hmul2]
  rw [← hRHSeq]
  exact ENNReal.ofReal_le_ofReal hreal

/-! ## 参数化版本（带边界值项） -/

set_option maxHeartbeats 4000000 in
/-- **参数化板层估计（带边界值项）**。

设 `Φ : ℝᵐ × ℝ → ℝ^{m+1}` 保测（`volume.prod volume` 到 `volume`）、`T ⊆ ℝᵐ` 可测、
`δ > 0`。若对 `σ`-a.e. `t ∈ T` 一元函数 `s ↦ g (Φ (t, s))` 在 `[0, δ]` 上绝对连续、
其导数 `σ`-a.e. 等于 `W (Φ (t, s))`，则

`∫_{Φ '' (T × (0,δ))} |g|^p ≤ 2^{p-1} (δ ∫_T |g(Φ(t,0))|^p + δ^p ∫_{Φ '' (T × (0,δ))} |W|^p)`。

与 `TraceLayer.trace_layer_param_le` 的差别：**去掉** `g (Φ (t, 0)) = 0` 的假设，
代之以左端的边界值积分 `∫_T |g(Φ(t,0))|^p`（`(m+1)` 维测度下 `{s = 0}` 是零测集，
故这一项不能写成像上的积分，只能写成参数空间上的积分）。 -/
theorem trace_layer_param_le_trace {m : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ)
    {Φ : traceRn m × ℝ → traceRn (m + 1)} {Φinv : traceRn (m + 1) → traceRn m × ℝ}
    (hΦ : MeasurePreserving Φ (volume.prod volume) volume)
    (hleft : ∀ q, Φinv (Φ q) = q) (hright : ∀ z, Φ (Φinv z) = z) (hΦinv : Measurable Φinv)
    {g : traceRn (m + 1) → ℝ} (hg : Measurable g)
    {W : traceRn (m + 1) → ℝ} (hW : Measurable W)
    {T : Set (traceRn m)} (hT : MeasurableSet T)
    (hac : ∀ᵐ t ∂(volume.restrict T),
      AbsolutelyContinuousOnInterval (fun s => g (Φ (t, s))) 0 δ)
    (hderiv : ∀ᵐ t ∂(volume.restrict T),
      (fun s => deriv (fun s => g (Φ (t, s))) s) =ᵐ[volume.restrict (Set.Ioo 0 δ)]
        (fun s => W (Φ (t, s))))
    (hLq : ∀ᵐ t ∂(volume.restrict T), IntegrableOn
      (fun s => |deriv (fun s => g (Φ (t, s))) s| ^ p.toReal) (Set.Ioo 0 δ) volume) :
    ∫⁻ z in Φ '' (T ×ˢ Set.Ioo 0 δ), ENNReal.ofReal |g z| ^ p.toReal
      ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
        ((ENNReal.ofReal δ * ∫⁻ t in T, ENNReal.ofReal |g (Φ (t, 0))| ^ p.toReal)
          + ENNReal.ofReal (δ ^ p.toReal) *
            ∫⁻ z in Φ '' (T ×ˢ Set.Ioo 0 δ), ENNReal.ofReal |W z| ^ p.toReal) := by
  classical
  set S : Set ℝ := Set.Ioo 0 δ with hS
  set R : Set (traceRn m × ℝ) := T ×ˢ S with hR
  have hRmeas : MeasurableSet R := hT.prod measurableSet_Ioo
  -- 逐 `t` 的一元估计（带边界值项）
  have hslice : ∀ᵐ t ∂(volume.restrict T),
      ∫⁻ s in S, ENNReal.ofReal |g (Φ (t, s))| ^ p.toReal
        ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
            (ENNReal.ofReal δ * ENNReal.ofReal |g (Φ (t, 0))| ^ p.toReal
              + ENNReal.ofReal (δ ^ p.toReal) *
                ∫⁻ s in S, ENNReal.ofReal |W (Φ (t, s))| ^ p.toReal) := by
    filter_upwards [hac, hderiv, hLq] with t ht1 ht3 ht4
    have hconv : ∫⁻ s in S, ENNReal.ofReal |deriv (fun s => g (Φ (t, s))) s| ^ p.toReal
        = ∫⁻ s in S, ENNReal.ofReal |W (Φ (t, s))| ^ p.toReal := by
      refine lintegral_congr_ae ?_
      filter_upwards [ht3] with s hs
      rw [hs]
    have ht1' : AbsolutelyContinuousOnInterval (fun s => g (Φ (t, s))) 0 (0 + δ) := by
      simpa using ht1
    have ht4' : IntegrableOn (fun s => |deriv (fun s => g (Φ (t, s))) s| ^ p.toReal)
        (Set.Ioo 0 (0 + δ)) volume := by
      simpa using ht4
    have hconv' : ∫⁻ s in Set.Ioo 0 (0 + δ),
          ENNReal.ofReal |deriv (fun s => g (Φ (t, s))) s| ^ p.toReal
        = ∫⁻ s in Set.Ioo 0 (0 + δ), ENNReal.ofReal |W (Φ (t, s))| ^ p.toReal := by
      simpa using hconv
    have hmain := trace_layer_one_dim_trace (p := p) hp hptop (G := fun s => g (Φ (t, s)))
      (a := 0) (δ := δ) hδ ht1' ht4'
    rw [hconv'] at hmain
    simpa using hmain
  -- 可测性
  have hH : Measurable fun z : traceRn (m + 1) => ENNReal.ofReal |g z| ^ p.toReal :=
    ENNReal.continuous_rpow_const.measurable.comp (Measurable.ennreal_ofReal hg.abs)
  have hH' : Measurable fun z : traceRn (m + 1) => ENNReal.ofReal |W z| ^ p.toReal :=
    ENNReal.continuous_rpow_const.measurable.comp (Measurable.ennreal_ofReal hW.abs)
  have hH0 : Measurable fun t : traceRn m => ENNReal.ofReal |g (Φ (t, 0))| ^ p.toReal :=
    ENNReal.continuous_rpow_const.measurable.comp
      (Measurable.ennreal_ofReal (hg.comp (hΦ.measurable.comp (measurable_id.prodMk measurable_const))).abs)
  -- Tonelli：参数积分 = 迭代积分
  have hsplit1 : ∫⁻ q in R, ENNReal.ofReal |g (Φ q)| ^ p.toReal
      = ∫⁻ t in T, ∫⁻ s in S, ENNReal.ofReal |g (Φ (t, s))| ^ p.toReal := by
    rw [hR]
    exact setLIntegral_prod (μ := volume) (ν := volume) (s := T) (t := S) _
      ((hH.comp hΦ.measurable).aemeasurable)
  have hsplit2 : ∫⁻ q in R, ENNReal.ofReal |W (Φ q)| ^ p.toReal
      = ∫⁻ t in T, ∫⁻ s in S, ENNReal.ofReal |W (Φ (t, s))| ^ p.toReal := by
    rw [hR]
    exact setLIntegral_prod (μ := volume) (ν := volume) (s := T) (t := S) _
      ((hH'.comp hΦ.measurable).aemeasurable)
  -- 保测换元
  have himg1' := trace_lintegral_image_of_measurePreserving (Φ := Φ) (Φinv := Φinv)
    hΦ hleft hright hΦinv hH hRmeas
  have himg2' := trace_lintegral_image_of_measurePreserving (Φ := Φ) (Φinv := Φinv)
    hΦ hleft hright hΦinv hH' hRmeas
  have himg1 : ∫⁻ q in R, ENNReal.ofReal |g (Φ q)| ^ p.toReal
      = ∫⁻ z in Φ '' R, ENNReal.ofReal |g z| ^ p.toReal := himg1'
  have himg2 : ∫⁻ q in R, ENNReal.ofReal |W (Φ q)| ^ p.toReal
      = ∫⁻ z in Φ '' R, ENNReal.ofReal |W z| ^ p.toReal := himg2'
  calc ∫⁻ z in Φ '' R, ENNReal.ofReal |g z| ^ p.toReal
      = ∫⁻ q in R, ENNReal.ofReal |g (Φ q)| ^ p.toReal := himg1.symm
    _ = ∫⁻ t in T, ∫⁻ s in S, ENNReal.ofReal |g (Φ (t, s))| ^ p.toReal := hsplit1
    _ ≤ ∫⁻ t in T, ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          (ENNReal.ofReal δ * ENNReal.ofReal |g (Φ (t, 0))| ^ p.toReal
            + ENNReal.ofReal (δ ^ p.toReal) *
              ∫⁻ s in S, ENNReal.ofReal |W (Φ (t, s))| ^ p.toReal) :=
        lintegral_mono_ae hslice
    _ = ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          ∫⁻ t in T, (ENNReal.ofReal δ * ENNReal.ofReal |g (Φ (t, 0))| ^ p.toReal
            + ENNReal.ofReal (δ ^ p.toReal) *
              ∫⁻ s in S, ENNReal.ofReal |W (Φ (t, s))| ^ p.toReal) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          ((ENNReal.ofReal δ * ∫⁻ t in T, ENNReal.ofReal |g (Φ (t, 0))| ^ p.toReal)
            + ENNReal.ofReal (δ ^ p.toReal) *
              ∫⁻ t in T, ∫⁻ s in S, ENNReal.ofReal |W (Φ (t, s))| ^ p.toReal) := by
        rw [lintegral_add_left (hH0.const_mul (ENNReal.ofReal δ))]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          ((ENNReal.ofReal δ * ∫⁻ t in T, ENNReal.ofReal |g (Φ (t, 0))| ^ p.toReal)
            + ENNReal.ofReal (δ ^ p.toReal) *
              ∫⁻ q in R, ENNReal.ofReal |W (Φ q)| ^ p.toReal) := by
        rw [← hsplit2]
    _ = ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          ((ENNReal.ofReal δ * ∫⁻ t in T, ENNReal.ofReal |g (Φ (t, 0))| ^ p.toReal)
            + ENNReal.ofReal (δ ^ p.toReal) *
              ∫⁻ z in Φ '' R, ENNReal.ofReal |W z| ^ p.toReal) := by
        rw [show (∫⁻ q in R, ENNReal.ofReal |W (Φ q)| ^ p.toReal)
          = ∫⁻ z in Φ '' R, ENNReal.ofReal |W z| ^ p.toReal from himg2]

/-- **板层估计（`traceChartParam` 版本，带边界值项）**：把 `trace_layer_param_le_trace` 的
四个参数化假设用 `Trace.lean` 中已证的保测性 / 互逆性 / 可测性自动填好。 -/
theorem trace_layer_chart_le_trace {m : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {i : Fin (m + 1)} {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)}
    {δ : ℝ} (hδ : 0 < δ)
    {g : traceRn (m + 1) → ℝ} (hg : Measurable g)
    {W : traceRn (m + 1) → ℝ} (hW : Measurable W)
    {T : Set (traceRn m)} (hT : MeasurableSet T)
    (hac : ∀ᵐ t ∂(volume.restrict T),
      AbsolutelyContinuousOnInterval (fun s => g (traceChartParam i e (t, s))) 0 δ)
    (hderiv : ∀ᵐ t ∂(volume.restrict T),
      (fun s => deriv (fun s => g (traceChartParam i e (t, s))) s)
        =ᵐ[volume.restrict (Set.Ioo 0 δ)] (fun s => W (traceChartParam i e (t, s))))
    (hLq : ∀ᵐ t ∂(volume.restrict T), IntegrableOn
      (fun s => |deriv (fun s => g (traceChartParam i e (t, s))) s| ^ p.toReal)
        (Set.Ioo 0 δ) volume) :
    ∫⁻ z in traceChartParam i e '' (T ×ˢ Set.Ioo 0 δ), ENNReal.ofReal |g z| ^ p.toReal
      ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
        ((ENNReal.ofReal δ *
            ∫⁻ t in T, ENNReal.ofReal |g (traceChartParam i e (t, 0))| ^ p.toReal)
          + ENNReal.ofReal (δ ^ p.toReal) *
            ∫⁻ z in traceChartParam i e '' (T ×ˢ Set.Ioo 0 δ),
              ENNReal.ofReal |W z| ^ p.toReal) :=
  trace_layer_param_le_trace (m := m) (p := p) hp hptop hδ
    (measurePreserving_traceChartParam (m := m) i e)
    (traceChartParamInv_traceChartParam (m := m) i e)
    (traceChartParam_traceChartParamInv (m := m) i e)
    (measurable_traceChartParamInv (m := m) i e)
    hg hW hT hac hderiv hLq

/-! ## 迹类为零的定量形式：光滑逼近的迹在 `L^p(σ)` 中趋于零

`traceOperatorCore_kernel` 的 `⇐` 方向假设 `T.toFun u [] =ᵐ 0`；上一轮已把它对齐到
**规范迹** `traceClass G u = 0`（`TraceKernel.traceClass_eq_zero_of_toFun_eq_zero`）。
下面这条把「规范迹为零」翻译成**定量**形式：逼近序列 `traceApproxData G hu` 的边界值
`traceSmoothLp` 在 `L^p(σ)` 中趋于零。它是「光滑逼近 + 边界截断」路线的起点：
截断尺度 `δ_m` 可以按 `‖tr a_m‖` 选取，使 `δ_m^{1-p} ‖tr a_m‖^p → 0`。 -/

set_option maxHeartbeats 1000000 in
/-- **规范迹为零 ⟹ 逼近序列的迹趋于零**（`1 ≤ p < ∞`）。

设 `G : traceGeo p U`、`u ∈ W^{1,p}(U)` 且 `traceClass G u = 0`。则
`traceApproxData G hu` 给出的光滑逼近 `a_m` 的边界值（即 `traceSmoothLp`）在
`L^p(σ)` 中趋于 `0`。 -/
theorem trace_traceSmoothLp_tendsto_zero [NeZero n] {p : ℝ≥0∞} {U : Set (traceRn n)}
    (G : traceGeo p U) [Fact (1 ≤ p)] {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u)
    (h0 : traceClass G u = 0) :
    Tendsto (fun m => traceSmoothLp G.isBounded G.isC1Boundary p
        ((traceApproxData G hu).1 m) ((traceApproxData_contDiff G hu m).continuous))
      atTop (nhds 0) := by
  have hspec := traceLimitOfMem_spec G hu
  have hEq : traceLimitOfMem G hu = 0 := by
    have hpos : traceLocalW1p p U u := traceLocalW1p_of_memWkpOn hu
    have hw1 : MemWkpOn p 1 U (Classical.choose hpos) := (Classical.choose_spec hpos).1
    have hw2 : u =ᵐ[volume.restrict U] Classical.choose hpos := (Classical.choose_spec hpos).2
    have htc : traceClass G u = traceLimitOfMem G hw1 := by
      unfold traceClass
      rw [dif_pos hpos]
    have hswap : traceLimitOfMem G hw1 = traceLimitOfMem G hu :=
      traceLimitOfMem_ae_eq G hw1 hu hw2.symm
    rw [htc, hswap] at h0
    exact h0
  rwa [hEq] at hspec

end LeanProject.PDE
