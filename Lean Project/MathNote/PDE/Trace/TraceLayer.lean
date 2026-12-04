import MathNote.PDE.Trace.Trace

/-!
# 边界层估计：一元 FTC 与板层幂平均

## 用途（`Trace.lean` 中 `traceOperatorCore_kernel` 的 `⇐` 方向）

`tr u = 0 ⇒ u ∈ W^{k,p}_0(U)` 归结为**边界层估计**：取 `ζ_δ ∈ C_c^∞(U)` 满足
`ζ_δ ≡ 1` 于 `{dist(·, ∂U) ≥ δ}`、`‖D ζ_δ‖ ≤ C/δ`，需 `‖u - ζ_δ u‖_{W^{1,p}(U)} → 0`；
其中唯一非平凡的一步是板层质量的小性 `δ^{-p} ∫_{U ∩ {dist(·,∂U) < δ}} |u|^p → 0`。

本文件给出这一步所需的**一元解析核心**：沿拉平坐标的法向把 `u(y, ·)` 用其法向导数表示。

## 本文件内容

* `trace_ac_integral_deriv_sub`：绝对连续函数在子区间上的牛顿–莱布尼茨公式；
* `trace_ac_abs_le_integral`：`G(a) = 0` 时 `|G(s)| ≤ ∫_a^b |G'|`（`s ∈ (a,b)`）；
* `trace_rpow_integral_le_integral_rpow`：区间上的幂平均不等式
  `(∫_a^b f)^q ≤ (b-a)^{q-1} ∫_a^b f^q`（`q ≥ 1`、`f ≥ 0`，只需可积性，**不需连续性**）；
* `trace_layer_one_dim_real` / `trace_layer_one_dim`：**一维板层估计**
  `∫_a^{a+δ} |G|^q ≤ δ^q ∫_a^{a+δ} |G'|^q`（实形式与 `ℝ≥0∞` 形式）。

## 精确剩余缺口

一维估计的假设「`G` 在 `[a, a+δ]` 上绝对连续且 `G a = 0`」无法从 `MemWkpOn` 自动得到：
需要「Sobolev 函数沿几乎每条法向线段绝对连续」的 ACL 定理，本库目前没有 ACL 理论
（见 `DifferenceQuotient.lean`、`DqwAclCore.lean` 的评估）。因此无条件版本的唯一新输入
就是沿法向的 ACL。详见 `Trace.lean` 中 `traceOperatorCore_kernel` 的 docstring。
-/

namespace LeanProject.PDE

open MeasureTheory
open scoped Topology ENNReal

/-! ## 一元的牛顿–莱布尼茨公式与零点控制 -/

/-- **绝对连续函数在子区间上的牛顿–莱布尼茨公式**：若 `G` 在 `[a,b]` 上绝对连续、
`a ≤ s ≤ b`，则 `∫_a^s G' = G s - G a`。 -/
theorem trace_ac_integral_deriv_sub {G : ℝ → ℝ} {a b s : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval G a b) (has : a ≤ s) (hsb : s ≤ b) :
    ∫ t in a..s, deriv G t = G s - G a := by
  have hsub : Set.uIcc a s ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le has, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc le_rfl hsb
  exact (hac.mono hsub).integral_deriv_eq_sub

/-- **零点控制**：绝对连续函数 `G` 若 `G a = 0`，则对 `s ∈ (a,b)` 有
`|G s| ≤ ∫_a^b |G'|`。 -/
theorem trace_ac_abs_le_integral {G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval G a b) (h0 : G a = 0) {s : ℝ}
    (hs : s ∈ Set.Ioo a b) :
    |G s| ≤ ∫ t in a..b, |deriv G t| := by
  have hInt : IntervalIntegrable (fun t => |deriv G t|) volume a b :=
    IntervalIntegrable.abs hac.intervalIntegrable_deriv
  have h1 : ∫ t in a..s, deriv G t = G s := by
    rw [trace_ac_integral_deriv_sub hab hac hs.1.le hs.2.le, h0, sub_zero]
  have h2 : |G s| = |∫ t in a..s, deriv G t| := by rw [h1]
  rw [h2]
  refine (intervalIntegral.abs_integral_le_integral_abs hs.1.le).trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl hs.1.le hs.2.le
    (ae_of_all _ fun t => abs_nonneg (deriv G t)) hInt

/-! ## 区间上的幂平均不等式（只需可积性，不需连续性） -/

/-- **区间上的幂平均不等式**：`q ≥ 1`、`f ≥ 0`、`a < b` 时
`(∫_a^b f)^q ≤ (b-a)^{q-1} ∫_a^b f^q`。

证明：`x ↦ x^q` 在 `[0,∞)` 上凸（`convexOn_rpow`），对测度 `volume.restrict (Ioo a b)`
用 Jensen（`ConvexOn.map_set_average_le`）。只需 `f` 与 `f^q` 的可积性，**不需要** `f`
连续；这一点是与 `trace_rpow_integral_le_unit`（要求 `Continuous`）的关键区别，
因为绝对连续函数的导数不必连续。 -/
theorem trace_rpow_integral_le_integral_rpow {q : ℝ} (hq : 1 ≤ q) {f : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) {a b : ℝ} (hab : a < b)
    (hfi : IntegrableOn f (Set.Ioo a b) volume)
    (hgi : IntegrableOn (fun x => (f x) ^ q) (Set.Ioo a b) volume) :
    (∫ x in a..b, f x) ^ q ≤ (b - a) ^ (q - 1) * ∫ x in a..b, (f x) ^ q := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hne : volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr hba).ne'
  have hne_top : volume (Set.Ioo a b) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have key := (convexOn_rpow hq).map_set_average_le (s := Set.Ici 0) (t := Set.Ioo a b)
    (f := f) (g := fun x : ℝ => x ^ q) (μ := volume)
    (Real.continuous_rpow_const (q := q)).continuousOn isClosed_Ici hne hne_top
    (ae_of_all _ fun x => Set.mem_Ici.mpr (hf x)) hfi hgi
  rw [setAverage_eq, setAverage_eq, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal hba.le, smul_eq_mul] at key
  have hIeq : ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
    rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hGeq : ∫ x in Set.Ioo a b, (f x) ^ q = ∫ x in a..b, (f x) ^ q := by
    rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIeq, hGeq] at key
  set I : ℝ := ∫ x in a..b, f x with hI
  set J : ℝ := ∫ x in a..b, (f x) ^ q with hJ
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab.le fun x _ => hf x
  have hIinv0 : 0 ≤ (b - a)⁻¹ * I := mul_nonneg (inv_nonneg.mpr hba.le) hI0
  have hIeq2 : I = (b - a) * ((b - a)⁻¹ * I) := by
    field_simp
  calc I ^ q = ((b - a) * ((b - a)⁻¹ * I)) ^ q := by
        conv_lhs => rw [hIeq2]
    _ = (b - a) ^ q * ((b - a)⁻¹ * I) ^ q := Real.mul_rpow hba.le hIinv0
    _ ≤ (b - a) ^ q * ((b - a)⁻¹ * J) :=
        mul_le_mul_of_nonneg_left key (Real.rpow_nonneg hba.le q)
    _ = (b - a) ^ (q - 1) * J := by
        rw [Real.rpow_sub_one hba.ne']
        field_simp

/-! ## 一维板层估计 -/

/-- **一维板层估计（实形式）**：`q ≥ 1`、`0 < δ`，若 `G` 在 `[a, a+δ]` 上绝对连续、
`G a = 0`，且 `|G'|^q` 在此区间上可积，则
`∫_a^{a+δ} |G|^q ≤ δ^q ∫_a^{a+δ} |G'|^q`。

证明：由零点控制得 `|G s| ≤ A := ∫_a^{a+δ}|G'|`（对一切 `s ∈ (a, a+δ)`），故
`∫|G|^q ≤ δ A^q`；再由幂平均不等式 `A^q ≤ δ^{q-1}∫|G'|^q`。常数 `δ^q` 是最优阶
（沿法向的一元 Poincaré 不等式）。 -/
theorem trace_layer_one_dim_real {q : ℝ} (hq : 1 ≤ q) {G : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hac : AbsolutelyContinuousOnInterval G a (a + δ)) (h0 : G a = 0)
    (hLq : IntegrableOn (fun s => |deriv G s| ^ q) (Set.Ioo a (a + δ)) volume) :
    ∫ s in a..(a + δ), |G s| ^ q ≤ δ ^ q * ∫ s in a..(a + δ), |deriv G s| ^ q := by
  have hbal : a ≤ a + δ := by linarith
  have hq0 : 0 ≤ q := le_trans zero_le_one hq
  set A : ℝ := ∫ t in a..(a + δ), |deriv G t| with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hbal fun t _ => abs_nonneg _
  -- 逐点界 `|G s|^q ≤ A^q`
  have hpt : ∀ s ∈ Set.Ioo a (a + δ), |G s| ^ q ≤ A ^ q := fun s hs =>
    Real.rpow_le_rpow (abs_nonneg _) (trace_ac_abs_le_integral hbal hac h0 hs) hq0
  -- `|G|^q` 在区间上可积
  have hGint : IntervalIntegrable (fun s => |G s| ^ q) volume a (a + δ) :=
    ((Real.continuous_rpow_const (q := q)).comp_continuousOn hac.continuousOn.abs
      ).intervalIntegrable
  have hmono : ∫ s in a..(a + δ), |G s| ^ q ≤ ∫ s in a..(a + δ), A ^ q :=
    intervalIntegral.integral_mono_on_of_le_Ioo hbal hGint intervalIntegrable_const hpt
  have hconst : ∫ s in a..(a + δ), (fun _ => A ^ q) s = A ^ q * δ := by
    rw [intervalIntegral.integral_const]
    ring
  -- 幂平均
  have hderiv_int : IntegrableOn (fun t => |deriv G t|) (Set.Ioo a (a + δ)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hbal]
    exact IntervalIntegrable.abs hac.intervalIntegrable_deriv
  have hJ := trace_rpow_integral_le_integral_rpow (q := q) hq
    (f := fun t => |deriv G t|) (fun t => abs_nonneg _) (show a < a + δ by linarith)
    hderiv_int hLq
  rw [show a + δ - a = δ by ring] at hJ
  have hpow : δ ^ (q - 1) * δ = δ ^ q := by
    rw [← Real.rpow_add_one hδ.ne']
    ring_nf
  calc ∫ s in a..(a + δ), |G s| ^ q ≤ A ^ q * δ := by
        rw [← hconst]
        exact hmono
    _ ≤ (δ ^ (q - 1) * ∫ s in a..(a + δ), |deriv G s| ^ q) * δ :=
        mul_le_mul_of_nonneg_right hJ hδ.le
    _ = δ ^ q * ∫ s in a..(a + δ), |deriv G s| ^ q := by
        rw [← hpow]
        ring

/-- **一维板层估计（`ℝ≥0∞` 形式）**：`1 ≤ p < ∞`、`0 < δ`，若 `G` 在 `[a, a+δ]` 上
绝对连续、`G a = 0`，则
`∫⁻_{s ∈ (a,a+δ)} |G s|^p ≤ δ^p ∫⁻_{s ∈ (a,a+δ)} |G' s|^p`。 -/
theorem trace_layer_one_dim {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {G : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hac : AbsolutelyContinuousOnInterval G a (a + δ)) (h0 : G a = 0)
    (hLq : IntegrableOn (fun s => |deriv G s| ^ p.toReal) (Set.Ioo a (a + δ)) volume) :
    ∫⁻ s in Set.Ioo a (a + δ), ENNReal.ofReal |G s| ^ p.toReal
      ≤ ENNReal.ofReal (δ ^ p.toReal) *
        ∫⁻ s in Set.Ioo a (a + δ), ENNReal.ofReal |deriv G s| ^ p.toReal := by
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hq0 : 0 ≤ p.toReal := le_trans zero_le_one hq1
  have hbal : a ≤ a + δ := by linarith
  have hreal := trace_layer_one_dim_real (q := p.toReal) hq1 (G := G) hδ hac h0 hLq
  -- 左侧：`∫⁻ ofReal |G|^q = ofReal (∫ |G|^q)`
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
  rw [hL, hR, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le p.toReal)]
  exact ENNReal.ofReal_le_ofReal hreal


/-! ## 参数化板层估计（Fubini + 一元 FTC + 保测换元） -/

/-- **参数化板层估计**：设 `Φ : ℝᵐ × ℝ → ℝ^{m+1}` 保测（`volume.prod volume` 到 `volume`）、
`T ⊆ ℝᵐ` 可测、`δ > 0`。若对 `σ`-a.e. `t ∈ T` 一元函数 `s ↦ g (Φ (t, s))` 在 `[0, δ]` 上
绝对连续、在 `s = 0` 处为零、其导数 `σ`-a.e. 等于`W (Φ (t, s))`，则板层
`Φ '' (T ×ˢ (0, δ))` 上的 `L^p` 质量被法向导数 `W` 的 `L^p` 质量控制，常数恰为 `δ^p`：

`∫⁻_{Φ '' (T ×ˢ (0,δ))} |g|^p ≤ δ^p ∫⁻_{Φ '' (T ×ˢ (0,δ))} |W|^p`。

这是「边界层小性」的**参数化形式**：`Φ := traceChartParam i e` 时 `Φ '' R` 就是拉平坐标下的
板层（见 `measurePreserving_traceChartParam`），`W` 为沿法向 `e.symm eᵢ` 的（弱）方向导数。
证明：逐 `t` 用一元板层估计 `trace_layer_one_dim`，再用 Tonelli（`setLIntegral_prod`）与
保测换元（`trace_lintegral_image_of_measurePreserving`）把参数空间上的积分送回 `U`。 -/
theorem trace_layer_param_le {m : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ)
    {Φ : traceRn m × ℝ → traceRn (m + 1)} {Φinv : traceRn (m + 1) → traceRn m × ℝ}
    (hΦ : MeasurePreserving Φ (volume.prod volume) volume)
    (hleft : ∀ q, Φinv (Φ q) = q) (hright : ∀ z, Φ (Φinv z) = z) (hΦinv : Measurable Φinv)
    {g : traceRn (m + 1) → ℝ} (hg : Measurable g)
    {W : traceRn (m + 1) → ℝ} (hW : Measurable W)
    {T : Set (traceRn m)} (hT : MeasurableSet T)
    (hac : ∀ᵐ t ∂(volume.restrict T),
      AbsolutelyContinuousOnInterval (fun s => g (Φ (t, s))) 0 δ)
    (h0 : ∀ᵐ t ∂(volume.restrict T), g (Φ (t, 0)) = 0)
    (hderiv : ∀ᵐ t ∂(volume.restrict T),
      (fun s => deriv (fun s => g (Φ (t, s))) s) =ᵐ[volume.restrict (Set.Ioo 0 δ)]
        (fun s => W (Φ (t, s))))
    (hLq : ∀ᵐ t ∂(volume.restrict T), IntegrableOn
      (fun s => |deriv (fun s => g (Φ (t, s))) s| ^ p.toReal) (Set.Ioo 0 δ) volume) :
    ∫⁻ z in Φ '' (T ×ˢ Set.Ioo 0 δ), ENNReal.ofReal |g z| ^ p.toReal
      ≤ ENNReal.ofReal (δ ^ p.toReal) *
        ∫⁻ z in Φ '' (T ×ˢ Set.Ioo 0 δ), ENNReal.ofReal |W z| ^ p.toReal := by
  classical
  set S : Set ℝ := Set.Ioo 0 δ with hS
  set R : Set (traceRn m × ℝ) := T ×ˢ S with hR
  have hRmeas : MeasurableSet R := hT.prod measurableSet_Ioo
  -- 逐 `t` 的一元板层估计
  have hslice : ∀ᵐ t ∂(volume.restrict T),
      ∫⁻ s in S, ENNReal.ofReal |g (Φ (t, s))| ^ p.toReal
        ≤ ENNReal.ofReal (δ ^ p.toReal) *
          ∫⁻ s in S, ENNReal.ofReal |W (Φ (t, s))| ^ p.toReal := by
    filter_upwards [hac, h0, hderiv, hLq] with t ht1 ht2 ht3 ht4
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
    have hmain := trace_layer_one_dim (p := p) (G := fun s => g (Φ (t, s))) (a := 0)
      (δ := δ) hp hptop hδ ht1' ht2 ht4'
    rw [hconv'] at hmain
    simpa using hmain
  -- 可测性
  have hH : Measurable fun z : traceRn (m + 1) => ENNReal.ofReal |g z| ^ p.toReal :=
    ENNReal.continuous_rpow_const.measurable.comp (Measurable.ennreal_ofReal hg.abs)
  have hH' : Measurable fun z : traceRn (m + 1) => ENNReal.ofReal |W z| ^ p.toReal :=
    ENNReal.continuous_rpow_const.measurable.comp (Measurable.ennreal_ofReal hW.abs)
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
    _ ≤ ∫⁻ t in T, ENNReal.ofReal (δ ^ p.toReal) *
          ∫⁻ s in S, ENNReal.ofReal |W (Φ (t, s))| ^ p.toReal := lintegral_mono_ae hslice
    _ = ENNReal.ofReal (δ ^ p.toReal) *
          ∫⁻ t in T, ∫⁻ s in S, ENNReal.ofReal |W (Φ (t, s))| ^ p.toReal :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (δ ^ p.toReal) * ∫⁻ q in R, ENNReal.ofReal |W (Φ q)| ^ p.toReal := by
        rw [hsplit2]
    _ = ENNReal.ofReal (δ ^ p.toReal) * ∫⁻ z in Φ '' R, ENNReal.ofReal |W z| ^ p.toReal := by
        rw [himg2]


/-! ## `C¹` 情形的无条件版本 -/

/-- **`C¹` 函数在闭区间上绝对连续**：`ContDiff ℝ 1 G → AbsolutelyContinuousOnInterval G a b`。
证明：`G` 在 `[a,b]` 上等于 `G a + ∫_a^x G'`（牛顿–莱布尼茨公式），
而积分函数绝对连续（`IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`）。 -/
theorem trace_absolutelyContinuousOnInterval_of_contDiff {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (a b : ℝ) : AbsolutelyContinuousOnInterval G a b := by
  have hderiv : ∀ x : ℝ, HasDerivAt G (deriv G x) x := fun x =>
    ((hG.differentiable (by simp)).differentiableAt).hasDerivAt
  have hcont : Continuous (deriv G) := hG.continuous_deriv_one
  have hint : IntervalIntegrable (deriv G) volume a b := hcont.intervalIntegrable a b
  have hbase : AbsolutelyContinuousOnInterval (fun x => ∫ t in a..x, deriv G t) a b :=
    hint.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  -- 平移一个常数不改变绝对连续性（`dist (c + u) (c + v) = dist u v`）
  have hshift : AbsolutelyContinuousOnInterval (fun x => G a + ∫ t in a..x, deriv G t) a b := by
    simp only [AbsolutelyContinuousOnInterval] at hbase ⊢
    refine hbase.congr' ?_
    filter_upwards with E
    exact Finset.sum_congr rfl fun i _ => by
      rw [Real.dist_eq, Real.dist_eq]
      congr 1
      ring
  refine hshift.congr ?_
  intro x _
  show G a + ∫ t in a..x, deriv G t = G x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    (hcont.intervalIntegrable a x)]
  ring

/-- **一维板层估计（`C¹` 情形，无条件）**：`q ≥ 1`、`0 < δ`、`G` 是 `C¹` 函数且
`G a = 0`，则 `∫_a^{a+δ} |G|^q ≤ δ^q ∫_a^{a+δ} |G'|^q`。

这是 `trace_layer_one_dim_real` 的无条件形式（绝对连续性与可积性都由 `C¹` 自动给出）。 -/
theorem trace_layer_one_dim_contDiff {q : ℝ} (hq : 1 ≤ q) {G : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hG : ContDiff ℝ 1 G) (h0 : G a = 0) :
    ∫ s in a..(a + δ), |G s| ^ q ≤ δ ^ q * ∫ s in a..(a + δ), |deriv G s| ^ q := by
  have hcont : Continuous fun s => |deriv G s| ^ q :=
    (Real.continuous_rpow_const (q := q)).comp hG.continuous_deriv_one.abs
  refine trace_layer_one_dim_real (q := q) hq (G := G) (a := a) (δ := δ) hδ
    (trace_absolutelyContinuousOnInterval_of_contDiff hG a (a + δ)) h0 ?_
  exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Set.Ioo_subset_Icc_self


/-! ## 与 `traceChartParam` 的直接对接 -/

/-- **板层估计（`traceChartParam` 版本）**：把 `trace_layer_param_le` 的四个参数化假设
（保测性、双向互逆、逆的可测性）用 `Trace.lean` 中已证的
`measurePreserving_traceChartParam`、`traceChartParamInv_traceChartParam`、
`traceChartParam_traceChartParamInv`、`measurable_traceChartParamInv` 自动填好。

于是板层 `traceChartParam i e '' (T ×ˢ (0, δ))`（即拉平坐标下、法向厚度为 `δ` 的边界层）
的 `L^p` 质量被法向（弱）方向导数 `W` 的 `L^p` 质量控制，常数为 `δ^p`。 -/
theorem trace_layer_chart_le {m : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {i : Fin (m + 1)} {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)}
    {δ : ℝ} (hδ : 0 < δ)
    {g : traceRn (m + 1) → ℝ} (hg : Measurable g)
    {W : traceRn (m + 1) → ℝ} (hW : Measurable W)
    {T : Set (traceRn m)} (hT : MeasurableSet T)
    (hac : ∀ᵐ t ∂(volume.restrict T),
      AbsolutelyContinuousOnInterval (fun s => g (traceChartParam i e (t, s))) 0 δ)
    (h0 : ∀ᵐ t ∂(volume.restrict T), g (traceChartParam i e (t, 0)) = 0)
    (hderiv : ∀ᵐ t ∂(volume.restrict T),
      (fun s => deriv (fun s => g (traceChartParam i e (t, s))) s)
        =ᵐ[volume.restrict (Set.Ioo 0 δ)] (fun s => W (traceChartParam i e (t, s))))
    (hLq : ∀ᵐ t ∂(volume.restrict T), IntegrableOn
      (fun s => |deriv (fun s => g (traceChartParam i e (t, s))) s| ^ p.toReal)
        (Set.Ioo 0 δ) volume) :
    ∫⁻ z in traceChartParam i e '' (T ×ˢ Set.Ioo 0 δ), ENNReal.ofReal |g z| ^ p.toReal
      ≤ ENNReal.ofReal (δ ^ p.toReal) *
        ∫⁻ z in traceChartParam i e '' (T ×ˢ Set.Ioo 0 δ),
          ENNReal.ofReal |W z| ^ p.toReal :=
  trace_layer_param_le (m := m) (p := p) hp hptop hδ
    (measurePreserving_traceChartParam (m := m) i e)
    (traceChartParamInv_traceChartParam (m := m) i e)
    (traceChartParam_traceChartParamInv (m := m) i e)
    (measurable_traceChartParamInv (m := m) i e)
    hg hW hT hac h0 hderiv hLq

end LeanProject.PDE
