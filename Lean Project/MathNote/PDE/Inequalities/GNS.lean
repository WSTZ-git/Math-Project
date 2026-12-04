import Mathlib
import MathNote.PDE.Tools.LineIntegral
import MathNote.PDE.Inequalities.SobolevExp

/-!
# Gagliardo–Nirenberg–Sobolev 不等式与 Morrey 不等式（§5.6）

对应 LaTeX：`Chapter-05/section-06.tex`。Evans《偏微分方程》5.6 节。

本文件在 `namespace LeanProject.PDE` 中以 `gns.` 为前缀，给出 Evans §5.6 的
Gagliardo–Nirenberg–Sobolev 不等式的**完整证明**（常数尖锐），以及 Morrey 不等式的
**完整证明**（Evans 5.6.2，不用极坐标）。

本文件 import 定义层 `SobolevExp.lean`（而非 `SobolevInequality.lean`），
因此 `SobolevInequality.lean` 可以反过来 import 本文件并把 `gns.gns_shadow`
接入为 `sobolevIneq.gns`；依赖图无环。

## 已证明的定理

| 名称 | 内容 | LaTeX |
|---|---|---|
| `gns.ofLp_sliceAt` | `sliceAt` 在 `WithLp.ofLp` 下即 `Function.update` | — |
| `gns.measurable_lintegral_sliceAt` | 沿坐标直线的 `lintegral` 保持可测 | — |
| `gns.gridLines` | 网格线引理（迭代 Hölder） | `theorem:Gagliardo--Nirenberg--Sobolev不等式` |
| `gns.gagliardo` | Gagliardo 不等式 `∫\|u\|^{n/(n-1)} ≤ (∫‖Du‖)^{n/(n-1)}` | 同上，Evans 5.6.1 Step 1–2 |
| `gns.gagliardo_testFunction` | 上式对试验函数的形式 | 同上 |
| `gns.gagliardo_eLpNorm` | `‖u‖_{L^{n/(n-1)}} ≤ ‖Du‖_{L¹}`（常数 1） | 同上 |
| `gns.testFunction` | GNS：`‖φ‖_{L^{p*}} ≤ (p(n-1)/(n-p))‖Dφ‖_{L^p}` | `theorem:Gagliardo--Nirenberg--Sobolev不等式` |
| `gns.gns_shadow` | 与 `sobolevIneq.gns` 逐字相同的陈述（已证） | 同上 |

`gns.gridLines` 是本文件的关键技术砖块：它把 Mathlib 的
`MeasureTheory.lintegral_prod_lintegral_pow_le`（`Fin n → ℝ` 上带乘积测度的网格线引理）
沿 `PiLp.volume_preserving_ofLp` 搬运到 `EuclideanSpace ℝ (Fin n)` 上，从而可以直接与
`LineIntegral.lean` 中的坐标切片 `sliceAt` 配合使用，且**不需要**换到乘积空间。

## 常数

GNS 的常数恰为 `p(n-1)/(n-p)`（Evans 的常数），因为 `p = 1` 的 Gagliardo 不等式
常数恰为 `1`（不是某个只依赖 `n` 的常数）。这是本文件把网格线引理搬运到
`EuclideanSpace` 上直接证明 `p = 1` 情形（而不是引用
`MeasureTheory.lintegral_pow_le_pow_lintegral_fderiv`，后者的常数是
`lintegralPowLePowLIntegralFDerivConst`，不可控）的原因。

## Morrey 不等式（Evans §5.6.2，本文件已完整证明）

`gns.morrey_testFunction`：**Morrey 不等式**（`theorem:Morrey不等式`）。
证明**不用极坐标**，而用「球平均 + 相似变换 + 球上 Hölder + 对 `t` 积分」，
技术砖块如下（均在本文件中证明）：

| 名称 | 内容 |
|---|---|
| `gns.ballConst` | 单位球体积常数 `ω_n = √π^n/Γ(n/2+1)` |
| `gns.volume_ball_eq` | `volume (ball x r) = ofReal (r^n ω_n)` |
| `gns.map_smul_translate_ball` | `Measure.map (z ↦ x + t(z-x)) volume = ofReal ((abs t ^ n)⁻¹) • volume` |
| `gns.lintegral_ball_change` | 球上变量替换 `∫_{B(x,r)} F(x+t(z-x)) = (t^n)⁻¹ ∫_{B(x,tr)} F` |
| `gns.segment_integral` | 线段公式 `u y - u x = ∫₀¹ Du(x+t(y-x))·(y-x) dt` |
| `gns.lintegral_rpow_Ioc` | `∫₀¹ t^s dt = 1/(s+1)`（`s > -1`）的 `lintegral` 形式 |
| `gns.lintegral_le_eLpNorm_mul_rpow_volume` | 球上 Hölder `∫_s ‖f‖ ≤ ‖f‖_{L^p(s)} (vol s)^(1-1/p)` |
| `gns.ball_integral_estimate` | `∫_{B(x,r)} abs(u(x)-u(z)) ≤ C r^(n+γ) ‖Du‖_{L^p}` |
| `gns.abs_sub_le_holderConst` | 逐点振荡估计 `abs(u(x)-u(y)) ≤ C‖x-y‖^γ ‖Du‖_{L^p}` |
| `gns.supNorm_le` | 一致范数估计 `‖u(x)‖ ≤ 2C(‖u‖_{L^p}+‖Du‖_{L^p})` |
| `gns.morrey_testFunction` | **Morrey 不等式**（`theorem:Morrey不等式`） |

`p > n` 只在 `∫₀¹ t^(-n/p)dt = p/(p-n)` 处进入证明。
-/

open MeasureTheory Set
open scoped Topology ENNReal

namespace LeanProject.PDE

set_option maxHeartbeats 1000000

variable {n : ℕ}

/-! ## 0. 坐标搬运：`EuclideanSpace ℝ (Fin n)` 与 `Fin n → ℝ` -/

/-- `WithLp.ofLp` 把 `sliceAt` 送成 `Function.update`。

这是把 `Fin n → ℝ` 上的网格线引理（`MeasureTheory.lintegral_prod_lintegral_pow_le`）
搬到 `EuclideanSpace ℝ (Fin n)` 上的关键恒等式：沿第 `i` 个坐标方向的直线
正好对应「把第 `i` 个坐标改成 `t`」。 -/
theorem gns.ofLp_sliceAt (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    WithLp.ofLp (sliceAt i x t) = Function.update (WithLp.ofLp x) i t := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [sliceAt, Function.update_self]
  · rw [Function.update_of_ne hj]
    simp [sliceAt, hj]

/-- 沿坐标直线的 `lintegral` 保持可测性。 -/
theorem gns.measurable_lintegral_sliceAt {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hf : Measurable f) (i : Fin n) :
    Measurable fun x : EuclideanSpace ℝ (Fin n) => ∫⁻ t : ℝ, f (sliceAt i x t) := by
  have hmp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ))
      volume volume := PiLp.volume_preserving_ofLp (Fin n)
  set F : (Fin n → ℝ) → ℝ≥0∞ := fun y => f (WithLp.toLp 2 y) with hFdef
  have hF : Measurable F := hf.comp (WithLp.measurable_toLp 2 (Fin n → ℝ))
  have h := hF.lmarginal (fun _ : Fin n => (volume : Measure ℝ)) (s := {i})
  rw [lmarginal_singleton] at h
  have heq : (fun x : EuclideanSpace ℝ (Fin n) => ∫⁻ t : ℝ, f (sliceAt i x t))
      = (fun x => ∫⁻ t : ℝ, F (Function.update (WithLp.ofLp x) i t)) := by
    funext x
    congr 1 with t
    show f (sliceAt i x t) = f (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t))
    rw [← gns.ofLp_sliceAt i x t, WithLp.toLp_ofLp]
  rw [heq]
  exact h.comp hmp.measurable

/-- **网格线引理**（`EuclideanSpace` 版本，Evans 5.6.1 Step 2）。

对 `1/p + 1/n = 1`（`Real.HolderConjugate n p`）与可测 `f : ℝⁿ → ℝ≥0∞`，

`∫_x ∏_i (∫_{t} f(x + (t - x_i)e_i) dt)^{1/(n-1)} dx ≤ (∫_x f)^{p}`。

这正是 Gagliardo 证明中「逐个变量积分并反复使用广义 Hölder」的严格形式，
由 Mathlib 的 `MeasureTheory.lintegral_prod_lintegral_pow_le` 沿
`PiLp.volume_preserving_ofLp` 搬运得到。 -/
theorem gns.gridLines {p : ℝ} (hp : Real.HolderConjugate (n : ℝ) p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, (∏ i : Fin n, (∫⁻ t : ℝ, f (sliceAt i x t)) ^ (1 / ((n : ℝ) - 1)))
      ≤ (∫⁻ x, f x) ^ p := by
  have hmp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ))
      volume volume := PiLp.volume_preserving_ofLp (Fin n)
  set F : (Fin n → ℝ) → ℝ≥0∞ := fun y => f (WithLp.toLp 2 y) with hFdef
  have hF : Measurable F := hf.comp (WithLp.measurable_toLp 2 (Fin n → ℝ))
  have hQ : Measurable fun y : Fin n → ℝ =>
      ∏ i : Fin n, (∫⁻ t : ℝ, F (Function.update y i t)) ^ (1 / ((n : ℝ) - 1)) := by
    refine Finset.measurable_prod _ (fun i _ => ?_)
    have h := hF.lmarginal (fun _ : Fin n => (volume : Measure ℝ)) (s := {i})
    rw [lmarginal_singleton] at h
    exact h.pow_const _
  have hp' : Real.HolderConjugate (↑(Fintype.card (Fin n))) p := by simpa using hp
  have key := MeasureTheory.lintegral_prod_lintegral_pow_le
    (fun _ : Fin n => (volume : Measure ℝ)) hp' hF
  simp only [Fintype.card_fin] at key
  rw [← volume_pi] at key
  have hQeq : ∀ x : EuclideanSpace ℝ (Fin n),
      (∏ i : Fin n, (∫⁻ t : ℝ, F (Function.update (WithLp.ofLp x) i t)) ^ (1 / ((n : ℝ) - 1)))
        = (∏ i : Fin n, (∫⁻ t : ℝ, f (sliceAt i x t)) ^ (1 / ((n : ℝ) - 1))) := by
    intro x
    refine Finset.prod_congr rfl (fun i _ => ?_)
    congr 1
    refine lintegral_congr (fun t => ?_)
    show f (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)) = f (sliceAt i x t)
    rw [← gns.ofLp_sliceAt i x t, WithLp.toLp_ofLp]
  have hleft : ∫⁻ x : EuclideanSpace ℝ (Fin n),
      (∏ i : Fin n, (∫⁻ t : ℝ, f (sliceAt i x t)) ^ (1 / ((n : ℝ) - 1)))
      = ∫⁻ y : Fin n → ℝ,
        (∏ i : Fin n, (∫⁻ t : ℝ, F (Function.update y i t)) ^ (1 / ((n : ℝ) - 1))) := by
    have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin n),
        (∏ i : Fin n, (∫⁻ t : ℝ, f (sliceAt i x t)) ^ (1 / ((n : ℝ) - 1)))
        = ∫⁻ x : EuclideanSpace ℝ (Fin n),
          (∏ i : Fin n, (∫⁻ t : ℝ, F (Function.update (WithLp.ofLp x) i t)) ^ (1 / ((n : ℝ) - 1))) :=
      lintegral_congr (fun x => (hQeq x).symm)
    rw [h1, ← lintegral_map hQ hmp.measurable, hmp.map_eq]
  have hright : ∫⁻ x : EuclideanSpace ℝ (Fin n), f x = ∫⁻ y : Fin n → ℝ, F y := by
    have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin n), f x
        = ∫⁻ x : EuclideanSpace ℝ (Fin n), F (WithLp.ofLp x) := by
      refine lintegral_congr (fun x => ?_)
      show f x = f (WithLp.toLp 2 (WithLp.ofLp x))
      rw [WithLp.toLp_ofLp]
    rw [h1, ← lintegral_map hF hmp.measurable, hmp.map_eq]
  rw [hleft, hright]
  exact key

/-! ## 1. Gagliardo 不等式（Evans §5.6.1 Step 1–2） -/

/-- **Gagliardo 不等式**（`theorem:Gagliardo--Nirenberg--Sobolev不等式` 的 `p = 1` 情形，
Evans 5.6.1 Step 1–2）。

设 `n ≥ 2`，`u : ℝⁿ → ℝ` 是 `C¹` 且有紧支撑。则

`∫ |u|^{n/(n-1)} ≤ (∫ ‖Du‖)^{n/(n-1)}`，

其中 `‖Du(x)‖` 是 Fréchet 导数的算子范数。常数恰为 `1`。

证明：对每个 `i` 与每个 `x`，由沿第 `i` 条坐标直线的线段公式
（`lineIntegral_contDiff_abs_le_lintegral`）得
`|u x| ≤ ∫_t ‖∂_i u(sliceAt i x t)‖ ≤ ∫_t ‖Du(sliceAt i x t)‖`。
对 `i` 连乘并开 `n-1` 次方得逐点估计
`|u x|^{n/(n-1)} ≤ ∏_i (∫_t ‖Du(sliceAt i x t)‖)^{1/(n-1)}`，
再对 `x` 积分并用网格线引理 `gns.gridLines`。 -/
theorem gns.gagliardo {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hn : 2 ≤ n) :
    ∫⁻ x, ENNReal.ofReal |u x| ^ ((n : ℝ) / ((n : ℝ) - 1))
      ≤ (∫⁻ x, ENNReal.ofReal ‖fderiv ℝ u x‖) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    have h : 1 < n := by omega
    exact_mod_cast h
  have hq0 : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) := by
    have h : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  have hp : Real.HolderConjugate (n : ℝ) ((n : ℝ) / ((n : ℝ) - 1)) :=
    Real.HolderConjugate.conjExponent hn1
  have hpt : ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      ENNReal.ofReal |u x| ≤ ∫⁻ t, ENNReal.ofReal ‖fderiv ℝ u (sliceAt i x t)‖ := by
    intro x i
    refine le_trans (lineIntegral_contDiff_abs_le_lintegral hu hc i x) (lintegral_mono fun t => ?_)
    exact ENNReal.ofReal_le_ofReal (by
      calc ‖(fderiv ℝ u (sliceAt i x t)) (EuclideanSpace.single i 1)‖
          ≤ ‖fderiv ℝ u (sliceAt i x t)‖ * ‖EuclideanSpace.single i 1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ u (sliceAt i x t)‖ := by simp)
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal ‖fderiv ℝ u x‖ :=
    ((continuous_norm.comp (contDiff_one_iff_fderiv.mp hu).2).measurable).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal |u x| ^ ((n : ℝ) / ((n : ℝ) - 1))
      = ∫⁻ x, (ENNReal.ofReal |u x| ^ (1 / ((n : ℝ) - 1))) ^ (n : ℝ) := by
        refine lintegral_congr (fun x => ?_)
        have hexp : ((n : ℝ) / ((n : ℝ) - 1)) = (1 / ((n : ℝ) - 1)) * (n : ℝ) := by
          rw [div_eq_inv_mul, one_div, mul_comm]
        rw [hexp]
        exact ENNReal.rpow_mul _ _ _
    _ = ∫⁻ x, ∏ _i : Fin n, ENNReal.ofReal |u x| ^ (1 / ((n : ℝ) - 1)) := by
        refine lintegral_congr (fun x => ?_)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.rpow_natCast]
    _ ≤ ∫⁻ x, ∏ i : Fin n,
          (∫⁻ t, ENNReal.ofReal ‖fderiv ℝ u (sliceAt i x t)‖) ^ (1 / ((n : ℝ) - 1)) := by
        refine lintegral_mono (fun x => ?_)
        exact Finset.prod_le_prod (fun i _ => ENNReal.rpow_le_rpow (hpt x i) hq0)
    _ ≤ (∫⁻ x, ENNReal.ofReal ‖fderiv ℝ u x‖) ^ ((n : ℝ) / ((n : ℝ) - 1)) :=
        gns.gridLines (n := n) (p := (n : ℝ) / ((n : ℝ) - 1))
          (f := fun x => ENNReal.ofReal ‖fderiv ℝ u x‖) hp hmeas

/-- **Gagliardo 不等式**（`TestFunction` 形式）。 -/
theorem gns.gagliardo_testFunction {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : TestFunction Ω φ) (hn : 2 ≤ n) :
    ∫⁻ x, ENNReal.ofReal |φ x| ^ ((n : ℝ) / ((n : ℝ) - 1))
      ≤ (∫⁻ x, ENNReal.ofReal ‖fderiv ℝ φ x‖) ^ ((n : ℝ) / ((n : ℝ) - 1)) :=
  gns.gagliardo (hφ.contDiff.of_le (by simp)) hφ.hasCompactSupport hn

/-- **Gagliardo 不等式**（`eLpNorm` 形式，常数 1）。

`‖u‖_{L^{n/(n-1)}} ≤ ‖Du‖_{L¹}`。 -/
theorem gns.gagliardo_eLpNorm {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hn : 2 ≤ n) :
    eLpNorm u (ENNReal.ofReal ((n : ℝ) / ((n : ℝ) - 1))) volume
      ≤ eLpNorm (fun x => ‖fderiv ℝ u x‖) (1 : ℝ≥0∞) volume := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    have h : 1 < n := by omega
    exact_mod_cast h
  have hepos : 0 < (n : ℝ) / ((n : ℝ) - 1) := by
    have h : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u x‖ :=
    continuous_norm.comp (contDiff_one_iff_fderiv.mp hu).2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hepos)
      ENNReal.ofReal_ne_top hu.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hepos.le,
    eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable]
  have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖u x‖ₑ ^ ((n : ℝ) / ((n : ℝ) - 1))
      = ∫⁻ x, ENNReal.ofReal |u x| ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
    refine lintegral_congr (fun x => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
  have h2 : ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖(fun x => ‖fderiv ℝ u x‖) x‖ₑ
      = ∫⁻ x, ENNReal.ofReal ‖fderiv ℝ u x‖ := by
    refine lintegral_congr (fun x => ?_)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
  rw [h1, h2]
  have hgag := gns.gagliardo hu hc hn
  refine le_trans (ENNReal.rpow_le_rpow hgag (by positivity)) ?_
  have hexp : ((n : ℝ) / ((n : ℝ) - 1)) * (1 / ((n : ℝ) / ((n : ℝ) - 1))) = 1 := by
    field_simp
  rw [← ENNReal.rpow_mul, hexp, ENNReal.rpow_one]

/-! ## 2. Gagliardo–Nirenberg–Sobolev 不等式（Evans 5.6.1 Step 3） -/

/-- **Gagliardo–Nirenberg–Sobolev 不等式**
（`theorem:Gagliardo--Nirenberg--Sobolev不等式`，`align:ch05-GNS`）。

设 `1 ≤ p < n`，`p* = np/(n-p)`。则对一切试验函数 `φ ∈ C_c^∞(Ω)`，

`‖φ‖_{L^{p*}(ℝⁿ)} ≤ (p(n-1)/(n-p)) ‖Dφ‖_{L^p(ℝⁿ)}`，

其中 `‖Dφ(x)‖` 是 Fréchet 导数的算子范数。

证明（Evans 5.6.1 Step 3）：令 `γ = p(n-1)/(n-p)`，对 `v = |φ|^γ` 用 `p = 1` 的
Gagliardo 不等式得

`(∫ |φ|^{p*})^{1/n'} ≤ γ ∫ |φ|^{γ-1}‖Dφ‖`，`n' = n/(n-1)`，

再用 Hölder（指数 `q = p/(p-1)` 与 `p`，注意 `(γ-1)q = p*`）得

`(∫ |φ|^{p*})^{1/n'} ≤ γ (∫ |φ|^{p*})^{1/q} (∫ ‖Dφ‖^p)^{1/p}`，

两端除以 `(∫ |φ|^{p*})^{1/q}` 并用 `1/n' - 1/q = 1/p*` 即得。 -/
theorem gns.testFunction {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : TestFunction Ω φ) :
    eLpNorm φ (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume ≤
      ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
        eLpNorm (sobolevIneq.gradNorm φ) (ENNReal.ofReal p) volume := by
  rw [sobolevIneq.conjugateExponent]
  rw [show sobolevIneq.gradNorm φ = (fun x => ‖fderiv ℝ φ x‖) from rfl]
  have hN1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt hp hpn
  have hN0 : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hN1
  have hn2 : 2 ≤ n := by
    have h2 : 1 < n := by exact_mod_cast hN1
    omega
  rcases eq_or_lt_of_le hp with hp1 | hp1
  · -- `p = 1`：直接由 Gagliardo 不等式
    rw [← hp1]
    have hconst : (1 : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) - 1) = 1 := by
      have h : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [mul_one, hconst, ENNReal.ofReal_one, one_mul]
    exact gns.gagliardo_eLpNorm (hφ.contDiff.of_le (by simp)) hφ.hasCompactSupport hn2
  · -- `1 < p`
    have hp0 : (0 : ℝ) < p := lt_trans zero_lt_one hp1
    have hnp : (0 : ℝ) < (n : ℝ) - p := sub_pos.mpr hpn
    have hNp' : (n : ℝ) - 1 ≠ 0 := by linarith
    have hpn' : p - 1 ≠ 0 := by linarith
    have hN0' : (n : ℝ) ≠ 0 := hN0.ne'
    have hNp : (n : ℝ) - p ≠ 0 := hnp.ne'
    -- `γ = p(n-1)/(n-p)` 作为 `ℝ≥0`，`v = |φ|^γ`
    set Γ : NNReal := ⟨p * ((n : ℝ) - 1) / ((n : ℝ) - p), by positivity⟩ with hΓ
    have hΓcoe : (Γ : ℝ) = p * ((n : ℝ) - 1) / ((n : ℝ) - p) := rfl
    have hΓpos : (0 : ℝ) < (Γ : ℝ) := by rw [hΓcoe]; positivity
    have h1Γ : 1 < (Γ : ℝ) := by
      rw [hΓcoe, one_lt_div hnp]
      nlinarith
    set v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ‖φ x‖ ^ (Γ : ℝ) with hv
    have hv_cont : ContDiff ℝ 1 v := (hφ.contDiff.of_le (by simp)).norm_rpow h1Γ
    have hv_supp : HasCompactSupport v := hφ.hasCompactSupport.norm.rpow_const hΓpos.ne'
    -- 指数别名
    set N' : ℝ := (n : ℝ) / ((n : ℝ) - 1) with hN'def
    set pStar : ℝ := (n : ℝ) * p / ((n : ℝ) - p) with hpStardef
    set q : ℝ := p / (p - 1) with hqdef
    have hpStar_pos : 0 < pStar := by rw [hpStardef]; positivity
    have hN'pos : 0 < N' := by rw [hN'def]; positivity
    have hq_eq : q = Real.conjExponent p := rfl
    have hqpos : 0 < q := by rw [hqdef]; positivity
    -- 三个指数恒等式
    have hγN : (Γ : ℝ) * N' = pStar := by
      rw [hΓcoe, hN'def, hpStardef]
      field_simp
    have h3γ : ((Γ : ℝ) - 1) * q = pStar := by
      rw [hΓcoe, hqdef, hpStardef]
      field_simp
      ring
    have h2q : 1 / N' - 1 / q = 1 / pStar := by
      rw [hN'def, hqdef, hpStardef]
      field_simp
      ring
    -- 核心 `lintegral`
    set A : ℝ≥0∞ := ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖φ x‖ₑ ^ pStar with hAdef
    set B : ℝ≥0∞ := ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ φ x‖ₑ ^ p with hBdef
    set Cc : ℝ≥0∞ := ∫⁻ x : EuclideanSpace ℝ (Fin n),
      ‖φ x‖ₑ ^ ((Γ : ℝ) - 1) * ‖fderiv ℝ φ x‖ₑ with hCdef
    -- `eLpNorm φ p* = A^{1/p*}`
    have hφaesm : AEStronglyMeasurable φ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      hφ.contDiff.continuous.aestronglyMeasurable
    have hfdiff : Differentiable ℝ φ := (hφ.contDiff.of_le (by simp)).differentiable one_ne_zero
    have hfdcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ φ x‖ :=
      continuous_norm.comp (contDiff_one_iff_fderiv.mp (hφ.contDiff.of_le (by simp))).2
    have hAeLp : eLpNorm φ (ENNReal.ofReal pStar) volume = A ^ (1 / pStar) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_ne_zero_iff.mpr hpStar_pos) ENNReal.ofReal_ne_top hφaesm,
        ENNReal.toReal_ofReal hpStar_pos.le]
    have hBeLp : eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume = B ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top hfdcont.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      congr 1
      rw [hBdef]
      refine lintegral_congr (fun x => ?_)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _), ofReal_norm]
    -- `A` 有限
    have hAfin : A ≠ ⊤ := by
      have hEq : eLpNorm φ (ENNReal.ofReal pStar) volume = eLpNorm' φ pStar volume := by
        rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr hpStar_pos)
          ENNReal.ofReal_ne_top hφaesm, ENNReal.toReal_ofReal hpStar_pos.le]
      have hmem : eLpNorm' φ pStar volume < ⊤ := by
        rw [← hEq]
        exact hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.hasCompactSupport |>.eLpNorm_lt_top
      have := lintegral_rpow_eNorm_lt_top_of_eLpNorm'_lt_top hpStar_pos hmem
      rw [hAdef]
      exact this.ne
    by_cases hA0 : A = 0
    · rw [hAeLp, hA0, ENNReal.zero_rpow_of_pos (by positivity : (0:ℝ) < 1 / pStar), hBeLp]
      positivity
    -- Gagliardo 应用于 `v`
    have hgns := gns.gagliardo_eLpNorm hv_cont hv_supp hn2
    have hveLp : eLpNorm v (ENNReal.ofReal N') volume = A ^ (1 / N') := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_ne_zero_iff.mpr hN'pos) ENNReal.ofReal_ne_top
        hv_cont.continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hN'pos.le]
      congr 1
      rw [hAdef]
      refine lintegral_congr (fun x => ?_)
      have h1 : ‖v x‖ₑ = ‖φ x‖ₑ ^ (Γ : ℝ) := by
        rw [hv]
        show ‖‖φ x‖ ^ (Γ : ℝ)‖ₑ = ‖φ x‖ₑ ^ (Γ : ℝ)
        rw [Real.eNorm_rpow_of_nonneg (norm_nonneg _) hΓpos.le]
        congr 1
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _), ofReal_norm]
      rw [h1, ← ENNReal.rpow_mul, hγN]
    -- 导数估计
    have hstep1 : ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ v x‖ₑ ≤ (Γ : ℝ≥0∞) * Cc := by
      have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
          ‖fderiv ℝ v x‖ₑ ≤ (Γ : ℝ≥0∞) * (‖φ x‖ₑ ^ ((Γ : ℝ) - 1) * ‖fderiv ℝ φ x‖ₑ) := by
        intro x
        calc ‖fderiv ℝ v x‖ₑ
            ≤ (Γ : ℝ≥0∞) * ‖φ x‖ₑ ^ ((Γ : ℝ) - 1) * ‖fderiv ℝ φ x‖ₑ :=
              eNorm_fderiv_norm_rpow_le hfdiff h1Γ
          _ = (Γ : ℝ≥0∞) * (‖φ x‖ₑ ^ ((Γ : ℝ) - 1) * ‖fderiv ℝ φ x‖ₑ) := by ring
      calc ∫⁻ x, ‖fderiv ℝ v x‖ₑ
          ≤ ∫⁻ x, (Γ : ℝ≥0∞) * (‖φ x‖ₑ ^ ((Γ : ℝ) - 1) * ‖fderiv ℝ φ x‖ₑ) :=
            lintegral_mono hpt
        _ = (Γ : ℝ≥0∞) * Cc := lintegral_const_mul _ (by
            refine Measurable.mul ?_ ?_
            · exact (measurable_eNorm.comp hφ.contDiff.continuous.measurable).pow_const _
            · exact measurable_eNorm.comp ((contDiff_one_iff_fderiv.mp
                (hφ.contDiff.of_le (by simp))).2).measurable)
    -- Hölder
    have hholder : Cc ≤ A ^ (1 / q) * B ^ (1 / p) := by
      have hqp : Real.HolderConjugate q p := by
        rw [hq_eq]
        exact (Real.HolderConjugate.conjExponent hp1).symm
      have hfmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) =>
          ‖φ x‖ₑ ^ ((Γ : ℝ) - 1)) volume :=
        (measurable_eNorm.comp hφ.contDiff.continuous.measurable).pow_const _ |>.aemeasurable
      have hgmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ φ x‖ₑ) volume :=
        (measurable_eNorm.comp ((contDiff_one_iff_fderiv.mp
          (hφ.contDiff.of_le (by simp))).2).measurable).aemeasurable
      have hmain := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (EuclideanSpace ℝ (Fin n)))
        hqp hfmeas hgmeas
      calc Cc = ∫⁻ x : EuclideanSpace ℝ (Fin n),
            (fun x => ‖φ x‖ₑ ^ ((Γ : ℝ) - 1)) x * (fun x => ‖fderiv ℝ φ x‖ₑ) x := by
            rw [hCdef]
        _ ≤ _ := hmain
        _ = A ^ (1 / q) * B ^ (1 / p) := by
            have h1 : (∫⁻ x : EuclideanSpace ℝ (Fin n),
                (‖φ x‖ₑ ^ ((Γ : ℝ) - 1)) ^ q) = A := by
              rw [hAdef]
              refine lintegral_congr (fun x => ?_)
              rw [← ENNReal.rpow_mul, h3γ]
            rw [h1, hBdef]
    -- 组装
    have hstep : A ^ (1 / N') ≤ (Γ : ℝ≥0∞) * (A ^ (1 / q) * B ^ (1 / p)) := by
      calc A ^ (1 / N') = eLpNorm v (ENNReal.ofReal N') volume := hveLp.symm
        _ ≤ eLpNorm (fun x => ‖fderiv ℝ v x‖) (1 : ℝ≥0∞) volume := hgns
        _ = ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ v x‖ₑ := by
            rw [eLpNorm_one_eq_lintegral_eNorm (μ := volume)
              (f := fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ v x‖)
              (continuous_norm.comp (contDiff_one_iff_fderiv.mp hv_cont).2).aestronglyMeasurable]
            refine lintegral_congr (fun x => ?_)
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _), ofReal_norm]
        _ ≤ (Γ : ℝ≥0∞) * Cc := hstep1
        _ ≤ (Γ : ℝ≥0∞) * (A ^ (1 / q) * B ^ (1 / p)) := by
            exact mul_le_mul_right hholder (Γ : ℝ≥0∞)
    have hAq0 : A ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hAfin).ne'
    have hAqt : A ^ (1 / q) ≠ ⊤ := by
      intro h
      rw [ENNReal.rpow_eq_top_iff] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hA0 h
      · exact hAfin h
    have hfinal : A ^ (1 / pStar) ≤ (Γ : ℝ≥0∞) * B ^ (1 / p) := by
      have hsub : (1 : ℝ) / pStar = 1 / N' - 1 / q := h2q.symm
      rw [hsub, ENNReal.rpow_sub _ _ hA0 hAfin, ENNReal.div_le_iff hAq0 hAqt]
      calc A ^ (1 / N')
          ≤ (Γ : ℝ≥0∞) * (A ^ (1 / q) * B ^ (1 / p)) := hstep
        _ = (Γ : ℝ≥0∞) * B ^ (1 / p) * A ^ (1 / q) := by ring
    have hΓeq : (Γ : ℝ≥0∞) = ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) := by
      conv_rhs => rw [← hΓcoe]
      rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hΓpos.le]
      rfl
    rw [← hAeLp, ← hBeLp, hΓeq] at hfinal
    exact hfinal


/-- **`sobolevIneq.gns` 的陈述**在此被**证明**（`SobolevInequality.lean` 中已接线）。

这条推论与 `sobolevIneq.gns` 的陈述逐字一致（`ContDiff ⊤` + `HasCompactSupport`
而非 `TestFunction`），故 `SobolevInequality.lean` 中该定理的证明项就是
`gns.gns_shadow hp hpn`。 -/
theorem gns.gns_shadow {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) u → HasCompactSupport u →
      eLpNorm u (ENNReal.ofReal (sobolevIneq.conjugateExponent n p)) volume ≤
        ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
          eLpNorm (sobolevIneq.gradNorm u) (ENNReal.ofReal p) volume := by
  intro u hu hc
  exact gns.testFunction hp hpn ⟨hu, hc, subset_univ _⟩


/-! ## 3. Morrey 不等式（Evans §5.6.2）

Evans 5.6.2 的标准证明要用极坐标把 `∫_{B(x,r)} ‖Du(z)‖/‖z-x‖^(n-1)dz` 化成球面积分。
本文件走一条**完全避开极坐标**的路线（只用到 `Measure.addHaar_smul`、球上 Hölder、
以及 `∫₀¹ t^(-n/p)dt`）：

1. **线段公式**（`gns.segment_integral`）：
   `abs(u(x)-u(z)) ≤ ∫₀¹ ‖Du(x+t(z-x))‖‖z-x‖dt`；
2. **球平均**（`gns.ball_integral_estimate`）：对 `z ∈ B(x,r)` 积分并交换次序，
   对固定的 `t` 用相似变换 `w = x + t(z-x)`：
   `∫_{B(x,r)} F(x+t(z-x)) dz = (t^n)⁻¹ ∫_{B(x,tr)} F`
   （`gns.map_smul_translate_ball` + `Measure.restrict_map`）；
   再用球上 Hölder `∫_{B(x,tr)}‖Du‖ ≤ ‖Du‖_{L^p}(ω_n(tr)^n)^(1-1/p)`。
   `t` 的幂次为 `t^(-n)·(t^n)^(1-1/p) = t^(-n/p)`；
3. **对 `t` 积分**：`∫₀¹ t^(-n/p)dt = p/(p-n)`，**这是 `p > n` 唯一起作用的地方**；
4. **取平均并令 `r = ‖x-y‖`**（`gns.abs_sub_le_holderConst`）：
   `abs(u(x)-u(y)) ≤ C‖x-y‖^γ ‖Du‖_{L^p}`，其中 `γ = 1 - n/p`；
5. **一致范数**（`gns.supNorm_le`）：用 `B(x,1)` 上的平均与 `‖u‖_{L^p}`。

最后 `gns.morrey_testFunction` 把这些拼成 Evans 5.6.2 的三条结论。 -/


/-- 单位球的体积常数 `ω_n = √π ^ n / Γ(n/2 + 1)`（`EuclideanSpace.volume_ball` 中的常数）。 -/
noncomputable def gns.ballConst (n : ℕ) : ℝ := √Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

theorem gns.ballConst_pos (n : ℕ) : 0 < gns.ballConst n := by
  have h1 : (0 : ℝ) < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2 : (0 : ℝ) < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  exact div_pos (pow_pos h1 n) h2

/-- 球的体积：`volume (ball x r) = r^n · ω_n`（`r ≥ 0`）。 -/
theorem gns.volume_ball_eq (hn : 0 < n) {x : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ n * gns.ballConst n) := by
  rw [@EuclideanSpace.volume_ball (Fin n) ⟨⟨0, hn⟩⟩ _, Fintype.card_fin, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity)]
  rfl

/-- **变量替换（球）**。对 `t ≠ 0`，
`Measure.map (fun z ↦ x + t • (z - x)) volume = ofReal ((|t|^n)⁻¹) • volume`。

这是 `Measure.map_addHaar_smul`（测度在 `r • ·` 下的伸缩）与平移不变性
（`Measure.IsAddRightInvariant.map_add_right_eq_self`）的合成：
`x + t • (z - x) = t • z + (x - t • x)`，于是该映射是「先伸缩 `t`、再平移」。

（注意 `ofReal ((|t|^n)⁻¹) = (ofReal |t|⁻¹)^n`，因为 `ENNReal.ofReal_pow`。） -/
theorem gns.map_smul_translate_ball {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : t ≠ 0) :
    Measure.map (fun z : EuclideanSpace ℝ (Fin n) => x + t • (z - x)) volume
      = ENNReal.ofReal ((|t| ^ n)⁻¹) • volume := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) => x + t • (z - x))
      = (fun v => v + (x - t • x)) ∘ (fun z => t • z) := by
    funext z
    simp only [Function.comp]
    rw [smul_sub]
    abel
  have hg : Measurable fun v : EuclideanSpace ℝ (Fin n) => v + (x - t • x) := by fun_prop
  have hf : Measurable fun z : EuclideanSpace ℝ (Fin n) => t • z := by fun_prop
  rw [hfun, ← Measure.map_map hg hf, Measure.map_addHaar_smul volume ht,
    Measure.map_smul _ hg.aemeasurable,
    Measure.IsAddRightInvariant.map_add_right_eq_self]
  congr 1
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [abs_inv, abs_pow]

/-- **球上的变量替换（`lintegral` 形式）**：对 `t > 0`、`r > 0`，
`∫_{B(x,r)} F (x + t(z-x)) dz = (t^n)⁻¹ ∫_{B(x,tr)} F`。 -/
theorem gns.lintegral_ball_change {x : EuclideanSpace ℝ (Fin n)} {t r : ℝ}
    (ht : 0 < t) {F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in Metric.ball x r, F (x + t • (z - x))
      = ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ w in Metric.ball x (t * r), F w := by
  have hmeas : Measurable fun z : EuclideanSpace ℝ (Fin n) => x + t • (z - x) := by fun_prop
  have hball : MeasurableSet (Metric.ball x (t * r)) := measurableSet_ball
  have hdist : ∀ z : EuclideanSpace ℝ (Fin n), dist (x + t • (z - x)) x = t * dist z x := by
    intro z
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
  have hiff : ∀ z : EuclideanSpace ℝ (Fin n),
      (x + t • (z - x)) ∈ Metric.ball x (t * r) ↔ z ∈ Metric.ball x r := by
    intro z
    simp only [Metric.mem_ball, hdist z]
    exact ⟨fun h => lt_of_mul_lt_mul_left h ht.le, fun h => mul_lt_mul_of_pos_left h ht⟩
  have hpre : (fun z : EuclideanSpace ℝ (Fin n) => x + t • (z - x)) ⁻¹'
      (Metric.ball x (t * r)) = Metric.ball x r := by
    ext z
    simp only [Set.mem_preimage, hiff z]
  calc ∫⁻ z in Metric.ball x r, F (x + t • (z - x))
      = ∫⁻ w, F w ∂(Measure.map (fun z : EuclideanSpace ℝ (Fin n) => x + t • (z - x))
          (volume.restrict (Metric.ball x r))) := by
        rw [lintegral_map hF hmeas]
    _ = ∫⁻ w, F w ∂((Measure.map (fun z : EuclideanSpace ℝ (Fin n) => x + t • (z - x))
          volume).restrict (Metric.ball x (t * r))) := by
        rw [Measure.restrict_map hmeas hball, hpre]
    _ = ∫⁻ w, F w ∂(ENNReal.ofReal ((|t| ^ n)⁻¹) •
          (volume.restrict (Metric.ball x (t * r)))) := by
        rw [gns.map_smul_translate_ball (x := x) (t := t) ht.ne', Measure.restrict_smul]
    _ = ENNReal.ofReal ((|t| ^ n)⁻¹) * ∫⁻ w in Metric.ball x (t * r), F w := by
        rw [lintegral_smul_measure]
        simp only [smul_eq_mul]
    _ = ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ w in Metric.ball x (t * r), F w := by
        rw [abs_of_pos ht]

/-- **线段公式**：`C¹` 函数沿连接 `x`、`y` 的线段积分得增量。 -/
theorem gns.segment_integral {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (x y : EuclideanSpace ℝ (Fin n)) :
    u y - u x = ∫ t in (0 : ℝ)..1, (fderiv ℝ u (x + t • (y - x))) (y - x) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => u (x + s • (y - x)))
      ((fderiv ℝ u (x + t • (y - x))) (y - x)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have h2 : HasFDerivAt u (fderiv ℝ u (x + t • (y - x))) (x + t • (y - x)) :=
      ((hu.differentiable one_ne_zero).differentiableAt).hasFDerivAt
    exact h2.comp_hasDerivAt t h1
  have hcont : Continuous fun t : ℝ => (fderiv ℝ u (x + t • (y - x))) (y - x) := by
    have hc : Continuous fun t : ℝ => x + t • (y - x) := by fun_prop
    exact ((hu.continuous_fderiv one_ne_zero).comp hc).clm_apply continuous_const
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable 0 1)
  simpa using hid.symm

/-- `∫₀¹ t^s dt = 1/(s+1)`（`s > -1`），`lintegral` 形式。 -/
theorem gns.lintegral_rpow_Ioc {s : ℝ} (hs : -1 < s) :
    ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (1 / (s + 1)) := by
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hInt : IntegrableOn (fun t : ℝ => t ^ s) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hs)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun t => t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg (le_of_lt ht.1) s
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt hnn]
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hs)]
  rw [Real.one_rpow, Real.zero_rpow hs1.ne', sub_zero]

/-- Morrey 常数：`C = (p/(p-n)) · ω_n^{-1/p}`（`ω_n` 为单位球体积）。 -/
noncomputable def gns.morreyConst (n : ℕ) (p : ℝ) : ℝ :=
  p / (p - (n : ℝ)) * gns.ballConst n ^ (-(1 / p))

theorem gns.morreyConst_pos {n : ℕ} {p : ℝ} (hp : 0 < p) (hnp : (n : ℝ) < p) :
    0 < gns.morreyConst n p := by
  have h1 : 0 < p / (p - (n : ℝ)) := div_pos hp (by linarith)
  have h2 : 0 < gns.ballConst n ^ (-(1 / p)) := Real.rpow_pos_of_pos (gns.ballConst_pos n) _
  exact mul_pos h1 h2

/-- **球上的 Hölder 估计**（`L^p`–`L¹`）：
`∫_s ‖f‖ ≤ ‖f‖_{L^p(s)} · (vol s)^{1-1/p}`。

对 `p > 1`，取 Hölder 共轭指数 `q = p/(p-1)`，把 `‖f‖` 写成 `‖f‖ · 1` 并用
`ENNReal.lintegral_mul_le_Lp_mul_Lq`。 -/
theorem gns.lintegral_le_eLpNorm_mul_rpow_volume {s : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hp : 1 < p)
    (hf : AEMeasurable f (volume.restrict s)) :
    ∫⁻ z in s, ‖f z‖ₑ ≤
      eLpNorm f (ENNReal.ofReal p) (volume.restrict s) * (volume s) ^ (1 - 1 / p) := by
  have hp0 : (0 : ℝ) < p := lt_trans zero_lt_one hp
  set q : ℝ := p / (p - 1) with hq
  have hpq : Real.HolderConjugate p q := by
    have h := Real.HolderConjugate.conjExponent hp
    rw [hq]
    exact h
  have hq1 : 1 / q = 1 - 1 / p := by
    rw [hq]
    field_simp
  have hfm : AEMeasurable (fun z => ‖f z‖ₑ) (volume.restrict s) := hf.eNorm
  have hgm : AEMeasurable (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ≥0∞))
      (volume.restrict s) := aemeasurable_const
  have hmain := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict s) hpq hfm hgm
  have hE : eLpNorm f (ENNReal.ofReal p) (volume.restrict s)
      = (∫⁻ z, ‖f z‖ₑ ^ p ∂(volume.restrict s)) ^ (1 / p) := by
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
  have hone : (∫⁻ z : EuclideanSpace ℝ (Fin n), (1 : ℝ≥0∞) ^ q ∂(volume.restrict s))
      = volume s := by
    rw [lintegral_const]
    simp
  calc ∫⁻ z in s, ‖f z‖ₑ
      = ∫⁻ z, (fun z => ‖f z‖ₑ) z * (fun _ => (1 : ℝ≥0∞)) z ∂(volume.restrict s) := by
        refine lintegral_congr fun z => ?_
        simp
    _ ≤ (∫⁻ z, ‖f z‖ₑ ^ p ∂(volume.restrict s)) ^ (1 / p) *
          (∫⁻ z, (1 : ℝ≥0∞) ^ q ∂(volume.restrict s)) ^ (1 / q) := hmain
    _ = eLpNorm f (ENNReal.ofReal p) (volume.restrict s) * (volume s) ^ (1 - 1 / p) := by
        rw [hE, hq1, hone]

/-- **线段公式的 `lintegral` 估计**：
`|u y - u x| ≤ ∫₀¹ ‖Du(x + t(y-x))‖ ‖y-x‖ dt`，写成 `ℝ≥0∞` 形式。 -/
theorem gns.ofReal_abs_sub_le_lintegral {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (x y : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal |u y - u x| ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (‖fderiv ℝ u (x + t • (y - x))‖ * ‖y - x‖) := by
  have hpath : Continuous fun t : ℝ => x + t • (y - x) := by fun_prop
  have hfdc : Continuous fun t : ℝ => fderiv ℝ u (x + t • (y - x)) :=
    (hu.continuous_fderiv one_ne_zero).comp hpath
  have hcont : Continuous fun t : ℝ => (fderiv ℝ u (x + t • (y - x))) (y - x) :=
    hfdc.clm_apply continuous_const
  have hncont : Continuous fun t : ℝ => ‖fderiv ℝ u (x + t • (y - x))‖ * ‖y - x‖ :=
    (hfdc.norm).mul continuous_const
  have h1 : |u y - u x| ≤ ∫ t in (0 : ℝ)..1, |(fderiv ℝ u (x + t • (y - x))) (y - x)| := by
    rw [gns.segment_integral hu x y]
    exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)
  have h2 : ∫ t in (0 : ℝ)..1, |(fderiv ℝ u (x + t • (y - x))) (y - x)|
      ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (x + t • (y - x))‖ * ‖y - x‖ :=
    intervalIntegral.integral_mono (by norm_num) (hcont.abs.intervalIntegrable 0 1)
      (hncont.intervalIntegrable 0 1) (fun t => ContinuousLinearMap.le_opNorm _ _)
  calc ENNReal.ofReal |u y - u x|
      ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (x + t • (y - x))‖ * ‖y - x‖) :=
        ENNReal.ofReal_le_ofReal (h1.trans h2)
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (‖fderiv ℝ u (x + t • (y - x))‖ * ‖y - x‖) :=
        lineIntegral_ofReal_integral_le_lintegral (by norm_num)
          (Filter.Eventually.of_forall fun t => by positivity)


/-- Morrey 证明中的核心指数恒等式（`t` 的幂次合成 `t^{-n/p}`）。 -/
theorem gns.rpow_identity {n : ℕ} {p t r a : ℝ} (ht : 0 < t) (hr : 0 < r) (ha : 0 < a)
    (hp : 0 < p) :
    (t ^ n)⁻¹ * ((t * r) ^ n * a) ^ (1 - 1 / p) * r
      = t ^ (-((n : ℝ) / p)) *
        (r ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) := by
  have h1 : ((t * r) ^ n * a) ^ (1 - 1 / p)
      = t ^ ((n : ℝ) * (1 - 1 / p)) * (r ^ ((n : ℝ) * (1 - 1 / p)) * a ^ (1 - 1 / p)) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (t * r) ^ n) ha.le,
      ← Real.rpow_natCast (t * r) n, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ t * r),
      Real.mul_rpow ht.le hr.le]
    ring
  have h2 : (t ^ n)⁻¹ = t ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast t n, ← Real.rpow_neg ht.le]
  have h3 : t ^ (-(n : ℝ)) * t ^ ((n : ℝ) * (1 - 1 / p)) = t ^ (-((n : ℝ) / p)) := by
    rw [← Real.rpow_add ht]
    congr 1
    field_simp
    ring
  have h4 : r ^ ((n : ℝ) * (1 - 1 / p)) * r = r ^ ((n : ℝ) * (1 - 1 / p) + 1) := by
    nth_rewrite 2 [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
  rw [h1, h2]
  have hre : t ^ (-(n : ℝ)) *
        (t ^ ((n : ℝ) * (1 - 1 / p)) * (r ^ ((n : ℝ) * (1 - 1 / p)) * a ^ (1 - 1 / p))) * r
      = (t ^ (-(n : ℝ)) * t ^ ((n : ℝ) * (1 - 1 / p))) *
        (r ^ ((n : ℝ) * (1 - 1 / p)) * r) * a ^ (1 - 1 / p) := by
    ring
  rw [hre, h3, h4]
  ring

/-- **球上的平均估计**（Evans 5.6.2 Step 1–2 的核心）：
`∫_{B(x,r)} |u(x)-u(z)| dz ≤ C r^{n+γ} ‖Du‖_{L^p}`，`γ = 1 - n/p`。

证明：线段公式 `|u(x)-u(z)| ≤ ∫₀¹ ‖Du(x+t(z-x))‖‖z-x‖dt`，交换积分次序，
对固定的 `t` 做相似变换 `w = x + t(z-x)`（`gns.lintegral_ball_change`），
用球上的 Hölder（`gns.lintegral_le_eLpNorm_mul_rpow_volume`），最后对 `t` 积分
`∫₀¹ t^{-n/p}dt = p/(p-n)`（`gns.lintegral_rpow_Ioc`）。`p > n` 只用在这里。 -/
theorem gns.ball_integral_estimate (hn : 0 < n) {p : ℝ} (hnp : (n : ℝ) < p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in Metric.ball x r, ENNReal.ofReal |u x - u z|
      ≤ ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) *
          eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p) volume := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := lt_trans hn0 hnp
  have hp1 : (1 : ℝ) < p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hq0 : (0 : ℝ) < 1 - 1 / p := by
    have h : 1 / p < 1 := by rw [div_lt_one hp0]; linarith
    linarith
  have ha : (0 : ℝ) < gns.ballConst n := gns.ballConst_pos n
  have hGcont : Continuous fun w : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u w‖ :=
    continuous_norm.comp (hu.continuous_fderiv one_ne_zero)
  set M : ℝ≥0∞ := eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p) volume with hMdef
  set a : ℝ := gns.ballConst n with hadef
  set G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun w => ENNReal.ofReal ‖fderiv ℝ u w‖ with hGdef
  have hGmeas : Measurable G := hGcont.measurable.ennreal_ofReal
  -- 第一步：逐点线段估计 + 积分单调
  have hstep1 : ∫⁻ z in Metric.ball x r, ENNReal.ofReal |u x - u z|
      ≤ ∫⁻ z in Metric.ball x r, ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (‖fderiv ℝ u (x + t • (z - x))‖ * ‖z - x‖) := by
    refine lintegral_mono fun z => ?_
    simpa only [abs_sub_comm] using gns.ofReal_abs_sub_le_lintegral hu x z
  -- 第二步：Tonelli 交换
  have hstep2 : ∫⁻ z in Metric.ball x r, ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (‖fderiv ℝ u (x + t • (z - x))‖ * ‖z - x‖)
      = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ z in Metric.ball x r,
        ENNReal.ofReal (‖fderiv ℝ u (x + t • (z - x))‖ * ‖z - x‖) := by
    have hcont : Measurable fun w : EuclideanSpace ℝ (Fin n) × ℝ =>
        ENNReal.ofReal (‖fderiv ℝ u (x + w.2 • (w.1 - x))‖ * ‖w.1 - x‖) := by
      have h1 : Continuous fun w : EuclideanSpace ℝ (Fin n) × ℝ => x + w.2 • (w.1 - x) := by
        fun_prop
      have h2 : Continuous fun w : EuclideanSpace ℝ (Fin n) × ℝ => ‖w.1 - x‖ := by fun_prop
      exact (((hu.continuous_fderiv one_ne_zero).comp h1).norm.mul h2).measurable.ennreal_ofReal
    have hle : (volume.restrict (Metric.ball x r)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))
        ≤ volume.prod volume :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    exact lintegral_lintegral_swap (μ := volume.restrict (Metric.ball x r))
      (ν := volume.restrict (Set.Ioc (0 : ℝ) 1)) (hcont.aemeasurable.mono_measure hle)
  -- 第三步：固定 `t` 的界
  have hstep3 : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ∫⁻ z in Metric.ball x r, ENNReal.ofReal (‖fderiv ℝ u (x + t • (z - x))‖ * ‖z - x‖)
        ≤ ENNReal.ofReal (r ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
            ENNReal.ofReal (t ^ (-((n : ℝ) / p))) * M := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hpath : Continuous fun z : EuclideanSpace ℝ (Fin n) => x + t • (z - x) := by fun_prop
    have hfd : Continuous fun z : EuclideanSpace ℝ (Fin n) => fderiv ℝ u (x + t • (z - x)) :=
      (hu.continuous_fderiv one_ne_zero).comp hpath
    have hfm : Measurable fun z : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal ‖fderiv ℝ u (x + t • (z - x))‖ :=
      hfd.norm.measurable.ennreal_ofReal
    -- (i) 提出 `‖z-x‖ ≤ r`
    have h1 : ∫⁻ z in Metric.ball x r, ENNReal.ofReal (‖fderiv ℝ u (x + t • (z - x))‖ * ‖z - x‖)
        ≤ (∫⁻ z in Metric.ball x r, ENNReal.ofReal ‖fderiv ℝ u (x + t • (z - x))‖) *
            ENNReal.ofReal r := by
      rw [← lintegral_mul_const _ hfm]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [ENNReal.ofReal_mul (norm_nonneg _)]
      gcongr
      rw [← dist_eq_norm]
      exact le_of_lt hz
    -- (ii) 相似变换
    have h2 : (∫⁻ z in Metric.ball x r, ENNReal.ofReal ‖fderiv ℝ u (x + t • (z - x))‖)
        = ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ w in Metric.ball x (t * r), G w :=
      gns.lintegral_ball_change (F := G) ht0 hGmeas
    -- (iii) 球上 Hölder
    have h3 : ∫⁻ w in Metric.ball x (t * r), G w
        ≤ M * (volume (Metric.ball x (t * r))) ^ (1 - 1 / p) := by
      have hhm := gns.lintegral_le_eLpNorm_mul_rpow_volume
        (s := Metric.ball x (t * r)) (f := fun w => ‖fderiv ℝ u w‖) hp1 hGcont.aemeasurable
      calc ∫⁻ w in Metric.ball x (t * r), G w
          = ∫⁻ w in Metric.ball x (t * r), ‖(fun w => ‖fderiv ℝ u w‖) w‖ₑ := by
            refine lintegral_congr fun w => ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
        _ ≤ eLpNorm (fun w => ‖fderiv ℝ u w‖) (ENNReal.ofReal p)
              (volume.restrict (Metric.ball x (t * r))) *
              (volume (Metric.ball x (t * r))) ^ (1 - 1 / p) := hhm
        _ ≤ M * (volume (Metric.ball x (t * r))) ^ (1 - 1 / p) := by
            have hle' : eLpNorm (fun w => ‖fderiv ℝ u w‖) (ENNReal.ofReal p)
                (volume.restrict (Metric.ball x (t * r))) ≤ M := by
              rw [hMdef]
              exact eLpNorm_mono_measure _ Measure.restrict_le_self
            exact mul_le_mul_left hle' _
    have hvol : volume (Metric.ball x (t * r)) = ENNReal.ofReal ((t * r) ^ n * a) := by
      rw [gns.volume_ball_eq hn (by positivity : (0 : ℝ) ≤ t * r), hadef]
    calc ∫⁻ z in Metric.ball x r, ENNReal.ofReal (‖fderiv ℝ u (x + t • (z - x))‖ * ‖z - x‖)
        ≤ (∫⁻ z in Metric.ball x r, ENNReal.ofReal ‖fderiv ℝ u (x + t • (z - x))‖) *
            ENNReal.ofReal r := h1
      _ = (ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ w in Metric.ball x (t * r), G w) *
            ENNReal.ofReal r := by rw [h2]
      _ ≤ (ENNReal.ofReal ((t ^ n)⁻¹) * (M * (volume (Metric.ball x (t * r))) ^ (1 - 1 / p))) *
            ENNReal.ofReal r := by gcongr
      _ = ENNReal.ofReal (r ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
            ENNReal.ofReal (t ^ (-((n : ℝ) / p))) * M := by
          rw [hvol, ENNReal.ofReal_rpow_of_nonneg (by positivity) (le_of_lt hq0)]
          have hre := gns.rpow_identity (n := n) ht0 hr ha hp0
          calc ENNReal.ofReal ((t ^ n)⁻¹) *
                (M * ENNReal.ofReal (((t * r) ^ n * a) ^ (1 - 1 / p))) * ENNReal.ofReal r
              = (ENNReal.ofReal ((t ^ n)⁻¹) *
                  ENNReal.ofReal (((t * r) ^ n * a) ^ (1 - 1 / p)) * ENNReal.ofReal r) * M := by
                ring
            _ = ENNReal.ofReal (((t ^ n)⁻¹ * (((t * r) ^ n * a) ^ (1 - 1 / p))) * r) * M := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            _ = ENNReal.ofReal (t ^ (-((n : ℝ) / p)) *
                  (r ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p))) * M := by rw [hre]
            _ = ENNReal.ofReal (r ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
                  ENNReal.ofReal (t ^ (-((n : ℝ) / p))) * M := by
                rw [ENNReal.ofReal_mul (by positivity)]
                ring
  -- 第四步：对 `t` 积分
  have hstep4 : ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (r ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
          ENNReal.ofReal (t ^ (-((n : ℝ) / p))) * M
      = ENNReal.ofReal (p / (p - (n : ℝ)) * a ^ (1 - 1 / p) *
          r ^ ((n : ℝ) * (1 - 1 / p) + 1)) * M := by
    have hs : -1 < -((n : ℝ) / p) := by
      have h : (n : ℝ) / p < 1 := by rw [div_lt_one hp0]; linarith
      linarith
    have hmeas : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-((n : ℝ) / p))) := by fun_prop
    have hsplit : ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (r ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
            ENNReal.ofReal (t ^ (-((n : ℝ) / p))) * M
        = (ENNReal.ofReal (r ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) * M) *
            ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-((n : ℝ) / p))) := by
      rw [← lintegral_const_mul _ hmeas]
      refine lintegral_congr fun t => ?_
      ring
    rw [hsplit, gns.lintegral_rpow_Ioc hs]
    have hcoef : (1 : ℝ) / (-((n : ℝ) / p) + 1) = p / (p - (n : ℝ)) := by
      have h1 : -((n : ℝ) / p) + 1 = (p - (n : ℝ)) / p := by
        field_simp
        ring
      rw [h1, one_div_div]
    rw [hcoef]
    rw [show (ENNReal.ofReal (r ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) * M) *
          ENNReal.ofReal (p / (p - (n : ℝ)))
        = (ENNReal.ofReal (r ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
            ENNReal.ofReal (p / (p - (n : ℝ)))) * M from by ring]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc ∫⁻ z in Metric.ball x r, ENNReal.ofReal |u x - u z|
      ≤ ∫⁻ z in Metric.ball x r, ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (‖fderiv ℝ u (x + t • (z - x))‖ * ‖z - x‖) := hstep1
    _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ z in Metric.ball x r,
          ENNReal.ofReal (‖fderiv ℝ u (x + t • (z - x))‖ * ‖z - x‖) := hstep2
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (r ^ ((n : ℝ) * (1 - 1 / p) + 1) * a ^ (1 - 1 / p)) *
            ENNReal.ofReal (t ^ (-((n : ℝ) / p))) * M := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hstep3 t ht
    _ = ENNReal.ofReal (p / (p - (n : ℝ)) * a ^ (1 - 1 / p) *
          r ^ ((n : ℝ) * (1 - 1 / p) + 1)) * M := hstep4
    _ = ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
          r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M := by
        have hexp : (n : ℝ) * (1 - 1 / p) + 1 = (n : ℝ) + sobolevIneq.morreyExponent n p := by
          rw [sobolevIneq.morreyExponent]; ring
        rw [hadef, hexp]

/-- Morrey 的 H"older 常数：`C (1 + 2^{n+γ})`。 -/
noncomputable def gns.holderConst (n : ℕ) (p : ℝ) : ℝ :=
  gns.morreyConst n p * (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p))

theorem gns.holderConst_pos {n : ℕ} {p : ℝ} (hp : 0 < p) (hnp : (n : ℝ) < p) :
    0 < gns.holderConst n p :=
  mul_pos (gns.morreyConst_pos hp hnp) (by positivity)

/-- `κ ω^{1-1/p} = C ω`（`κ = p/(p-n)`，`C = morreyConst`）。 -/
theorem gns.morreyConst_mul_ballConst {n : ℕ} {p : ℝ} :
    p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p)
      = gns.morreyConst n p * gns.ballConst n := by
  have ha : (0 : ℝ) < gns.ballConst n := gns.ballConst_pos n
  rw [gns.morreyConst, Real.rpow_neg ha.le]
  have h1 : (gns.ballConst n ^ (1 / p))⁻¹ * gns.ballConst n
      = gns.ballConst n ^ (1 - 1 / p) := by
    rw [show (1 - 1 / p : ℝ) = -(1 / p) + 1 by ring, Real.rpow_add ha, Real.rpow_one]
    rw [Real.rpow_neg ha.le]
  rw [← h1]
  ring

/-- **Morrey 的逐点振荡估计**：`n < p` 时
`|u(x) - u(y)| ≤ C ‖x-y‖^{1-n/p} ‖Du‖_{L^p}`。

证明：`|u(x)-u(y)| · |B(x,r)| ≤ ∫_{B(x,r)}|u(x)-u(z)| + ∫_{B(x,r)}|u(y)-u(z)|`，
第一项用 `gns.ball_integral_estimate`，第二项把 `B(x,r) ⊆ B(y,2r)` 放大后用同一定理，
`r = ‖x-y‖`，最后除以 `|B(x,r)| = r^n ω_n`。 -/
theorem gns.abs_sub_le_holderConst (hn : 0 < n) {p : ℝ} (hnp : (n : ℝ) < p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (hM : eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p) volume ≠ ⊤)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |u x - u y| ≤
      gns.holderConst n p * ‖x - y‖ ^ sobolevIneq.morreyExponent n p *
        (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p) volume).toReal := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := lt_trans hn0 hnp
  have ha : (0 : ℝ) < gns.ballConst n := gns.ballConst_pos n
  have hγ : 0 < sobolevIneq.morreyExponent n p := sobolevIneq.morreyExponent_pos hn0 hnp
  set M : ℝ≥0∞ := eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p) volume with hMdef
  have hM' : M ≠ ⊤ := by rw [hMdef]; exact hM
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, abs_zero, sub_self, norm_zero, Real.zero_rpow hγ.ne']
    simp
  set r : ℝ := ‖x - y‖ with hrdef
  have hr : 0 < r := by rw [hrdef]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hdist : dist x y = r := by rw [dist_eq_norm, hrdef]
  -- `B(x,r) ⊆ B(y,2r)`
  have hsub : Metric.ball x r ⊆ Metric.ball y (2 * r) := by
    intro z hz
    simp only [Metric.mem_ball] at hz ⊢
    have h1 : dist z y ≤ dist z x + dist x y := dist_triangle _ _ _
    rw [hdist] at h1
    linarith
  have hvolx : volume (Metric.ball x r) = ENNReal.ofReal (r ^ n * gns.ballConst n) :=
    gns.volume_ball_eq hn hr.le
  -- 核心 `ℝ≥0∞` 不等式
  have key : ENNReal.ofReal (|u x - u y| * (r ^ n * gns.ballConst n))
      ≤ ENNReal.ofReal (gns.morreyConst n p * (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) *
          r ^ sobolevIneq.morreyExponent n p * (r ^ n * gns.ballConst n)) * M := by
    -- (1) 常数积分
    have e1 : ∫⁻ z in Metric.ball x r, ENNReal.ofReal |u x - u y|
        = ENNReal.ofReal (|u x - u y| * (r ^ n * gns.ballConst n)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, hvolx, ENNReal.ofReal_mul (abs_nonneg _)]
    -- (2) 三角不等式
    have e2 : ∫⁻ z in Metric.ball x r, ENNReal.ofReal |u x - u y|
        ≤ ∫⁻ z in Metric.ball x r,
            (ENNReal.ofReal |u x - u z| + ENNReal.ofReal |u z - u y|) := by
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsplit : u x - u y = (u x - u z) + (u z - u y) := by ring
      rw [hsplit]
      exact abs_add_le _ _
    -- (3) 拆分
    have hmeas1 : Measurable fun z : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal |u x - u z| :=
      (continuous_const.sub hu.continuous).abs.measurable.ennreal_ofReal
    have e3 : ∫⁻ z in Metric.ball x r,
          (ENNReal.ofReal |u x - u z| + ENNReal.ofReal |u z - u y|)
        = (∫⁻ z in Metric.ball x r, ENNReal.ofReal |u x - u z|) +
          (∫⁻ z in Metric.ball x r, ENNReal.ofReal |u z - u y|) :=
      lintegral_add_left hmeas1 _
    -- (4) 两项估计
    have b1 : ∫⁻ z in Metric.ball x r, ENNReal.ofReal |u x - u z|
        ≤ ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M := by
      rw [hMdef]
      exact gns.ball_integral_estimate hn hnp hu x hr
    have b2 : ∫⁻ z in Metric.ball x r, ENNReal.ofReal |u z - u y|
        ≤ ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            (2 * r) ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M := by
      have hmono : ∫⁻ z in Metric.ball x r, ENNReal.ofReal |u z - u y|
          ≤ ∫⁻ z in Metric.ball y (2 * r), ENNReal.ofReal |u z - u y| :=
        lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
      have hEq : ∫⁻ z in Metric.ball y (2 * r), ENNReal.ofReal |u z - u y|
          = ∫⁻ z in Metric.ball y (2 * r), ENNReal.ofReal |u y - u z| :=
        lintegral_congr fun z => by rw [abs_sub_comm]
      have h2 := gns.ball_integral_estimate hn hnp hu y (by linarith : (0 : ℝ) < 2 * r)
      calc ∫⁻ z in Metric.ball x r, ENNReal.ofReal |u z - u y|
          ≤ ∫⁻ z in Metric.ball y (2 * r), ENNReal.ofReal |u z - u y| := hmono
        _ = ∫⁻ z in Metric.ball y (2 * r), ENNReal.ofReal |u y - u z| := hEq
        _ ≤ ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
              (2 * r) ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M := h2
    -- (5) 合并
    have bsum : ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M +
        ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            (2 * r) ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M
      = ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p) * (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p))) * M := by
        have hAB : p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
              r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p) +
            p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
              (2 * r) ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)
            = p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
              r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p) *
              (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) := by
          rw [Real.mul_rpow (by norm_num) hr.le]
          ring
        rw [← add_mul]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), hAB]
    have hcoef : p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
          r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p) *
          (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p))
        = gns.morreyConst n p * (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) *
          r ^ sobolevIneq.morreyExponent n p * (r ^ n * gns.ballConst n) := by
      have h1 : p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p)
          = gns.morreyConst n p * gns.ballConst n :=
        gns.morreyConst_mul_ballConst
      have h2 : r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)
          = r ^ n * r ^ sobolevIneq.morreyExponent n p := by
        rw [Real.rpow_add hr, Real.rpow_natCast]
      rw [h1, h2]
      ring
    calc ENNReal.ofReal (|u x - u y| * (r ^ n * gns.ballConst n))
        = ∫⁻ z in Metric.ball x r, ENNReal.ofReal |u x - u y| := e1.symm
      _ ≤ ∫⁻ z in Metric.ball x r,
            (ENNReal.ofReal |u x - u z| + ENNReal.ofReal |u z - u y|) := e2
      _ = (∫⁻ z in Metric.ball x r, ENNReal.ofReal |u x - u z|) +
          (∫⁻ z in Metric.ball x r, ENNReal.ofReal |u z - u y|) := e3
      _ ≤ ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
              r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M +
          ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
              (2 * r) ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) * M :=
          add_le_add b1 b2
      _ = ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p) *
            r ^ ((n : ℝ) + sobolevIneq.morreyExponent n p) *
            (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p))) * M := bsum
      _ = ENNReal.ofReal (gns.morreyConst n p *
            (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) *
            r ^ sobolevIneq.morreyExponent n p * (r ^ n * gns.ballConst n)) * M := by
          rw [hcoef]
  -- 从 `ℝ≥0∞` 转回 `ℝ`
  have hpos : 0 < r ^ n * gns.ballConst n := by positivity
  have hkey : ENNReal.ofReal (gns.morreyConst n p *
        (1 + 2 ^ ((n : ℝ) + sobolevIneq.morreyExponent n p)) *
        r ^ sobolevIneq.morreyExponent n p * (r ^ n * gns.ballConst n)) * M
      = ENNReal.ofReal (gns.holderConst n p * r ^ sobolevIneq.morreyExponent n p *
          (r ^ n * gns.ballConst n) * M.toReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hM']
    rw [← ENNReal.ofReal_mul (by have h := gns.morreyConst_pos hp0 hnp; positivity)]
    congr 1
  rw [hkey] at key
  have hreal : |u x - u y| * (r ^ n * gns.ballConst n)
      ≤ gns.holderConst n p * r ^ sobolevIneq.morreyExponent n p *
        (r ^ n * gns.ballConst n) * M.toReal :=
    (ENNReal.ofReal_le_ofReal_iff (by have h := gns.holderConst_pos hp0 hnp; positivity)).mp key
  have hfin : |u x - u y| ≤ gns.holderConst n p * r ^ sobolevIneq.morreyExponent n p * M.toReal := by
    have hre : gns.holderConst n p * r ^ sobolevIneq.morreyExponent n p *
        (r ^ n * gns.ballConst n) * M.toReal
        = (gns.holderConst n p * r ^ sobolevIneq.morreyExponent n p * M.toReal) *
          (r ^ n * gns.ballConst n) := by ring
    rw [hre] at hreal
    exact le_of_mul_le_mul_right hreal hpos
  rw [hrdef] at hfin
  exact hfin

/-- **Morrey 的一致范数估计**：`|u(x)| ≤ 2C(‖u‖_{L^p} + ‖Du‖_{L^p})`。

证明：`|u(x)| ≤ ⨍_{B(x,1)}|u(x)-u(z)| + ⨍_{B(x,1)}|u(z)|`，
第一项用 `gns.ball_integral_estimate`（`r = 1`），第二项用球上的 Hölder
（`gns.lintegral_le_eLpNorm_mul_rpow_volume`），最后除以 `|B(x,1)| = ω_n`。 -/
theorem gns.supNorm_le (hn : 0 < n) {p : ℝ} (hnp : (n : ℝ) < p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u)
    (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal |u x| ≤
      ENNReal.ofReal (2 * gns.morreyConst n p) *
        (eLpNorm u (ENNReal.ofReal p) volume +
          eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p) volume) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := lt_trans hn0 hnp
  have hp1 : (1 : ℝ) < p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hq0 : (0 : ℝ) < 1 - 1 / p := by
    have h : 1 / p < 1 := by rw [div_lt_one hp0]; linarith
    linarith
  have ha : (0 : ℝ) < gns.ballConst n := gns.ballConst_pos n
  have hκ1 : 1 ≤ p / (p - (n : ℝ)) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < p - (n : ℝ))]
    linarith
  set M : ℝ≥0∞ := eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p) volume with hMdef
  set M1 : ℝ≥0∞ := eLpNorm u (ENNReal.ofReal p) volume with hM1def
  have hvol : volume (Metric.ball x 1) = ENNReal.ofReal (gns.ballConst n) := by
    rw [gns.volume_ball_eq hn (by norm_num : (0 : ℝ) ≤ 1), one_pow, one_mul]
  -- 两项的界
  have hA : ∫⁻ z in Metric.ball x 1, ENNReal.ofReal |u x - u z|
      ≤ ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p)) * M := by
    have h := gns.ball_integral_estimate hn hnp hu x (by norm_num : (0 : ℝ) < 1)
    rw [Real.one_rpow, mul_one] at h
    exact h
  have hB : ∫⁻ z in Metric.ball x 1, ENNReal.ofReal |u z|
      ≤ ENNReal.ofReal (gns.ballConst n ^ (1 - 1 / p)) * M1 := by
    have hhm := gns.lintegral_le_eLpNorm_mul_rpow_volume
      (s := Metric.ball x 1) (f := fun z => u z) hp1 hu.continuous.aemeasurable
    have hcongr : ∫⁻ z in Metric.ball x 1, ENNReal.ofReal |u z|
        = ∫⁻ z in Metric.ball x 1, ‖u z‖ₑ :=
      lintegral_congr fun z => (Real.eNorm_eq_ofReal_abs (u z)).symm
    have hmono : eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball x 1)) ≤ M1 := by
      rw [hM1def]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    calc ∫⁻ z in Metric.ball x 1, ENNReal.ofReal |u z|
        = ∫⁻ z in Metric.ball x 1, ‖u z‖ₑ := hcongr
      _ ≤ eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball x 1)) *
            (volume (Metric.ball x 1)) ^ (1 - 1 / p) := hhm
      _ ≤ M1 * (volume (Metric.ball x 1)) ^ (1 - 1 / p) := mul_le_mul_left hmono _
      _ = ENNReal.ofReal (gns.ballConst n ^ (1 - 1 / p)) * M1 := by
          rw [hvol, ENNReal.ofReal_rpow_of_nonneg ha.le hq0.le, mul_comm]
  -- `ω^{1-1/p} ≤ C ω`
  have hle1 : ENNReal.ofReal (gns.ballConst n ^ (1 - 1 / p))
      ≤ ENNReal.ofReal (gns.morreyConst n p) * ENNReal.ofReal (gns.ballConst n) := by
    rw [← ENNReal.ofReal_mul (by have h := gns.morreyConst_pos hp0 hnp; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc gns.ballConst n ^ (1 - 1 / p)
        = 1 * gns.ballConst n ^ (1 - 1 / p) := (one_mul _).symm
      _ ≤ (p / (p - (n : ℝ))) * gns.ballConst n ^ (1 - 1 / p) :=
          mul_le_mul_of_nonneg_right hκ1 (Real.rpow_nonneg ha.le _)
      _ = gns.morreyConst n p * gns.ballConst n := gns.morreyConst_mul_ballConst
  -- 合并
  have key : ENNReal.ofReal |u x| * ENNReal.ofReal (gns.ballConst n)
      ≤ ENNReal.ofReal (2 * gns.morreyConst n p) * (M1 + M) * ENNReal.ofReal (gns.ballConst n) := by
    have e1 : ENNReal.ofReal |u x| * ENNReal.ofReal (gns.ballConst n)
        = ∫⁻ z in Metric.ball x 1, ENNReal.ofReal |u x| := by
      rw [lintegral_const, Measure.restrict_apply_univ, hvol]
    have e2 : ∫⁻ z in Metric.ball x 1, ENNReal.ofReal |u x|
        ≤ ∫⁻ z in Metric.ball x 1,
            (ENNReal.ofReal |u x - u z| + ENNReal.ofReal |u z|) := by
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsplit : |u x| = |(u x - u z) + u z| := by
        congr 1
        ring
      calc |u x| = |(u x - u z) + u z| := hsplit
        _ ≤ |u x - u z| + |u z| := abs_add_le _ _
    have hmeas1 : Measurable fun z : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal |u x - u z| :=
      (continuous_const.sub hu.continuous).abs.measurable.ennreal_ofReal
    have e3 : ∫⁻ z in Metric.ball x 1,
          (ENNReal.ofReal |u x - u z| + ENNReal.ofReal |u z|)
        = (∫⁻ z in Metric.ball x 1, ENNReal.ofReal |u x - u z|) +
          (∫⁻ z in Metric.ball x 1, ENNReal.ofReal |u z|) :=
      lintegral_add_left hmeas1 _
    have hmceq : ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p))
        = ENNReal.ofReal (gns.morreyConst n p * gns.ballConst n) := by
      rw [gns.morreyConst_mul_ballConst]
    have h2le : ENNReal.ofReal (gns.morreyConst n p) ≤ ENNReal.ofReal (2 * gns.morreyConst n p) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h := gns.morreyConst_pos hp0 hnp
      linarith
    calc ENNReal.ofReal |u x| * ENNReal.ofReal (gns.ballConst n)
        = ∫⁻ z in Metric.ball x 1, ENNReal.ofReal |u x| := e1
      _ ≤ ∫⁻ z in Metric.ball x 1,
            (ENNReal.ofReal |u x - u z| + ENNReal.ofReal |u z|) := e2
      _ = (∫⁻ z in Metric.ball x 1, ENNReal.ofReal |u x - u z|) +
          (∫⁻ z in Metric.ball x 1, ENNReal.ofReal |u z|) := e3
      _ ≤ ENNReal.ofReal (p / (p - (n : ℝ)) * gns.ballConst n ^ (1 - 1 / p)) * M +
          ENNReal.ofReal (gns.ballConst n ^ (1 - 1 / p)) * M1 := add_le_add hA hB
      _ = ENNReal.ofReal (gns.morreyConst n p * gns.ballConst n) * M +
          ENNReal.ofReal (gns.ballConst n ^ (1 - 1 / p)) * M1 := by rw [hmceq]
      _ ≤ ENNReal.ofReal (gns.morreyConst n p * gns.ballConst n) * M +
          (ENNReal.ofReal (gns.morreyConst n p) * ENNReal.ofReal (gns.ballConst n)) * M1 := by
          exact add_le_add le_rfl (mul_le_mul_left hle1 _)
      _ = ENNReal.ofReal (gns.morreyConst n p) * ENNReal.ofReal (gns.ballConst n) * (M1 + M) := by
          rw [ENNReal.ofReal_mul (by have h := gns.morreyConst_pos hp0 hnp; positivity)]
          ring
      _ ≤ ENNReal.ofReal (2 * gns.morreyConst n p) * ENNReal.ofReal (gns.ballConst n) * (M1 + M) := by
          refine mul_le_mul_left (mul_le_mul_left h2le _) _
      _ = ENNReal.ofReal (2 * gns.morreyConst n p) * (M1 + M) * ENNReal.ofReal (gns.ballConst n) := by
          ring
  -- 除以 `ω_n`
  have ha0 : ENNReal.ofReal (gns.ballConst n) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ha
  have hatop : ENNReal.ofReal (gns.ballConst n) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv : ENNReal.ofReal |u x|
      = (ENNReal.ofReal (gns.ballConst n))⁻¹ *
        (ENNReal.ofReal |u x| * ENNReal.ofReal (gns.ballConst n)) := by
    rw [mul_comm (ENNReal.ofReal |u x|), ← mul_assoc,
      ENNReal.inv_mul_cancel ha0 hatop, one_mul]
  rw [hdiv]
  have step1 : (ENNReal.ofReal (gns.ballConst n))⁻¹ *
        (ENNReal.ofReal |u x| * ENNReal.ofReal (gns.ballConst n))
      ≤ (ENNReal.ofReal (gns.ballConst n))⁻¹ *
        (ENNReal.ofReal (2 * gns.morreyConst n p) * (M1 + M) * ENNReal.ofReal (gns.ballConst n)) := by
    gcongr
  refine le_trans step1 (le_of_eq ?_)
  calc (ENNReal.ofReal (gns.ballConst n))⁻¹ *
        (ENNReal.ofReal (2 * gns.morreyConst n p) * (M1 + M) * ENNReal.ofReal (gns.ballConst n))
      = ((ENNReal.ofReal (gns.ballConst n))⁻¹ * ENNReal.ofReal (gns.ballConst n)) *
        (ENNReal.ofReal (2 * gns.morreyConst n p) * (M1 + M)) := by ring
    _ = ENNReal.ofReal (2 * gns.morreyConst n p) * (M1 + M) := by
        rw [ENNReal.inv_mul_cancel ha0 hatop, one_mul]

/-- **Morrey 不等式**（`theorem:Morrey不等式`，Evans 5.6.2）。

设 `n < p`（有限），`γ = 1 - n/p`。则存在只依赖 `p` 与 `n` 的常数 `C`，使对一切
试验函数 `φ ∈ C_c^∞(Ω)`（`n ≥ 1`）：

* `φ` 是 `γ` 阶 Hölder 连续的（`HolderOn Set.univ γ φ`）；
* Hölder 半范数满足 `[φ]_{C^{0,γ}} ≤ C ‖Dφ‖_{L^p(ℝⁿ)}`；
* 一致范数满足 `‖φ‖_{L^∞} ≤ C (‖φ‖_{L^p} + ‖Dφ‖_{L^p})`。

证明路线（**不用极坐标**）：线段公式 + 球上相似变换 + 球上 Hölder + `∫₀¹ t^{-n/p}`。 -/
theorem gns.morrey_testFunction {n : ℕ} {p : ℝ} (hn : 0 < n) (hnp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (φ : EuclideanSpace ℝ (Fin n) → ℝ), TestFunction Ω φ →
      HolderOn Set.univ (sobolevIneq.morreyExponent n p) φ ∧
      holderSeminorm Set.univ (sobolevIneq.morreyExponent n p) φ
        ≤ ENNReal.ofReal C *
            eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume ∧
      supNormOn Set.univ φ
        ≤ ENNReal.ofReal C * (eLpNorm φ (ENNReal.ofReal p) volume
            + eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p := lt_trans hn0 hnp
  have hposC : 0 ≤ gns.holderConst n p + 2 * gns.morreyConst n p :=
    add_nonneg (le_of_lt (gns.holderConst_pos hp0 hnp)) (by have h := gns.morreyConst_pos hp0 hnp; positivity)
  refine ⟨gns.holderConst n p + 2 * gns.morreyConst n p, hposC, ?_⟩
  intro Ω φ hφ
  have hcont1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hMp : MemLp (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume := by
    have hfd : HasCompactSupport (fderiv ℝ φ) := hφ.hasCompactSupport.fderiv ℝ
    exact (continuous_norm.comp (contDiff_one_iff_fderiv.mp hcont1).2).memLp_of_hasCompactSupport
      hfd.norm
  have hM : eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume ≠ ⊤ :=
    hMp.eLpNorm_lt_top.ne
  have hC1 : gns.holderConst n p ≤ gns.holderConst n p + 2 * gns.morreyConst n p :=
    le_add_of_nonneg_right (by have h := gns.morreyConst_pos hp0 hnp; positivity)
  have hC2 : 2 * gns.morreyConst n p ≤ gns.holderConst n p + 2 * gns.morreyConst n p :=
    le_add_of_nonneg_left (le_of_lt (gns.holderConst_pos hp0 hnp))
  refine ⟨?_, ?_, ?_⟩
  · -- Hölder 连续
    refine ⟨gns.holderConst n p * (eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume).toReal,
      by have h := gns.holderConst_pos hp0 hnp; positivity, ?_⟩
    intro x _ y _
    calc |φ x - φ y| ≤ gns.holderConst n p *
          ‖x - y‖ ^ sobolevIneq.morreyExponent n p *
          (eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume).toReal :=
        gns.abs_sub_le_holderConst hn hnp hcont1 hM x y
      _ = gns.holderConst n p *
          (eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume).toReal *
          ‖x - y‖ ^ sobolevIneq.morreyExponent n p := by ring
  · -- Hölder 半范数
    rw [holderSeminorm]
    refine sSup_le (fun a ha => ?_)
    obtain ⟨r, hr, rfl⟩ := ha
    obtain ⟨x, -, y, -, hxy, rfl⟩ := hr
    have hd : 0 < ‖x - y‖ ^ sobolevIneq.morreyExponent n p :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
    have hb := gns.abs_sub_le_holderConst hn hnp hcont1 hM x y
    have hle : |φ x - φ y| / ‖x - y‖ ^ sobolevIneq.morreyExponent n p ≤
        gns.holderConst n p *
          (eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume).toReal := by
      rw [div_le_iff₀ hd]
      calc |φ x - φ y| ≤ gns.holderConst n p *
            ‖x - y‖ ^ sobolevIneq.morreyExponent n p *
            (eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume).toReal := hb
        _ = gns.holderConst n p *
            (eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume).toReal *
            ‖x - y‖ ^ sobolevIneq.morreyExponent n p := by ring
    calc ENNReal.ofReal (|φ x - φ y| / ‖x - y‖ ^ sobolevIneq.morreyExponent n p)
        ≤ ENNReal.ofReal (gns.holderConst n p *
            (eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume).toReal) :=
          ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (gns.holderConst n p) *
            eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume := by
          rw [ENNReal.ofReal_mul (by have h := gns.holderConst_pos hp0 hnp; positivity),
            ENNReal.ofReal_toReal hM]
      _ ≤ ENNReal.ofReal (gns.holderConst n p + 2 * gns.morreyConst n p) *
            eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume := by
          gcongr
  · -- 一致范数
    rw [supNormOn]
    refine iSup_le (fun x => ?_)
    calc ENNReal.ofReal |φ x.1|
        ≤ ENNReal.ofReal (2 * gns.morreyConst n p) *
            (eLpNorm φ (ENNReal.ofReal p) volume +
              eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume) :=
          gns.supNorm_le hn hnp hcont1 x.1
      _ ≤ ENNReal.ofReal (gns.holderConst n p + 2 * gns.morreyConst n p) *
            (eLpNorm φ (ENNReal.ofReal p) volume +
              eLpNorm (fun x => ‖fderiv ℝ φ x‖) (ENNReal.ofReal p) volume) := by
          gcongr

/-! ## 4. 状态汇总

### 已证明（全部，0 个 `sorry`）

`gns.ofLp_sliceAt`、`gns.measurable_lintegral_sliceAt`、`gns.gridLines`、
`gns.gagliardo`、`gns.gagliardo_testFunction`、`gns.gagliardo_eLpNorm`、
`gns.testFunction`、`gns.gns_shadow`，
以及第 3 节的 Morrey 全部砖块与 `gns.morrey_testFunction`。

### 与 `SobolevInequality.lean` 的接线（已完成）

本文件**不** import `SobolevInequality.lean`；两者共同 import 定义层
`SobolevExp.lean`（`sobolevIneq.conjugateExponent`、`sobolevIneq.gradNorm` 等），
`SobolevInequality.lean` 再 import 本文件，从而

```lean
theorem sobolevIneq.gns ... := gns.gns_shadow hp hpn
theorem sobolevIneq.morrey ... := -- 由 gns.abs_sub_le_holderConst 与 gns.supNorm_le 组合
```

把该文件中原先的 `sorry` 消去。依赖图无环：
`SobolevExp.lean → GNS.lean → SobolevInequality.lean`。 -/

end LeanProject.PDE
