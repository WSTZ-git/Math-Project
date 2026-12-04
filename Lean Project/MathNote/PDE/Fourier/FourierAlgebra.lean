import MathNote.PDE.Fourier.Fourier

/-!
# `H^s(ℝⁿ)`（`s > n/2`）是 Sobolev 代数

对应 Evans《偏微分方程》第 5 章 §5.10 习题 15(b)：`s > n/2` 时
`‖uv‖_{H^s} ≤ C ‖u‖_{H^s} ‖v‖_{H^s}`，即 `H^s` 对逐点乘法封闭且是 Banach 代数。

## 框架（`TODO(statement fixed)`）

原陈述（`Exercises.exercise15b_hs_mul`）以参数 `𝓕` 与公理化的 `IsFourierTransform`
（Plancherel + `𝓕² = 反射`）为框架。该框架**完全不涉及** `𝓕(u·v)`，因此推不出结论；
本文件按 `TODO(statement fixed)` 改用 mathlib 的 `Real.fourierIntegral`（记法 `𝓕`）
与 `Fourier.lean` 中的 `fourierMemHs`／`fourierHsNorm`（即 `H^s` 的 Fourier 侧定义
`(1+|ξ|²)^{s/2} 𝓕u ∈ L²`），在该框架下**证明**原命题。

## 主要结果

* `fs_fourierWeight_add_le`：权 `w_s(ξ) = (1+|ξ|²)^{s/2}` 的**次可加不等式**
  `w_s(ξ+η) ≤ 2^s (w_s ξ + w_s η)`（`s ≥ 0`），即可加形式的 Peetre 不等式；
* `fs_young_L2`：**Young 卷积不等式**（`L² × L¹ → L²`，含可积性）
  `‖F * G‖_{L²} ≤ ‖F‖_{L²} ‖G‖_{L¹}`（`F, G ≥ 0`）；
* `fs_young_weighted`：**加权 Young 估计**
  `∫ (w_s · (F*G))² ≤ 2^{2s+1}((∫(w_s F)²)(∫G)² + (∫(w_s G)²)(∫F)²)`；
* `fs_fourier_mul_eq_convolution`：**乘积的 Fourier 变换**
  `𝓕(u·v) = 𝓕u * 𝓕v`（由卷积定理 + 反演公式导出，`u, v ∈ L¹` 连续、`𝓕u, 𝓕v ∈ L¹`）；
* `fs_hs_mul`：**主定理**——存在常数 `C = C(s,n) ≥ 0`，使
  `‖u·v‖_{H^s} ≤ C ‖u‖_{H^s} ‖v‖_{H^s}` 且 `u·v ∈ H^s`；
* `exercise15b_hs_mul`（在 `Exercises.lean` 中）：改述后的习题 15(b) 陈述，转调 `fs_hs_mul`。

## 附加假设

为使 `𝓕(u·v)` 与卷积恒等式成立，除 `u, v ∈ H^s` 外还需 `u, v ∈ L¹` 且连续
（与 15(a) 的假设一致；`s > n/2` 时 `H^s ⊆ L^∞` 由 15(a) 给出）。

本文件零 `sorry`、零 `axiom`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal FourierTransform RealInnerProductSpace Convolution

set_option maxHeartbeats 1600000

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ### 权函数的初等估计（Peetre 型） -/

/-- `(x²)^{s/2} = x^s`（`x ≥ 0`，`s ≥ 0`）。 -/
theorem fs_rpow_sq_half {x s : ℝ} (hx : 0 ≤ x) (_hs : 0 ≤ s) :
    (x ^ 2) ^ (s / 2) = x ^ s := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  congr 1
  ring

/-- `(√A)^s = A^{s/2}`（`A ≥ 0`）。 -/
theorem fs_sqrt_rpow {A s : ℝ} (hA : 0 ≤ A) :
    (Real.sqrt A) ^ s = A ^ (s / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA]
  congr 1
  ring

/-- 初等次可加不等式：`(a+b)^s ≤ 2^s (a^s + b^s)`（`a, b ≥ 0`，`s ≥ 0`）。

证明用 `a + b ≤ 2 max a b` 与 `Real.rpow` 的单调性。 -/
theorem fs_rpow_add_le {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (a + b) ^ s ≤ 2 ^ s * (a ^ s + b ^ s) := by
  have hmax : a + b ≤ 2 * max a b := by
    have h1 : a ≤ max a b := le_max_left a b
    have h2 : b ≤ max a b := le_max_right a b
    linarith
  have hmaxpos : 0 ≤ max a b := le_trans ha (le_max_left a b)
  have h2s : (0 : ℝ) ≤ 2 ^ s := Real.rpow_nonneg (by norm_num) s
  calc (a + b) ^ s ≤ (2 * max a b) ^ s := Real.rpow_le_rpow (by linarith) hmax hs
    _ = 2 ^ s * (max a b) ^ s := Real.mul_rpow (by norm_num) hmaxpos
    _ ≤ 2 ^ s * (a ^ s + b ^ s) := by
        apply mul_le_mul_of_nonneg_left _ h2s
        rcases le_total a b with h | h
        · rw [max_eq_right h]
          linarith [Real.rpow_nonneg ha s]
        · rw [max_eq_left h]
          linarith [Real.rpow_nonneg hb s]

/-- **权的次可加不等式**：`w_s(ξ+η) ≤ 2^s (w_s ξ + w_s η)`（`s ≥ 0`）。

其中 `w_s(ξ) = (1+|ξ|²)^{s/2}`。这是 Peetre 型不等式的可加形式，
它是 Sobolev 代数估计中「频率拆分」的初等替代品。 -/
theorem fs_fourierWeight_add_le {s : ℝ} (hs : 0 ≤ s) (ξ η : fourierEuc n) :
    fourierWeight s (ξ + η) ≤ 2 ^ s * (fourierWeight s ξ + fourierWeight s η) := by
  have hA : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by positivity
  have hB : (0 : ℝ) ≤ 1 + ‖η‖ ^ 2 := by positivity
  have hA' : (0 : ℝ) ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_nonneg _
  have hB' : (0 : ℝ) ≤ Real.sqrt (1 + ‖η‖ ^ 2) := Real.sqrt_nonneg _
  have hsq : (0 : ℝ) ≤ 1 + ‖ξ + η‖ ^ 2 := by positivity
  -- 关键点态估计：`1 + ‖ξ+η‖² ≤ (√A + √B)²`
  have hkey : 1 + ‖ξ + η‖ ^ 2 ≤
      (Real.sqrt (1 + ‖ξ‖ ^ 2) + Real.sqrt (1 + ‖η‖ ^ 2)) ^ 2 := by
    have h1 : Real.sqrt (1 + ‖ξ‖ ^ 2) ^ 2 = 1 + ‖ξ‖ ^ 2 := Real.sq_sqrt hA
    have h2 : Real.sqrt (1 + ‖η‖ ^ 2) ^ 2 = 1 + ‖η‖ ^ 2 := Real.sq_sqrt hB
    have h3 : ‖ξ‖ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) :=
      calc ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
        _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖])
    have h4 : ‖η‖ ≤ Real.sqrt (1 + ‖η‖ ^ 2) :=
      calc ‖η‖ = Real.sqrt (‖η‖ ^ 2) := (Real.sqrt_sq (norm_nonneg η)).symm
        _ ≤ Real.sqrt (1 + ‖η‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖η‖])
    have h5 : ‖ξ‖ * ‖η‖ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) * Real.sqrt (1 + ‖η‖ ^ 2) :=
      mul_le_mul h3 h4 (norm_nonneg η) hA'
    have h8 : ‖ξ + η‖ ^ 2 ≤ (‖ξ‖ + ‖η‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ξ η) 2
    nlinarith [h8, h5, h1, h2, norm_nonneg ξ, norm_nonneg η]
  calc fourierWeight s (ξ + η) = (1 + ‖ξ + η‖ ^ 2) ^ (s / 2) := rfl
    _ ≤ ((Real.sqrt (1 + ‖ξ‖ ^ 2) + Real.sqrt (1 + ‖η‖ ^ 2)) ^ 2) ^ (s / 2) :=
        Real.rpow_le_rpow hsq hkey (by linarith)
    _ = (Real.sqrt (1 + ‖ξ‖ ^ 2) + Real.sqrt (1 + ‖η‖ ^ 2)) ^ s :=
        fs_rpow_sq_half (by positivity) hs
    _ ≤ 2 ^ s * ((Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ s + (Real.sqrt (1 + ‖η‖ ^ 2)) ^ s) :=
        fs_rpow_add_le hA' hB' hs
    _ = 2 ^ s * (fourierWeight s ξ + fourierWeight s η) := by
        rw [fs_sqrt_rpow hA, fs_sqrt_rpow hB]
        rfl

/-! ### Young 卷积不等式（`L² × L¹ → L²`） -/

/-- `√g ∈ L²`，当 `g ∈ L¹` 且 `g ≥ 0`。 -/
theorem fs_sqrt_memLp {g : fourierEuc n → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg : MemLp g 1 volume) : MemLp (fun x => Real.sqrt (g x)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (g x)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (memLp_one_iff_integrable.mp hg).congr (Eventually.of_forall fun x => ?_)
  show g x = Real.sqrt (g x) ^ 2
  rw [Real.sq_sqrt (hg0 x)]

/-- 卷积的逐点 Cauchy–Schwarz 估计（`L² × L¹`）。

对固定的 `ξ`，若 `η ↦ F η² G (ξ-η)` 可积，则
`(∫ η, F η G (ξ-η))² ≤ (∫ η, F η² G (ξ-η)) (∫ η, G η)`。 -/
theorem fs_conv_sq_le {F G : fourierEuc n → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hF : MemLp F 2 volume) (hG : MemLp G 1 volume) {ξ : fourierEuc n}
    (hint : Integrable (fun η => F η ^ 2 * G (ξ - η)) volume) :
    Integrable (fun η => F η * G (ξ - η)) volume ∧
    (∫ η, F η * G (ξ - η)) ^ 2 ≤ (∫ η, F η ^ 2 * G (ξ - η)) * (∫ η, G η) := by
  have hshift : MemLp (fun η => G (ξ - η)) 1 volume :=
    memLp_one_iff_integrable.mpr (memLp_one_iff_integrable.mp hG |>.comp_sub_left ξ)
  have hsqrt : MemLp (fun η => Real.sqrt (G (ξ - η))) 2 volume :=
    fs_sqrt_memLp (fun η => hG0 _) hshift
  have hFG : MemLp (fun η => F η * Real.sqrt (G (ξ - η))) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun η => F η * Real.sqrt (G (ξ - η))) volume :=
      hF.aestronglyMeasurable.mul hsqrt.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    refine hint.congr (Eventually.of_forall fun η => ?_)
    show F η ^ 2 * G (ξ - η) = (F η * Real.sqrt (G (ξ - η))) ^ 2
    rw [mul_pow, Real.sq_sqrt (hG0 _)]
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    exact ⟨by norm_num, by norm_num⟩
  have hCS : ∫ η, Real.sqrt (G (ξ - η)) * (F η * Real.sqrt (G (ξ - η)))
      ≤ (∫ η, (Real.sqrt (G (ξ - η))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        * (∫ η, (F η * Real.sqrt (G (ξ - η))) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (p := 2) (q := 2) hpq
      (Eventually.of_forall fun η => Real.sqrt_nonneg _)
      (Eventually.of_forall fun η => mul_nonneg (hF0 η) (Real.sqrt_nonneg _))
      (by simpa using hsqrt) (by simpa using hFG)
  -- 把 `LHS` 与两个 `L²` 范数化简
  have hLHS : ∫ η, Real.sqrt (G (ξ - η)) * (F η * Real.sqrt (G (ξ - η)))
      = ∫ η, F η * G (ξ - η) := by
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    calc Real.sqrt (G (ξ - η)) * (F η * Real.sqrt (G (ξ - η)))
        = F η * (Real.sqrt (G (ξ - η)) * Real.sqrt (G (ξ - η))) := by ring
      _ = F η * G (ξ - η) := by rw [Real.mul_self_sqrt (hG0 _)]
  have hA : ∫ η, (Real.sqrt (G (ξ - η))) ^ (2 : ℝ) = ∫ η, G η := by
    have hcongr : ∫ η, (Real.sqrt (G (ξ - η))) ^ (2 : ℝ) = ∫ η, G (ξ - η) := by
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      show Real.sqrt (G (ξ - η)) ^ (2 : ℝ) = G (ξ - η)
      rw [Real.rpow_two, Real.sq_sqrt (hG0 _)]
    rw [hcongr]
    exact integral_sub_left_eq_self (fun x => G x) volume ξ
  have hB : ∫ η, (F η * Real.sqrt (G (ξ - η))) ^ (2 : ℝ)
      = ∫ η, F η ^ 2 * G (ξ - η) := by
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    show (F η * Real.sqrt (G (ξ - η))) ^ (2 : ℝ) = F η ^ 2 * G (ξ - η)
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hG0 _)]
  have hAn : (0 : ℝ) ≤ ∫ η, G η := integral_nonneg hG0
  have hBn : (0 : ℝ) ≤ ∫ η, F η ^ 2 * G (ξ - η) :=
    integral_nonneg fun η => mul_nonneg (sq_nonneg _) (hG0 _)
  have hCS' : ∫ η, F η * G (ξ - η)
      ≤ Real.sqrt (∫ η, G η) * Real.sqrt (∫ η, F η ^ 2 * G (ξ - η)) := by
    rw [hLHS, hA, hB] at hCS
    simpa only [Real.sqrt_eq_rpow] using hCS
  have hLHSnn : (0 : ℝ) ≤ ∫ η, F η * G (ξ - η) :=
    integral_nonneg fun η => mul_nonneg (hF0 η) (hG0 _)
  have hmain : (∫ η, F η * G (ξ - η)) ^ 2 ≤ (∫ η, G η) * (∫ η, F η ^ 2 * G (ξ - η)) := by
    calc (∫ η, F η * G (ξ - η)) ^ 2
        ≤ (Real.sqrt (∫ η, G η) * Real.sqrt (∫ η, F η ^ 2 * G (ξ - η))) ^ 2 :=
          pow_le_pow_left₀ hLHSnn hCS' 2
      _ = (∫ η, G η) * (∫ η, F η ^ 2 * G (ξ - η)) := by
          rw [mul_pow, Real.sq_sqrt hAn, Real.sq_sqrt hBn]
  have hint1 : Integrable (fun η => Real.sqrt (G (ξ - η)) * (F η * Real.sqrt (G (ξ - η)))) volume :=
    memLp_one_iff_integrable.mp (hsqrt.mul hFG)
  have hintF : Integrable (fun η => F η * G (ξ - η)) volume :=
    hint1.congr (Eventually.of_forall fun η => by
      show Real.sqrt (G (ξ - η)) * (F η * Real.sqrt (G (ξ - η))) = F η * G (ξ - η)
      calc Real.sqrt (G (ξ - η)) * (F η * Real.sqrt (G (ξ - η)))
          = F η * (Real.sqrt (G (ξ - η)) * Real.sqrt (G (ξ - η))) := by ring
        _ = F η * G (ξ - η) := by rw [Real.mul_self_sqrt (hG0 _)])
  refine ⟨hintF, ?_⟩
  rw [mul_comm]
  exact hmain

/-- **Young 卷积不等式（`L² × L¹ → L²`）**：对非负 `F ∈ L²`、`G ∈ L¹`，
`‖F * G‖_{L²} ≤ ‖F‖_{L²} ‖G‖_{L¹}`，即
`∫ ξ, (∫ η, F η * G (ξ - η))² ≤ (∫ ξ, F ξ²) (∫ η, G η)²`。 -/
theorem fs_young_L2 {F G : fourierEuc n → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hF : MemLp F 2 volume) (hG : MemLp G 1 volume) :
    Integrable (fun ξ => (∫ η, F η * G (ξ - η)) ^ 2) volume ∧
    ∫ ξ, (∫ η, F η * G (ξ - η)) ^ 2 ≤ (∫ ξ, F ξ ^ 2) * (∫ η, G η) ^ 2 := by
  have hGint : Integrable G volume := memLp_one_iff_integrable.mp hG
  have hFsq : Integrable (fun x => F x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  -- 联合可积性
  have hHint : Integrable (fun p : fourierEuc n × fourierEuc n => F p.2 ^ 2 * G (p.1 - p.2))
      (volume.prod volume) := hFsq.convolution_integrand (L := ContinuousLinearMap.mul ℝ ℝ) hGint
  -- 截面几乎处处可积
  have hsec : ∀ᵐ ξ ∂volume, Integrable (fun η => F η ^ 2 * G (ξ - η)) volume :=
    hHint.prod_right_ae
  -- 逐点 Cauchy–Schwarz（几乎处处）
  have hpt : ∀ᵐ ξ ∂volume,
      (∫ η, F η * G (ξ - η)) ^ 2 ≤ (∫ η, F η ^ 2 * G (ξ - η)) * (∫ η, G η) := by
    filter_upwards [hsec] with ξ hξ using (fs_conv_sq_le hF0 hG0 hF hG hξ).2
  -- 右端可积
  have hI : Integrable (fun ξ => ∫ η, F η ^ 2 * G (ξ - η)) volume := hHint.integral_prod_left
  have hRight : Integrable (fun ξ => (∫ η, F η ^ 2 * G (ξ - η)) * (∫ η, G η)) volume :=
    hI.mul_const _
  -- 左端几乎处处强可测
  have hLeft_meas : AEStronglyMeasurable (fun ξ => (∫ η, F η * G (ξ - η)) ^ 2) volume := by
    have hjoint : AEStronglyMeasurable
        (fun p : fourierEuc n × fourierEuc n => F p.2 * G (p.1 - p.2)) (volume.prod volume) := by
      have h1 : AEStronglyMeasurable
          (fun p : fourierEuc n × fourierEuc n => F p.2) (volume.prod volume) :=
        hF.aestronglyMeasurable.comp_snd
      have h2 : AEStronglyMeasurable
          (fun p : fourierEuc n × fourierEuc n => G (p.1 - p.2)) (volume.prod volume) :=
        hG.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_of_right_invariant volume volume)
      exact h1.mul h2
    have hconv : AEStronglyMeasurable (fun ξ => ∫ η, F η * G (ξ - η)) volume := by
      have := hjoint.integral_prod_right' (μ := volume) (ν := volume)
      simpa only [] using this
    have heq : (fun ξ => (∫ η, F η * G (ξ - η)) ^ 2)
        = (fun ξ => ∫ η, F η * G (ξ - η)) * (fun ξ => ∫ η, F η * G (ξ - η)) := by
      funext ξ
      simp only [Pi.mul_apply, pow_two]
    rw [heq]
    exact hconv.mul hconv
  have hLeft : Integrable (fun ξ => (∫ η, F η * G (ξ - η)) ^ 2) volume := by
    refine Integrable.mono' hRight hLeft_meas ?_
    filter_upwards [hpt] with ξ hξ
    show ‖(∫ η, F η * G (ξ - η)) ^ 2‖ ≤ (∫ η, F η ^ 2 * G (ξ - η)) * (∫ η, G η)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  -- 交换积分次序
  have hswap : ∫ ξ, ∫ η, F η ^ 2 * G (ξ - η) = (∫ ξ, F ξ ^ 2) * (∫ η, G η) := by
    have hsw := integral_integral_swap (f := fun ξ η => F η ^ 2 * G (ξ - η)) (by
      show Integrable (Function.uncurry fun ξ η => F η ^ 2 * G (ξ - η)) (volume.prod volume)
      exact hHint)
    rw [hsw]
    have hinner : ∀ η, ∫ ξ, F η ^ 2 * G (ξ - η) = F η ^ 2 * (∫ η, G η) := by
      intro η
      rw [integral_const_mul, integral_sub_right_eq_self (fun x => G x) η]
    simp_rw [hinner]
    rw [integral_mul_const]
  refine ⟨hLeft, ?_⟩
  calc ∫ ξ, (∫ η, F η * G (ξ - η)) ^ 2
      ≤ ∫ ξ, (∫ η, F η ^ 2 * G (ξ - η)) * (∫ η, G η) :=
        integral_mono_ae hLeft hRight hpt
    _ = (∫ ξ, ∫ η, F η ^ 2 * G (ξ - η)) * (∫ η, G η) := by
        rw [integral_mul_const]
    _ = (∫ ξ, F ξ ^ 2) * (∫ η, G η) ^ 2 := by
        rw [hswap]
        ring

/-- **Young 卷积不等式（`L² × L¹ → L²`，只取不等式部分）**。 -/
theorem fs_young_L2_le {F G : fourierEuc n → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hF : MemLp F 2 volume) (hG : MemLp G 1 volume) :
    ∫ ξ, (∫ η, F η * G (ξ - η)) ^ 2 ≤ (∫ ξ, F ξ ^ 2) * (∫ η, G η) ^ 2 :=
  (fs_young_L2 hF0 hG0 hF hG).2

/-! ### 卷积的对称性与加权卷积估计 -/

/-- 卷积的逐点对称性：`∫ η, F η G (ξ-η) = ∫ η, G η F (ξ-η)`。 -/
theorem fs_conv_comm_pointwise (F G : fourierEuc n → ℝ) (ξ : fourierEuc n) :
    ∫ η, F η * G (ξ - η) = ∫ η, G η * F (ξ - η) := by
  have h := integral_sub_left_eq_self (fun u : fourierEuc n => G u * F (ξ - u)) volume ξ
  simp only [sub_sub_cancel] at h
  calc ∫ η, F η * G (ξ - η) = ∫ η, G (ξ - η) * F η :=
        integral_congr_ae (Eventually.of_forall fun η => by ring)
    _ = ∫ η, G η * F (ξ - η) := h

/-- 初等代数：`w ≤ 2^s (A+B)` 蕴含 `w² ≤ 2^{2s+1}(A²+B²)`（`s ≥ 0`，`w ≥ 0`）。 -/
theorem fs_sq_add_bound {w A B s : ℝ} (_hs : 0 ≤ s) (hw : 0 ≤ w)
    (hwB : w ≤ 2 ^ s * (A + B)) :
    w ^ 2 ≤ 2 ^ (2 * s) * 2 * (A ^ 2 + B ^ 2) := by
  have h2s : ((2 : ℝ) ^ s) ^ 2 = 2 ^ (2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  calc w ^ 2 ≤ (2 ^ s * (A + B)) ^ 2 := pow_le_pow_left₀ hw hwB 2
    _ = 2 ^ (2 * s) * (A + B) ^ 2 := by rw [mul_pow, h2s]
    _ ≤ 2 ^ (2 * s) * (2 * (A ^ 2 + B ^ 2)) := by
        gcongr
        nlinarith [sq_nonneg (A - B)]
    _ = 2 ^ (2 * s) * 2 * (A ^ 2 + B ^ 2) := by ring

/-- **加权卷积估计（逐点形式）**：在三个截面可积的假设下，
`(w_s ξ · (F * G) ξ)² ≤ 2^{2s+1} (A² + B²)`，其中
`A = ((w_s F) * G)(ξ)`，`B = (F * (w_s G))(ξ)`。 -/
theorem fs_conv_weighted_pt {s : ℝ} (hs : 0 ≤ s) {F G : fourierEuc n → ℝ}
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x) {ξ : fourierEuc n}
    (h0 : Integrable (fun η => F η * G (ξ - η)) volume)
    (h1 : Integrable (fun η => (fourierWeight s η * F η) * G (ξ - η)) volume)
    (h2 : Integrable (fun η => (fourierWeight s η * G η) * F (ξ - η)) volume) :
    (fourierWeight s ξ * (∫ η, F η * G (ξ - η))) ^ 2
      ≤ 2 ^ (2 * s) * 2 * ((∫ η, (fourierWeight s η * F η) * G (ξ - η)) ^ 2
          + (∫ η, (fourierWeight s η * G η) * F (ξ - η)) ^ 2) := by
  -- 换元后的第二项被积函数可积
  have hB1 : Integrable (fun u => F u * (fourierWeight s (ξ - u) * G (ξ - u))) volume := by
    have h := h2.comp_sub_left ξ
    have h' : Integrable (fun u => (fourierWeight s (ξ - u) * G (ξ - u)) * F u) volume := by
      simpa only [sub_sub_cancel] using h
    exact h'.congr (Eventually.of_forall fun u => by ring)
  -- 右端被积函数可积
  have hRint : Integrable (fun η => 2 ^ s *
      ((fourierWeight s η + fourierWeight s (ξ - η)) * (F η * G (ξ - η)))) volume := by
    have hsum : Integrable (fun η => (fourierWeight s η * F η) * G (ξ - η)
        + F η * (fourierWeight s (ξ - η) * G (ξ - η))) volume := h1.add hB1
    have heq : (fun η => (fourierWeight s η * F η) * G (ξ - η)
        + F η * (fourierWeight s (ξ - η) * G (ξ - η)))
        = fun η => (fourierWeight s η + fourierWeight s (ξ - η)) * (F η * G (ξ - η)) := by
      funext η
      ring
    rw [heq] at hsum
    exact hsum.const_mul (2 ^ s)
  -- 逐点单调性
  have hmono : ∀ η, fourierWeight s ξ * (F η * G (ξ - η))
      ≤ 2 ^ s * ((fourierWeight s η + fourierWeight s (ξ - η)) * (F η * G (ξ - η))) := by
    intro η
    have hle := fs_fourierWeight_add_le hs η (ξ - η)
    rw [add_sub_cancel] at hle
    calc fourierWeight s ξ * (F η * G (ξ - η))
        ≤ (2 ^ s * (fourierWeight s η + fourierWeight s (ξ - η))) * (F η * G (ξ - η)) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg (hF0 η) (hG0 (ξ - η)))
      _ = 2 ^ s * ((fourierWeight s η + fourierWeight s (ξ - η)) * (F η * G (ξ - η))) := by
          ring
  -- (a) 提出常数
  have e1 : fourierWeight s ξ * (∫ η, F η * G (ξ - η))
      ≤ ∫ η, 2 ^ s * ((fourierWeight s η + fourierWeight s (ξ - η)) * (F η * G (ξ - η))) := by
    rw [← integral_const_mul]
    exact integral_mono (h0.const_mul (fourierWeight s ξ)) hRint hmono
  -- (b) 拆分
  have hsymm : ∫ η, F η * (fourierWeight s (ξ - η) * G (ξ - η))
      = ∫ η, (fourierWeight s η * G η) * F (ξ - η) :=
    fs_conv_comm_pointwise F (fun η => fourierWeight s η * G η) ξ
  have e2 : ∫ η, 2 ^ s * ((fourierWeight s η + fourierWeight s (ξ - η)) * (F η * G (ξ - η)))
      = 2 ^ s * ((∫ η, (fourierWeight s η * F η) * G (ξ - η))
          + ∫ η, (fourierWeight s η * G η) * F (ξ - η)) := by
    rw [integral_const_mul]
    have hsplit : ∫ η, ((fourierWeight s η + fourierWeight s (ξ - η)) * (F η * G (ξ - η)))
        = (∫ η, (fourierWeight s η * F η) * G (ξ - η))
          + ∫ η, (fourierWeight s η * G η) * F (ξ - η) := by
      have heq : (fun η => (fourierWeight s η + fourierWeight s (ξ - η)) * (F η * G (ξ - η)))
          = fun η => (fourierWeight s η * F η) * G (ξ - η)
            + F η * (fourierWeight s (ξ - η) * G (ξ - η)) := by
        funext η
        ring
      rw [heq, integral_add h1 hB1, hsymm]
    rw [hsplit]
  -- (c) 平方
  have hnn : (0 : ℝ) ≤ fourierWeight s ξ * (∫ η, F η * G (ξ - η)) :=
    mul_nonneg (fourierWeight_nonneg s ξ) (integral_nonneg fun η => mul_nonneg (hF0 η) (hG0 _))
  exact fs_sq_add_bound hs hnn (e1.trans_eq e2)

set_option maxHeartbeats 4000000 in
/-- **加权卷积估计**：设 `w_s(ξ) = (1+|ξ|²)^{s/2}`，`F, G ≥ 0`，
`F ∈ L¹ ∩ L²`、`G ∈ L¹`、`w_s F ∈ L²`、`w_s G ∈ L²`，则
`∫ ξ, (w_s ξ · (F * G) ξ)² ≤ 2^{2s+1} ((∫ (w_s F)²)(∫ G)² + (∫ (w_s G)²)(∫ F)²)`。

证明：由权的次可加不等式 `w_s ξ ≤ 2^s (w_s η + w_s(ξ-η))` 得
`w_s ξ (F*G) ξ ≤ 2^s ((w_s F)*G + F*(w_s G))(ξ)`；平方后用 `(a+b)² ≤ 2(a²+b²)`
与两次 Young 不等式（`L²×L¹` 与 `L¹×L²`）即得。 -/
theorem fs_young_weighted {s : ℝ} (hs : 0 ≤ s) {F G : fourierEuc n → ℝ}
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hF : MemLp F 2 volume) (hF1 : MemLp F 1 volume) (hG : MemLp G 1 volume)
    (hFw : MemLp (fun ξ => fourierWeight s ξ * F ξ) 2 volume)
    (hGw : MemLp (fun ξ => fourierWeight s ξ * G ξ) 2 volume) :
    Integrable (fun ξ => (fourierWeight s ξ * (∫ η, F η * G (ξ - η))) ^ 2) volume ∧
    ∫ ξ, (fourierWeight s ξ * (∫ η, F η * G (ξ - η))) ^ 2
      ≤ 2 ^ (2 * s) * 2 * ((∫ ξ, (fourierWeight s ξ * F ξ) ^ 2) * (∫ ξ, G ξ) ^ 2
          + (∫ ξ, (fourierWeight s ξ * G ξ) ^ 2) * (∫ ξ, F ξ) ^ 2) := by
  have hFw0 : ∀ x, 0 ≤ fourierWeight s x * F x :=
    fun x => mul_nonneg (fourierWeight_nonneg s x) (hF0 x)
  have hGw0 : ∀ x, 0 ≤ fourierWeight s x * G x :=
    fun x => mul_nonneg (fourierWeight_nonneg s x) (hG0 x)
  have hGint : Integrable G volume := memLp_one_iff_integrable.mp hG
  have hFint : Integrable F volume := memLp_one_iff_integrable.mp hF1
  have hFsq_int : Integrable (fun x => F x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hFw_sq : Integrable (fun x => (fourierWeight s x * F x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hFw.aestronglyMeasurable).mp hFw
  have hGw_sq : Integrable (fun x => (fourierWeight s x * G x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hGw.aestronglyMeasurable).mp hGw
  -- 二阶截面几乎处处可积
  have hsec0 : ∀ᵐ ξ ∂volume, Integrable (fun η => F η ^ 2 * G (ξ - η)) volume :=
    (hFsq_int.convolution_integrand (L := ContinuousLinearMap.mul ℝ ℝ) hGint).prod_right_ae
  have hsec1 : ∀ᵐ ξ ∂volume,
      Integrable (fun η => (fourierWeight s η * F η) ^ 2 * G (ξ - η)) volume :=
    (hFw_sq.convolution_integrand (L := ContinuousLinearMap.mul ℝ ℝ) hGint).prod_right_ae
  have hsec2 : ∀ᵐ ξ ∂volume,
      Integrable (fun η => (fourierWeight s η * G η) ^ 2 * F (ξ - η)) volume :=
    (hGw_sq.convolution_integrand (L := ContinuousLinearMap.mul ℝ ℝ) hFint).prod_right_ae
  -- 一阶截面几乎处处可积
  have hone0 : ∀ᵐ ξ ∂volume, Integrable (fun η => F η * G (ξ - η)) volume := by
    filter_upwards [hsec0] with ξ hξ
    exact (fs_conv_sq_le hF0 hG0 hF hG hξ).1
  have hone1 : ∀ᵐ ξ ∂volume,
      Integrable (fun η => (fourierWeight s η * F η) * G (ξ - η)) volume := by
    filter_upwards [hsec1] with ξ hξ
    exact (fs_conv_sq_le hFw0 hG0 hFw hG hξ).1
  have hone2 : ∀ᵐ ξ ∂volume,
      Integrable (fun η => (fourierWeight s η * G η) * F (ξ - η)) volume := by
    filter_upwards [hsec2] with ξ hξ
    exact (fs_conv_sq_le hGw0 hF0 hGw hF1 hξ).1
  -- 逐点（几乎处处）估计
  have hpt : ∀ᵐ ξ ∂volume, (fourierWeight s ξ * (∫ η, F η * G (ξ - η))) ^ 2
      ≤ 2 ^ (2 * s) * 2 * ((∫ η, (fourierWeight s η * F η) * G (ξ - η)) ^ 2
          + (∫ η, (fourierWeight s η * G η) * F (ξ - η)) ^ 2) := by
    filter_upwards [hone0, hone1, hone2] with ξ h0 h1 h2
    exact fs_conv_weighted_pt hs hF0 hG0 h0 h1 h2
  -- 两次 Young 不等式
  have hY1 := fs_young_L2 hFw0 hG0 hFw hG
  have hY2 := fs_young_L2 hGw0 hF0 hGw hF1
  have hRHS : Integrable (fun ξ => 2 ^ (2 * s) * 2 *
      ((∫ η, (fourierWeight s η * F η) * G (ξ - η)) ^ 2
        + (∫ η, (fourierWeight s η * G η) * F (ξ - η)) ^ 2)) volume := by
    have h1 : Integrable (fun ξ => (∫ η, (fourierWeight s η * F η) * G (ξ - η)) ^ 2
        + (∫ η, (fourierWeight s η * G η) * F (ξ - η)) ^ 2) volume := hY1.1.add hY2.1
    refine (h1.const_mul (2 ^ (2 * s) * 2)).congr (Eventually.of_forall fun ξ => ?_)
    ring
  have hconv_meas : AEStronglyMeasurable (fun ξ => ∫ η, F η * G (ξ - η)) volume := by
    have hjoint : AEStronglyMeasurable
        (fun p : fourierEuc n × fourierEuc n => F p.2 * G (p.1 - p.2)) (volume.prod volume) := by
      have h1 : AEStronglyMeasurable
          (fun p : fourierEuc n × fourierEuc n => F p.2) (volume.prod volume) :=
        hF.aestronglyMeasurable.comp_snd
      have h2 : AEStronglyMeasurable
          (fun p : fourierEuc n × fourierEuc n => G (p.1 - p.2)) (volume.prod volume) :=
        hG.aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_of_right_invariant volume volume)
      exact h1.mul h2
    have h := hjoint.integral_prod_right' (μ := volume) (ν := volume)
    simpa only [] using h
  have hLHS : Integrable (fun ξ => (fourierWeight s ξ * (∫ η, F η * G (ξ - η))) ^ 2) volume := by
    have hw : AEStronglyMeasurable (fun ξ : fourierEuc n => fourierWeight s ξ) volume :=
      (fourier_continuous_one_add_norm_sq_rpow (s / 2)).aestronglyMeasurable
    have hmul : AEStronglyMeasurable ((fun ξ : fourierEuc n => fourierWeight s ξ) *
        fun ξ => ∫ η, F η * G (ξ - η)) volume := hw.mul hconv_meas
    have heq : (fun ξ => (fourierWeight s ξ * (∫ η, F η * G (ξ - η))) ^ 2)
        = ((fun ξ : fourierEuc n => fourierWeight s ξ) * fun ξ => ∫ η, F η * G (ξ - η)) *
          ((fun ξ : fourierEuc n => fourierWeight s ξ) * fun ξ => ∫ η, F η * G (ξ - η)) := by
      funext ξ
      simp only [Pi.mul_apply, pow_two]
    have hmeas : AEStronglyMeasurable
        (fun ξ => (fourierWeight s ξ * (∫ η, F η * G (ξ - η))) ^ 2) volume := by
      rw [heq]
      exact hmul.mul hmul
    refine Integrable.mono' hRHS hmeas ?_
    filter_upwards [hpt] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hξ
  refine ⟨hLHS, ?_⟩
  calc ∫ ξ, (fourierWeight s ξ * (∫ η, F η * G (ξ - η))) ^ 2
      ≤ ∫ ξ, 2 ^ (2 * s) * 2 * ((∫ η, (fourierWeight s η * F η) * G (ξ - η)) ^ 2
          + (∫ η, (fourierWeight s η * G η) * F (ξ - η)) ^ 2) :=
        integral_mono_ae hLHS hRHS hpt
    _ = 2 ^ (2 * s) * 2 * ((∫ ξ, (∫ η, (fourierWeight s η * F η) * G (ξ - η)) ^ 2)
          + (∫ ξ, (∫ η, (fourierWeight s η * G η) * F (ξ - η)) ^ 2)) := by
        rw [integral_const_mul, integral_add hY1.1 hY2.1]
    _ ≤ 2 ^ (2 * s) * 2 * (((∫ ξ, (fourierWeight s ξ * F ξ) ^ 2) * (∫ ξ, G ξ) ^ 2)
          + ((∫ ξ, (fourierWeight s ξ * G ξ) ^ 2) * (∫ ξ, F ξ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hY1.2 hY2.2) ?_
        positivity


/-! ### 乘积的 Fourier 变换（卷积定理的对偶形式） -/

/-- 反射与 Fourier 变换交换：`𝓕 (fun x => h (-x)) y = 𝓕 h (-y)`。 -/
theorem fs_fourier_neg_eq (h : fourierEuc n → ℂ) (y : fourierEuc n) :
    𝓕 (fun x => h (-x)) y = 𝓕 h (-y) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  rw [← integral_neg_eq_self (fun v => 𝐞 (-⟪v, y⟫) • h (-v))]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp

/-- 双重 Fourier 变换：`𝓕 (𝓕 u) x = u (-x)`（`u ∈ L¹`，`𝓕u ∈ L¹`，`u` 连续）。 -/
theorem fs_fourier_fourier_eq {u : fourierEuc n → ℂ} (hu : Integrable u volume)
    (hu' : Integrable (𝓕 u) volume) (huc : Continuous u) (x : fourierEuc n) :
    𝓕 (𝓕 u) x = u (-x) := by
  have h1 : 𝓕⁻ (𝓕 u) = u := huc.fourierInv_fourier_eq hu hu'
  have h2 := congrFun h1 (-x)
  rw [Real.fourierInv_eq_fourier_neg] at h2
  rw [neg_neg] at h2
  exact h2

/-- **乘积的 Fourier 变换**（卷积定理的对偶形式）。

若 `u, v ∈ L¹` 且连续、`𝓕u, 𝓕v ∈ L¹`、`u·v ∈ L¹`，则
`𝓕 (u·v) ξ = ∫ η, 𝓕u η · 𝓕v (ξ-η)`（mathlib 的卷积约定）。

证明：设 `H = 𝓕u * 𝓕v`，由卷积定理 `𝓕 H = 反射 (u·v)`；对 `H` 用反演公式得
`H ξ = 𝓕 (𝓕 H) (-ξ) = 𝓕 (反射 (u·v)) (-ξ) = 𝓕 (u·v) ξ`。 -/
theorem fs_fourier_mul_eq_convolution {u v : fourierEuc n → ℂ}
    (hu : Integrable u volume) (hv : Integrable v volume)
    (huc : Continuous u) (hvc : Continuous v)
    (hFu : Integrable (𝓕 u) volume) (hFv : Integrable (𝓕 v) volume)
    (huv : Integrable (fun x => u x * v x) volume) :
    ∀ ξ, 𝓕 (fun x => u x * v x) ξ = ∫ η, 𝓕 u η * 𝓕 v (ξ - η) := by
  intro ξ
  set H : fourierEuc n → ℂ := 𝓕 u ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] 𝓕 v with hH
  have hHval : ∀ y, H y = ∫ η, 𝓕 u η * 𝓕 v (y - η) := by
    intro y
    rw [hH, MeasureTheory.convolution_def]
    rfl
  -- 卷积定理：𝓕 H = 反射 (u·v)
  have hFH : ∀ x, 𝓕 H x = u (-x) * v (-x) := by
    intro x
    have h := Real.fourier_mul_convolution_eq (f₁ := 𝓕 u) (f₂ := 𝓕 v) hFu hFv x
    rw [← hH] at h
    rw [h, fs_fourier_fourier_eq hu hFu huc x, fs_fourier_fourier_eq hv hFv hvc x]
  have hHint : Integrable H volume := by
    rw [hH]
    exact hFu.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hFv
  have hFH_int : Integrable (𝓕 H) volume := by
    rw [funext hFH]
    exact huv.comp_neg
  have hHcont : Continuous H := by
    have hb : BddAbove (Set.range fun x => ‖𝓕 v x‖) :=
      ⟨_, fun y hy => by
        obtain ⟨z, hz⟩ := hy
        rw [← hz]
        exact Real.norm_fourier_le_integral_norm v z⟩
    have hcv : Continuous (𝓕 v) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        continuous_inner hv
    rw [hH]
    exact BddAbove.continuous_convolution_right_of_integrable
      (L := ContinuousLinearMap.mul ℂ ℂ) hb hFu hcv
  -- 反演
  have hgoal : H ξ = 𝓕 (fun x => u x * v x) ξ := by
    calc H ξ = 𝓕⁻ (𝓕 H) ξ :=
          (hHint.fourierInv_fourier_eq hFH_int hHcont.continuousAt).symm
      _ = 𝓕 (𝓕 H) (-ξ) := Real.fourierInv_eq_fourier_neg _ _
      _ = 𝓕 (fun x => u (-x) * v (-x)) (-ξ) := by rw [funext hFH]
      _ = 𝓕 (fun x => u x * v x) (-(-ξ)) := by
            rw [fs_fourier_neg_eq (fun z => u z * v z) (-ξ)]
      _ = 𝓕 (fun x => u x * v x) ξ := by rw [neg_neg]
  rw [← hgoal]
  exact hHval ξ


/-! ### 习题 15(b)：H^s（s > n/2）是 Sobolev 代数 -/

/-- Sobolev 嵌入常数 `C_s = (∫ (1+|ξ|²)^{-s})^{\frac{1}{2}}`。 -/
noncomputable def fsEmbConst (s : ℝ) (n : ℕ) : ℝ :=
  (∫ ξ : fourierEuc n, ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

theorem fsEmbConst_nonneg (s : ℝ) (n : ℕ) : 0 ≤ fsEmbConst s n :=
  Real.rpow_nonneg (integral_nonneg fun ξ => by positivity) _

/-- Sobolev 代数常数 `C = √(2^{2s+2} C_s²)`。 -/
noncomputable def fsAlgebraConst (s : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 ^ (2 * s + 2) * (fsEmbConst s n) ^ 2)

theorem fsAlgebraConst_nonneg (s : ℝ) (n : ℕ) : 0 ≤ fsAlgebraConst s n :=
  Real.sqrt_nonneg _

/-- `‖𝓕u‖_{L¹} ≤ C_s ‖u‖_{H^s}`（用 `fourierHsNormSq` 表述）。 -/
theorem fs_integral_norm_fourier_le {s : ℝ} (h2s : (n : ℝ) < 2 * s) {u : fourierEuc n → ℂ}
    (hu : fourierMemHs (n := n) s u) :
    ∫ ξ, ‖𝓕 u ξ‖ ≤ fsEmbConst s n * (fourierHsNormSq s u) ^ (1 / 2 : ℝ) := by
  have h := integral_norm_fourier_le (n := n) h2s hu
  rw [show (∫ ξ : fourierEuc n, ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖ ^ (2 : ℝ))
      = fourierHsNormSq s u from ?_] at h
  · exact h
  · rw [fourierHsNormSq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [Real.rpow_two]

/-- 加权 `L²` 范数的平方等于 `fourierHsNormSq`。 -/
theorem fs_weighted_norm_sq_eq {s : ℝ} (u : fourierEuc n → ℂ) :
    (∫ ξ, (fourierWeight s ξ * ‖𝓕 u ξ‖) ^ 2) = fourierHsNormSq s u := by
  rw [fourierHsNormSq]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  show (fourierWeight s ξ * ‖𝓕 u ξ‖) ^ 2 = ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖ ^ 2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (fourierWeight_nonneg s ξ)]

/-- 加权后的 `‖𝓕u‖` 属于 `L²`。 -/
theorem fs_memLp_weighted {s : ℝ} {u : fourierEuc n → ℂ}
    (hu : fourierMemHs (n := n) s u) :
    MemLp (fun ξ => fourierWeight s ξ * ‖𝓕 u ξ‖) 2 volume := by
  refine MemLp.ae_eq ?_ (MemLp.norm hu.2)
  filter_upwards with ξ
  show ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖ = fourierWeight s ξ * ‖𝓕 u ξ‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (fourierWeight_nonneg s ξ)]

/-- `‖𝓕u‖ ∈ L²`（`s ≥ 0` 时由加权 `L²` 性推出）。 -/
theorem fs_memLp_fourier_norm {s : ℝ} (hs : 0 ≤ s) {u : fourierEuc n → ℂ}
    (hu : fourierMemHs (n := n) s u) : MemLp (fun ξ => ‖𝓕 u ξ‖) 2 volume := by
  refine MemLp.of_le (fs_memLp_weighted hu) ?_ ?_
  · exact (aestronglyMeasurable_fourier hu.2).norm
  · filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (fourierWeight_nonneg s ξ) (norm_nonneg _))]
    calc ‖𝓕 u ξ‖ = 1 * ‖𝓕 u ξ‖ := (one_mul _).symm
      _ ≤ fourierWeight s ξ * ‖𝓕 u ξ‖ := by
          have h1 : (1 : ℝ) ≤ fourierWeight s ξ := one_le_fourierWeight hs ξ
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)


/-- 实值卷积 `ξ ↦ ∫ η, F η * G (ξ-η)` 的几乎处处强可测性。 -/
theorem fs_aesm_conv {F G : fourierEuc n → ℝ} (hF : AEStronglyMeasurable F volume)
    (hG : AEStronglyMeasurable G volume) :
    AEStronglyMeasurable (fun ξ => ∫ η, F η * G (ξ - η)) volume := by
  have hjoint : AEStronglyMeasurable
      (fun p : fourierEuc n × fourierEuc n => F p.2 * G (p.1 - p.2)) (volume.prod volume) :=
    hF.comp_snd.mul (hG.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume volume))
  have h := hjoint.integral_prod_right' (μ := volume) (ν := volume)
  simpa only [] using h

/-- 复值卷积 `ξ ↦ ∫ η, F η * G (ξ-η)` 的几乎处处强可测性。 -/
theorem fs_aesm_conv_complex {F G : fourierEuc n → ℂ} (hF : AEStronglyMeasurable F volume)
    (hG : AEStronglyMeasurable G volume) :
    AEStronglyMeasurable (fun ξ => ∫ η, F η * G (ξ - η)) volume := by
  have hjoint : AEStronglyMeasurable
      (fun p : fourierEuc n × fourierEuc n => F p.2 * G (p.1 - p.2)) (volume.prod volume) :=
    hF.comp_snd.mul (hG.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume volume))
  have h := hjoint.integral_prod_right' (μ := volume) (ν := volume)
  simpa only [] using h


set_option maxHeartbeats 4000000 in
/-- **习题 15(b)**（`s > n/2` 时 `H^s` 是 Sobolev 代数）。

存在常数 `C = C(s,n) ≥ 0`，使一切 `u, v ∈ H^s(ℝⁿ)` 满足
`‖u·v‖_{H^s} ≤ C ‖u‖_{H^s} ‖v‖_{H^s}`，且 `u·v ∈ H^s`。

**`TODO(statement fixed)`**：原陈述用参数 `𝓕` 与公理化的 `IsFourierTransform`
（Plancherel + `𝓕² = 反射`）为框架，该框架不涉及 `𝓕(u·v)`，推不出结论。此处改用
`Real.fourierIntegral` 与 `fourierMemHs`／`fourierHsNorm`（`Fourier.lean`）。为使
`𝓕(u·v) = 𝓕u * 𝓕v` 的卷积恒等式成立，另需 `u, v ∈ L¹` 且连续
（与习题 15(a) 的假设一致；`s > n/2` 时 `H^s ⊆ L^∞` 由 15(a) 提供）。

证明：`𝓕(u·v) = 𝓕u * 𝓕v`（`fs_fourier_mul_eq_convolution`），故
`‖u·v‖_{H^s}` 由加权卷积 `ω ↦ ∫ η, ‖𝓕u η‖ · ‖𝓕v (ω-η)‖` 控制；
用权的次可加不等式与两次 Young 不等式（`fs_young_weighted`）得
`‖u·v‖²_{H^s} ≤ 2^{2s+2} C_s² ‖u‖²_{H^s}‖v‖²_{H^s}`，其中
`C_s = ‖(1+|ξ|²)^{-s/2}‖_{L²}` 来自 `s > n/2` 时的 `‖𝓕u‖_{L¹} ≤ C_s ‖u‖_{H^s}`。 -/
theorem fs_hs_mul {s : ℝ} (hs : (n : ℝ) / 2 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : fourierEuc n → ℂ,
      fourierMemHs (n := n) s u → fourierMemHs (n := n) s v →
      Integrable u volume → Continuous u → Integrable v volume → Continuous v →
      fourierMemHs (n := n) s (fun x => u x * v x) ∧
      fourierHsNorm (n := n) s (fun x => u x * v x)
        ≤ C * fourierHsNorm (n := n) s u * fourierHsNorm (n := n) s v := by
  refine ⟨fsAlgebraConst s n, fsAlgebraConst_nonneg s n, ?_⟩
  intro u v hu hv hu1 huc hv1 hvc
  have h2s : (n : ℝ) < 2 * s := by linarith
  have hs0 : 0 ≤ s := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hFu : Integrable (𝓕 u) volume := integrable_fourier_of_memHs (n := n) h2s hu
  have hFv : Integrable (𝓕 v) volume := integrable_fourier_of_memHs (n := n) h2s hv
  -- 15(a)：L^∞ 界
  have hub : ∀ x, ‖u x‖ ≤ fsEmbConst s n * (fourierHsNormSq s u) ^ (1 / 2 : ℝ) := by
    intro x
    have h := exercise15a_hs_embeds_Linfty (n := n) h2s hu hu1 huc x
    have e2 : (∫ ξ : fourierEuc n, ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        = (fourierHsNormSq s u) ^ (1 / 2 : ℝ) := by
      rw [show (∫ ξ : fourierEuc n, ‖(fourierWeight s ξ : ℂ) * 𝓕 u ξ‖ ^ (2 : ℝ))
          = fourierHsNormSq s u from ?_]
      rw [fourierHsNormSq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Real.rpow_two]
    rw [e2] at h
    exact h
  -- 乘积可积
  have huv : Integrable (fun x => u x * v x) volume := by
    refine Integrable.mono' (hv1.norm.const_mul
      (fsEmbConst s n * (fourierHsNormSq s u) ^ (1 / 2 : ℝ))) ?_ ?_
    · exact huc.aestronglyMeasurable.mul hvc.aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hub x) (norm_nonneg _)
  -- 乘积的 Fourier 变换
  have hconv : ∀ ξ, 𝓕 (fun x => u x * v x) ξ = ∫ η, 𝓕 u η * 𝓕 v (ξ - η) :=
    fs_fourier_mul_eq_convolution hu1 hv1 huc hvc hFu hFv huv
  have haesm_u : AEStronglyMeasurable (fun ξ : fourierEuc n => 𝓕 u ξ) volume :=
    aestronglyMeasurable_fourier hu.2
  have haesm_v : AEStronglyMeasurable (fun ξ : fourierEuc n => 𝓕 v ξ) volume :=
    aestronglyMeasurable_fourier hv.2
  -- 加权 Young 估计
  have hY := fs_young_weighted (n := n) hs0
    (F := fun ξ => ‖𝓕 u ξ‖) (G := fun ξ => ‖𝓕 v ξ‖)
    (fun x => norm_nonneg _) (fun x => norm_nonneg _)
    (fs_memLp_fourier_norm (n := n) hs0 hu)
    (memLp_one_iff_integrable.mpr hFu.norm)
    (memLp_one_iff_integrable.mpr hFv.norm)
    (fs_memLp_weighted (n := n) hu) (fs_memLp_weighted (n := n) hv)
  -- 逐点界：‖𝓕(u·v) ξ‖ ≤ (‖𝓕u‖ * ‖𝓕v‖)(ξ)
  have hpt1 : ∀ ξ, ‖𝓕 (fun x => u x * v x) ξ‖
      ≤ ∫ η, ‖𝓕 u η‖ * ‖𝓕 v (ξ - η)‖ := by
    intro ξ
    rw [hconv ξ]
    calc ‖∫ η, 𝓕 u η * 𝓕 v (ξ - η)‖ ≤ ∫ η, ‖𝓕 u η * 𝓕 v (ξ - η)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ η, ‖𝓕 u η‖ * ‖𝓕 v (ξ - η)‖ := by
          refine integral_congr_ae (Eventually.of_forall fun η => ?_)
          show ‖𝓕 u η * 𝓕 v (ξ - η)‖ = ‖𝓕 u η‖ * ‖𝓕 v (ξ - η)‖
          rw [norm_mul]
  -- 平方形式
  have hpt2 : ∀ ξ, ‖(fourierWeight s ξ : ℂ) * 𝓕 (fun x => u x * v x) ξ‖ ^ 2
      ≤ (fourierWeight s ξ * (∫ η, ‖𝓕 u η‖ * ‖𝓕 v (ξ - η)‖)) ^ 2 := by
    intro ξ
    have hw : (0 : ℝ) ≤ fourierWeight s ξ := fourierWeight_nonneg s ξ
    have h1 : ‖(fourierWeight s ξ : ℂ) * 𝓕 (fun x => u x * v x) ξ‖
        = fourierWeight s ξ * ‖𝓕 (fun x => u x * v x) ξ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    rw [h1]
    exact pow_le_pow_left₀ (mul_nonneg hw (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hpt1 ξ) hw) 2
  -- 𝓕(u·v) 的强可测性
  have haesm_uv : AEStronglyMeasurable (fun ξ => 𝓕 (fun x => u x * v x) ξ) volume := by
    have hc : AEStronglyMeasurable (fun ξ => ∫ η, 𝓕 u η * 𝓕 v (ξ - η)) volume :=
      fs_aesm_conv_complex haesm_u haesm_v
    simpa only [funext hconv] using hc
  -- `fourierHsNormSq` 的界
  have hMuv_int : Integrable
      (fun ξ => ‖(fourierWeight s ξ : ℂ) * 𝓕 (fun x => u x * v x) ξ‖ ^ 2) volume := by
    refine Integrable.mono' hY.1 ?_ ?_
    · exact ((continuous_fourierWeight_complex s).aestronglyMeasurable.mul haesm_uv).norm.pow 2
    · filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt2 ξ
  have hMuv_le : fourierHsNormSq s (fun x => u x * v x)
      ≤ ∫ ξ, (fourierWeight s ξ * (∫ η, ‖𝓕 u η‖ * ‖𝓕 v (ξ - η)‖)) ^ 2 :=
    integral_mono_ae hMuv_int hY.1 (Eventually.of_forall hpt2)
  -- ∫ ‖𝓕u‖ 的界
  have hB : (∫ ξ, ‖𝓕 v ξ‖) ^ 2 ≤ (fsEmbConst s n) ^ 2 * fourierHsNormSq s v := by
    have h := fs_integral_norm_fourier_le (n := n) h2s hv
    have h0 : (0 : ℝ) ≤ ∫ ξ, ‖𝓕 v ξ‖ := integral_nonneg fun ξ => norm_nonneg _
    calc (∫ ξ, ‖𝓕 v ξ‖) ^ 2
        ≤ ((fsEmbConst s n) * (fourierHsNormSq s v) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ h0 h 2
      _ = (fsEmbConst s n) ^ 2 * fourierHsNormSq s v := by
          rw [mul_pow]
          congr 1
          rw [← Real.sqrt_eq_rpow]
          exact Real.sq_sqrt
            (show (0 : ℝ) ≤ fourierHsNormSq s v from integral_nonneg fun ξ => by positivity)
  have hD : (∫ ξ, ‖𝓕 u ξ‖) ^ 2 ≤ (fsEmbConst s n) ^ 2 * fourierHsNormSq s u := by
    have h := fs_integral_norm_fourier_le (n := n) h2s hu
    have h0 : (0 : ℝ) ≤ ∫ ξ, ‖𝓕 u ξ‖ := integral_nonneg fun ξ => norm_nonneg _
    calc (∫ ξ, ‖𝓕 u ξ‖) ^ 2
        ≤ ((fsEmbConst s n) * (fourierHsNormSq s u) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ h0 h 2
      _ = (fsEmbConst s n) ^ 2 * fourierHsNormSq s u := by
          rw [mul_pow]
          congr 1
          rw [← Real.sqrt_eq_rpow]
          exact Real.sq_sqrt
            (show (0 : ℝ) ≤ fourierHsNormSq s u from integral_nonneg fun ξ => by positivity)
  -- 汇总
  have hmain : ∫ ξ, (fourierWeight s ξ * (∫ η, ‖𝓕 u η‖ * ‖𝓕 v (ξ - η)‖)) ^ 2
      ≤ 2 ^ (2 * s + 2) * (fsEmbConst s n) ^ 2 * fourierHsNormSq s u
        * fourierHsNormSq s v := by
    have h1 := hY.2
    rw [show (∫ ξ, (fourierWeight s ξ * ‖𝓕 u ξ‖) ^ 2) = fourierHsNormSq s u from
          fs_weighted_norm_sq_eq (n := n) u,
        show (∫ ξ, (fourierWeight s ξ * ‖𝓕 v ξ‖) ^ 2) = fourierHsNormSq s v from
          fs_weighted_norm_sq_eq (n := n) v] at h1
    have hMu0 : (0 : ℝ) ≤ fourierHsNormSq s u := integral_nonneg fun ξ => by positivity
    have hMv0 : (0 : ℝ) ≤ fourierHsNormSq s v := integral_nonneg fun ξ => by positivity
    have hCs0 : (0 : ℝ) ≤ fsEmbConst s n := fsEmbConst_nonneg s n
    have h2 : fourierHsNormSq s u * (∫ ξ, ‖𝓕 v ξ‖) ^ 2
          + fourierHsNormSq s v * (∫ ξ, ‖𝓕 u ξ‖) ^ 2
        ≤ fourierHsNormSq s u * ((fsEmbConst s n) ^ 2 * fourierHsNormSq s v)
          + fourierHsNormSq s v * ((fsEmbConst s n) ^ 2 * fourierHsNormSq s u) :=
      add_le_add (mul_le_mul_of_nonneg_left hB hMu0)
        (mul_le_mul_of_nonneg_left hD hMv0)
    calc ∫ ξ, (fourierWeight s ξ * (∫ η, ‖𝓕 u η‖ * ‖𝓕 v (ξ - η)‖)) ^ 2
        ≤ 2 ^ (2 * s) * 2 * (fourierHsNormSq s u * (∫ ξ, ‖𝓕 v ξ‖) ^ 2
            + fourierHsNormSq s v * (∫ ξ, ‖𝓕 u ξ‖) ^ 2) := h1
      _ ≤ 2 ^ (2 * s) * 2 * (fourierHsNormSq s u * ((fsEmbConst s n) ^ 2 * fourierHsNormSq s v)
            + fourierHsNormSq s v * ((fsEmbConst s n) ^ 2 * fourierHsNormSq s u)) := by
          refine mul_le_mul_of_nonneg_left h2 ?_
          positivity
      _ = 2 ^ (2 * s + 2) * (fsEmbConst s n) ^ 2 * fourierHsNormSq s u
            * fourierHsNormSq s v := by
          have h2s2 : (2 : ℝ) ^ (2 * s) * 2 * 2 = 2 ^ (2 * s + 2) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
            norm_num
            ring
          rw [← h2s2]
          ring
  -- 范数界
  have hnorm : fourierHsNorm s (fun x => u x * v x)
      ≤ fsAlgebraConst s n * fourierHsNorm s u * fourierHsNorm s v := by
    have hMu0 : (0 : ℝ) ≤ fourierHsNormSq s u := integral_nonneg fun ξ => by positivity
    have hMv0 : (0 : ℝ) ≤ fourierHsNormSq s v := integral_nonneg fun ξ => by positivity
    have hK := hMuv_le.trans hmain
    calc fourierHsNorm s (fun x => u x * v x)
        = Real.sqrt (fourierHsNormSq s (fun x => u x * v x)) := by
          rw [fourierHsNorm, Real.sqrt_eq_rpow]
      _ ≤ Real.sqrt (2 ^ (2 * s + 2) * (fsEmbConst s n) ^ 2 * fourierHsNormSq s u
            * fourierHsNormSq s v) := Real.sqrt_le_sqrt hK
      _ = fsAlgebraConst s n * fourierHsNorm s u * fourierHsNorm s v := by
          rw [fsAlgebraConst, fourierHsNorm, fourierHsNorm, ← Real.sqrt_eq_rpow,
            ← Real.sqrt_eq_rpow]
          rw [show 2 ^ (2 * s + 2) * (fsEmbConst s n) ^ 2 * fourierHsNormSq s u
                * fourierHsNormSq s v
              = (2 ^ (2 * s + 2) * (fsEmbConst s n) ^ 2)
                * (fourierHsNormSq s u * fourierHsNormSq s v) from by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_mul hMu0]
          ring
  refine ⟨⟨?_, ?_⟩, hnorm⟩
  · -- `u·v ∈ L²`
    refine MemLp.of_le_mul (c := fsEmbConst s n * (fourierHsNormSq s u) ^ (1 / 2 : ℝ)) hv.1 ?_ ?_
    · exact huc.aestronglyMeasurable.mul hvc.aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hub x) (norm_nonneg _)
  · -- 加权 𝓕(u·v) ∈ L²
    refine (memLp_two_iff_integrable_sq_norm ?_).mpr hMuv_int
    exact (continuous_fourierWeight_complex s).aestronglyMeasurable.mul haesm_uv

end

end LeanProject.PDE
