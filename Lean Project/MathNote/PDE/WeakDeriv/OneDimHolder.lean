import MathNote.PDE.Tools.NormalACL

/-!
# 一维 `W^{1,p}` 函数的 Hölder 估计（区间版）

对应 LaTeX：`Chapter-05/section-02.tex`，
`\label{proposition:W1p空间函数基本性质}` 之 (2)
（子标签 `\label{proposition:W1p空间函数基本性质-2}`）：

> 设 `-∞ < a < b < +∞`，`u ∈ W^{1,p}(a,b)`，`1 ≤ p ≤ ∞`。则对几乎处处的
> `x, y ∈ (a,b)`，
> `|u(x) - u(y)| ≤ |x-y|^{1-1/p} ‖Du‖_{L^p(a,b)}`。

（子标签 `-1`（`u` 有绝对连续代表元 `f`、`f' = Du` a.e.）由
`Tools/NormalACL.lean` 中的 `nacl_one_dim_exists_ac` 在全空间 `ℝ` 上给出；
本文件补上区间版本并完成 `-2`。）

## 内容

1. **积分估计** `oneDim_abs_intervalIntegral_le`：
   `|∫_x^y g| ≤ |x-y|^{1-1/p} ‖g‖_{L^p(a,b)}`（`1 ≤ p ≤ ∞` 统一处理）。
   证明只用 `L¹`-`L^p` 插值不等式
   `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`。

2. **区间弱导数** `HasWeakDerivOnInterval u g a b`：`u, g` 在 `(a,b)` 上局部可积，
   且对一切光滑紧支撑、支撑含于 `(a,b)` 的 `ψ`，
   `∫ u ψ' = -∫ g ψ`。这就是「`u ∈ W^{1,p}(a,b)`、`g = Du`」的形式化。

3. **截断升级** `oneDim_cutoff_weak`：取 `θ ∈ C_c^∞(a,b)`，则 `w = θ·u` 在**全空间**
   `ℝ` 上有弱导数 `θ·g + θ'·u`。证明用乘积求导
   `∫(θu)ψ' = ∫u(θψ)' - ∫uθ'ψ`（`ψ` 为任意全空间试验函数），
   再用 `θψ` 的支撑含于 `(a,b)` 及区间弱导数假设。

4. **截断存在性** `exists_oneDim_cutoff`：对 `a < a' ≤ b' < b`，存在
   `θ ∈ C_c^∞(a,b)` 且 `θ ≡ 1` 于 `[a',b']`。用 mathlib 的
   `exists_contDiff_support_eq_eq_one_iff`（开集 `(a+ε, b-ε)`、闭集 `[a',b']`）。

5. **AC 代表元与逐点估计** `oneDim_exists_ac_rep_abs_sub_le`：对内区间 `(a',b')`，
   存在 `u` 的绝对连续代表元 `F`，使 `F` 在 `(a',b')` 上**逐点**满足
   `|F x - F y| ≤ |x-y|^{1-1/p} ‖g‖_{L^p(a,b)}`。
   做法：对 `w = θ·u` 用 `nacl_one_dim_exists_ac` 得 `F`；`θ ≡ 1`、`θ' ≡ 0`
   于 `(a',b')`，故线段公式给出 `F y - F x = ∫_x^y g`，套第 1 条。

6. **零测集** `oneDim_bad_set_null_on_inner`：把第 5 条翻译成「坏集在乘积测度下为零测」。

7. **主定理** `oneDim_abs_sub_le_of_memW1p`：对可数内区间
   `J n = (a + 1/(n+1), b - 1/(n+1))`（单调递增、并集为 `(a,b)`）取可数并，
   得到 a.e. `(x,y) ∈ (a,b)²` 的估计。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

/-! ## 1. 一维 Hölder 积分估计 -/

/-- **一维积分估计**：`|∫_x^y g| ≤ |x-y|^{1-1/p} ‖g‖_{L^p(a,b)}`（`x ≤ y`）。

证明：`|∫_x^y g| ≤ ∫_x^y ‖g‖`，而后者是 `g` 在 `ν = volume.restrict (Ioc x y)`
上的 `L¹` 半范数（`.toReal`）；由 `L¹`-`Lᵖ` 插值
`eLpNorm g 1 ν ≤ eLpNorm g p ν * (ν univ)^{1 - 1/p}`，且
`ν univ = y - x`、`eLpNorm g p ν ≤ eLpNorm g p (volume.restrict (Ioo a b))`。 -/
theorem oneDim_abs_intervalIntegral_le {g : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {a b : ℝ} (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) (hxy : x ≤ y) :
    |∫ t in x..y, g t| ≤ (y - x) ^ (1 - 1 / p.toReal) *
      (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal := by
  have hI : Set.Ioc x y ⊆ Set.Ioo a b :=
    fun t ht => ⟨lt_trans hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩
  have hνle : volume.restrict (Set.Ioc x y) ≤ volume.restrict (Set.Ioo a b) :=
    Measure.restrict_mono hI le_rfl
  have hνfin : IsFiniteMeasure (volume.restrict (Set.Ioc x y)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hgν : MemLp g p (volume.restrict (Set.Ioc x y)) := hg.mono_measure hνle
  -- 第一步：`|∫| ≤ ∫ ‖g‖`
  have h1 : |∫ t in x..y, g t| ≤ ∫ t in x..y, ‖g t‖ := by
    have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g) hxy
    simpa only [Real.norm_eq_abs] using h
  -- 第二步：区间积分 = 限制测度上的积分
  have h2 : ∫ t in x..y, ‖g t‖ = ∫ t, ‖g t‖ ∂(volume.restrict (Set.Ioc x y)) := by
    rw [intervalIntegral.integral_of_le hxy]
  -- 第三步：`L¹` 半范数
  have hInt : Integrable g (volume.restrict (Set.Ioc x y)) := hgν.integrable hp
  have h3 : ∫ t, ‖g t‖ ∂(volume.restrict (Set.Ioc x y))
      = (eLpNorm g 1 (volume.restrict (Set.Ioc x y))).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hInt.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hInt,
      ENNReal.toReal_ofReal (integral_nonneg fun t => norm_nonneg (g t))]
  -- 第四步：插值
  have hexp : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / p.toReal = 1 - 1 / p.toReal := by
    rw [ENNReal.toReal_one, div_one]
  have hinterp : eLpNorm g 1 (volume.restrict (Set.Ioc x y))
      ≤ eLpNorm g p (volume.restrict (Set.Ioc x y)) *
        (volume.restrict (Set.Ioc x y)) Set.univ ^ (1 - 1 / p.toReal) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Set.Ioc x y))
      (f := g) hp hgν.aestronglyMeasurable
    rwa [hexp] at h
  -- 第五步：把 `ν univ` 换成 `y - x`，并把 `eLpNorm` 放大到区间 `(a,b)`
  have hνuniv : (volume.restrict (Set.Ioc x y)) Set.univ = ENNReal.ofReal (y - x) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
  have hmono : eLpNorm g p (volume.restrict (Set.Ioc x y))
      ≤ eLpNorm g p (volume.restrict (Set.Ioo a b)) := eLpNorm_mono_measure g hνle
  have hexpnn : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with hp_top | hp_top
    · rw [hp_top]; simp
    · have hp1 : (1 : ℝ) ≤ p.toReal := by
        have h := ENNReal.toReal_mono hp_top hp
        simpa using h
      have hpos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
      have hle : 1 / p.toReal ≤ 1 := by
        rw [div_le_one hpos]; exact hp1
      linarith
  have hB : ENNReal.ofReal (y - x) ^ (1 - 1 / p.toReal)
      = ENNReal.ofReal ((y - x) ^ (1 - 1 / p.toReal)) :=
    ENNReal.ofReal_rpow_of_nonneg (by linarith) hexpnn
  have hinterp' : eLpNorm g 1 (volume.restrict (Set.Ioc x y))
      ≤ eLpNorm g p (volume.restrict (Set.Ioc x y)) *
        ENNReal.ofReal (y - x) ^ (1 - 1 / p.toReal) := by
    rw [hνuniv] at hinterp
    exact hinterp
  have hfin1 : eLpNorm g p (volume.restrict (Set.Ioo a b)) ≠ ⊤ := hg.eLpNorm_lt_top.ne
  have hfin1' : eLpNorm g p (volume.restrict (Set.Ioc x y)) ≠ ⊤ := hgν.eLpNorm_lt_top.ne
  have hfin2 : ENNReal.ofReal (y - x) ^ (1 - 1 / p.toReal) ≠ ⊤ := by
    rw [hB]; exact ENNReal.ofReal_ne_top
  calc |∫ t in x..y, g t|
      ≤ (eLpNorm g 1 (volume.restrict (Set.Ioc x y))).toReal := by
        rw [← h3, ← h2]; exact h1
    _ ≤ (eLpNorm g p (volume.restrict (Set.Ioc x y)) *
          ENNReal.ofReal (y - x) ^ (1 - 1 / p.toReal)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hfin1' hfin2) hinterp'
    _ = (eLpNorm g p (volume.restrict (Set.Ioc x y))).toReal *
          (y - x) ^ (1 - 1 / p.toReal) := by
        rw [ENNReal.toReal_mul, hB,
          ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)]
    _ ≤ (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal *
          (y - x) ^ (1 - 1 / p.toReal) :=
        mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hfin1 hmono)
          (Real.rpow_nonneg (by linarith) _)
    _ = (y - x) ^ (1 - 1 / p.toReal) *
          (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal := mul_comm _ _

/-! ## 2. 区间弱导数与可积性工具 -/

/-- **区间 `(a,b)` 上的一维弱导数**。

`HasWeakDerivOnInterval u g a b` 表示：`u`、`g` 都在 `(a,b)` 上局部可积，
且对一切光滑紧支撑、支撑含于 `(a,b)` 的试验函数 `ψ`，

`∫ u ψ' = -∫ g ψ`。

这正是「`u ∈ W^{1,p}(a,b)` 且 `g = Du`」在 `n = 1` 时的形式化；
`L^p` 归属（`g ∈ L^p(a,b)`）作为独立假设另给，因为本文件的估计只用得到 `L^p` 范数。 -/
def HasWeakDerivOnInterval (u g : ℝ → ℝ) (a b : ℝ) : Prop :=
  LocallyIntegrableOn u (Set.Ioo a b) volume ∧
    LocallyIntegrableOn g (Set.Ioo a b) volume ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Set.Ioo a b →
          ∫ x, u x * deriv ψ x = -∫ x, g x * ψ x

/-- **局部可积 × 光滑紧支撑 ⟹ 可积**（一维）。 -/
theorem oneDim_integrable_mul_of_locallyIntegrableOn {u : ℝ → ℝ} {Ω : Set ℝ}
    (hLI : LocallyIntegrableOn u Ω volume) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Ω) :
    Integrable (fun x => u x * ψ x) := by
  have hK : IsCompact (tsupport ψ) := hc.isCompact
  have h1 : IntegrableOn u (tsupport ψ) volume := hLI.integrableOn_compact_subset hsub hK
  have h2 : IntegrableOn (fun x => u x * ψ x) (tsupport ψ) volume :=
    h1.mul_continuousOn hψ.continuousOn hK
  exact h2.integrable_of_forall_notMem_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- **局部可积 × 光滑（支撑含于区域）⟹ 全局局部可积**（一维）。

证明与 `ext_locallyIntegrable_mul_of_locallyIntegrableOn` 相同：在紧集 `K` 上，
乘积只在紧集 `K ∩ tsupport θ ⊆ Ω` 上可能非零。 -/
theorem oneDim_locallyIntegrable_mul_of_locallyIntegrableOn {w : ℝ → ℝ} {Ω : Set ℝ}
    (hLI : LocallyIntegrableOn w Ω volume) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθs : tsupport θ ⊆ Ω) :
    LocallyIntegrable (fun x => θ x * w x) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hK' : IsCompact (K ∩ tsupport θ) := hK.inter_right (isClosed_tsupport θ)
  have h1 : IntegrableOn w (K ∩ tsupport θ) volume :=
    hLI.integrableOn_compact_subset (fun x hx => hθs hx.2) hK'
  have h2' : IntegrableOn (fun x => w x * θ x) (K ∩ tsupport θ) volume :=
    h1.mul_continuousOn hθ.continuousOn hK'
  have h2 : IntegrableOn (fun x => θ x * w x) (K ∩ tsupport θ) volume := by
    simpa only [mul_comm] using h2'
  refine h2.of_forall_sdiff_eq_zero hK.measurableSet ?_
  intro x hx
  rw [Set.mem_sdiff] at hx
  have hx' : x ∉ tsupport θ := fun h => hx.2 ⟨hx.1, h⟩
  rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]

set_option maxHeartbeats 4000000 in
/-- **第 1 步：区间弱导数的截断升级**。

设 `θ ∈ C_c^∞(a,b)`（即 `θ` 光滑且 `tsupport θ ⊆ (a,b)`）。则 `w = θ·u` 在**全空间**
`ℝ` 上有弱导数 `θ·g + θ'·u`：对一切 `ψ ∈ C_c^∞(ℝ)`，

`∫ (θu) ψ' = -∫ (θg + θ'u) ψ`。

证明：由乘积求导 `(θψ)' = θ'ψ + θψ'`，

`∫ u (θψ)' = ∫ u θ' ψ + ∫ u θ ψ'`；

而 `tsupport (θψ) ⊆ tsupport θ ⊆ (a,b)`，故区间弱导数假设给出
`∫ u (θψ)' = -∫ g θ ψ`。移项并用 `(θg + θ'u)ψ = g(θψ) + u(θ'ψ)` 即得。 -/
theorem oneDim_cutoff_weak {u g : ℝ → ℝ} {a b : ℝ} (h : HasWeakDerivOnInterval u g a b)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ) (hθs : tsupport θ ⊆ Set.Ioo a b) :
    ∀ ψ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
      ∫ x, (θ x * u x) * deriv ψ x = -∫ x, (θ x * g x + deriv θ x * u x) * ψ x := by
  classical
  intro ψ hψ hψc
  have hθcont : Continuous θ := hθ.continuous
  have hdθcont : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  set φ : ℝ → ℝ := fun x => θ x * ψ x with hφdef
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := hθ.mul hψ
  have hφc : HasCompactSupport φ := hψc.mul_left (f := θ) (f' := ψ)
  have hφs : tsupport φ ⊆ Set.Ioo a b :=
    (tsupport_mul_subset_left (f := θ) (g := ψ)).trans hθs
  -- 区间弱导数假设作用在 `φ = θψ` 上
  have hkey : ∫ x, u x * deriv φ x = -∫ x, g x * φ x := h.2.2 φ hφ hφc hφs
  -- 乘积求导
  have hφderiv : ∀ x, deriv φ x = deriv θ x * ψ x + θ x * deriv ψ x := by
    intro x
    have h1 : HasDerivAt θ (deriv θ x) x := (hθ.differentiable (by simp) x).hasDerivAt
    have h2 : HasDerivAt ψ (deriv ψ x) x := (hψ.differentiable (by simp) x).hasDerivAt
    have hmul : HasDerivAt (fun y => θ y * ψ y) (deriv θ x * ψ x + θ x * deriv ψ x) x :=
      h1.mul h2
    rw [hφdef]
    exact hmul.deriv
  -- 三块可积性
  have hdψcont : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hIuθψ : Integrable (fun x => u x * (θ x * deriv ψ x)) := by
    have hcont : Continuous (fun x => θ x * deriv ψ x) := hθcont.mul hdψcont
    have hc : HasCompactSupport (fun x => θ x * deriv ψ x) :=
      (hψc.deriv).mul_left (f := θ) (f' := deriv ψ)
    have hs : tsupport (fun x => θ x * deriv ψ x) ⊆ Set.Ioo a b :=
      (tsupport_mul_subset_left (f := θ) (g := deriv ψ)).trans hθs
    exact oneDim_integrable_mul_of_locallyIntegrableOn h.1 hcont hc hs
  have hIudθψ : Integrable (fun x => u x * (deriv θ x * ψ x)) := by
    have hcont : Continuous (fun x => deriv θ x * ψ x) := hdθcont.mul hψ.continuous
    have hc : HasCompactSupport (fun x => deriv θ x * ψ x) :=
      hψc.mul_left (f := deriv θ) (f' := ψ)
    have hs : tsupport (fun x => deriv θ x * ψ x) ⊆ Set.Ioo a b :=
      (tsupport_mul_subset_left (f := deriv θ) (g := ψ)).trans
        (tsupport_deriv_subset.trans hθs)
    exact oneDim_integrable_mul_of_locallyIntegrableOn h.1 hcont hc hs
  have hIgθψ : Integrable (fun x => g x * (θ x * ψ x)) := by
    exact oneDim_integrable_mul_of_locallyIntegrableOn h.2.1 hφ.continuous hφc hφs
  -- 拆分 `∫ u (θψ)'`
  have hsplit : ∫ x, u x * deriv φ x
      = (∫ x, u x * (deriv θ x * ψ x)) + ∫ x, u x * (θ x * deriv ψ x) := by
    rw [show (fun x => u x * deriv φ x)
        = fun x => (u x * (deriv θ x * ψ x) + u x * (θ x * deriv ψ x)) from by
      funext x; rw [hφderiv x]; ring]
    exact integral_add hIudθψ hIuθψ
  -- 合并右端
  have hR : ∫ x, (θ x * g x + deriv θ x * u x) * ψ x
      = (∫ x, g x * (θ x * ψ x)) + ∫ x, u x * (deriv θ x * ψ x) := by
    rw [show (fun x => (θ x * g x + deriv θ x * u x) * ψ x)
        = fun x => (g x * (θ x * ψ x) + u x * (deriv θ x * ψ x)) from by
      funext x; ring]
    exact integral_add hIgθψ hIudθψ
  calc ∫ x, (θ x * u x) * deriv ψ x
      = ∫ x, u x * (θ x * deriv ψ x) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        ring
    _ = (∫ x, u x * deriv φ x) - ∫ x, u x * (deriv θ x * ψ x) := by
        rw [hsplit]; ring
    _ = (-∫ x, g x * φ x) - ∫ x, u x * (deriv θ x * ψ x) := by rw [hkey]
    _ = -∫ x, (θ x * g x + deriv θ x * u x) * ψ x := by rw [hR]; ring

/-! ## 3. 内区间上的截断存在性 -/

/-- **内区间截断**：若 `a < a' ≤ b' < b`，则存在 `θ : ℝ → ℝ` 使

* `θ` 光滑；
* `θ` 具紧支撑且 `tsupport θ ⊆ (a,b)`；
* `θ ≡ 1` 于 `[a',b']`。

证明：取 `ε = min (a'-a) (b-b') / 2 > 0`，用 mathlib 的
`exists_contDiff_support_eq_eq_one_iff` 构造在开集 `(a+ε, b-ε)` 上支撑恰好非零、
在闭集 `[a',b']` 上恒为 `1` 的光滑函数；其拓扑支撑为 `[a+ε, b-ε] ⊆ (a,b)`。 -/
theorem exists_oneDim_cutoff {a b a' b' : ℝ} (ha : a < a') (hb : b' < b) (hab : a' ≤ b') :
    ∃ θ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Set.Ioo a b ∧ ∀ x ∈ Set.Icc a' b', θ x = 1 := by
  classical
  set ε : ℝ := min (a' - a) (b - b') / 2 with hεdef
  have hεpos : 0 < ε := by
    have h1 : 0 < min (a' - a) (b - b') := lt_min (by linarith) (by linarith)
    rw [hεdef]; linarith
  have hεa : a + ε < a' := by
    have h1 : ε ≤ (a' - a) / 2 := by
      rw [hεdef]
      exact div_le_div_of_nonneg_right (min_le_left (a' - a) (b - b')) (by norm_num)
    linarith
  have hεb : b' < b - ε := by
    have h1 : ε ≤ (b - b') / 2 := by
      rw [hεdef]
      exact div_le_div_of_nonneg_right (min_le_right (a' - a) (b - b')) (by norm_num)
    linarith
  have hsub : Set.Icc a' b' ⊆ Set.Ioo (a + ε) (b - ε) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨θ, hθ, -, hsupp, hθ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) (s := Set.Ioo (a + ε) (b - ε))
      (t := Set.Icc a' b') isOpen_Ioo isClosed_Icc hsub
  have hne : a + ε ≠ b - ε := by linarith
  have htsupp : tsupport θ = Set.Icc (a + ε) (b - ε) := by
    simp only [tsupport, hsupp, closure_Ioo hne]
  refine ⟨θ, hθ, ?_, ?_, fun x hx => (hθ1 x).1 hx⟩
  · show IsCompact (tsupport θ)
    rw [htsupp]; exact isCompact_Icc
  · rw [htsupp]
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-! ## 4. AC 代表元与逐点 Hölder 估计 -/

set_option maxHeartbeats 4000000 in
/-- **AC 代表元上的逐点 Hölder 估计**。

设 `u` 在 `(a,b)` 上有弱导数 `g ∈ L^p(a,b)`、`1 ≤ p`。则对任意内区间
`a < a' ≤ b' < b`，存在 `F : ℝ → ℝ` 使

1. `F` 在每个 `[x,y]` 上绝对连续；
2. `F = u` 于 `(a',b')` 上几乎处处；
3. `F` 在 `(a',b')` 上**逐点**满足
   `|F x - F y| ≤ |x-y|^{1-1/p} ‖g‖_{L^p(a,b)}`。

证明：取截断 `θ ≡ 1` 于 `[a',b']`、`tsupport θ ⊆ (a,b)`。由 `oneDim_cutoff_weak`，
`θ·u` 在全空间有弱导数 `θ·g + θ'·u`；由 `nacl_one_dim_exists_ac` 得绝对连续代表元 `F`
与线段公式 `F y - F x = ∫_x^y (θg + θ'u)`。在 `(a',b')` 上 `θ ≡ 1`、`θ' ≡ 0`，
故被积函数就是 `g`，再用 `oneDim_abs_intervalIntegral_le`。 -/
theorem oneDim_exists_ac_rep_abs_sub_le {u g : ℝ → ℝ} {a b : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : HasWeakDerivOnInterval u g a b)
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    {a' b' : ℝ} (ha : a < a') (hb : b' < b) (hab : a' ≤ b') :
    ∃ F : ℝ → ℝ, (∀ x y : ℝ, AbsolutelyContinuousOnInterval F x y) ∧
      F =ᵐ[volume.restrict (Set.Ioo a' b')] u ∧
      ∀ x ∈ Set.Ioo a' b', ∀ y ∈ Set.Ioo a' b',
        |F x - F y| ≤ |x - y| ^ (1 - 1 / p.toReal) *
          (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal := by
  classical
  obtain ⟨θ, hθ, -, hθs, hθ1⟩ := exists_oneDim_cutoff ha hb hab
  have hθcont : Continuous θ := hθ.continuous
  have hdθcont : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  have hcut := oneDim_cutoff_weak h hθ hθs
  -- `θ·u` 与 `θ·g + θ'·u` 全局局部可积
  have hf : LocallyIntegrable (fun x => θ x * u x) volume :=
    oneDim_locallyIntegrable_mul_of_locallyIntegrableOn h.1 hθcont hθs
  have hg1 : LocallyIntegrable (fun x => θ x * g x) volume :=
    oneDim_locallyIntegrable_mul_of_locallyIntegrableOn h.2.1 hθcont hθs
  have hg2 : LocallyIntegrable (fun x => deriv θ x * u x) volume :=
    oneDim_locallyIntegrable_mul_of_locallyIntegrableOn h.1 hdθcont
      (tsupport_deriv_subset.trans hθs)
  obtain ⟨F, hFac, hFeq, -, hFint⟩ := nacl_one_dim_exists_ac hf (hg1.add hg2) hcut
  -- 在 `(a',b')` 上 `θ ≡ 1`、`θ' ≡ 0`
  have hγg : ∀ t ∈ Set.Ioo a' b', θ t * g t + deriv θ t * u t = g t := by
    intro t ht
    have ht1 : θ t = 1 := hθ1 t (Set.Ioo_subset_Icc_self ht)
    have hd0 : deriv θ t = 0 := by
      have hopen : Set.Ioo a' b' ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
      have heq : θ =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
        filter_upwards [hopen] with s hs
        exact hθ1 s (Set.Ioo_subset_Icc_self hs)
      rw [heq.deriv_eq]
      simp
    rw [ht1, hd0, one_mul, zero_mul, add_zero]
  refine ⟨F, hFac, ?_, ?_⟩
  · -- `F =ᵐ u` 于 `(a',b')`
    filter_upwards [ae_mono Measure.restrict_le_self hFeq,
      ae_restrict_mem isOpen_Ioo.measurableSet] with x hx hxJ
    rw [hx, hθ1 x (Set.Ioo_subset_Icc_self hxJ), one_mul]
  · intro x hx y hy
    have hxab : x ∈ Set.Ioo a b := ⟨lt_trans ha hx.1, lt_trans hx.2 hb⟩
    have hyab : y ∈ Set.Ioo a b := ⟨lt_trans ha hy.1, lt_trans hy.2 hb⟩
    -- `uIcc x y ⊆ (a',b')`
    have hIccsub : ∀ {c d : ℝ}, c ∈ Set.Ioo a' b' → d ∈ Set.Ioo a' b' →
        Set.uIcc c d ⊆ Set.Ioo a' b' := by
      intro c d hc hd
      rcases le_total c d with h | h
      · rw [Set.uIcc_of_le h]
        intro t ht
        exact ⟨by linarith [ht.1, hc.1], by linarith [ht.2, hd.2]⟩
      · rw [Set.uIcc_of_ge h]
        intro t ht
        exact ⟨by linarith [ht.1, hd.1], by linarith [ht.2, hc.2]⟩
    have hJsub : Set.uIcc x y ⊆ Set.Ioo a' b' := hIccsub hx hy
    have hint : ∀ c d : ℝ, c ∈ Set.Ioo a' b' → d ∈ Set.Ioo a' b' →
        ∫ t in c..d, (θ t * g t + deriv θ t * u t) = ∫ t in c..d, g t := by
      intro c d hc hd
      exact intervalIntegral.integral_congr fun t ht => hγg t (hIccsub hc hd ht)
    rcases le_or_gt x y with hxy | hxy
    · have h1 : F y - F x = ∫ t in x..y, (θ t * g t + deriv θ t * u t) := hFint x y
      have h2 : ∫ t in x..y, (θ t * g t + deriv θ t * u t) = ∫ t in x..y, g t :=
        hint x y hx hy
      have h3 : |∫ t in x..y, g t| ≤ (y - x) ^ (1 - 1 / p.toReal) *
          (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal :=
        oneDim_abs_intervalIntegral_le hp hg hxab hyab hxy
      have hxy' : |x - y| = y - x := by
        rw [abs_of_nonpos (by linarith)]; ring
      calc |F x - F y| = |F y - F x| := by rw [abs_sub_comm]
        _ = |∫ t in x..y, g t| := by rw [h1, h2]
        _ ≤ (y - x) ^ (1 - 1 / p.toReal) *
              (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal := h3
        _ = |x - y| ^ (1 - 1 / p.toReal) *
              (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal := by rw [hxy']
    · have h1 : F x - F y = ∫ t in y..x, (θ t * g t + deriv θ t * u t) := hFint y x
      have h2 : ∫ t in y..x, (θ t * g t + deriv θ t * u t) = ∫ t in y..x, g t :=
        hint y x hy hx
      have h3 : |∫ t in y..x, g t| ≤ (x - y) ^ (1 - 1 / p.toReal) *
          (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal :=
        oneDim_abs_intervalIntegral_le hp hg hyab hxab hxy.le
      have hxy' : |x - y| = x - y := by
        rw [abs_of_pos (by linarith)]
      calc |F x - F y| = |∫ t in y..x, g t| := by rw [h1, h2]
        _ ≤ (x - y) ^ (1 - 1 / p.toReal) *
              (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal := h3
        _ = |x - y| ^ (1 - 1 / p.toReal) *
              (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal := by rw [hxy']

set_option maxHeartbeats 4000000 in
/-- **坏集在内区间上零测**：把 `oneDim_exists_ac_rep_abs_sub_le` 的逐点估计翻译成
「坏集在乘积测度下为零测」。

对 `a < a'`、`b' < b`（不要求 `a' ≤ b'`；此时 `(a',b') = ∅`，结论平凡），
`{z : ℝ × ℝ | ¬ |u z.1 - u z.2| ≤ |z.1 - z.2|^{1-1/p} ‖g‖_{L^p(a,b)}} ∩ ((a',b') × (a',b'))`
关于 `volume.prod volume` 是零测集。 -/
theorem oneDim_bad_set_null_on_inner {u g : ℝ → ℝ} {a b : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : HasWeakDerivOnInterval u g a b)
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    {a' b' : ℝ} (ha : a < a') (hb : b' < b) :
    (volume.prod volume)
      ({z : ℝ × ℝ | ¬ (|u z.1 - u z.2| ≤ |z.1 - z.2| ^ (1 - 1 / p.toReal) *
        (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal)}
        ∩ (Set.Ioo a' b' ×ˢ Set.Ioo a' b')) = 0 := by
  classical
  rcases le_or_gt a' b' with hab | hlt
  · obtain ⟨F, -, hFu, hFbd⟩ := oneDim_exists_ac_rep_abs_sub_le hp h hg ha hb hab
    set J : Set ℝ := Set.Ioo a' b' with hJ
    set N : Set ℝ := {x | F x ≠ u x} ∩ J with hN
    have hNvol : volume N = 0 := by
      have h0 : volume.restrict J {x | F x ≠ u x} = 0 := MeasureTheory.ae_iff.1 hFu
      rwa [Measure.restrict_apply' isOpen_Ioo.measurableSet] at h0
    have heq : ∀ x, x ∉ N → x ∈ J → F x = u x := by
      intro x hxN hxJ
      by_contra hne
      exact hxN ⟨hne, hxJ⟩
    refine measure_mono_null (t := (N ×ˢ Set.univ) ∪ (Set.univ ×ˢ N)) ?_ ?_
    · rintro ⟨x, y⟩ ⟨hbad, hxJ, hyJ⟩
      by_contra hcon
      have hxN : x ∉ N := fun hNx =>
        hcon (Set.mem_union_left _ (Set.mk_mem_prod hNx (Set.mem_univ y)))
      have hyN : y ∉ N := fun hNy =>
        hcon (Set.mem_union_right _ (Set.mk_mem_prod (Set.mem_univ x) hNy))
      have h1 := hFbd x hxJ y hyJ
      rw [heq x hxN hxJ, heq y hyN hyJ] at h1
      exact hbad h1
    · rw [measure_union_null_iff]
      constructor
      · rw [Measure.prod_prod, hNvol, zero_mul]
      · rw [Measure.prod_prod, hNvol, mul_zero]
  · rw [Set.Ioo_eq_empty (not_lt.mpr hlt.le)]
    simp

/-- **内区间上的 `a.e.` 形式**：`oneDim_bad_set_null_on_inner` 的 `∀ᵐ` 版本。

不要求 `a' ≤ b'`；此时 `(a',b') = ∅`，乘积测度为零测。 -/
theorem oneDim_abs_sub_le_on_inner {u g : ℝ → ℝ} {a b : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : HasWeakDerivOnInterval u g a b)
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    {a' b' : ℝ} (ha : a < a') (hb : b' < b) :
    ∀ᵐ z ∂((volume.restrict (Set.Ioo a' b')).prod (volume.restrict (Set.Ioo a' b'))),
      |u z.1 - u z.2| ≤ |z.1 - z.2| ^ (1 - 1 / p.toReal) *
        (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal := by
  rw [MeasureTheory.ae_iff, Measure.prod_restrict,
    Measure.restrict_apply' (isOpen_Ioo.measurableSet.prod isOpen_Ioo.measurableSet)]
  exact oneDim_bad_set_null_on_inner hp h hg ha hb

/-! ## 5. 主定理 -/

set_option maxHeartbeats 4000000 in
/-- **`proposition:W1p空间函数基本性质` 之 (2)**
（子标签 `proposition:W1p空间函数基本性质-2`）。

设 `-∞ < a < b < +∞`，`u` 在 `(a,b)` 上有弱导数 `g ∈ L^p(a,b)`、`1 ≤ p ≤ ∞`。
则对几乎处处的 `x, y ∈ (a,b)`，

`|u(x) - u(y)| ≤ |x-y|^{1-1/p} ‖g‖_{L^p(a,b)}`。

（等价地：对 `(volume.restrict (a,b)).prod (volume.restrict (a,b))` 几乎处处的
`(x,y)` 成立。）

证明：取可数递增内区间 `J n = (a + 1/(n+1), b - 1/(n+1))`，其并集为 `(a,b)`。
在每个 `J n × J n` 上由 `oneDim_bad_set_null_on_inner` 得坏集零测；
坏集含于可数个零测集之并，故零测。 -/
theorem oneDim_abs_sub_le_of_memW1p {u g : ℝ → ℝ} {a b : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : HasWeakDerivOnInterval u g a b)
    (hg : MemLp g p (volume.restrict (Set.Ioo a b))) :
    ∀ᵐ z ∂((volume.restrict (Set.Ioo a b)).prod (volume.restrict (Set.Ioo a b))),
      |u z.1 - u z.2| ≤ |z.1 - z.2| ^ (1 - 1 / p.toReal) *
        (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal := by
  classical
  -- 每个内区间上坏集零测
  have hnull : ∀ n : ℕ, (volume.prod volume)
      ({z : ℝ × ℝ | ¬ (|u z.1 - u z.2| ≤ |z.1 - z.2| ^ (1 - 1 / p.toReal) *
        (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal)}
        ∩ (Set.Ioo (a + 1 / ((n : ℝ) + 1)) (b - 1 / ((n : ℝ) + 1)) ×ˢ
           Set.Ioo (a + 1 / ((n : ℝ) + 1)) (b - 1 / ((n : ℝ) + 1)))) = 0 := by
    intro n
    refine oneDim_bad_set_null_on_inner hp h hg (a' := a + 1 / ((n : ℝ) + 1))
      (b' := b - 1 / ((n : ℝ) + 1)) ?_ ?_
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  -- 内区间单调递增
  have hmono : Monotone (fun n : ℕ =>
      Set.Ioo (a + 1 / ((n : ℝ) + 1)) (b - 1 / ((n : ℝ) + 1))) := by
    intro p q hpq
    have hpq' : (p : ℝ) + 1 ≤ (q : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hpq 1
    have hle : 1 / ((q : ℝ) + 1) ≤ 1 / ((p : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hpq'
    exact Set.Ioo_subset_Ioo (by linarith) (by linarith)
  -- 内区间并集为 `(a,b)`
  have hcover : ∀ x ∈ Set.Ioo a b, ∃ n : ℕ,
      x ∈ Set.Ioo (a + 1 / ((n : ℝ) + 1)) (b - 1 / ((n : ℝ) + 1)) := by
    intro x hx
    have hpos : 0 < min (x - a) (b - x) :=
      lt_min (by linarith [hx.1]) (by linarith [hx.2])
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have h1 : 1 / ((n : ℝ) + 1) < x - a := lt_of_lt_of_le hn (min_le_left _ _)
    have h2 : 1 / ((n : ℝ) + 1) < b - x := lt_of_lt_of_le hn (min_le_right _ _)
    exact ⟨n, by linarith, by linarith⟩
  rw [MeasureTheory.ae_iff, Measure.prod_restrict,
    Measure.restrict_apply' (isOpen_Ioo.measurableSet.prod isOpen_Ioo.measurableSet)]
  refine measure_mono_null ?_ (measure_iUnion_null hnull)
  rintro ⟨x, y⟩ ⟨hbad, hxab, hyab⟩
  obtain ⟨m, hm⟩ := hcover x hxab
  obtain ⟨k, hk⟩ := hcover y hyab
  rcases le_total m k with hmk | hkm
  · exact Set.mem_iUnion.2 ⟨k, hbad, Set.mk_mem_prod (hmono hmk hm) hk⟩
  · exact Set.mem_iUnion.2 ⟨m, hbad, Set.mk_mem_prod hm (hmono hkm hk)⟩

end LeanProject.PDE
