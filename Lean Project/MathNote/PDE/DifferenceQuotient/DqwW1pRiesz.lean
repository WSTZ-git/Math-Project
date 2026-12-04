import MathNote.PDE.DifferenceQuotient.DqwTendsto

/-!
# 差商有界 ⟹ 弱导数：`L^{p'}` 泛函界（Evans 5.8.2 收尾的解析砖块）

本文件把差商界 `‖D_i^h u‖_{L^p} ≤ C` 提炼成「弱导数泛函在 `L^{p'}` 上有界」这一条，
即 Evans 5.8.2 定理 (ii) 证明中「让 `h → 0`」那一步所需的**全部**估计。

## 一、本文件的内容（零 `sorry`）

* `dqw_toReal_eLpNorm_eq`：`‖h‖_{L^s} = (∫ ‖h‖^s)^{1/s}`（`h ∈ L^s`）；
* `dqw_abs_integral_le_of_eLpNorm_le`：配对估计
  `‖f‖_{L^p(μ)} ≤ C ⟹ |∫ f g| ≤ C ‖g‖_{L^q(μ)}`（`p, q` 共轭，`C ≥ 0`）；
* `dqw_abs_integral_deriv_le`：**主砖块**。设 `U` 开、`u` 局部可积、`1 < r < ∞`，
  且对一切 `0 < |h| < 1` 有 `‖D_i^h u‖_{L^r(U ∩ (U - h eᵢ))} ≤ C`。则对一切
  `φ ∈ C_c^∞(U)`，
  `|∫ u ∂_i φ| ≤ C ‖φ‖_{L^{r'}(U)}`。

主砖块的证明：差商版分部积分 `∫ u D^h φ = -∫ D^{-h} u · φ`；`φ` 的支撑到 `∂U`
有正距离 `d`，故 `φ` 在 `S_h = U ∩ (U - h eᵢ)` 之外为零，右端可写成 `S_h` 上的积分，
用 Hölder 得 `≤ C ‖φ‖_{L^{r'}(S_h)} ≤ C ‖φ‖_{L^{r'}(U)}`；再令 `h → 0`（沿数列
`h_k = 1/(k+1)`），用 `tendsto_integral_mul_diffQuot`（同文件 `DifferenceQuotientW1p`
已证）与极限保序。

## 二、本文件**没有**做的事：路线评估（重要）

`memW1p_of_diffQuot_bounded` 的正确陈述要求存在 `g ∈ L^p(U)` 使
`∫ u ∂_i φ = -∫ g φ`。由上面的主砖块，该要求等价于

> **（Riesz 型表示）** `C_c^∞(U)` 上关于 `‖·‖_{L^{p'}}` 有界的线性泛函
> 必由某个 `g ∈ L^p(U)` 表示，且 `‖g‖_{L^p} ≤ C`。

这一步在 Mathlib v4.36 中**没有现成结论**，任何收尾都必须自己造。经评估，两条常规
路线的现状是：

1. **「磨光 + Fréchet–Kolmogorov」路线**（`DqwW1pMollify` / `fk_exists_subseq_tendsto`）
   **不能**独立收尾。磨光只能给出
   `u^ε → u` 于 `L^p` 的**强**收敛子列；要识别 `∂_i u` 需要的是
   `∂_i u^{ε_k}` 的**弱**极限，而 `{∂_i u^ε}` 的平移模是二阶差商，不满足 FK 判据的
   `htrans`。换言之：FK 给的是 Rellich 紧性（`W^{1,p} ↪ L^p_loc` 紧），
   而弱导数的识别要的是 `L^p` 弱紧性（自反性 / Riesz 表示），二者不能互相替代。
2. **ACL 逐线路线**（`DqwAC` / `NormalACL`）在一维已完整（`dqw_exists_ac_of_diffQuot_bounded`），
   但多维逐线需要**逐线**的 `sup_k ‖D^{h_k} u(x', ·)‖_{L^p} < ∞`；`hC` 经 Fubini 只给
   每个固定 `h` 的积分界，上确界不能与积分交换（缺 Hardy–Littlewood 极大函数）。

**可行的收尾方案（未在本文件实现）**：用 Hahn–Banach + `L²` 的 Fréchet–Riesz 造
Riesz 表示，再沿 `U ∩ B(0, m)` 穷举以恢复 `L^p(U)` 上的常数 `C`。所需零件均已就位：
`hmz_testFunction_dense_L2_class`（试验函数在 `L²` 中稠密）、`exists_extension_norm_eq`
（Hahn–Banach）、`InnerProductSpace.toDual`（Fréchet–Riesz）、
`hmz_ae_eq_zero_of_forall_testFunction_integral`（变分法基本引理，用于拼接）；
本文件的主砖块提供有界性 `|L φ| ≤ C ‖φ‖_{p'} ≤ C |V|^{1/p' - \frac{1}{2}} ‖φ‖_{L²(V)}`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- `eLpNorm` 实数值的积分表示：`‖h‖_{L^s} = (∫ ‖h‖^s)^{1/s}`（`h ∈ L^s`）。 -/
lemma dqw_toReal_eLpNorm_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : ℝ}
    (hs : 0 < s) {h : α → ℝ} (hh : MemLp h (ENNReal.ofReal s) μ) :
    (eLpNorm h (ENNReal.ofReal s) μ).toReal = (∫ x, ‖h x‖ ^ s ∂μ) ^ (1 / s) := by
  rw [hh.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal (by positivity), one_div]

/-- **配对估计**：若 `‖f‖_{L^p(μ)} ≤ C`，则 `|∫ f g| ≤ C ‖g‖_{L^q(μ)}`
（`p, q` 共轭，`1 < p < ∞`，`C ≥ 0`）。 -/
lemma dqw_abs_integral_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ} (hr : 1 < r) {C : ℝ} (hC0 : 0 ≤ C) {f g : α → ℝ}
    (hf : eLpNorm f (ENNReal.ofReal r) μ ≤ ENNReal.ofReal C)
    (hg : MemLp g (ENNReal.ofReal r.conjExponent) μ) :
    |∫ x, f x * g x ∂μ| ≤ C * (eLpNorm g (ENNReal.ofReal r.conjExponent) μ).toReal := by
  classical
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hq0 : 0 < r.conjExponent := by
    rw [Real.conjExponent]
    exact div_pos (by linarith) (by linarith)
  have hpq : r.HolderConjugate r.conjExponent := Real.HolderConjugate.conjExponent hr
  have hfmem : MemLp f (ENNReal.ofReal r) μ :=
    memLp_iff.mpr (lt_of_le_of_lt hf ENNReal.ofReal_lt_top)
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (E := ℝ) (p := r)
    (q := r.conjExponent) hpq hfmem hg
  have h1 : (∫ x, ‖f x‖ ^ r ∂μ) ^ (1 / r) ≤ C := by
    have h4 := dqw_toReal_eLpNorm_eq (μ := μ) hr0 hfmem
    have h2 : (eLpNorm f (ENNReal.ofReal r) μ).toReal ≤ C := by
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
      rwa [ENNReal.toReal_ofReal hC0] at h3
    linarith [h4 ▸ h2]
  have h2 : (∫ x, ‖g x‖ ^ r.conjExponent ∂μ) ^ (1 / r.conjExponent)
      = (eLpNorm g (ENNReal.ofReal r.conjExponent) μ).toReal :=
    (dqw_toReal_eLpNorm_eq (μ := μ) hq0 hg).symm
  calc |∫ x, f x * g x ∂μ| ≤ ∫ x, ‖f x * g x‖ ∂μ :=
        norm_integral_le_integral_norm (fun x => f x * g x)
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [norm_mul]
    _ ≤ (∫ x, ‖f x‖ ^ r ∂μ) ^ (1 / r)
          * (∫ x, ‖g x‖ ^ r.conjExponent ∂μ) ^ (1 / r.conjExponent) := hholder
    _ = (∫ x, ‖f x‖ ^ r ∂μ) ^ (1 / r)
          * (eLpNorm g (ENNReal.ofReal r.conjExponent) μ).toReal := by rw [h2]
    _ ≤ C * (eLpNorm g (ENNReal.ofReal r.conjExponent) μ).toReal :=
        mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg

/-- **差商界 ⟹ 弱导数泛函的 `L^{p'}` 界**。

设 `U` 开、`u` 局部可积、`1 < r < ∞`，且对一切 `0 < |h| < 1` 有
`‖D_i^h u‖_{L^r(U ∩ (U - h eᵢ))} ≤ C`。则对一切试验函数 `φ ∈ C_c^∞(U)`，

`|∫ u ∂_i φ| ≤ C ‖φ‖_{L^{r'}(U)}`。

证明：差商版分部积分 `∫ u D^h φ = -∫ D^{-h} u · φ`，右端在集合
`S_h = U ∩ (U - h eᵢ)` 上用 Hölder 控制（`φ` 在 `S_h` 外为 `0`，
因 `tsupport φ` 到 `∂U` 有正距离）；再令 `h → 0` 用控制收敛
（`tendsto_integral_mul_diffQuot`）与极限保序。 -/
theorem dqw_abs_integral_deriv_le {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {r : ℝ} (hr : 1 < r) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrable u volume)
    (i : Fin n) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ h : ℝ, h ≠ 0 → |h| < 1 →
      eLpNorm (diffQuot i h u) (ENNReal.ofReal r)
        (volume.restrict (U ∩ {x | translate i h x ∈ U})) ≤ ENNReal.ofReal C)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : TestFunction U φ) :
    |∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)|
      ≤ C * (eLpNorm φ (ENNReal.ofReal r.conjExponent) (volume.restrict U)).toReal := by
  classical
  set q : ℝ≥0∞ := ENNReal.ofReal r.conjExponent with hqdef
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hφmemU : MemLp φ q (volume.restrict U) :=
    (hφ.contDiff.continuous.memLp_of_hasCompactSupport hφ.hasCompactSupport).mono_measure
      Measure.restrict_le_self
  obtain ⟨d, hdpos, hdU⟩ := exists_dist_pos_of_isCompact_subset_open hUo
    hφ.hasCompactSupport.isCompact hφ.tsupport_subset
  have hbound : ∀ h : ℝ, h ≠ 0 → |h| < d → |h| < 1 →
      |∫ x, u x * diffQuot i h φ x|
        ≤ C * (eLpNorm φ q (volume.restrict U)).toReal := by
    intro h hh hhd hh1
    have hφuniv : TestFunction Set.univ φ :=
      ⟨hφ.contDiff, hφ.hasCompactSupport, Set.subset_univ _⟩
    have hIP := integral_diffQuot_mul (v := u) hu hu i hh φ hφuniv
    set S : Set (EuclideanSpace ℝ (Fin n)) := U ∩ {x | translate i (-h) x ∈ U} with hSdef
    have hSmeas : MeasurableSet S := by
      rw [hSdef]
      refine hUo.measurableSet.inter ?_
      exact hUo.measurableSet.preimage (f := fun x : EuclideanSpace ℝ (Fin n) => x + shiftVec i (-h))
        (by fun_prop)
    have hφzero : ∀ x, x ∉ S → φ x = 0 := by
      intro x hx
      by_contra hne
      have hxsup : x ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne)
      have hxU : x ∈ U := hφ.tsupport_subset hxsup
      have hxneg : translate i (-h) x ∈ U := by
        by_contra hcon
        have h1 := hdU x hxsup (translate i (-h) x) hcon
        rw [translate_dist] at h1
        rw [abs_neg] at h1
        linarith
      exact hx ⟨hxU, hxneg⟩
    have hint_eq : ∫ x, diffQuotBack i h u x * φ x
        = ∫ x, diffQuot i (-h) u x * φ x ∂(volume.restrict S) := by
      have hpt : (fun x => diffQuotBack i h u x * φ x)
          = S.indicator (fun x => diffQuot i (-h) u x * φ x) := by
        funext x
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx, diffQuotBack_eq_diffQuot_neg]
        · rw [Set.indicator_of_notMem hx, hφzero x hx, mul_zero]
      rw [hpt, integral_indicator hSmeas]
    have hfS : eLpNorm (diffQuot i (-h) u) (ENNReal.ofReal r) (volume.restrict S)
        ≤ ENNReal.ofReal C := by
      have h1 := hC (-h) (neg_ne_zero.mpr hh) (by rwa [abs_neg])
      simpa only [hSdef] using h1
    have hgS : MemLp φ q (volume.restrict S) :=
      hφmemU.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
    have hholder := dqw_abs_integral_le_of_eLpNorm_le (μ := volume.restrict S)
      (r := r) hr hC0 (f := diffQuot i (-h) u) (g := φ) hfS hgS
    have hmono : (eLpNorm φ q (volume.restrict S)).toReal
        ≤ (eLpNorm φ q (volume.restrict U)).toReal :=
      ENNReal.toReal_mono (ne_of_lt hφmemU)
        (eLpNorm_mono_measure φ (Measure.restrict_mono Set.inter_subset_left le_rfl))
    calc |∫ x, u x * diffQuot i h φ x|
        = |∫ x, diffQuotBack i h u x * φ x| := by rw [hIP, abs_neg]
      _ = |∫ x, diffQuot i (-h) u x * φ x ∂(volume.restrict S)| := by rw [hint_eq]
      _ ≤ C * (eLpNorm φ q (volume.restrict S)).toReal := hholder
      _ ≤ C * (eLpNorm φ q (volume.restrict U)).toReal :=
          mul_le_mul_of_nonneg_left hmono hC0
  have hseq : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop
      (nhdsWithin (0 : ℝ) {h : ℝ | h ≠ 0} ⊓ Filter.principal {h : ℝ | |h| < 1}) := by
    rw [nhdsWithin, Filter.tendsto_inf, Filter.tendsto_inf]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · rw [Filter.tendsto_principal]
      filter_upwards with k
      positivity
    · rw [Filter.tendsto_principal]
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
  have hlim := tendsto_integral_mul_diffQuot hu hφ.contDiff hφ.hasCompactSupport i
  have hseqlim : Tendsto (fun k : ℕ => |∫ x, u x * diffQuot i (1 / ((k : ℝ) + 1)) φ x|)
      atTop (nhds |∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)|) := by
    have h1 : Tendsto (fun k : ℕ => |∫ x, u x * diffQuot i (1 / ((k : ℝ) + 1)) φ x|)
        atTop (nhds |∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)|) := by
      have := hlim.norm.comp hseq
      simpa only [Real.norm_eq_abs, Function.comp_def] using this
    exact h1
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hdpos one_pos)
  refine le_of_tendsto_of_tendsto hseqlim tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hkle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlt : |1 / ((k : ℝ) + 1)| < min d 1 := by
    rw [abs_of_pos hpos]
    exact lt_of_le_of_lt hkle hN
  exact hbound _ (ne_of_gt hpos) (lt_of_lt_of_le hlt (min_le_left _ _))
    (lt_of_lt_of_le hlt (min_le_right _ _))

end LeanProject.PDE
