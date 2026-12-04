import MathNote.PDE.Fourier.FourierHkReverse

/-!
# ③ 反方向主链：`‖u‖_{H^k} ≤ 2^{(k+2)/2} ∑_{|α|≤k} ‖D^αu‖_{L²}`

对应 LaTeX `eq:ch05-整数阶-范数等价` 的反方向。本文件把
`FourierHkReverse.lean` 的砖块（`lp_norm_sq_eq_lintegral`、`sum_listsUpTo_hkQuotSymbol_sq_ge`、
`lintegral_finset_sum`）与 `FourierHkNorm.lean` 中抽取出的有界乘子认同
（`smulLeftCLM_fourierSymbol_eq_toTemperedDistribution_lpSMul`、
`fourier_fsCplx_eq_lpSMul_fourier_hsBesselLp`）拼成完整链条。

## 主链（`V := 𝓕S`，`S := hsBesselLp hu k h`，`b_is := hkQuotSymbol k is` 的 `L²` 类）

1. **(a)** 逐点恒等 `‖z‖ₑ^(2:ℝ) = ofReal (‖z‖²)`，以及其积分形式
   `∫⁻ ‖⇑W‖ₑ^(2:ℝ) = ofReal (‖W‖²)`；
2. **(b)** 砖 3b 的 `ℝ≥0∞` 形式：`ofReal (1/2^{k+2}) ≤ ∑_{is} ‖b_is ξ‖ₑ^(2:ℝ)`（逐点）；
3. **(c)** `lintegral_mono` 逐点放大 + `lintegral_finset_sum` 交换 `∫⁻` 与有限和；
4. **(d)** 逐 `is`：`∫⁻ ‖⇑b_is‖ₑ²‖⇑V‖ₑ² = ∫⁻ ‖⇑(b_is • V)‖ₑ²`（`Lp.coeFn_lpSMul`）；
5. **(e)** 逐 `is`：`‖b_is • V‖ = ‖fsCplx g_is‖`（`fourier_fsCplx_eq_lpSMul_fourier_hsBesselLp`
   + Plancherel `Lp.norm_fourier_eq`）；
6. **(f)** `ENNReal.toReal_mono` 落回实值，再开方得最终陈述。

最终得到 `‖u‖_{H^k} ≤ 2^{(k+2)/2} ∑_{|α|≤k} ‖D^αu‖_{L²}`（实值，常数取整幂形式）。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-- 指标类型：`|is| ≤ k` 的方向列表（`Finset.attach` 的元素类型）。 -/
abbrev WkpIdx (n : ℕ) (k : ℕ) : Type := {is : MultiIndex n // is ∈ listsUpTo (n := n) k}

/-! ### (a) `‖z‖ₑ^(2:ℝ) = ofReal (‖z‖²)` -/

/-- **(a)**：`‖z‖ₑ^(2:ℝ) = ENNReal.ofReal (‖z‖²)`。 -/
theorem eNorm_rpow_two_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E] (z : E) :
    ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
  have hz : (‖z‖ₑ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := by
    rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)]
    rfl
  calc ‖z‖ₑ ^ (2 : ℝ) = ‖z‖ₑ ^ 2 := by simp
    _ = (ENNReal.ofReal ‖z‖) ^ 2 := by rw [hz]
    _ = ENNReal.ofReal (‖z‖ ^ 2) := (ENNReal.ofReal_pow (norm_nonneg z) 2).symm

/-- `‖z * w‖ₑ^(2:ℝ) = ‖z‖ₑ^(2:ℝ) * ‖w‖ₑ^(2:ℝ)`（`eNorm` 乘性 + 指数拆开）。 -/
theorem eNorm_mul_rpow_two (z w : ℂ) :
    ‖z * w‖ₑ ^ (2 : ℝ) = ‖z‖ₑ ^ (2 : ℝ) * ‖w‖ₑ ^ (2 : ℝ) := by
  have h2 : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 := fun x => by simp
  rw [h2, eNorm_mul, mul_pow, h2, h2]

/-- **(a′)**：`∫⁻ ‖⇑W‖ₑ^(2:ℝ) = ENNReal.ofReal (‖W‖²)`。 -/
theorem lintegral_eNorm_rpow_two_eq_ofReal_norm_sq
    (W : Lp ℂ 2 (volume : Measure (fourierEuc n))) :
    ∫⁻ ξ, ‖(⇑W) ξ‖ₑ ^ (2 : ℝ) ∂volume = ENNReal.ofReal (‖W‖ ^ 2) := by
  set L := ∫⁻ ξ, ‖(⇑W) ξ‖ₑ ^ (2 : ℝ) ∂volume with hL
  have hmain : ‖W‖ ^ 2 = L.toReal := by
    simpa [hL] using lp_norm_sq_eq_lintegral W
  have hae : AEStronglyMeasurable (⇑W) (volume : Measure (fourierEuc n)) :=
    (Lp.memLp W).aestronglyMeasurable
  have h1 : eLpNorm (⇑W) 2 (volume : Measure (fourierEuc n)) = L ^ (1 / 2 : ℝ) := by
    simpa [one_div, hL] using eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := (⇑W)) (p := 2)
      (μ := volume) (by norm_num) (by norm_num) hae
  have hLtop : L ≠ ⊤ := by
    intro htop
    have htop' : eLpNorm (⇑W) 2 (volume : Measure (fourierEuc n)) = ⊤ := by
      rw [h1, htop]
      exact ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    exact ((Lp.memLp W).eLpNorm_lt_top).ne htop'
  rw [hmain, ENNReal.ofReal_toReal hLtop]

/-! ### (b) 逐点下界的 `ℝ≥0∞` 形式 -/

/-- **(b)**：`ENNReal.ofReal (1/2^{k+2}) ≤ ∑_{is ∈ listsUpTo k} ‖hkQuotSymbol k is ξ‖ₑ^(2:ℝ)`。 -/
theorem ofReal_inv_two_pow_le_sum_eNorm_sq {k : ℕ} (ξ : fourierEuc n) :
    ENNReal.ofReal (1 / (2 : ℝ) ^ (k + 2)) ≤
      ∑ is ∈ (listsUpTo (n := n) k).attach, ‖hkQuotSymbol k is.1 ξ‖ₑ ^ (2 : ℝ) := by
  have hge := sum_listsUpTo_hkQuotSymbol_sq_ge (n := n) k ξ
  rw [← Finset.sum_attach (s := listsUpTo (n := n) k)
    (f := fun is : MultiIndex n => ‖hkQuotSymbol k is ξ‖ ^ 2)] at hge
  calc ENNReal.ofReal (1 / (2 : ℝ) ^ (k + 2))
      ≤ ENNReal.ofReal (∑ is ∈ (listsUpTo (n := n) k).attach,
          ‖hkQuotSymbol k is.1 ξ‖ ^ 2) := ENNReal.ofReal_le_ofReal hge
    _ = ∑ is ∈ (listsUpTo (n := n) k).attach,
          ENNReal.ofReal (‖hkQuotSymbol k is.1 ξ‖ ^ 2) :=
        ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)
    _ = ∑ is ∈ (listsUpTo (n := n) k).attach, ‖hkQuotSymbol k is.1 ξ‖ₑ ^ (2 : ℝ) := by
        refine Finset.sum_congr rfl fun is _ => ?_
        exact (eNorm_rpow_two_eq_ofReal_norm_sq (hkQuotSymbol k is.1 ξ)).symm

/-! ### 弱导数代表的 `L²` 元素与有界乘子的 `L²` 类 -/

/-- `W^{k,2}` 中沿 `is`（`|is| ≤ k`）的弱导数代表，取 `wkpENorm` 所用的同一个
`Classical.choose` 代表。 -/
noncomputable def wkpDeriv (k : ℕ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn 2 k Set.univ u) (is : WkpIdx n k) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  Classical.choose (h is.1 (mem_listsUpTo.mp is.2))

/-- `wkpDeriv` 是弱导数且属于 `L²`。 -/
theorem wkpDeriv_spec {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn 2 k Set.univ u) (is : WkpIdx n k) :
    HasWeakDerivMulti u is.1 (wkpDeriv k h is) ∧ MemLp (wkpDeriv k h is) 2 volume := by
  have hh := Classical.choose_spec (h is.1 (mem_listsUpTo.mp is.2))
  refine ⟨hh.1, ?_⟩
  show MemLp (Classical.choose (h is.1 (mem_listsUpTo.mp is.2))) 2 volume
  simpa using hh.2

/-- `D^{is}u` 作为复值 `L²` 元素。 -/
noncomputable def wkpDerivLp {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn 2 k Set.univ u) (is : WkpIdx n k) :
    Lp ℂ 2 (volume : Measure (fourierEuc n)) :=
  fsCplx (wkpDeriv_spec h is).2

/-- 有界乘子 `hkQuotSymbol k is` 对应的 `L²`（实际是 `L^∞`）类。 -/
noncomputable def hkQuotLp (k : ℕ) (is : WkpIdx n k) :
    Lp ℂ ⊤ (volume : Measure (fourierEuc n)) :=
  MemLp.toLp (hkQuotSymbol k is.1) (hkQuotSymbol_memLp (mem_listsUpTo.mp is.2))

/-- `hkQuotLp` 的底层函数就是 `hkQuotSymbol`。 -/
theorem coeFn_hkQuotLp (k : ℕ) (is : WkpIdx n k) :
    ⇑(hkQuotLp (n := n) k is) =ᵐ[volume] hkQuotSymbol k is.1 :=
  MemLp.coeFn_toLp _

/-- **(d)**：`∫⁻ ‖⇑b_is‖ₑ²‖⇑V‖ₑ² = ∫⁻ ‖⇑(b_is • V)‖ₑ²`。

用 `Lp.coeFn_lpSMul` （`L²` 上有界乘子的底层函数公式）与 `eNorm` 的乘性。 -/
theorem lintegral_mul_eNorm_sq_eq (k : ℕ) (is : WkpIdx n k)
    (V : Lp ℂ 2 (volume : Measure (fourierEuc n))) :
    ∫⁻ ξ, ‖(⇑(hkQuotLp (n := n) k is)) ξ‖ₑ ^ (2 : ℝ) * ‖(⇑V) ξ‖ₑ ^ (2 : ℝ) ∂volume
      = ∫⁻ ξ, ‖(⇑(hkQuotLp (n := n) k is • V :
            Lp ℂ 2 (volume : Measure (fourierEuc n)))) ξ‖ₑ ^ (2 : ℝ) ∂volume := by
  have hsm : (hkQuotLp (n := n) k is • V : Lp ℂ 2 (volume : Measure (fourierEuc n)))
      =ᵐ[volume] ⇑(hkQuotLp (n := n) k is) • ⇑V :=
    Lp.coeFn_lpSMul (hkQuotLp (n := n) k is) (g := V)
  refine lintegral_congr_ae ?_
  filter_upwards [hsm] with ξ hξ
  rw [hξ]
  exact (eNorm_mul_rpow_two _ _).symm

/-- **(e)**：`‖b_is • 𝓕S‖ = ‖D^{is}u‖_{L²}`。 -/
theorem norm_hkQuotLp_smul_fourier_eq {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (h : MemWkpOn 2 k Set.univ u) (is : WkpIdx n k) :
    ‖hkQuotLp (n := n) k is •
        (𝓕 (hsBesselLp hu k h) : Lp ℂ 2 (volume : Measure (fourierEuc n)))‖
      = ‖wkpDerivLp h is‖ := by
  have hspec := wkpDeriv_spec h is
  have hF := fourier_fsCplx_eq_lpSMul_fourier_hsBesselLp (n := n) hu h
    (mem_listsUpTo.mp is.2) hspec.2 hspec.1
  have h1 : (𝓕 (fsCplx hspec.2) : Lp ℂ 2 (volume : Measure (fourierEuc n))) =
      hkQuotLp (n := n) k is •
        (𝓕 (hsBesselLp hu k h) : Lp ℂ 2 (volume : Measure (fourierEuc n))) :=
    hF
  calc ‖hkQuotLp (n := n) k is •
        (𝓕 (hsBesselLp hu k h) : Lp ℂ 2 (volume : Measure (fourierEuc n)))‖
      = ‖(𝓕 (fsCplx hspec.2) : Lp ℂ 2 (volume : Measure (fourierEuc n)))‖ := by rw [h1]
    _ = ‖fsCplx hspec.2‖ := Lp.norm_fourier_eq _
    _ = ‖wkpDerivLp h is‖ := rfl

/-! ### (c)(d)(e)(f) 主链 -/

/-- **反方向（平方形式）**：
`‖u‖_{H^k}² ≤ 2^{k+2} ∑_{|α|≤k} ‖D^αu‖²_{L²}`。 -/
theorem norm_hsBesselLp_sq_le_sum_sq {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (h : MemWkpOn 2 k Set.univ u) :
    ‖hsBesselLp hu k h‖ ^ 2 ≤ (2 : ℝ) ^ (k + 2) *
      ∑ is ∈ (listsUpTo (n := n) k).attach, ‖wkpDerivLp h is‖ ^ 2 := by
  classical
  set S : Lp ℂ 2 (volume : Measure (fourierEuc n)) := hsBesselLp hu k h with hS
  set V : Lp ℂ 2 (volume : Measure (fourierEuc n)) := 𝓕 S with hV
  have hFmeas : ∀ is : WkpIdx n k,
      Measurable (fun ξ : fourierEuc n => ‖hkQuotSymbol k is.1 ξ‖ₑ ^ (2 : ℝ)) :=
    fun is => Measurable.pow ((continuous_hkQuotSymbol k is.1).measurable.eNorm)
      measurable_const
  have hVmeas : AEMeasurable (fun ξ : fourierEuc n => ‖(⇑V) ξ‖ₑ ^ (2 : ℝ)) volume :=
    AEMeasurable.pow (Lp.aestronglyMeasurable V).eNorm aemeasurable_const
  -- (c) + (d) + (e)：`ℝ≥0∞` 层面的主链
  have hstep : ∫⁻ ξ, ENNReal.ofReal (1 / (2 : ℝ) ^ (k + 2)) * ‖(⇑V) ξ‖ₑ ^ (2 : ℝ) ∂volume
      ≤ ∑ is ∈ (listsUpTo (n := n) k).attach,
          ENNReal.ofReal (‖wkpDerivLp h is‖ ^ 2) := by
    calc ∫⁻ ξ, ENNReal.ofReal (1 / (2 : ℝ) ^ (k + 2)) * ‖(⇑V) ξ‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ ξ, (∑ is ∈ (listsUpTo (n := n) k).attach,
              ‖hkQuotSymbol k is.1 ξ‖ₑ ^ (2 : ℝ)) * ‖(⇑V) ξ‖ₑ ^ (2 : ℝ) ∂volume :=
          lintegral_mono fun ξ =>
            mul_le_mul_of_nonneg_right (ofReal_inv_two_pow_le_sum_eNorm_sq ξ) (by positivity)
      _ = ∑ is ∈ (listsUpTo (n := n) k).attach,
            ∫⁻ ξ, ‖hkQuotSymbol k is.1 ξ‖ₑ ^ (2 : ℝ) * ‖(⇑V) ξ‖ₑ ^ (2 : ℝ) ∂volume := by
          rw [show (fun ξ : fourierEuc n =>
                (∑ is ∈ (listsUpTo (n := n) k).attach,
                  ‖hkQuotSymbol k is.1 ξ‖ₑ ^ (2 : ℝ)) * ‖(⇑V) ξ‖ₑ ^ (2 : ℝ))
              = (fun ξ => ∑ is ∈ (listsUpTo (n := n) k).attach,
                  ‖hkQuotSymbol k is.1 ξ‖ₑ ^ (2 : ℝ) * ‖(⇑V) ξ‖ₑ ^ (2 : ℝ)) from by
                funext ξ
                rw [Finset.sum_mul]]
          exact lintegral_finset_sum _ _ fun is => (hFmeas is).aemeasurable.mul hVmeas
      _ = ∑ is ∈ (listsUpTo (n := n) k).attach,
            ∫⁻ ξ, ‖(⇑(hkQuotLp (n := n) k is)) ξ‖ₑ ^ (2 : ℝ) *
              ‖(⇑V) ξ‖ₑ ^ (2 : ℝ) ∂volume := by
          refine Finset.sum_congr rfl fun is _ => lintegral_congr_ae ?_
          filter_upwards [coeFn_hkQuotLp (n := n) k is] with ξ hξ
          rw [hξ]
      _ = ∑ is ∈ (listsUpTo (n := n) k).attach,
            ∫⁻ ξ, ‖(⇑(hkQuotLp (n := n) k is • V)) ξ‖ₑ ^ (2 : ℝ) ∂volume := by
          refine Finset.sum_congr rfl fun is _ => lintegral_mul_eNorm_sq_eq k is V
      _ = ∑ is ∈ (listsUpTo (n := n) k).attach,
            ENNReal.ofReal (‖hkQuotLp (n := n) k is • V‖ ^ 2) := by
          refine Finset.sum_congr rfl fun is _ => ?_
          exact lintegral_eNorm_rpow_two_eq_ofReal_norm_sq _
      _ = ∑ is ∈ (listsUpTo (n := n) k).attach,
            ENNReal.ofReal (‖wkpDerivLp h is‖ ^ 2) := by
          refine Finset.sum_congr rfl fun is _ => ?_
          have hnv : ‖hkQuotLp (n := n) k is • V‖ = ‖wkpDerivLp h is‖ := by
            simpa [hV, hS] using norm_hkQuotLp_smul_fourier_eq (n := n) hu h is
          rw [hnv]
  -- 换算两端
  have hL : ∫⁻ ξ, ENNReal.ofReal (1 / (2 : ℝ) ^ (k + 2)) * ‖(⇑V) ξ‖ₑ ^ (2 : ℝ) ∂volume
      = ENNReal.ofReal (1 / (2 : ℝ) ^ (k + 2)) * ENNReal.ofReal (‖V‖ ^ 2) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_eNorm_rpow_two_eq_ofReal_norm_sq V]
  have hstep' : ENNReal.ofReal (1 / (2 : ℝ) ^ (k + 2)) * ENNReal.ofReal (‖V‖ ^ 2)
      ≤ ∑ is ∈ (listsUpTo (n := n) k).attach,
          ENNReal.ofReal (‖wkpDerivLp h is‖ ^ 2) := by
    rw [← hL]
    exact hstep
  have hRlt : (∑ is ∈ (listsUpTo (n := n) k).attach,
      ENNReal.ofReal (‖wkpDerivLp h is‖ ^ 2)) < ⊤ := by
    rw [ENNReal.sum_lt_top]
    intro is _
    exact ENNReal.ofReal_lt_top
  have hR : (∑ is ∈ (listsUpTo (n := n) k).attach,
      ENNReal.ofReal (‖wkpDerivLp h is‖ ^ 2)).toReal
      = ∑ is ∈ (listsUpTo (n := n) k).attach, ‖wkpDerivLp h is‖ ^ 2 := by
    rw [ENNReal.toReal_sum (fun is _ => ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun is _ => ENNReal.toReal_ofReal (sq_nonneg _)
  -- (f) 落回实值
  have hreal : (1 / (2 : ℝ) ^ (k + 2)) * ‖V‖ ^ 2
      ≤ ∑ is ∈ (listsUpTo (n := n) k).attach, ‖wkpDerivLp h is‖ ^ 2 := by
    have h := ENNReal.toReal_mono hRlt.ne hstep'
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (sq_nonneg ‖V‖), hR] at h
    exact h
  have hVn : ‖V‖ = ‖hsBesselLp hu k h‖ := by
    rw [hV, Lp.norm_fourier_eq, hS]
  have h2 : ‖V‖ ^ 2 ≤ (2 : ℝ) ^ (k + 2) *
      ∑ is ∈ (listsUpTo (n := n) k).attach, ‖wkpDerivLp h is‖ ^ 2 := by
    calc ‖V‖ ^ 2 = (2 : ℝ) ^ (k + 2) *
          ((1 / (2 : ℝ) ^ (k + 2)) * ‖V‖ ^ 2) := by
          have h2k : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
          field_simp
      _ ≤ (2 : ℝ) ^ (k + 2) *
          ∑ is ∈ (listsUpTo (n := n) k).attach, ‖wkpDerivLp h is‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
  rw [hVn] at h2
  exact h2

/-- **反方向主定理**：
`‖u‖_{H^k} ≤ 2^{(k+2)/2} ∑_{|α|≤k} ‖D^αu‖_{L²}`。

**`TODO(statement aligned)`**：LaTeX 侧已改用**统一常数**
`C_{n,k}=\max\{N_{n,k},2(1+k!)\}`（Lean：`FourierHkQuant.polyConstUnif`，
统一版见 `FourierHkQuant.polyEquiv_unif`）。本条的 `2^{(k+2)/2}` 是一个**与 `n` 无关**的
粗常数，来自 `ofReal_inv_two_pow_le_sum_eNorm_sq`（权层面的 `1/2^{k+2}`）与
`norm_hsBesselLp_sq_le_sum_sq` 的开方；此外本条的求和指标是**方向列表**
`listsUpTo n k`（`wkpENorm` 的分组），而 `polyConstUnif` 的 `N_{n,k}` 数的是
**多重指标盒** `multiIndexBox n k` 的元素，两个指标集不同，不能直接把 `C_{n,k}` 套进来。
两者只差常数、不影响结论。本条陈述保持不变。 -/
theorem norm_hsBesselLp_le_sum_iterDeriv {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (h : MemWkpOn 2 k Set.univ u) :
    ‖hsBesselLp hu k h‖ ≤ (2 : ℝ) ^ ((k : ℝ) / 2 + 1) *
      ∑ is ∈ (listsUpTo (n := n) k).attach, ‖wkpDerivLp h is‖ := by
  have hs := norm_hsBesselLp_sq_le_sum_sq (n := n) hu h
  set X : ℝ := ∑ is ∈ (listsUpTo (n := n) k).attach, ‖wkpDerivLp h is‖ with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq : ∑ is ∈ (listsUpTo (n := n) k).attach, ‖wkpDerivLp h is‖ ^ 2 ≤ X ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
  have h2 : ‖hsBesselLp hu k h‖ ^ 2 ≤ (2 : ℝ) ^ (k + 2) * X ^ 2 := by
    calc ‖hsBesselLp hu k h‖ ^ 2
        ≤ (2 : ℝ) ^ (k + 2) *
            ∑ is ∈ (listsUpTo (n := n) k).attach, ‖wkpDerivLp h is‖ ^ 2 := hs
      _ ≤ (2 : ℝ) ^ (k + 2) * X ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  have h3 : ‖hsBesselLp hu k h‖ ≤ Real.sqrt ((2 : ℝ) ^ (k + 2)) * X := by
    have h := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hX0] at h
  have h4 : Real.sqrt ((2 : ℝ) ^ (k + 2)) = (2 : ℝ) ^ ((k : ℝ) / 2 + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) (k + 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [h4] at h3
  exact h3

end

end LeanProject.PDE
