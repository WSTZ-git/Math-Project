import MathNote.PDE.Fourier.FourierEvansHk

/-!
# Evans 归一化下 `H^k` 刻画的 `L²` 版（LaTeX 定理 5.28，常数恰为 `√C_{n,k}`）

`FourierEvansHk.lean` 的 `norm_hkEvans_equiv` 只对 **Schwartz 函数** `f : 𝓢(ℝⁿ, ℂ)` 证明了

`(1/√C_{n,k})·‖f‖_{H^k} ≤ ‖(1+|y|^k)·𝓕ₑf‖_{L²} ≤ √C_{n,k}·‖f‖_{H^k}`，

其中 `C_{n,k} = polyConstUnif n k`。本文件把它推广到**一般** `u ∈ L²(ℝⁿ)`（`u ∈ H^k`），
即 LaTeX `theorem:Fourier刻画Hk`（定理 5.28）的对象 `u ∈ L²(ℂ)`。

## 编码约定（沿用本库既有形式）

* `u ∈ L²` 用 `U : Lp ℂ 2 (volume : Measure (fourierEuc n))` 表示（缩写 `HkL2 n`）；
* `u ∈ H^k` 用本库的谓词 `memHs (k:ℝ) (U : 𝓢'(fourierEuc n, ℂ))`
  （`= TemperedDistribution.MemSobolev (k:ℝ) 2 U`，Bessel 位势定义，
  等价于「`|α| ≤ k` 的弱导数都在 `L²` 中」，见 `FourierHs.lean` 的
  `memWkpOn_iff_memHs` 与 `FourierSobolev.lean` 的 `fourierCharacterizationHk`）；
* `D^αu` 用 `Lp` 元素 `boxDerivLp k U hU α`（`= lpIterDeriv k U hU (degVecList α) _`）表示，
  其特征性质是 `fsIterDeriv (U : 𝓢') (degVecList α) = ↑(boxDerivLp k U hU α)`
  （分布导数由该 `L²` 函数代表）；
* `‖u‖²_{H^k} = ∑_{|α|≤k} ‖D^αu‖²_{L²}` 即 `evansHkNormSqL2 k U hU`。

## 主要结果

* **第 1 步（本文件核心新件）** `fourierEvansLp_lpIterDeriv`：`L²` 层面的 Evans 求导法则
  `𝓕ₑ(D^αu)(y) = (∏_{j∈α} i y_j)·𝓕ₑu(y)`（几乎处处），`|α| ≤ k`，`u ∈ H^k`。
  证明走分布论证：`fourier_fsIterDeriv` 给出 mathlib 归一化下的
  `𝓕(∂^αU) = sym(α)·𝓕U`；把**无界**符号 `sym(α)` 写成 `w_k · (sym(α)/w_k)`（后者有界），
  从而化为有界乘子的 `L²` 认同（`Lp.toTemperedDistribution_smul_eq`），
  再取 `Lp` 到 `𝓢'` 的单射性去掉 `↑`。
  最后把 mathlib 归一化的 `sym(α)(ξ)` 在 `ξ = (2π)⁻¹y` 处化为 `(∏ i y_j)`。
* **第 2 步** `lintegral_polySum_mul_eNorm_sq_fourierEvansLp`：
  `∫ (∑_{|α|≤k}|y^α|²)·‖𝓕ₑu‖² = ∑_{|α|≤k}‖D^αu‖²_{L²}`。
* **第 3 步（主定理）** `norm_hkEvans_equiv_l2`：对 `u ∈ L²`、`u ∈ H^k`，
  `(1/√C_{n,k})·‖u‖_{H^k} ≤ ‖(1+|y|^k)·𝓕ₑu‖_{L²} ≤ √C_{n,k}·‖u‖_{H^k}`，
  **常数恰为 `polyConstUnif n k` 的平方根**，与 Schwartz 版 `norm_hkEvans_equiv` 完全一致。

因为采用 Evans 归一化 `𝓕ₑ(∂^{is}f)(y) = (∏_{j∈is} i y_j)·𝓕ₑf(y)`，乘子不含 `2π`，
故 `∑_{|α|≤k}|y^α|²` 恰是 `polySum k y`，常数中不出现 `max{2^k,(2π)^{2k}}` 之类的归一化因子
（对比 mathlib 归一化下的 `FourierHkBoxNorm.hkBoxConst`）。
-/

set_option maxHeartbeats 4000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-- 局部缩写：`volume` 上的 `L²(ℂ)` 空间。 -/
abbrev HkL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (fourierEuc n))

/-! ### 1. `evansCharProd` 的连续性与伸缩关系 -/

/-- `evansCharProd D` 是多项式，故连续。 -/
theorem continuous_evansCharProd (D : MultiIndex n) : Continuous (evansCharProd D) := by
  induction D with
  | nil =>
      have h : evansCharProd (n := n) [] = fun _ : fourierEuc n => (1 : ℂ) := rfl
      rw [h]; exact continuous_const
  | cons i is ih =>
      have h : evansCharProd (n := n) (i :: is) =
          fun y : fourierEuc n =>
            (Complex.I * (inner ℝ y (EuclideanSpace.single i (1 : ℝ)) : ℂ)) *
              evansCharProd is y := by
        funext y
        rw [evansCharProd_cons]
        congr 1
        rw [EuclideanSpace.inner_single_right]
        simp
      rw [h]
      exact (by fun_prop : Continuous (fun y : fourierEuc n =>
        Complex.I * (inner ℝ y (EuclideanSpace.single i (1 : ℝ)) : ℂ))).mul ih

/-- mathlib 归一化的单方向符号在 `ξ = (2π)⁻¹y` 处取值：`2πi⟨(2π)⁻¹y, eᵢ⟩ = i·yᵢ`。 -/
theorem lineSymbol_inv_two_pi_smul (i : Fin n) (y : fourierEuc n) :
    lineSymbol (n := n) i ((2 * Real.pi)⁻¹ • y) = Complex.I * (y.ofLp i : ℂ) := by
  unfold lineSymbol lineInner
  have hinner : (inner ℝ ((2 * Real.pi)⁻¹ • y) (EuclideanSpace.single i (1 : ℝ)) : ℝ)
      = (2 * Real.pi)⁻¹ * y.ofLp i := by
    rw [real_inner_smul_left, EuclideanSpace.inner_single_right]; simp
  rw [hinner]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    have h : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast h
  have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
  calc 2 * (Real.pi : ℂ) * Complex.I * (((2 * Real.pi)⁻¹ * y.ofLp i : ℝ) : ℂ)
      = ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          (Complex.I * (y.ofLp i : ℂ)) := by
        rw [hcast]; push_cast; ring
    _ = Complex.I * (y.ofLp i : ℂ) := by
        rw [mul_inv_cancel₀ h2pi, one_mul]

/-- **伸缩关系**：`fourierSymbol D ((2π)⁻¹ • y) = evansCharProd D y`。

即 mathlib 归一化的乘子 `∏_{j∈D} 2πi⟨ξ,e_j⟩` 在 `ξ = (2π)⁻¹y` 处恰是 Evans 乘子
`∏_{j∈D} i y_j`。 -/
theorem fourierSymbol_inv_two_pi_smul (D : MultiIndex n) (y : fourierEuc n) :
    fourierSymbol D ((2 * Real.pi)⁻¹ • y) = evansCharProd D y := by
  induction D with
  | nil => rfl
  | cons i is ih =>
      rw [fourierSymbol_cons]
      change fourierSymbol is ((2 * Real.pi)⁻¹ • y) * lineSymbol i ((2 * Real.pi)⁻¹ • y)
        = evansCharProd (i :: is) y
      rw [ih, evansCharProd_cons, lineSymbol_inv_two_pi_smul]
      ring

/-! ### 2. `memHs` 的 Bessel 代表元与 Fourier 侧的恒等式 -/

/-- `MemSobolev (k:ℝ) 2 U` 给出的 Bessel 代表元 `S`：`besselPotential k U = ↑S`。 -/
noncomputable def evansBesselLp (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ))) : HkL2 n :=
  Classical.choose hU

/-- `evansBesselLp` 的特征性质。 -/
theorem evansBesselLp_spec (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ))) :
    TemperedDistribution.besselPotential (fourierEuc n) ℂ (k : ℝ)
      (U : 𝓢'(fourierEuc n, ℂ)) = (evansBesselLp k U hU : 𝓢'(fourierEuc n, ℂ)) :=
  Classical.choose_spec hU

/-- **`𝓕S = w_k · 𝓕U`**：Bessel 代表元的 Fourier 变换恰是 `w_k` 乘 `𝓕u`。 -/
theorem fourier_evansBesselLp (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ))) :
    Lp.toTemperedDistribution (𝓕 (evansBesselLp k U hU) : HkL2 n) =
      TemperedDistribution.smulLeftCLM ℂ (wkc n k) (𝓕 (U : 𝓢'(fourierEuc n, ℂ))) := by
  have hb := TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply
    (E := fourierEuc n) (F := ℂ) (s := (k : ℝ)) (f := (U : 𝓢'(fourierEuc n, ℂ)))
  rw [evansBesselLp_spec k U hU, Lp.fourier_toTemperedDistribution_eq] at hb
  rw [show wkc n k = (fun x : fourierEuc n =>
      (((1 + ‖x‖ ^ 2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)) from rfl]
  exact hb

/-- `qkc` 的模不超过 `1`。 -/
theorem norm_qkc_le_one (k : ℕ) (ξ : fourierEuc n) : ‖qkc n k ξ‖ ≤ 1 := by
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have h1 : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  have h2 : (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-(k : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith)
  have hnn : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-(k : ℝ) / 2) :=
    le_of_lt (Real.rpow_pos_of_pos hpos _)
  have hq : qkc n k ξ = (((1 + ‖ξ‖ ^ 2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) := rfl
  rw [hq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact h2

/-- `qkc` 有界，故属于 `L^∞`。 -/
theorem qkc_memLp (k : ℕ) : MemLp (qkc n k) ⊤ (volume : Measure (fourierEuc n)) :=
  memLp_top_of_bound (continuous_qkc k).aestronglyMeasurable 1
    (Eventually.of_forall (norm_qkc_le_one k))

/-- **`w_k` 与 `q_k = w_k⁻¹` 逐点相乘为 `1`**。 -/
theorem wkc_mul_qkc (k : ℕ) : (wkc n k * qkc n k) = fun _ : fourierEuc n => (1 : ℂ) := by
  funext ξ
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hw : wkc n k ξ = (((1 + ‖ξ‖ ^ 2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := rfl
  have hq : qkc n k ξ = (((1 + ‖ξ‖ ^ 2 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) := rfl
  rw [Pi.mul_apply, hw, hq, ← Complex.ofReal_mul, ← Real.rpow_add hpos,
    show (k : ℝ) / 2 + (-(k : ℝ) / 2) = 0 from by ring, Real.rpow_zero, Complex.ofReal_one]

/-- **用有界符号 `q_k = w_k⁻¹` 反解 `𝓕U`**：`↑(q_k • 𝓕S) = 𝓕U`。 -/
theorem smulLeftCLM_qkc_fourier_evansBesselLp (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ))) :
    Lp.toTemperedDistribution
        (MemLp.toLp (qkc n k) (qkc_memLp k) • (𝓕 (evansBesselLp k U hU) : HkL2 n)) =
      𝓕 (U : 𝓢'(fourierEuc n, ℂ)) := by
  rw [Lp.toTemperedDistribution_smul_eq (qkc_hasTemperateGrowth k) (qkc_memLp k)]
  rw [fourier_evansBesselLp k U hU]
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (wkc_hasTemperateGrowth k)
    (qkc_hasTemperateGrowth k)]
  rw [wkc_mul_qkc, TemperedDistribution.smulLeftCLM_const, one_smul]

/-- **`L²` 层面的反解**：`𝓕u = q_k • 𝓕S`（`Lp` 等式）。 -/
theorem fourier_eq_toLp_qkc_smul (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ))) :
    (𝓕 U : HkL2 n) =
      MemLp.toLp (qkc n k) (qkc_memLp k) • (𝓕 (evansBesselLp k U hU) : HkL2 n) := by
  refine LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (E := fourierEuc n) (F := ℂ) (μ := volume)
      (p := 2)) ?_
  exact (Lp.fourier_toTemperedDistribution_eq U).symm.trans
    (smulLeftCLM_qkc_fourier_evansBesselLp k U hU).symm

/-- **逐点形式**：`⇑𝓕u =ᵐ q_k · ⇑𝓕S`。 -/
theorem ae_coeFn_fourier_eq_qkcLp_smul (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ))) :
    ⇑(𝓕 U : HkL2 n) =ᵐ[volume]
      fun ξ => qkc n k ξ * ⇑(𝓕 (evansBesselLp k U hU) : HkL2 n) ξ := by
  have hL : ⇑(𝓕 U : HkL2 n) =ᵐ[volume]
      ⇑(MemLp.toLp (qkc n k) (qkc_memLp k)) • ⇑(𝓕 (evansBesselLp k U hU) : HkL2 n) := by
    rw [fourier_eq_toLp_qkc_smul k U hU]
    exact Lp.coeFn_lpSMul (p := ⊤) (q := 2) (r := 2) _ _
  filter_upwards [hL, MemLp.coeFn_toLp (qkc_memLp k)] with ξ h1 h2
  rw [h1]
  change ⇑(MemLp.toLp (qkc n k) (qkc_memLp k)) ξ • ⇑(𝓕 (evansBesselLp k U hU) : HkL2 n) ξ
    = qkc n k ξ * ⇑(𝓕 (evansBesselLp k U hU) : HkL2 n) ξ
  rw [h2, smul_eq_mul]

/-! ### 3. 迭代分布导数的 `L²` 代表；`H^k` 范数 -/

/-- `H^k` 中 `L²` 元素沿方向列表 `D`（`|D| ≤ k`）的**迭代分布导数的 `L²` 代表**。 -/
noncomputable def lpIterDeriv (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)))
    (D : MultiIndex n) (hD : D.length ≤ k) : HkL2 n :=
  Classical.choose (fs_memSobolev_iterDeriv_exists_lp (n := n) hU (by exact_mod_cast hD))

/-- `lpIterDeriv` 的特征性质：其分布恰是迭代分布导数。 -/
theorem lpIterDeriv_spec (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)))
    (D : MultiIndex n) (hD : D.length ≤ k) :
    fsIterDeriv (U : 𝓢'(fourierEuc n, ℂ)) D =
      (lpIterDeriv k U hU D hD : 𝓢'(fourierEuc n, ℂ)) :=
  Classical.choose_spec (fs_memSobolev_iterDeriv_exists_lp (n := n) hU (by exact_mod_cast hD))

/-- 盒指标 `α`（`|α| ≤ k`）对应的导数 `D^αu` 的 `L²` 代表。 -/
noncomputable def boxDerivLp (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)))
    (α : {α : Fin n → ℕ // α ∈ multiIndexBox (n := n) k}) : HkL2 n :=
  lpIterDeriv k U hU (degVecList α.1) (mem_listsUpTo.mp (mem_listsUpTo_degVecList α.2))

/-- `boxDerivLp` 的特征性质：其分布是沿 `degVecList α` 的迭代分布导数。 -/
theorem boxDerivLp_spec (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)))
    (α : {α : Fin n → ℕ // α ∈ multiIndexBox (n := n) k}) :
    fsIterDeriv (U : 𝓢'(fourierEuc n, ℂ)) (degVecList α.1) =
      (boxDerivLp k U hU α : 𝓢'(fourierEuc n, ℂ)) :=
  lpIterDeriv_spec k U hU (degVecList α.1)
    (mem_listsUpTo.mp (mem_listsUpTo_degVecList α.2))

/-- **`L²` 层面的 `H^k` 半范数平方**（LaTeX 定理 5.28 的 `‖u‖²_{H^k}`）：
`∑_{|α|≤k} ‖D^αu‖²_{L²}`，其中 `D^αu` 是 `degVecList α` 方向上的弱导数代表。 -/
noncomputable def evansHkNormSqL2 (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ))) : ℝ :=
  ∑ α ∈ (multiIndexBox (n := n) k).attach, ‖boxDerivLp k U hU α‖ ^ 2

/-- **`L²` 层面的 `H^k` 半范数** `‖u‖_{H^k} = √(∑_{|α|≤k}‖D^αu‖²_{L²})`。 -/
noncomputable def evansHkNormL2 (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ))) : ℝ :=
  Real.sqrt (evansHkNormSqL2 k U hU)

/-- `evansHkNormSqL2` 非负。 -/
theorem evansHkNormSqL2_nonneg (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ))) : 0 ≤ evansHkNormSqL2 k U hU :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### 4. 第 1 步：`L²` 层面的 Evans 求导法则 -/

/-- **第 1 步（关键新件）**：设 `u ∈ L²`、`u ∈ H^k`，`D` 是长度 `≤ k` 的方向列表，则
`𝓕ₑ(D^D u)(y) = (∏_{j∈D} i y_j)·𝓕ₑu(y)` 几乎处处。

这是 LaTeX `eq:ch05-Fourier-求导交换`（`\widehat{D^αu} = (iy)^α\widehat u`）的
**`L²` 层面**、**Evans 归一化**版本：乘子不含 `2π` 因子。 -/
theorem fourierEvansLp_lpIterDeriv (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)))
    (D : MultiIndex n) (hD : D.length ≤ k) :
    fourierEvansLp (lpIterDeriv k U hU D hD) =ᵐ[volume]
      fun y => evansCharProd D y * fourierEvansLp U y := by
  classical
  have hkey : TemperedDistribution.smulLeftCLM ℂ (fourierSymbol D)
        (𝓕 (U : 𝓢'(fourierEuc n, ℂ))) =
      Lp.toTemperedDistribution
        (MemLp.toLp (hkQuotSymbol k D) (hkQuotSymbol_memLp hD) •
          (𝓕 (evansBesselLp k U hU) : HkL2 n)) :=
    smulLeftCLM_fourierSymbol_eq_toTemperedDistribution_lpSMul hD
      (U : 𝓢'(fourierEuc n, ℂ)) (evansBesselLp k U hU) (fourier_evansBesselLp k U hU)
  have hFF : Lp.toTemperedDistribution (𝓕 (lpIterDeriv k U hU D hD) : HkL2 n) =
      TemperedDistribution.smulLeftCLM ℂ (fourierSymbol D)
        (𝓕 (U : 𝓢'(fourierEuc n, ℂ))) := by
    rw [← Lp.fourier_toTemperedDistribution_eq (lpIterDeriv k U hU D hD)]
    rw [← lpIterDeriv_spec k U hU D hD]
    exact fourier_fsIterDeriv (U : 𝓢'(fourierEuc n, ℂ)) D
  have hZeq : (𝓕 (lpIterDeriv k U hU D hD) : HkL2 n) =
      MemLp.toLp (hkQuotSymbol k D) (hkQuotSymbol_memLp hD) •
        (𝓕 (evansBesselLp k U hU) : HkL2 n) := by
    refine LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (E := fourierEuc n) (F := ℂ) (μ := volume)
        (p := 2)) ?_
    show Lp.toTemperedDistribution (𝓕 (lpIterDeriv k U hU D hD) : HkL2 n) =
      Lp.toTemperedDistribution
        (MemLp.toLp (hkQuotSymbol k D) (hkQuotSymbol_memLp hD) •
          (𝓕 (evansBesselLp k U hU) : HkL2 n))
    rw [hFF, hkey]
  have haeF : ⇑(𝓕 (lpIterDeriv k U hU D hD) : HkL2 n) =ᵐ[volume]
      fun ξ => hkQuotSymbol k D ξ * ⇑(𝓕 (evansBesselLp k U hU) : HkL2 n) ξ := by
    have h1 : ⇑(𝓕 (lpIterDeriv k U hU D hD) : HkL2 n) =ᵐ[volume]
        fun ξ => ⇑(MemLp.toLp (hkQuotSymbol k D) (hkQuotSymbol_memLp hD)) ξ *
          ⇑(𝓕 (evansBesselLp k U hU) : HkL2 n) ξ := by
      rw [hZeq]
      filter_upwards [Lp.coeFn_lpSMul (p := ⊤) (q := 2) (r := 2)
        (MemLp.toLp (hkQuotSymbol k D) (hkQuotSymbol_memLp hD))
        (𝓕 (evansBesselLp k U hU) : HkL2 n)] with ξ hξ
      rw [hξ]
      change ⇑(MemLp.toLp (hkQuotSymbol k D) (hkQuotSymbol_memLp hD)) ξ •
          ⇑(𝓕 (evansBesselLp k U hU) : HkL2 n) ξ
        = ⇑(MemLp.toLp (hkQuotSymbol k D) (hkQuotSymbol_memLp hD)) ξ *
          ⇑(𝓕 (evansBesselLp k U hU) : HkL2 n) ξ
      rw [smul_eq_mul]
    filter_upwards [h1, MemLp.coeFn_toLp (hkQuotSymbol_memLp hD)] with ξ h1 h2
    rw [h1, h2]
  have hpt : ⇑(𝓕 (lpIterDeriv k U hU D hD) : HkL2 n) =ᵐ[volume]
      fun ξ => fourierSymbol D ξ * ⇑(𝓕 U : HkL2 n) ξ := by
    filter_upwards [haeF, ae_coeFn_fourier_eq_qkcLp_smul k U hU] with ξ h1 h2
    have hwq : wkc n k ξ * qkc n k ξ = 1 := by
      have h := congrFun (wkc_mul_qkc (n := n) k) ξ
      simpa using h
    have hsym : fourierSymbol D ξ = wkc n k ξ * hkQuotSymbol k D ξ := by
      have h := congrFun (hkQuotSymbol_mul_fourierWeight (n := n) k D) ξ
      simpa using h.symm
    rw [h1, h2, hsym]
    calc hkQuotSymbol k D ξ * ⇑(𝓕 (evansBesselLp k U hU) : HkL2 n) ξ
        = (wkc n k ξ * qkc n k ξ) *
            (hkQuotSymbol k D ξ * ⇑(𝓕 (evansBesselLp k U hU) : HkL2 n) ξ) := by
          rw [hwq, one_mul]
      _ = (wkc n k ξ * hkQuotSymbol k D ξ) *
            (qkc n k ξ * ⇑(𝓕 (evansBesselLp k U hU) : HkL2 n) ξ) := by ring
  have hqmp : QuasiMeasurePreserving (fun y : fourierEuc n => (2 * Real.pi)⁻¹ • y)
      volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by positivity)
  have hscaled := hqmp.ae hpt
  filter_upwards [hscaled] with y hy
  rw [fourierEvansLp_apply, fourierEvansLp_apply, hy, fourierSymbol_inv_two_pi_smul]
  ring

/-- 盒指标版本的第 1 步：`𝓕ₑ(D^αu) = (∏_{j∈α} i y_j)·𝓕ₑu` 几乎处处。 -/
theorem fourierEvansLp_boxDerivLp (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)))
    (α : {α : Fin n → ℕ // α ∈ multiIndexBox (n := n) k}) :
    fourierEvansLp (boxDerivLp k U hU α) =ᵐ[volume]
      fun y => evansCharProd (degVecList α.1) y * fourierEvansLp U y :=
  fourierEvansLp_lpIterDeriv k U hU (degVecList α.1)
    (mem_listsUpTo.mp (mem_listsUpTo_degVecList α.2))

/-! ### 5. 逐点和的多项式恒等式 -/

/-- **逐点和**：`∑_{|α|≤k} ‖evansCharProd (degVecList α) y‖² = polySum k y`。 -/
theorem sum_eNorm_sq_evansCharProd (k : ℕ) (y : fourierEuc n) :
    ∑ α ∈ (multiIndexBox (n := n) k).attach,
        ‖evansCharProd (degVecList α.1) y‖ₑ ^ (2 : ℝ)
      = ENNReal.ofReal (polySum k y) := by
  rw [polySum_eq]
  rw [ENNReal.ofReal_sum_of_nonneg (fun α _ => by positivity)]
  rw [← Finset.sum_attach (s := multiIndexBox (n := n) k)
    (f := fun α : Fin n → ℕ => ENNReal.ofReal (∏ i, ‖y.ofLp i‖ ^ (2 * α i)))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eNorm_rpow_two_eq_ofReal_norm_sq, evansCharProd_degVecList_norm_sq]

/-! ### 6. 两个积分恒等式 -/

/-- `fourierEvansLp U` 几乎强可测（`U` 只属于 `L²`，故不能指望连续性）。 -/
theorem aestronglyMeasurable_fourierEvansLp (U : HkL2 n) :
    AEStronglyMeasurable (fourierEvansLp U) volume := by
  have hbase : AEStronglyMeasurable (⇑(𝓕 U : HkL2 n)) volume :=
    Lp.aestronglyMeasurable _
  have hcomp : AEStronglyMeasurable (fun y : fourierEuc n =>
      ⇑(𝓕 U : HkL2 n) ((2 * Real.pi)⁻¹ • y)) volume :=
    hbase.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (by positivity))
  have hfun : fourierEvansLp U = fun y : fourierEuc n => (evansConst n : ℂ) *
      ⇑(𝓕 U : HkL2 n) ((2 * Real.pi)⁻¹ • y) := rfl
  rw [hfun]
  exact hcomp.const_mul _

/-- 逐 `α`：`∫ ‖evansCharProd α · 𝓕ₑu‖² = ∫ ‖𝓕ₑ(D^αu)‖²`。 -/
theorem lintegral_boxDerivLp (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)))
    (α : {α : Fin n → ℕ // α ∈ multiIndexBox (n := n) k}) :
    ∫⁻ y, ‖evansCharProd (degVecList α.1) y‖ₑ ^ (2 : ℝ) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
      = ∫⁻ y, ‖fourierEvansLp (boxDerivLp k U hU α) y‖ₑ ^ (2 : ℝ) := by
  refine lintegral_congr_ae ?_
  filter_upwards [fourierEvansLp_boxDerivLp k U hU α] with y hy
  rw [← eNorm_mul_rpow_two, ← hy]

/-- 逐 `α` 的 `P` 侧积分：`∫ ‖𝓕ₑ(D^αu)‖² = ‖D^αu‖²_{L²}`。 -/
theorem lintegral_eNorm_sq_fourierEvansLp_boxDerivLp (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ)))
    (α : {α : Fin n → ℕ // α ∈ multiIndexBox (n := n) k}) :
    ∫⁻ y, ‖fourierEvansLp (boxDerivLp k U hU α) y‖ₑ ^ (2 : ℝ)
      = ENNReal.ofReal (‖boxDerivLp k U hU α‖ ^ 2) :=
  lintegral_eNorm_sq_fourierEvansLp _

/-- **第 2 步（`P` 侧的积分恒等式）**：
`∫ (∑_{|α|≤k}|y^α|²)·‖𝓕ₑu‖² = ∑_{|α|≤k}‖D^αu‖²_{L²} = ‖u‖²_{H^k}`。 -/
theorem lintegral_polySum_mul_eNorm_sq_fourierEvansLp (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ))) :
    ∫⁻ y, ENNReal.ofReal (polySum k y) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
      = ENNReal.ofReal (evansHkNormSqL2 k U hU) := by
  have hpt : ∀ y : fourierEuc n,
      ENNReal.ofReal (polySum k y) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
        = ∑ α ∈ (multiIndexBox (n := n) k).attach,
            ‖evansCharProd (degVecList α.1) y‖ₑ ^ (2 : ℝ) *
              ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ) := by
    intro y
    rw [← Finset.sum_mul, sum_eNorm_sq_evansCharProd k y]
  have hW : AEMeasurable
      (fun y : fourierEuc n => ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)) volume :=
    (aestronglyMeasurable_fourierEvansLp U).aemeasurable.eNorm.pow aemeasurable_const
  have hmeas : ∀ α : {α : Fin n → ℕ // α ∈ multiIndexBox (n := n) k},
      AEMeasurable (fun y : fourierEuc n =>
        ‖evansCharProd (degVecList α.1) y‖ₑ ^ (2 : ℝ) *
          ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)) volume := fun α =>
    ((continuous_evansCharProd (degVecList α.1)).measurable.aemeasurable.eNorm.pow_const
      (2 : ℝ)).mul hW
  rw [show (∫⁻ y, ENNReal.ofReal (polySum k y) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ))
      = ∫⁻ y, ∑ α ∈ (multiIndexBox (n := n) k).attach,
          ‖evansCharProd (degVecList α.1) y‖ₑ ^ (2 : ℝ) *
            ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ) from lintegral_congr hpt]
  rw [lintegral_finset_sum _ _ hmeas]
  rw [Finset.sum_congr rfl (fun α _ => lintegral_boxDerivLp k U hU α)]
  rw [Finset.sum_congr rfl (fun α _ => lintegral_eNorm_sq_fourierEvansLp_boxDerivLp k U hU α)]
  exact (ENNReal.ofReal_sum_of_nonneg (fun α _ => by positivity)).symm

/-- **`Q` 侧的积分恒等式**：
`∫ (1+|y|^k)²·‖𝓕ₑu‖² = ‖(1+|y|^k)·𝓕ₑu‖²_{L²}`。 -/
theorem lintegral_weight_mul_eNorm_sq_fourierEvansLp (k : ℕ) (U : HkL2 n) :
    ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
      = (eLpNorm (fun y : fourierEuc n =>
          (1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖) 2 volume) ^ (2 : ℝ) := by
  have hG : AEStronglyMeasurable
      (fun y : fourierEuc n => (1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖) volume :=
    ((continuous_const.add (continuous_norm.pow k)).aestronglyMeasurable).mul
      (aestronglyMeasurable_fourierEvansLp U).norm
  have hcongr : ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) *
        ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
      = ∫⁻ y, ‖((1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖)‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr fun y => ?_
    rw [show ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
        = ENNReal.ofReal (‖fourierEvansLp U y‖ ^ 2) from
      eNorm_rpow_two_eq_ofReal_norm_sq _]
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [show ‖((1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖)‖ₑ ^ (2 : ℝ)
        = ENNReal.ofReal (‖((1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖)‖ ^ 2) from
      eNorm_rpow_two_eq_ofReal_norm_sq _]
    congr 1
    rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖)]
    ring
  rw [hcongr]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num) hG]
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num,
    show (1 : ℝ) / (2 : ℝ) = (2 : ℝ)⁻¹ by ring]
  exact (ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0) _).symm

/-! ### 7. 主定理：定理 5.28 的 `L²` 版 -/

/-- **LaTeX 定理 5.28（Evans 归一化，常数恰为 `√C_{n,k}`，`L²` 版）**：

设 `u ∈ L²(ℝⁿ)` 且 `u ∈ H^k`（`memHs`，等价于一切 `|α| ≤ k` 的弱导数属于 `L²`），则
`(1/√C_{n,k})·‖u‖_{H^k} ≤ ‖(1+|y|^k)·𝓕ₑu‖_{L²} ≤ √C_{n,k}·‖u‖_{H^k}`，
其中 `C_{n,k} = polyConstUnif n k`，`‖u‖_{H^k} = √(∑_{|α|≤k}‖D^αu‖²_{L²})`
（`evansHkNormL2`），`𝓕ₑu` 是 Evans 归一化的 Fourier 变换（`fourierEvansLp`）。

这与 Schwartz 版 `norm_hkEvans_equiv` 的常数**完全一致**，不含任何归一化因子。 -/
theorem norm_hkEvans_equiv_l2 (k : ℕ) (U : HkL2 n)
    (hU : memHs (k : ℝ) (U : 𝓢'(fourierEuc n, ℂ))) :
    (1 / Real.sqrt (polyConstUnif n k)) * evansHkNormL2 k U hU
        ≤ (eLpNorm (fun y : fourierEuc n =>
            (1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖) 2 volume).toReal ∧
      (eLpNorm (fun y : fourierEuc n =>
            (1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖) 2 volume).toReal
        ≤ Real.sqrt (polyConstUnif n k) * evansHkNormL2 k U hU := by
  classical
  set C : ℝ := polyConstUnif n k with hCdef
  have hC : 0 < C := by rw [hCdef]; exact polyConstUnif_pos n k
  have hC0 : (0 : ℝ) ≤ C := le_of_lt hC
  have hCI0 : (0 : ℝ) ≤ C⁻¹ := le_of_lt (inv_pos.mpr hC)
  set Ee : ℝ≥0∞ := eLpNorm (fun y : fourierEuc n =>
      (1 + ‖y‖ ^ k) * ‖fourierEvansLp U y‖) 2 volume with hEedef
  set E : ℝ := Ee.toReal with hEdef
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  set I : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) *
      ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ) with hIdef
  have hQ := lintegral_weight_mul_eNorm_sq_fourierEvansLp (n := n) k U
  have hP := lintegral_polySum_mul_eNorm_sq_fourierEvansLp (n := n) k U hU
  have hIeq : I = Ee ^ (2 : ℝ) := by
    rw [hIdef, hEedef]
    exact hQ
  have hchain1 : ENNReal.ofReal C⁻¹ * I ≤ ENNReal.ofReal (evansHkNormSqL2 k U hU) := by
    rw [hIdef, ← hP, ← lintegral_const_mul' (ENNReal.ofReal C⁻¹) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    have hle : C⁻¹ * (1 + ‖y‖ ^ k) ^ 2 ≤ polySum k y := by
      rw [hCdef]; exact (polyEquiv_unif n k y).1
    calc ENNReal.ofReal C⁻¹ * (ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) *
          ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ))
        = (ENNReal.ofReal C⁻¹ * ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2)) *
            ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ) := by rw [mul_assoc]
      _ = ENNReal.ofReal (C⁻¹ * (1 + ‖y‖ ^ k) ^ 2) *
            ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ) := by
          rw [← ENNReal.ofReal_mul hCI0]
      _ ≤ ENNReal.ofReal (polySum k y) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) (by positivity)
  have hchain2 : ENNReal.ofReal (evansHkNormSqL2 k U hU) ≤ ENNReal.ofReal C * I := by
    rw [hIdef, ← hP, ← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    have hle : polySum k y ≤ C * (1 + ‖y‖ ^ k) ^ 2 := by
      rw [hCdef]; exact (polyEquiv_unif n k y).2
    calc ENNReal.ofReal (polySum k y) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (C * (1 + ‖y‖ ^ k) ^ 2) * ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) (by positivity)
      _ = ENNReal.ofReal C * (ENNReal.ofReal ((1 + ‖y‖ ^ k) ^ 2) *
            ‖fourierEvansLp U y‖ₑ ^ (2 : ℝ)) := by
          rw [ENNReal.ofReal_mul hC0, mul_assoc]
  have hIfin : I ≠ ⊤ := by
    have hle : I ≤ ENNReal.ofReal (C * evansHkNormSqL2 k U hU) := by
      calc I = ENNReal.ofReal C * (ENNReal.ofReal C⁻¹ * I) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hC0, mul_inv_cancel₀ (ne_of_gt hC),
                ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (evansHkNormSqL2 k U hU) :=
              mul_le_mul_of_nonneg_left hchain1 (by positivity)
        _ = ENNReal.ofReal (C * evansHkNormSqL2 k U hU) := by rw [ENNReal.ofReal_mul hC0]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hEne : Ee ≠ ⊤ := by
    intro htop
    have htop2 : Ee ^ (2 : ℝ) = ⊤ := by
      rw [htop]; exact ENNReal.top_rpow_of_pos (by norm_num)
    rw [← hIeq] at htop2
    exact hIfin htop2
  have hEerepr : Ee = ENNReal.ofReal E := by
    rw [hEdef]
    exact (ENNReal.ofReal_toReal hEne).symm
  have hE2 : Ee ^ (2 : ℝ) = ENNReal.ofReal (E ^ 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, hEerepr,
      ← ENNReal.ofReal_pow hE0]
  have hIeq2 : I = ENNReal.ofReal (E ^ 2) := hIeq.trans hE2
  have hchain1' : ENNReal.ofReal C⁻¹ * ENNReal.ofReal (E ^ 2)
      ≤ ENNReal.ofReal (evansHkNormSqL2 k U hU) := by
    rw [← hIeq2]; exact hchain1
  have hchain2' : ENNReal.ofReal (evansHkNormSqL2 k U hU)
      ≤ ENNReal.ofReal C * ENNReal.ofReal (E ^ 2) := by
    rw [← hIeq2]; exact hchain2
  have h1 : C⁻¹ * E ^ 2 ≤ evansHkNormSqL2 k U hU := by
    have key : ENNReal.ofReal (C⁻¹ * E ^ 2) ≤ ENNReal.ofReal (evansHkNormSqL2 k U hU) := by
      rw [ENNReal.ofReal_mul hCI0]
      exact hchain1'
    exact (ENNReal.ofReal_le_ofReal_iff (evansHkNormSqL2_nonneg k U hU)).mp key
  have h2 : evansHkNormSqL2 k U hU ≤ C * E ^ 2 := by
    have key : ENNReal.ofReal (evansHkNormSqL2 k U hU) ≤ ENNReal.ofReal (C * E ^ 2) := by
      rw [ENNReal.ofReal_mul hC0]
      exact hchain2'
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : (0:ℝ) ≤ C * E ^ 2)).mp key
  constructor
  · have hsq : Real.sqrt (evansHkNormSqL2 k U hU) ≤ Real.sqrt (C * E ^ 2) :=
      Real.sqrt_le_sqrt h2
    rw [Real.sqrt_mul hC0, Real.sqrt_sq hE0] at hsq
    rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hC)]
    exact hsq
  · have hsq : E ^ 2 ≤ C * evansHkNormSqL2 k U hU := by
      rw [inv_mul_le_iff₀ hC] at h1
      exact h1
    calc E = Real.sqrt (E ^ 2) := (Real.sqrt_sq hE0).symm
      _ ≤ Real.sqrt (C * evansHkNormSqL2 k U hU) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt C * Real.sqrt (evansHkNormSqL2 k U hU) := Real.sqrt_mul hC0 _
      _ = Real.sqrt C * evansHkNormL2 k U hU := rfl

end

end LeanProject.PDE
