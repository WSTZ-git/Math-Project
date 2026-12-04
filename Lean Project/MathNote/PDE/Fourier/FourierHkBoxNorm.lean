import MathNote.PDE.Fourier.FourierHkReverseMain

/-!
# `boxHkNorm`：多重指标盒版 `H^k` 范数与统一常数 `C_{n,k}`

LaTeX `theorem:Fourier刻画Hk-严谨`（定理 5.28）把 `‖u‖_{H^k}` 取成**多重指标盒**求和

`‖u‖²_{H^k} = ∑_{|α| ≤ k} ‖D^α u‖²_{L²}`,

并用**同一个**常数 `C_{n,k} = max{N_{n,k}, 2(1+k!)}`（`FourierHkQuant.polyConstUnif`）
与 Bessel 侧的量 `‖w_k 𝓞(𝓕u)‖_{L²}`（`hsBesselLp`）双向比较。

## 与方向列表 `listsUpTo` 的关系

本库的 `wkpENorm` 与 `FourierHkReverseMain` 是按**方向列表** `listsUpTo k` 分组
（`is : List (Fin n)`，带顺序与重复）。本节的定理 5.28 按**次数向量** `α : Fin n → ℕ`
分组。两者由 `degVecList` 联系：把第 `i` 个方向重复 `α i` 次得到的列表长度为 `∑ α i`，
故 `α ∈ multiIndexBox k ⟹ degVecList α ∈ listsUpTo k`。

## 本文件的内容

* `degVecList`、`length_degVecList`、`mem_listsUpTo_degVecList`；
* `boxHkNormSq`：`∑_{α ∈ multiIndexBox k} ‖D^α u‖²`；
* **正向** `boxHkNormSq_le_polyConstUnif_mul_bessel_sq`：
  `‖u‖²_{H^k,box} ≤ C_{n,k}(2π)^{2k}‖w_k𝓞(𝓕u)‖²`（用 `norm_fsCplx_le_bessel` 逐 `α` 求和）；
  其开方形式为 `inv_sqrt_mul_sqrt_boxHkNormSq_le_bessel`；
* **反向的逐点代数** `norm_fourierSymbol_degVecList_sq`、`sum_norm_hkQuotSymbol_sq_eq`、
  `inv_mul_le_sum_norm_hkQuotSymbol_sq`：
  `∑_α ‖b_{is α}(ξ)‖² = (w_k(ξ)²)⁻¹·polySumW(k,ξ) ≥ (C_{n,k}2^k)⁻¹`，
  其中 `b_{is} = sym(is)/w_k`、`polySumW` 是 `polySum` 的 `(2π)^{2|α|}` 加权版；
* **反向的积分化** `ofReal_boxHkNormSq_eq_lintegral` 与
  `bessel_sq_le_polyConstUnif_mul_boxHkNormSq`：
  `‖w_k𝓞(𝓕u)‖² ≤ C_{n,k}2^k‖u‖²_{H^k,box}`；
* **定理 5.28** `boxHkNormSq_equiv_bessel_sq`：单一常数
  `K_{n,k} = hkBoxConst n k = C_{n,k}·max{2^k,(2π)^{2k}}` 给出
  `(1/K_{n,k})‖u‖²_{H^k,box} ≤ ‖w_k𝓞(𝓕u)‖² ≤ K_{n,k}‖u‖²_{H^k,box}`；
  其开方形式（mathlib 归一化下的紧形式）为 `inv_sqrt_hkBoxConst_mul_sqrt_le_bessel`：
  `(1/√K_{n,k})‖u‖_{H^k,box} ≤ ‖w_k𝓞(𝓕u)‖ ≤ √K_{n,k}‖u‖_{H^k,box}`。

**`(2π)^{2k}` 的来源**：mathlib 的 `Real.fourierIntegral` 约定为 `∫ e^{-2πiξ·x}`，
故 `𝓕(D^αu) = (2πi)^{|α|}ξ^α𝓕u`，`(2π)^{|α|}` 因子不可约（见 LaTeX
`remark:ch05-Fourier-约定说明`）。它只依赖 `k`，与 `C_{n,k}` 相乘仍是只依赖 `n,k`
的单一常数。

**与 LaTeX 字面陈述的关系**：LaTeX 定理 5.28 用 Evans 归一化 (2π)^{-n/2}∫e^{-ix·y}，
其字面陈述（常数恰为 √C_{n,k}）已由 FourierEvansHk.lean 的 
orm_hkEvans_equiv
在 Evans 归一化的 Fourier 变换上直接证明；本文件的 K_{n,k} 版本是 mathlib 归一化
∫e^{-2πiξ·x} 下的对应物，两者各自独立陈述，
orm_hkEvans_equiv 不引用本文件的常数。

-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ### 次数向量 ↔ 方向列表 -/

/-- 次数向量 `α : Fin n → ℕ` 对应的**方向列表**：第 `i` 个方向重复 `α i` 次。

顺序取 `Fin n` 的自然顺序（`List.ofFn`），故这是 `α` 的一个确定性代表。 -/
def degVecList (α : Fin n → ℕ) : MultiIndex n :=
  (List.ofFn (fun i : Fin n => List.replicate (α i) i)).flatten

theorem length_degVecList (α : Fin n → ℕ) :
    (degVecList α).length = ∑ i, α i := by
  simp only [degVecList, List.length_flatten, List.map_ofFn, Function.comp_def,
    List.length_replicate, List.sum_ofFn]

/-- `degVecList` 上的乘积公式：`∏_{i ∈ degVecList α} f i = ∏_i (f i) ^ (α i)`。 -/
theorem prod_degVecList (f : Fin n → ℝ) (α : Fin n → ℕ) :
    ((degVecList α).map f).prod = ∏ i, f i ^ (α i) := by
  simp only [degVecList, List.map_flatten, List.map_ofFn, Function.comp_def,
    List.map_replicate, List.prod_flatten, List.prod_replicate, List.prod_ofFn]

/-- `α ∈ multiIndexBox k` 时 `degVecList α` 是长度不超过 `k` 的方向列表。 -/
theorem mem_listsUpTo_degVecList {k : ℕ} {α : Fin n → ℕ}
    (hα : α ∈ multiIndexBox (n := n) k) : degVecList α ∈ listsUpTo (n := n) k := by
  rw [mem_listsUpTo, length_degVecList]
  exact mem_multiIndexBox.mp hα

/-! ### 盒范数 -/

/-- **多重指标盒版 `H^k` 半范数的平方**（LaTeX 定理 5.28 的 `‖u‖²_{H^k}`）：
`∑_{|α| ≤ k} ‖D^α u‖²_{L²}`，其中 `D^αu` 指 `degVecList α` 方向上的弱导数代表
（与 `wkpENorm` 用同一个 `Classical.choose` 代表，见 `wkpDerivLp`）。 -/
noncomputable def boxHkNormSq (k : ℕ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn 2 k Set.univ u) : ℝ :=
  ∑ α ∈ (multiIndexBox (n := n) k).attach,
    ‖wkpDerivLp (k := k) h ⟨degVecList α.1, mem_listsUpTo_degVecList α.2⟩‖ ^ 2

theorem boxHkNormSq_nonneg (k : ℕ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {h : MemWkpOn 2 k Set.univ u} : 0 ≤ boxHkNormSq (n := n) k h :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 2

/-! ### 单向：盒范数被 Bessel 范数控制 -/

/-- 逐 `α`：`‖D^αu‖ ≤ (2π)^{|α|}‖w_k𝓞(𝓕u)‖`（`norm_fsCplx_le_bessel` 的次数向量形式）。 -/
theorem norm_wkpDerivLp_le (k : ℕ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u 2 volume) (h : MemWkpOn 2 k Set.univ u)
    {α : Fin n → ℕ} (hα : α ∈ multiIndexBox (n := n) k) :
    ‖wkpDerivLp (k := k) h ⟨degVecList α, mem_listsUpTo_degVecList hα⟩‖
      ≤ (2 * Real.pi) ^ (∑ i, α i) * ‖hsBesselLp hu k h‖ := by
  have his : (degVecList α).length ≤ k := mem_listsUpTo.mp (mem_listsUpTo_degVecList hα)
  have hspec := wkpDeriv_spec h ⟨degVecList α, mem_listsUpTo_degVecList hα⟩
  have hb := norm_fsCplx_le_bessel (n := n) hu h his hspec.2 hspec.1
  rw [show (2 * Real.pi) ^ (degVecList α).length = (2 * Real.pi) ^ (∑ i, α i) from by
    rw [length_degVecList]] at hb
  simpa only [wkpDerivLp] using hb

/-- **单向范数不等式（多重指标盒版，统一常数）**：
`‖u‖²_{H^k,box} ≤ C_{n,k}(2π)^{2k}‖w_k𝓞(𝓕u)‖²`。 -/
theorem boxHkNormSq_le_polyConstUnif_mul_bessel_sq (k : ℕ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (h : MemWkpOn 2 k Set.univ u) :
    boxHkNormSq (n := n) k h ≤
      polyConstUnif n k * (2 * Real.pi) ^ (2 * k) * ‖hsBesselLp hu k h‖ ^ 2 := by
  have hNle : (multiIndexCount (n := n) k : ℝ) ≤ polyConstUnif n k :=
    multiIndexCount_le_polyConstUnif n k
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hterm : ∀ α ∈ (multiIndexBox (n := n) k).attach,
      ‖wkpDerivLp (k := k) h ⟨degVecList α.1, mem_listsUpTo_degVecList α.2⟩‖ ^ 2
        ≤ (2 * Real.pi) ^ (2 * k) * ‖hsBesselLp hu k h‖ ^ 2 := by
    intro α _
    have hb := norm_wkpDerivLp_le (n := n) k hu h α.2
    have hsum : ∑ i, α.1 i ≤ k := mem_multiIndexBox.mp α.2
    have hle : (2 * Real.pi) ^ (∑ i, α.1 i) ≤ (2 * Real.pi) ^ k :=
      pow_le_pow_right₀ hpi hsum
    have hV0 : (0 : ℝ) ≤ ‖hsBesselLp hu k h‖ := norm_nonneg _
    have hb2 : ‖wkpDerivLp (k := k) h ⟨degVecList α.1, mem_listsUpTo_degVecList α.2⟩‖
        ≤ (2 * Real.pi) ^ k * ‖hsBesselLp hu k h‖ :=
      le_trans hb (mul_le_mul_of_nonneg_right hle hV0)
    calc ‖wkpDerivLp (k := k) h ⟨degVecList α.1, mem_listsUpTo_degVecList α.2⟩‖ ^ 2
        ≤ ((2 * Real.pi) ^ k * ‖hsBesselLp hu k h‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb2 2
      _ = (2 * Real.pi) ^ (2 * k) * ‖hsBesselLp hu k h‖ ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm k 2]
  calc boxHkNormSq (n := n) k h
      ≤ ∑ _α ∈ (multiIndexBox (n := n) k).attach,
          ((2 * Real.pi) ^ (2 * k) * ‖hsBesselLp hu k h‖ ^ 2) := Finset.sum_le_sum hterm
    _ = (multiIndexCount (n := n) k : ℝ) *
          ((2 * Real.pi) ^ (2 * k) * ‖hsBesselLp hu k h‖ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_attach, multiIndexCount]
    _ ≤ polyConstUnif n k * ((2 * Real.pi) ^ (2 * k) * ‖hsBesselLp hu k h‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hNle (by positivity)
    _ = polyConstUnif n k * (2 * Real.pi) ^ (2 * k) * ‖hsBesselLp hu k h‖ ^ 2 := by ring

/-- `C_{n,k}(2π)^{2k}` 是正数。 -/
theorem polyConstUnif_mul_two_pi_pos (n k : ℕ) :
    0 < polyConstUnif n k * (2 * Real.pi) ^ (2 * k) := by
  have h1 : (0 : ℝ) < polyConstUnif n k := polyConstUnif_pos n k
  have h2 : (0 : ℝ) < (2 * Real.pi) ^ (2 * k) := by positivity
  exact mul_pos h1 h2

/-- **单向范数不等式（开方形式）**：
`(C_{n,k}(2π)^{2k})^{-1/2}‖u‖_{H^k,box} ≤ ‖w_k𝓞(𝓕u)‖`。 -/
theorem inv_sqrt_mul_sqrt_boxHkNormSq_le_bessel (k : ℕ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (h : MemWkpOn 2 k Set.univ u) :
    (Real.sqrt (polyConstUnif n k * (2 * Real.pi) ^ (2 * k)))⁻¹ *
        Real.sqrt (boxHkNormSq (n := n) k h)
      ≤ ‖hsBesselLp hu k h‖ := by
  have hK : (0 : ℝ) < polyConstUnif n k * (2 * Real.pi) ^ (2 * k) :=
    polyConstUnif_mul_two_pi_pos n k
  have hmain := boxHkNormSq_le_polyConstUnif_mul_bessel_sq (n := n) k hu h
  have hs : Real.sqrt (boxHkNormSq (n := n) k h)
      ≤ Real.sqrt (polyConstUnif n k * (2 * Real.pi) ^ (2 * k)) * ‖hsBesselLp hu k h‖ := by
    calc Real.sqrt (boxHkNormSq (n := n) k h)
        ≤ Real.sqrt ((polyConstUnif n k * (2 * Real.pi) ^ (2 * k)) *
            ‖hsBesselLp hu k h‖ ^ 2) := Real.sqrt_le_sqrt hmain
      _ = Real.sqrt (polyConstUnif n k * (2 * Real.pi) ^ (2 * k)) *
            Real.sqrt (‖hsBesselLp hu k h‖ ^ 2) := Real.sqrt_mul (le_of_lt hK) _
      _ = Real.sqrt (polyConstUnif n k * (2 * Real.pi) ^ (2 * k)) *
            ‖hsBesselLp hu k h‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
  calc (Real.sqrt (polyConstUnif n k * (2 * Real.pi) ^ (2 * k)))⁻¹ *
        Real.sqrt (boxHkNormSq (n := n) k h)
      ≤ (Real.sqrt (polyConstUnif n k * (2 * Real.pi) ^ (2 * k)))⁻¹ *
          (Real.sqrt (polyConstUnif n k * (2 * Real.pi) ^ (2 * k)) *
            ‖hsBesselLp hu k h‖) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = ‖hsBesselLp hu k h‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hK)), one_mul]

/-! ### 反方向：逐点代数 -/

/-- `x ^ (2m) = ‖x‖ ^ (2m)`。 -/
theorem pow_two_mul_eq_norm_pow (x : ℝ) (m : ℕ) : x ^ (2 * m) = ‖x‖ ^ (2 * m) := by
  rw [Real.norm_eq_abs, pow_mul, pow_mul, sq_abs]

/-- `‖sym(degVecList α)(ξ)‖² = (2π)^{2|α|} ∏_i ‖ξ_i‖^{2α_i}`。 -/
theorem norm_fourierSymbol_degVecList_sq (α : Fin n → ℕ) (ξ : fourierEuc n) :
    ‖fourierSymbol (degVecList α) ξ‖ ^ 2
      = (2 * Real.pi) ^ (2 * ∑ i, α i) * ∏ i, ‖ξ.ofLp i‖ ^ (2 * α i) := by
  have h1 : ∀ i : Fin n, ((2 * Real.pi) ^ 2 * (ξ.ofLp i) ^ 2) ^ (α i)
      = ((2 * Real.pi) ^ 2) ^ (α i) * (ξ.ofLp i) ^ (2 * α i) := by
    intro i
    calc ((2 * Real.pi) ^ 2 * (ξ.ofLp i) ^ 2) ^ (α i)
        = ((2 * Real.pi) ^ 2) ^ (α i) * ((ξ.ofLp i) ^ 2) ^ (α i) := mul_pow _ _ _
      _ = ((2 * Real.pi) ^ 2) ^ (α i) * (ξ.ofLp i) ^ (2 * α i) := by
          rw [(pow_mul (ξ.ofLp i) 2 (α i)).symm]
  rw [norm_fourierSymbol_sq,
    prod_degVecList (f := fun i => (2 * Real.pi) ^ 2 * (ξ.ofLp i) ^ 2),
    Finset.prod_congr rfl (fun i _ => h1 i),
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_mul,
    Finset.prod_congr rfl (fun i _ => pow_two_mul_eq_norm_pow (ξ.ofLp i) (α i))]

/-- `S(ξ) := ∑_{|α| ≤ k} (2π)^{2|α|}∏_i‖ξ_i‖^{2α_i}`（`polySum` 的 `2π` 加权版）。 -/
noncomputable def polySumW (k : ℕ) (ξ : fourierEuc n) : ℝ :=
  ∑ α ∈ multiIndexBox (n := n) k,
    (2 * Real.pi) ^ (2 * ∑ i, α i) * ∏ i, ‖ξ.ofLp i‖ ^ (2 * α i)

/-- `polySum ≤ polySumW`（`(2π)^{2|α|} ≥ 1`）。 -/
theorem polySum_le_polySumW (k : ℕ) (ξ : fourierEuc n) :
    polySum k ξ ≤ polySumW (n := n) k ξ := by
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  rw [polySum_eq]
  refine Finset.sum_le_sum fun α hα => ?_
  have hsum : ∑ i, α i ≤ k := mem_multiIndexBox.mp hα
  have h1 : (1 : ℝ) ≤ (2 * Real.pi) ^ (2 * ∑ i, α i) := one_le_pow₀ hpi
  have h0 : (0 : ℝ) ≤ ∏ i, ‖ξ.ofLp i‖ ^ (2 * α i) :=
    Finset.prod_nonneg fun i _ => by positivity
  calc ∏ i, ‖ξ.ofLp i‖ ^ (2 * α i)
      = 1 * ∏ i, ‖ξ.ofLp i‖ ^ (2 * α i) := (one_mul _).symm
    _ ≤ (2 * Real.pi) ^ (2 * ∑ i, α i) * ∏ i, ‖ξ.ofLp i‖ ^ (2 * α i) :=
        mul_le_mul_of_nonneg_right h1 h0

/-- **逐点显式形式**：`∑_α ‖b_{is α}(ξ)‖² = (w_k(ξ)²)⁻¹ · polySumW(k,ξ)`。 -/
theorem sum_norm_hkQuotSymbol_sq_eq (k : ℕ) (ξ : fourierEuc n) :
    ∑ α ∈ (multiIndexBox (n := n) k).attach, ‖hkQuotSymbol k (degVecList α.1) ξ‖ ^ 2
      = (fourierWeight (k : ℝ) ξ ^ 2)⁻¹ * polySumW (n := n) k ξ := by
  have hterm : ∀ α : {α : Fin n → ℕ // α ∈ multiIndexBox (n := n) k},
      ‖hkQuotSymbol k (degVecList α.1) ξ‖ ^ 2
        = (fourierWeight (k : ℝ) ξ ^ 2)⁻¹ *
            ((2 * Real.pi) ^ (2 * ∑ i, α.1 i) * ∏ i, ‖ξ.ofLp i‖ ^ (2 * α.1 i)) := by
    intro α
    rw [norm_hkQuotSymbol_sq, norm_fourierSymbol_degVecList_sq, div_eq_mul_inv, mul_comm]
  rw [Finset.sum_congr rfl fun α _ => hterm α, ← Finset.mul_sum,
    Finset.sum_attach (s := multiIndexBox (n := n) k)
      (f := fun α => (2 * Real.pi) ^ (2 * ∑ i, α i) * ∏ i, ‖ξ.ofLp i‖ ^ (2 * α i))]
  rfl

/-- `Q² = (1+‖ξ‖^k)² ≤ C_{n,k}·polySumW`。 -/
theorem one_add_norm_pow_sq_le_polyConstUnif_mul_polySumW (k : ℕ) (ξ : fourierEuc n) :
    (1 + ‖ξ‖ ^ k) ^ 2 ≤ polyConstUnif n k * polySumW (n := n) k ξ :=
  le_trans (one_add_norm_pow_sq_le_polyConstUnif_mul_polySum n k ξ)
    (mul_le_mul_of_nonneg_left (polySum_le_polySumW k ξ) (le_of_lt (polyConstUnif_pos n k)))

/-- `(2^k)⁻¹ w_k(ξ)² ≤ (1+‖ξ‖^k)²`。 -/
theorem inv_two_pow_mul_fourierWeight_sq_le (k : ℕ) (ξ : fourierEuc n) :
    ((2 : ℝ) ^ k)⁻¹ * fourierWeight (k : ℝ) ξ ^ 2 ≤ (1 + ‖ξ‖ ^ k) ^ 2 := by
  have h := fourierWeight_sq_le (n := n) k ξ
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  calc ((2 : ℝ) ^ k)⁻¹ * fourierWeight (k : ℝ) ξ ^ 2
      ≤ ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (1 + ‖ξ‖ ^ k) ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h2k), one_mul]

/-- **反方向的逐点核心**：`(C_{n,k}·2^k)⁻¹ ≤ ∑_α ‖b_{is α}(ξ)‖²`。 -/
theorem inv_mul_le_sum_norm_hkQuotSymbol_sq (k : ℕ) (ξ : fourierEuc n) :
    (polyConstUnif n k * (2 : ℝ) ^ k)⁻¹
      ≤ ∑ α ∈ (multiIndexBox (n := n) k).attach, ‖hkQuotSymbol k (degVecList α.1) ξ‖ ^ 2 := by
  rw [sum_norm_hkQuotSymbol_sq_eq]
  have hw : (0 : ℝ) < fourierWeight (k : ℝ) ξ ^ 2 := pow_pos (fourierWeight_pos (k : ℝ) ξ) 2
  have hC : (0 : ℝ) < polyConstUnif n k := polyConstUnif_pos n k
  have hmain : ((2 : ℝ) ^ k)⁻¹ * fourierWeight (k : ℝ) ξ ^ 2
      ≤ polyConstUnif n k * polySumW (n := n) k ξ :=
    le_trans (inv_two_pow_mul_fourierWeight_sq_le k ξ)
      (one_add_norm_pow_sq_le_polyConstUnif_mul_polySumW k ξ)
  rw [show (polyConstUnif n k * (2 : ℝ) ^ k)⁻¹
      = (polyConstUnif n k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ from by rw [mul_inv, mul_comm]]
  rw [inv_mul_le_iff₀ hC]
  calc ((2 : ℝ) ^ k)⁻¹
      = (fourierWeight (k : ℝ) ξ ^ 2)⁻¹ *
          (((2 : ℝ) ^ k)⁻¹ * fourierWeight (k : ℝ) ξ ^ 2) := by
        rw [← mul_assoc, mul_comm ((fourierWeight (k : ℝ) ξ ^ 2)⁻¹) (((2 : ℝ) ^ k)⁻¹),
          mul_assoc, inv_mul_cancel₀ (ne_of_gt hw), mul_one]
    _ ≤ (fourierWeight (k : ℝ) ξ ^ 2)⁻¹ * (polyConstUnif n k * polySumW (n := n) k ξ) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = polyConstUnif n k *
          ((fourierWeight (k : ℝ) ξ ^ 2)⁻¹ * polySumW (n := n) k ξ) := by ring


/-! ### 反方向：积分化 -/

/-- `boxHkNormSq` 的 `ℝ≥0∞` 表示：
`ofReal(‖u‖²_{H^k,box}) = ∫⁻ (∑_α ‖b_{is α}(ξ)‖ₑ²)·‖𝓕(w_k𝓞(𝓕u))(ξ)‖ₑ²`。 -/
theorem ofReal_boxHkNormSq_eq_lintegral (k : ℕ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (h : MemWkpOn 2 k Set.univ u) :
    ENNReal.ofReal (boxHkNormSq (n := n) k h)
      = ∫⁻ ξ, (∑ α ∈ (multiIndexBox (n := n) k).attach,
            ‖hkQuotSymbol k (degVecList α.1) ξ‖ₑ ^ (2 : ℝ)) *
          ‖(⇑(𝓕 (hsBesselLp hu k h) : Lp ℂ 2 (volume : Measure (fourierEuc n)))) ξ‖ₑ ^
            (2 : ℝ) := by
  classical
  set V : Lp ℂ 2 (volume : Measure (fourierEuc n)) := 𝓕 (hsBesselLp hu k h) with hV
  have hVmeas : AEMeasurable (fun ξ : fourierEuc n => ‖(⇑V) ξ‖ₑ ^ (2 : ℝ)) volume :=
    AEMeasurable.pow (Lp.aestronglyMeasurable V).eNorm aemeasurable_const
  have hFmeas : ∀ α : {α : Fin n → ℕ // α ∈ multiIndexBox (n := n) k},
      Measurable (fun ξ : fourierEuc n => ‖hkQuotSymbol k (degVecList α.1) ξ‖ₑ ^ (2 : ℝ)) :=
    fun α =>
      Measurable.pow ((continuous_hkQuotSymbol k (degVecList α.1)).measurable.eNorm)
        measurable_const
  have hterm : ∀ α ∈ (multiIndexBox (n := n) k).attach,
      ENNReal.ofReal
          (‖wkpDerivLp (k := k) h ⟨degVecList α.1, mem_listsUpTo_degVecList α.2⟩‖ ^ 2)
        = ∫⁻ ξ, ‖hkQuotSymbol k (degVecList α.1) ξ‖ₑ ^ (2 : ℝ) * ‖(⇑V) ξ‖ₑ ^ (2 : ℝ) := by
    intro α _
    have hbV : ‖hkQuotLp (n := n) k ⟨degVecList α.1, mem_listsUpTo_degVecList α.2⟩ • V‖
        = ‖wkpDerivLp (k := k) h ⟨degVecList α.1, mem_listsUpTo_degVecList α.2⟩‖ :=
      norm_hkQuotLp_smul_fourier_eq (n := n) hu h _
    rw [← hbV, ← lintegral_eNorm_rpow_two_eq_ofReal_norm_sq,
      ← lintegral_mul_eNorm_sq_eq (n := n) k
        ⟨degVecList α.1, mem_listsUpTo_degVecList α.2⟩ V]
    exact lintegral_congr_ae (by
      filter_upwards [coeFn_hkQuotLp (n := n) k
        ⟨degVecList α.1, mem_listsUpTo_degVecList α.2⟩] with ξ hξ
      rw [hξ])
  have h12 : ENNReal.ofReal (boxHkNormSq (n := n) k h)
      = ∑ α ∈ (multiIndexBox (n := n) k).attach,
          ∫⁻ ξ, ‖hkQuotSymbol k (degVecList α.1) ξ‖ₑ ^ (2 : ℝ) * ‖(⇑V) ξ‖ₑ ^ (2 : ℝ) := by
    rw [boxHkNormSq, ENNReal.ofReal_sum_of_nonneg (fun α _ => by positivity)]
    exact Finset.sum_congr rfl hterm
  rw [h12]
  simp only [Finset.sum_mul]
  exact (lintegral_finset_sum _ _ fun α => (hFmeas α).aemeasurable.mul hVmeas).symm

/-- `∑_α ‖b_{is α}(ξ)‖ₑ² = ofReal(∑_α ‖b_{is α}(ξ)‖²)`。 -/
theorem sum_eNorm_sq_eq_ofReal_sum_norm_sq (k : ℕ) (ξ : fourierEuc n) :
    (∑ α ∈ (multiIndexBox (n := n) k).attach, ‖hkQuotSymbol k (degVecList α.1) ξ‖ₑ ^ (2 : ℝ))
      = ENNReal.ofReal (∑ α ∈ (multiIndexBox (n := n) k).attach,
          ‖hkQuotSymbol k (degVecList α.1) ξ‖ ^ 2) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun α _ => by positivity)]
  exact Finset.sum_congr rfl fun α _ => eNorm_rpow_two_eq_ofReal_norm_sq _

/-- **反方向范数不等式（多重指标盒版，统一常数）**：
`‖w_k𝓞(𝓕u)‖² ≤ C_{n,k}·2^k·‖u‖²_{H^k,box}`。 -/
theorem bessel_sq_le_polyConstUnif_mul_boxHkNormSq (k : ℕ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (h : MemWkpOn 2 k Set.univ u) :
    ‖hsBesselLp hu k h‖ ^ 2 ≤
      polyConstUnif n k * (2 : ℝ) ^ k * boxHkNormSq (n := n) k h := by
  classical
  set V : Lp ℂ 2 (volume : Measure (fourierEuc n)) := 𝓕 (hsBesselLp hu k h) with hV
  have hVn : ‖V‖ = ‖hsBesselLp hu k h‖ := by rw [hV, Lp.norm_fourier_eq]
  have hK : (0 : ℝ) < polyConstUnif n k * (2 : ℝ) ^ k := by
    have h1 : (0 : ℝ) < polyConstUnif n k := polyConstUnif_pos n k
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    exact mul_pos h1 h2
  have hkey := ofReal_boxHkNormSq_eq_lintegral (n := n) k hu h
  have hmono : ∫⁻ ξ, ENNReal.ofReal ((polyConstUnif n k * (2 : ℝ) ^ k)⁻¹) *
        ‖(⇑V) ξ‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ ξ, (∑ α ∈ (multiIndexBox (n := n) k).attach,
            ‖hkQuotSymbol k (degVecList α.1) ξ‖ₑ ^ (2 : ℝ)) * ‖(⇑V) ξ‖ₑ ^ (2 : ℝ) := by
    refine lintegral_mono fun ξ => ?_
    have h1 : ENNReal.ofReal ((polyConstUnif n k * (2 : ℝ) ^ k)⁻¹)
        ≤ ∑ α ∈ (multiIndexBox (n := n) k).attach,
            ‖hkQuotSymbol k (degVecList α.1) ξ‖ₑ ^ (2 : ℝ) := by
      rw [sum_eNorm_sq_eq_ofReal_sum_norm_sq]
      exact ENNReal.ofReal_le_ofReal (inv_mul_le_sum_norm_hkQuotSymbol_sq (n := n) k ξ)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hL : ∫⁻ ξ, ENNReal.ofReal ((polyConstUnif n k * (2 : ℝ) ^ k)⁻¹) *
        ‖(⇑V) ξ‖ₑ ^ (2 : ℝ)
      = ENNReal.ofReal ((polyConstUnif n k * (2 : ℝ) ^ k)⁻¹ * ‖V‖ ^ 2) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_eNorm_rpow_two_eq_ofReal_norm_sq, ENNReal.ofReal_mul (by positivity)]
  have hfin : ENNReal.ofReal ((polyConstUnif n k * (2 : ℝ) ^ k)⁻¹ * ‖V‖ ^ 2)
      ≤ ENNReal.ofReal (boxHkNormSq (n := n) k h) := by
    rw [hkey]
    calc ENNReal.ofReal ((polyConstUnif n k * (2 : ℝ) ^ k)⁻¹ * ‖V‖ ^ 2)
        = ∫⁻ ξ, ENNReal.ofReal ((polyConstUnif n k * (2 : ℝ) ^ k)⁻¹) *
            ‖(⇑V) ξ‖ₑ ^ (2 : ℝ) := hL.symm
      _ ≤ ∫⁻ ξ, (∑ α ∈ (multiIndexBox (n := n) k).attach,
            ‖hkQuotSymbol k (degVecList α.1) ξ‖ₑ ^ (2 : ℝ)) * ‖(⇑V) ξ‖ₑ ^ (2 : ℝ) := hmono
  have hreal : (polyConstUnif n k * (2 : ℝ) ^ k)⁻¹ * ‖V‖ ^ 2 ≤ boxHkNormSq (n := n) k h :=
    (ENNReal.ofReal_le_ofReal_iff (boxHkNormSq_nonneg k)).mp hfin
  rw [hVn] at hreal
  calc ‖hsBesselLp hu k h‖ ^ 2
      = (polyConstUnif n k * (2 : ℝ) ^ k) *
          ((polyConstUnif n k * (2 : ℝ) ^ k)⁻¹ * ‖hsBesselLp hu k h‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hK), one_mul]
    _ ≤ (polyConstUnif n k * (2 : ℝ) ^ k) * boxHkNormSq (n := n) k h :=
        mul_le_mul_of_nonneg_left hreal (le_of_lt hK)
    _ = polyConstUnif n k * (2 : ℝ) ^ k * boxHkNormSq (n := n) k h := rfl

/-! ### 定理 5.28：双边等价，单一常数 -/

/-- `max{2^k, (2π)^{2k}}` 的单一常数盒：`K_{n,k} = C_{n,k}·max{2^k, (2π)^{2k}}`。 -/
noncomputable def hkBoxConst (n k : ℕ) : ℝ :=
  polyConstUnif n k * max ((2 : ℝ) ^ k) ((2 * Real.pi) ^ (2 * k))

theorem hkBoxConst_pos (n k : ℕ) : 0 < hkBoxConst n k := by
  have h1 : (0 : ℝ) < polyConstUnif n k := polyConstUnif_pos n k
  have h2 : (0 : ℝ) < max ((2 : ℝ) ^ k) ((2 * Real.pi) ^ (2 * k)) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) (le_max_left _ _)
  exact mul_pos h1 h2

/-- `C_{n,k}·2^k ≤ K_{n,k}`。 -/
theorem polyConstUnif_mul_two_pow_le_hkBoxConst (n k : ℕ) :
    polyConstUnif n k * (2 : ℝ) ^ k ≤ hkBoxConst n k := by
  have hC : (0 : ℝ) ≤ polyConstUnif n k := le_of_lt (polyConstUnif_pos n k)
  rw [hkBoxConst]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hC

/-- `C_{n,k}(2π)^{2k} ≤ K_{n,k}`。 -/
theorem polyConstUnif_mul_two_pi_pow_le_hkBoxConst (n k : ℕ) :
    polyConstUnif n k * (2 * Real.pi) ^ (2 * k) ≤ hkBoxConst n k := by
  have hC : (0 : ℝ) ≤ polyConstUnif n k := le_of_lt (polyConstUnif_pos n k)
  rw [hkBoxConst]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hC

/-- **定理 5.28（双重指标盒版，单一常数 `K_{n,k}`）**：
`‖w_k𝓞(𝓕u)‖` 与 `‖u‖_{H^k,box}` 由同一个只依赖 `n,k` 的常数双向控制。 -/
theorem boxHkNormSq_equiv_bessel_sq (k : ℕ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (h : MemWkpOn 2 k Set.univ u) :
    (hkBoxConst n k)⁻¹ * boxHkNormSq (n := n) k h ≤ ‖hsBesselLp hu k h‖ ^ 2 ∧
      ‖hsBesselLp hu k h‖ ^ 2 ≤ hkBoxConst n k * boxHkNormSq (n := n) k h := by
  have hK : (0 : ℝ) < hkBoxConst n k := hkBoxConst_pos n k
  constructor
  · -- 下界：`boxSum ≤ C(2π)^{2k}‖V‖²`，再除以 `C(2π)^{2k} ≥ ...`
    have hf := boxHkNormSq_le_polyConstUnif_mul_bessel_sq (n := n) k hu h
    have hpi : (0 : ℝ) < (2 * Real.pi) ^ (2 * k) := by positivity
    have hCpos : (0 : ℝ) < polyConstUnif n k := polyConstUnif_pos n k
    have h1 : (polyConstUnif n k * (2 * Real.pi) ^ (2 * k))⁻¹
        * boxHkNormSq (n := n) k h ≤ ‖hsBesselLp hu k h‖ ^ 2 := by
      rw [inv_mul_le_iff₀ (by positivity : (0:ℝ) < polyConstUnif n k * (2 * Real.pi) ^ (2 * k))]
      exact hf
    have hle : (hkBoxConst n k)⁻¹ ≤
        (polyConstUnif n k * (2 * Real.pi) ^ (2 * k))⁻¹ := by
      have h := one_div_le_one_div_of_le (by positivity :
        (0:ℝ) < polyConstUnif n k * (2 * Real.pi) ^ (2 * k))
        (polyConstUnif_mul_two_pi_pow_le_hkBoxConst n k)
      simpa [one_div] using h
    exact le_trans (mul_le_mul_of_nonneg_right hle (boxHkNormSq_nonneg k)) h1
  · -- 上界
    have hr := bessel_sq_le_polyConstUnif_mul_boxHkNormSq (n := n) k hu h
    exact le_trans hr
      (mul_le_mul_of_nonneg_right (polyConstUnif_mul_two_pow_le_hkBoxConst n k)
        (boxHkNormSq_nonneg k))


/-- **定理 5.28（开方形式）**：`K_{n,k} = hkBoxConst n k`，
$$\frac{1}{\sqrt{K_{n,k}}}\,\|u\|_{H^k,\mathrm{box}}\ \le\
\bigl\|w_k\widehat u\bigr\|_{L^2}\ \le\ \sqrt{K_{n,k}}\,\|u\|_{H^k,\mathrm{box}} .$$ -/
theorem inv_sqrt_hkBoxConst_mul_sqrt_le_bessel (k : ℕ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (h : MemWkpOn 2 k Set.univ u) :
    (Real.sqrt (hkBoxConst n k))⁻¹ * Real.sqrt (boxHkNormSq (n := n) k h)
        ≤ ‖hsBesselLp hu k h‖ ∧
      ‖hsBesselLp hu k h‖ ≤ Real.sqrt (hkBoxConst n k) * Real.sqrt (boxHkNormSq (n := n) k h) := by
  have hK : (0 : ℝ) < hkBoxConst n k := hkBoxConst_pos n k
  obtain ⟨h1, h2⟩ := boxHkNormSq_equiv_bessel_sq (n := n) k hu h
  constructor
  · -- `K⁻¹B ≤ V²` ⟹ `√B ≤ √K·V` ⟹ `(√K)⁻¹√B ≤ V`
    have hB : boxHkNormSq (n := n) k h ≤ hkBoxConst n k * ‖hsBesselLp hu k h‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hK)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hK), one_mul] at hm
    have hs : Real.sqrt (boxHkNormSq (n := n) k h)
        ≤ Real.sqrt (hkBoxConst n k) * ‖hsBesselLp hu k h‖ := by
      have h2' : Real.sqrt (boxHkNormSq (n := n) k h)
          ≤ Real.sqrt (hkBoxConst n k * ‖hsBesselLp hu k h‖ ^ 2) := Real.sqrt_le_sqrt hB
      rwa [Real.sqrt_mul (le_of_lt hK), Real.sqrt_sq (norm_nonneg _)] at h2'
    calc (Real.sqrt (hkBoxConst n k))⁻¹ * Real.sqrt (boxHkNormSq (n := n) k h)
        ≤ (Real.sqrt (hkBoxConst n k))⁻¹ *
            (Real.sqrt (hkBoxConst n k) * ‖hsBesselLp hu k h‖) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = ‖hsBesselLp hu k h‖ := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hK)), one_mul]
  · calc ‖hsBesselLp hu k h‖ = Real.sqrt (‖hsBesselLp hu k h‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (hkBoxConst n k * boxHkNormSq (n := n) k h) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt (hkBoxConst n k) * Real.sqrt (boxHkNormSq (n := n) k h) :=
          Real.sqrt_mul (le_of_lt hK) _


end

end LeanProject.PDE
