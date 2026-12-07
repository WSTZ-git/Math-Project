import Mathlib
import MathNote.PDE.Fourier.FourierHs

/-!
# `lemma:多项式等价`：多重指标单项式平方和的双边估计

对应 LaTeX `Chapter-05/section-08.tex` 的 `\label{lemma:多项式等价}`
（`eq:多项式等价` 与 `eq:多项式等价-常数`）：

$$A_{n,k}\bigl(1+\|\xi\|^k\bigr)^{2}\ \le\ \sum_{|\alpha|\le k}|\xi^{\alpha}|^{2}
\ \le\ B_{n,k}\bigl(1+\|\xi\|^k\bigr)^{2},$$

其中 $B_{n,k}:=2^{2k}N_{n,k}$，$A_{n,k}:=\dfrac{1}{1+\sqrt{k!}+k!}$。

## 表示约定

* 多重指标用**次数向量** `Fin n → ℕ` 表示，`|\alpha| = \sum_i \alpha_i`。
  这与 `WeakDeriv/Sobolev.lean` 中迭代弱导数所用的方向列表
  `MultiIndex n = List (Fin n)` 不同：后者带重复与顺序，前者是纯粹的次数分布。
* `\xi` 是频率变量（本工程用 mathlib 的 `Real.fourierIntegral`，约定
  `\int e^{-2\pi i\,\xi\cdot x}`，见 `Fourier/Fourier.lean`）；
  `|\xi^\alpha|` 记作 `monomialAbs ξ α`。

## 关于 `k = 0` 的说明

LaTeX 的证明中用到 `P(y)\ge 1+X`（`P=\sum_{|\alpha|\le k}`，`X=\sum_{|\alpha|=k}`），
这一步在 `k=0` 时失效：此时 `P\equiv 1`、`X\equiv 1`，`1+X=2>P`。
因此 `A_{n,k}=\frac{1}{1+\sqrt{k!}+k!}` 的下界只在 `k\ge 1` 成立
（见 `polyConstA_mul_sq_le_polySum`）；`k=0` 时精确取值为 `P\equiv1`、`Q\equiv4`，
可用的常数是 `\frac14`（见 `polySum_zero`）。

但下游实际使用的是**统一形式**
`(1+\|\xi\|^k)^2 \le 2(1+k!)\,P(\xi)`，
它对一切 `k\ge0` 成立（见 `one_add_norm_pow_sq_le_two_mul_factorial_mul_polySum`），
并且在 `k\ge1` 时由上面的 `A_{n,k}` 推出（因为 `1+\sqrt{k!}+k!\le 2(1+k!)`）。

## 按阶数分组与 `|y|^{2k}`（笔记无对应 remark，已形式化，见下）

笔记中**没有** `remark:ch05-阶数分组` 这一环境。相关的数学内容是
`lemma:多项式等价` 证明的 Step 2（`section-08.tex:410--448`）：那里用 `eq:齐次控制`
（`section-08.tex:423`）
$$
|y|^{2k}=\sum_{|\alpha|=k}\frac{k!}{\alpha!}|y^{\alpha}|^{2}\le k!\sum_{|\alpha|=k}|y^{\alpha}|^{2}
$$
把 `|y|^{2k}` 与按阶数分组的和 `\sum_{|\alpha|=k}|y^\alpha|^2` 联系起来；后者的系数
`k!/\alpha!` 并非全为 `1`，故按阶数分组的和一般**不等于** `|y|^{2k}`（数值反例见下方
`orderGrouping_counterexample`），凡涉及 `H^k` 范数的等式必须按多重指标分组写。

**已形式化的部分**：

* 逐项控制 `|\xi^\alpha| \le (1+\|\xi\|^k)`：`monomialAbs_le_one_add_norm_pow`；
* 反方向的定量控制 `\|\xi\|^{2k} \le k!\,\sum_{|\alpha|=k}|\xi^\alpha|^2`
  （即 LaTeX 中「反方向的不等式由 `eq:齐次控制` 给出」一句）：
  `le_factorial_mul_polyLevelSum`、`norm_pow_le_sqrt_factorial_mul_polyLevelSum`；
* 数值反例本身（`n=2`、`k=2`、`y=(1,1)`）：`orderGrouping_counterexample`（本文件末尾）。

**数值反例（已形式化）**：LaTeX 给出的具体数值反例
（`n=2`、`k=2`、`y=(1,1)` 时 `\sum_{|\alpha|=2}|y^\alpha|^2=3<4=|y|^4`）是一个两次
具体的有限求和/范数计算，现写成定理 `orderGrouping_counterexample`（本文件末尾）：
`polyLevelSum 2 !₂[1,1] = 3`、`‖!₂[1,1]‖^4 = 4`，且两者**不相等**。
它是「等号一般不成立」的**举例**，不影响任何下游定理的使用（下游全部用
按多重指标分组的 `polySum`）。

## 主要声明

* `multiIndexLevel`、`multiIndexBox`、`multiIndexCount` ↔ `\sum_{|\alpha|\le k}` 的指标集与 `N_{n,k}`；
* `monomialAbs`、`polySum`、`polyLevelSum` ↔ `|\xi^\alpha|`、`P(\xi)`、`\sum_{|\alpha|=k}|\xi^\alpha|^2`；
* `monomialAbs_le_one_add_norm_pow` ↔ `eq:多项式等价` 上界证明的第一步 `|y^\alpha|\le1+|y|^k`；
* `le_factorial_mul_polyLevelSum` ↔ `eq:齐次控制`（`|y|^{2k}\le k!\sum_{|\alpha|=k}|y^\alpha|^2`）；
* `polySum_le_card_mul`、`polySum_le_polyConstB_mul_sq` ↔ `eq:多项式等价` 上界；
* `one_add_polyLevelSum_le_polySum` ↔ 证明中的 `P(y)\ge 1+X`（`k\ge1`）；
* `polyConstA_mul_sq_le_polySum` ↔ `eq:多项式等价` 下界（`k\ge1`）；
* `fourierWeight_sq_le`、`one_add_norm_pow_sq_le_four_mul_fourierWeight_sq`
  ↔ `eq:Fourier-Hk-222`、`eq:Fourier-Hk-211`；
* `orderGrouping_counterexample`：`|y|^{2k} ≠ ∑_{|α|=k}|y^α|²` 的数值反例
  （`n=2`、`k=2`、`y=(1,1)`：`3 < 4`；笔记无独立环境，对应 `eq:齐次控制`，
  `section-08.tex:423`）。
-/

open Finset MeasureTheory
open scoped ENNReal

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ### 多重指标的有限盒 -/

/-- 阶数恰为 `m` 的多重指标集合（`Fin n → ℕ` 上的次数向量）。 -/
def multiIndexLevel (m : ℕ) : Finset (Fin n → ℕ) := Finset.piAntidiag Finset.univ m

/-- 阶数不超过 `k` 的多重指标盒，即 `\sum_{|\alpha|\le k}` 的指标集。 -/
def multiIndexBox (k : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.range (k + 1)).biUnion fun m => multiIndexLevel (n := n) m

theorem mem_multiIndexLevel {m : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndexLevel (n := n) m ↔ ∑ i, α i = m := by
  simp [multiIndexLevel, Finset.mem_piAntidiag]

theorem mem_multiIndexBox {k : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndexBox (n := n) k ↔ ∑ i, α i ≤ k := by
  rw [multiIndexBox, Finset.mem_biUnion]
  constructor
  · rintro ⟨m, hm, hα⟩
    rw [Finset.mem_range] at hm
    rw [mem_multiIndexLevel] at hα
    omega
  · intro h
    exact ⟨∑ i, α i, by rw [Finset.mem_range]; omega, by rw [mem_multiIndexLevel]⟩

theorem multiIndexLevel_subset_box {m k : ℕ} (hmk : m ≤ k) :
    multiIndexLevel (n := n) m ⊆ multiIndexBox (n := n) k := by
  intro α hα
  rw [mem_multiIndexBox, mem_multiIndexLevel] at *
  omega

theorem zero_mem_multiIndexBox (k : ℕ) : (0 : Fin n → ℕ) ∈ multiIndexBox (n := n) k := by
  rw [mem_multiIndexBox]
  simp

theorem zero_notMem_multiIndexLevel {k : ℕ} (hk : 1 ≤ k) :
    (0 : Fin n → ℕ) ∉ multiIndexLevel (n := n) k := by
  intro h
  have h1 := mem_multiIndexLevel.mp h
  have h2 : (0 : ℕ) = k := by simpa using h1
  omega

theorem multiIndexBox_zero : multiIndexBox (n := n) 0 = {(0 : Fin n → ℕ)} := by
  ext α
  rw [mem_multiIndexBox, Finset.mem_singleton]
  constructor
  · intro h
    have hsum : ∑ i, α i = 0 := Nat.eq_zero_of_le_zero h
    funext i
    have h1 : α i ≤ ∑ j, α j :=
      Finset.single_le_sum (f := α) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Pi.zero_apply]
    omega
  · rintro rfl
    simp

/-- 满足 `|\alpha|\le k` 的多重指标个数 `N_{n,k}`
（LaTeX `remark:ch05-Hk-与Wk2`、`eq:多项式等价-常数` 中的记号）。 -/
def multiIndexCount (k : ℕ) : ℕ := (multiIndexBox (n := n) k).card

/-! ### 单项式的模与 `P(\xi)` -/

/-- `|\xi^\alpha| = \prod_i |\xi_i|^{\alpha_i}`。 -/
def monomialAbs (ξ : fourierEuc n) (α : Fin n → ℕ) : ℝ := ∏ i, ‖ξ i‖ ^ (α i)

/-- `P(\xi) = \sum_{|\alpha|\le k}|\xi^\alpha|^2`（`eq:多项式等价` 左端被加项之和）。 -/
def polySum (k : ℕ) (ξ : fourierEuc n) : ℝ :=
  ∑ α ∈ multiIndexBox (n := n) k, (monomialAbs ξ α) ^ 2

/-- 齐次层 `X(\xi) = \sum_{|\alpha| = k}|\xi^\alpha|^2`。 -/
def polyLevelSum (k : ℕ) (ξ : fourierEuc n) : ℝ :=
  ∑ α ∈ multiIndexLevel (n := n) k, ∏ i, ‖ξ i‖ ^ (2 * α i)

theorem monomialAbs_nonneg (ξ : fourierEuc n) (α : Fin n → ℕ) : 0 ≤ monomialAbs ξ α :=
  Finset.prod_nonneg fun i _ => by positivity

/-- `|\xi^\alpha|^2 = \prod_i |\xi_i|^{2\alpha_i}`。 -/
theorem monomialAbs_sq (ξ : fourierEuc n) (α : Fin n → ℕ) :
    (monomialAbs ξ α) ^ 2 = ∏ i, ‖ξ i‖ ^ (2 * α i) := by
  rw [monomialAbs, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, Nat.mul_comm]

theorem polySum_eq (k : ℕ) (ξ : fourierEuc n) :
    polySum k ξ = ∑ α ∈ multiIndexBox (n := n) k, ∏ i, ‖ξ i‖ ^ (2 * α i) := by
  rw [polySum]
  exact Finset.sum_congr rfl fun α _ => monomialAbs_sq ξ α

theorem polyLevelSum_nonneg (k : ℕ) (ξ : fourierEuc n) : 0 ≤ polyLevelSum k ξ :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => by positivity

/-- `P(\xi)\ge 1`：零阶项 `\alpha = 0` 贡献 `1`。 -/
theorem one_le_polySum (k : ℕ) (ξ : fourierEuc n) : 1 ≤ polySum k ξ := by
  rw [polySum_eq]
  have hmem := zero_mem_multiIndexBox (n := n) k
  have hterm : ∏ i, ‖ξ i‖ ^ (2 * (0 : Fin n → ℕ) i) = 1 := by simp
  calc (1 : ℝ) = ∏ i, ‖ξ i‖ ^ (2 * (0 : Fin n → ℕ) i) := hterm.symm
    _ ≤ ∑ α ∈ multiIndexBox (n := n) k, ∏ i, ‖ξ i‖ ^ (2 * α i) :=
        Finset.single_le_sum (f := fun α => ∏ i, ‖ξ i‖ ^ (2 * α i))
          (fun α _ => Finset.prod_nonneg fun i _ => by positivity) hmem

theorem polySum_nonneg (k : ℕ) (ξ : fourierEuc n) : 0 ≤ polySum k ξ :=
  le_trans zero_le_one (one_le_polySum k ξ)

/-- `P(\xi)\ge 1+X(\xi)`（`k\ge1`）：零阶项与 `k` 阶齐次层不相交。

对应 LaTeX `eq:多项式等价` 下界证明中的 `P(y)\ge 1+X`。 -/
theorem one_add_polyLevelSum_le_polySum {k : ℕ} (hk : 1 ≤ k) (ξ : fourierEuc n) :
    1 + polyLevelSum k ξ ≤ polySum k ξ := by
  have hnotmem := zero_notMem_multiIndexLevel (n := n) hk
  have hsub : insert (0 : Fin n → ℕ) (multiIndexLevel (n := n) k) ⊆ multiIndexBox (n := n) k := by
    intro α hα
    rcases Finset.mem_insert.mp hα with rfl | hα
    · exact zero_mem_multiIndexBox k
    · exact multiIndexLevel_subset_box le_rfl hα
  have hsplit : ∑ α ∈ insert (0 : Fin n → ℕ) (multiIndexLevel (n := n) k),
        ∏ i, ‖ξ i‖ ^ (2 * α i)
      = 1 + ∑ α ∈ multiIndexLevel (n := n) k, ∏ i, ‖ξ i‖ ^ (2 * α i) := by
    rw [Finset.sum_insert hnotmem]
    congr 1
    simp
  rw [polyLevelSum]
  calc (1 : ℝ) + ∑ α ∈ multiIndexLevel (n := n) k, ∏ i, ‖ξ i‖ ^ (2 * α i)
      = ∑ α ∈ insert (0 : Fin n → ℕ) (multiIndexLevel (n := n) k),
          ∏ i, ‖ξ i‖ ^ (2 * α i) := hsplit.symm
    _ ≤ ∑ α ∈ multiIndexBox (n := n) k, ∏ i, ‖ξ i‖ ^ (2 * α i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ => Finset.prod_nonneg fun i _ => by positivity
    _ = polySum k ξ := (polySum_eq k ξ).symm

/-! ### 上界：`|\xi^\alpha| \le 1 + \|\xi\|^k` -/

theorem norm_apply_le_norm (ξ : fourierEuc n) (i : Fin n) : ‖ξ i‖ ≤ ‖ξ‖ := by
  have h1 : (ξ i) ^ 2 ≤ ∑ j, (ξ j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (ξ j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← EuclideanSpace.real_norm_sq_eq] at h1
  have h2 : ‖ξ i‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; exact h1
  have h3 := sq_le_sq.mp h2
  simpa using h3

/-- `|\xi^\alpha| \le 1+\|\xi\|^k`（当 `|\alpha|\le k`）。

对应 LaTeX `eq:多项式等价` 上界证明的第一步。 -/
theorem monomialAbs_le_one_add_norm_pow {k : ℕ} {α : Fin n → ℕ} (hα : ∑ i, α i ≤ k)
    (ξ : fourierEuc n) : monomialAbs ξ α ≤ 1 + ‖ξ‖ ^ k := by
  have h₁ : monomialAbs ξ α ≤ ‖ξ‖ ^ (∑ i, α i) := by
    rw [monomialAbs]
    calc ∏ i, ‖ξ i‖ ^ (α i) ≤ ∏ i, ‖ξ‖ ^ (α i) := by
          gcongr
          exact norm_apply_le_norm ξ i
      _ = ‖ξ‖ ^ (∑ i, α i) := by rw [Finset.prod_pow_eq_pow_sum]
  have h₂ : ‖ξ‖ ^ (∑ i, α i) ≤ 1 + ‖ξ‖ ^ k := by
    have hk : (0 : ℝ) ≤ ‖ξ‖ ^ k := pow_nonneg (norm_nonneg _) k
    rcases le_or_gt ‖ξ‖ 1 with h | h
    · have hle : ‖ξ‖ ^ (∑ i, α i) ≤ 1 := pow_le_one₀ (norm_nonneg _) h
      linarith
    · have hle : ‖ξ‖ ^ (∑ i, α i) ≤ ‖ξ‖ ^ k := pow_le_pow_right₀ h.le hα
      linarith
  linarith

/-- `P(\xi) \le N_{n,k}(1+\|\xi\|^k)^2`（`eq:多项式等价` 上界，紧常数形式）。 -/
theorem polySum_le_card_mul (k : ℕ) (ξ : fourierEuc n) :
    polySum k ξ ≤ (multiIndexCount (n := n) k : ℝ) * (1 + ‖ξ‖ ^ k) ^ 2 := by
  have hterm : ∀ α ∈ multiIndexBox (n := n) k,
      (monomialAbs ξ α) ^ 2 ≤ (1 + ‖ξ‖ ^ k) ^ 2 := by
    intro α hα
    have h1 : monomialAbs ξ α ≤ 1 + ‖ξ‖ ^ k :=
      monomialAbs_le_one_add_norm_pow (mem_multiIndexBox.mp hα) ξ
    have h0 : (0 : ℝ) ≤ monomialAbs ξ α := monomialAbs_nonneg ξ α
    have h2 : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ k := by positivity
    nlinarith [h0, h1, h2]
  calc polySum k ξ ≤ ∑ _α ∈ multiIndexBox (n := n) k, (1 + ‖ξ‖ ^ k) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (multiIndexCount (n := n) k : ℝ) * (1 + ‖ξ‖ ^ k) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, multiIndexCount]

/-! ### 多项定理：`\|\xi\|^{2k} \le k!\sum_{|\alpha|=k}|\xi^\alpha|^2` -/

theorem one_le_prod_factorial (x : Fin n → ℕ) : (1 : ℕ) ≤ ∏ i, Nat.factorial (x i) := by
  have h : (0 : ℕ) < ∏ i, Nat.factorial (x i) :=
    Finset.prod_pos fun i _ => Nat.factorial_pos (x i)
  omega

/-- 多项系数不超过 `k!`（当 `|\alpha| = k`）。 -/
theorem multinomial_le_factorial {k : ℕ} {α : Fin n → ℕ} (hα : ∑ i, α i = k) :
    Nat.multinomial Finset.univ α ≤ Nat.factorial k := by
  have hspec := Nat.multinomial_spec (s := Finset.univ) (f := α)
  rw [show Finset.univ.sum α = k from hα] at hspec
  have hle : Nat.multinomial Finset.univ α * ∏ i, Nat.factorial (α i) = Nat.factorial k := by
    rw [mul_comm]; exact hspec
  calc Nat.multinomial Finset.univ α = Nat.multinomial Finset.univ α * 1 := (Nat.mul_one _).symm
    _ ≤ Nat.multinomial Finset.univ α * ∏ i, Nat.factorial (α i) :=
        Nat.mul_le_mul_left _ (one_le_prod_factorial (n := n) α)
    _ = Nat.factorial k := hle

set_option maxHeartbeats 2000000 in
/-- **齐次控制**（LaTeX `eq:齐次控制`）：
`\|\xi\|^{2k} = (\sum_j \xi_j^2)^k \le k!\sum_{|\alpha|=k}|\xi^\alpha|^2`。 -/
theorem le_factorial_mul_polyLevelSum (k : ℕ) (ξ : fourierEuc n) :
    ‖ξ‖ ^ (2 * k) ≤ (Nat.factorial k : ℝ) * polyLevelSum k ξ := by
  have hpow : ‖ξ‖ ^ (2 * k) = (∑ i : Fin n, (ξ i) ^ 2) ^ k := by
    rw [pow_mul, EuclideanSpace.real_norm_sq_eq]
  have hmult := Finset.sum_pow_eq_sum_piAntidiag (s := (Finset.univ : Finset (Fin n)))
    (f := fun i : Fin n => (ξ i) ^ 2) (n := k)
  rw [hpow, hmult]
  have hterm : ∀ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
      (Nat.multinomial Finset.univ α : ℝ) * ∏ i, ((ξ i) ^ 2) ^ (α i)
        ≤ (Nat.factorial k : ℝ) * ∏ i, ‖ξ i‖ ^ (2 * α i) := by
    intro α hα
    have hα' : ∑ i, α i = k := by
      simpa using (Finset.mem_piAntidiag.mp hα).1
    have hmult' : (Nat.multinomial Finset.univ α : ℝ) ≤ (Nat.factorial k : ℝ) := by
      exact_mod_cast multinomial_le_factorial (n := n) hα'
    have hprod : (∏ i, ((ξ i) ^ 2) ^ (α i)) = ∏ i, ‖ξ i‖ ^ (2 * α i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have h2 : ‖ξ i‖ ^ (2 * α i) = ((ξ i) ^ 2) ^ (α i) := by
        rw [pow_mul, Real.norm_eq_abs, sq_abs]
      rw [h2]
    rw [hprod]
    exact mul_le_mul_of_nonneg_right hmult' (Finset.prod_nonneg fun i _ => by positivity)
  calc ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
        (Nat.multinomial Finset.univ α : ℝ) * ∏ i, ((ξ i) ^ 2) ^ (α i)
      ≤ ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
          (Nat.factorial k : ℝ) * ∏ i, ‖ξ i‖ ^ (2 * α i) := Finset.sum_le_sum hterm
    _ = (Nat.factorial k : ℝ) *
          ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
            ∏ i, ‖ξ i‖ ^ (2 * α i) := by rw [Finset.mul_sum]
    _ = (Nat.factorial k : ℝ) * polyLevelSum k ξ := by rw [polyLevelSum, multiIndexLevel]

/-! ### 下界 -/

/-- `2\sqrt{X} \le 1+X`（`X\ge 0`）。 -/
theorem two_mul_sqrt_le_one_add {X : ℝ} (hX : 0 ≤ X) : 2 * Real.sqrt X ≤ 1 + X := by
  nlinarith [sq_nonneg (1 - Real.sqrt X), Real.sq_sqrt hX, Real.sqrt_nonneg X]

/-- `\|\xi\|^k \le \sqrt{k!\,X}`，其中 `X = \sum_{|\alpha|=k}|\xi^\alpha|^2`。 -/
theorem norm_pow_le_sqrt_factorial_mul_polyLevelSum (k : ℕ) (ξ : fourierEuc n) :
    ‖ξ‖ ^ k ≤ Real.sqrt ((Nat.factorial k : ℝ) * polyLevelSum k ξ) := by
  have hmain := le_factorial_mul_polyLevelSum (n := n) k ξ
  have hsq : ‖ξ‖ ^ k = Real.sqrt ((‖ξ‖ ^ k) ^ 2) :=
    (Real.sqrt_sq (pow_nonneg (norm_nonneg ξ) k)).symm
  rw [hsq]
  apply Real.sqrt_le_sqrt
  rw [sq]
  calc ‖ξ‖ ^ k * ‖ξ‖ ^ k = ‖ξ‖ ^ (2 * k) := by rw [← pow_add]; congr 1; ring
    _ ≤ (Nat.factorial k : ℝ) * polyLevelSum k ξ := hmain

set_option maxHeartbeats 2000000 in
/-- **`lemma:多项式等价` 的下界**（`k\ge1`）：
`A_{n,k}(1+\|\xi\|^k)^2 \le P(\xi)`，`A_{n,k} = 1/(1+\sqrt{k!}+k!)`。 -/
theorem polyConstA_mul_sq_le_polySum {k : ℕ} (hk : 1 ≤ k) (ξ : fourierEuc n) :
    (1 / (1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ))) *
        (1 + ‖ξ‖ ^ k) ^ 2 ≤ polySum k ξ := by
  have hK0 : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := by positivity
  have hS0 : (0 : ℝ) ≤ Real.sqrt (Nat.factorial k : ℝ) := Real.sqrt_nonneg _
  have ht0 : (0 : ℝ) ≤ ‖ξ‖ ^ k := pow_nonneg (norm_nonneg ξ) k
  have hX0 : (0 : ℝ) ≤ polyLevelSum k ξ := polyLevelSum_nonneg k ξ
  have h1X : 1 + polyLevelSum k ξ ≤ polySum k ξ := one_add_polyLevelSum_le_polySum hk ξ
  have ht : ‖ξ‖ ^ k ≤ Real.sqrt (Nat.factorial k : ℝ) * Real.sqrt (polyLevelSum k ξ) := by
    have h := norm_pow_le_sqrt_factorial_mul_polyLevelSum (n := n) k ξ
    rwa [Real.sqrt_mul hK0] at h
  have ht2 : ‖ξ‖ ^ k * ‖ξ‖ ^ k ≤ (Nat.factorial k : ℝ) * polyLevelSum k ξ := by
    have h := le_factorial_mul_polyLevelSum (n := n) k ξ
    rw [show ‖ξ‖ ^ k * ‖ξ‖ ^ k = ‖ξ‖ ^ (2 * k) from by rw [← pow_add]; congr 1; ring]
    exact h
  have htwo : 2 * Real.sqrt (polyLevelSum k ξ) ≤ 1 + polyLevelSum k ξ :=
    two_mul_sqrt_le_one_add hX0
  have hSX : (0 : ℝ) ≤ Real.sqrt (Nat.factorial k : ℝ) * polyLevelSum k ξ :=
    mul_nonneg hS0 hX0
  have hstep1 : 2 * ‖ξ‖ ^ k ≤ Real.sqrt (Nat.factorial k : ℝ) * (1 + polyLevelSum k ξ) := by
    have ha : 2 * ‖ξ‖ ^ k
        ≤ 2 * (Real.sqrt (Nat.factorial k : ℝ) * Real.sqrt (polyLevelSum k ξ)) := by linarith
    have hb : 2 * (Real.sqrt (Nat.factorial k : ℝ) * Real.sqrt (polyLevelSum k ξ))
        = Real.sqrt (Nat.factorial k : ℝ) * (2 * Real.sqrt (polyLevelSum k ξ)) := by ring
    have hc : Real.sqrt (Nat.factorial k : ℝ) * (2 * Real.sqrt (polyLevelSum k ξ))
        ≤ Real.sqrt (Nat.factorial k : ℝ) * (1 + polyLevelSum k ξ) :=
      mul_le_mul_of_nonneg_left htwo hS0
    linarith
  have hmain : (1 + ‖ξ‖ ^ k) ^ 2
      ≤ (1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ)) *
          (1 + polyLevelSum k ξ) := by
    have hexp : (1 + ‖ξ‖ ^ k) ^ 2 = 1 + 2 * ‖ξ‖ ^ k + ‖ξ‖ ^ k * ‖ξ‖ ^ k := by ring
    rw [hexp]
    nlinarith [hstep1, ht2, hX0, hK0, hS0, hSX, ht0]
  have hstep3 : (1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ)) *
        (1 + polyLevelSum k ξ)
      ≤ (1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ)) * polySum k ξ :=
    mul_le_mul_of_nonneg_left h1X (by positivity)
  have hpos : (0 : ℝ) < 1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ) := by
    positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
  calc (1 + ‖ξ‖ ^ k) ^ 2
      ≤ (1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ)) *
          (1 + polyLevelSum k ξ) := hmain
    _ ≤ (1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ)) * polySum k ξ := hstep3
    _ = polySum k ξ * (1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ)) := by ring

/-- `k=0` 时 `P\equiv 1`。 -/
theorem polySum_zero (ξ : fourierEuc n) : polySum 0 ξ = 1 := by
  rw [polySum_eq, multiIndexBox_zero, Finset.sum_singleton]
  simp

set_option maxHeartbeats 2000000 in
/-- **`lemma:多项式等价` 的下界（统一形式）**：
`(1+\|\xi\|^k)^2 \le 2(1+k!)\,P(\xi)`，对一切 `k\ge0` 成立。

这是下游 `eq:Fourier-Hk-20` 右半不等式实际使用的形式；`k\ge1` 时由
`polyConstA_mul_sq_le_polySum` 与 `1+\sqrt{k!}+k!\le 2(1+k!)` 推出，
`k=0` 时两端均等于 `4`。 -/
theorem one_add_norm_pow_sq_le_two_mul_factorial_mul_polySum (k : ℕ) (ξ : fourierEuc n) :
    (1 + ‖ξ‖ ^ k) ^ 2 ≤ 2 * (1 + (Nat.factorial k : ℝ)) * polySum k ξ := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have h0 : ‖ξ‖ ^ (0 : ℕ) = 1 := pow_zero _
    rw [polySum_zero, h0]
    norm_num
  · have hA := polyConstA_mul_sq_le_polySum (n := n) hk ξ
    have hK0 : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := by positivity
    have hS0 : (0 : ℝ) ≤ Real.sqrt (Nat.factorial k : ℝ) := Real.sqrt_nonneg _
    have hle : 1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ)
        ≤ 2 * (1 + (Nat.factorial k : ℝ)) := by
      nlinarith [Real.sq_sqrt hK0, sq_nonneg (Real.sqrt (Nat.factorial k : ℝ) - 1)]
    have hpos : (0 : ℝ) < 1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ) := by
      positivity
    have hA' : (1 + ‖ξ‖ ^ k) ^ 2
        ≤ (1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ)) * polySum k ξ := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos] at hA
      calc (1 + ‖ξ‖ ^ k) ^ 2
          ≤ polySum k ξ * (1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ)) := hA
        _ = (1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ)) * polySum k ξ := by ring
    calc (1 + ‖ξ‖ ^ k) ^ 2
        ≤ (1 + Real.sqrt (Nat.factorial k : ℝ) + (Nat.factorial k : ℝ)) * polySum k ξ := hA'
      _ ≤ (2 * (1 + (Nat.factorial k : ℝ))) * polySum k ξ :=
          mul_le_mul_of_nonneg_right hle (polySum_nonneg k ξ)

/-- **`lemma:多项式等价` 的上界**：`P(\xi) \le B_{n,k}(1+\|\xi\|^k)^2`，
其中 `B_{n,k} = 2^{2k}N_{n,k}`。 -/
theorem polySum_le_polyConstB_mul_sq (k : ℕ) (ξ : fourierEuc n) :
    polySum k ξ ≤ (2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ) *
      (1 + ‖ξ‖ ^ k) ^ 2 := by
  have h := polySum_le_card_mul (n := n) k ξ
  have hN : (0 : ℝ) ≤ (multiIndexCount (n := n) k : ℝ) := by positivity
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := one_le_pow₀ (by norm_num)
  have hsq : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ k) ^ 2 := by positivity
  have hle : (multiIndexCount (n := n) k : ℝ)
      ≤ (2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ) := by nlinarith
  calc polySum k ξ ≤ (multiIndexCount (n := n) k : ℝ) * (1 + ‖ξ‖ ^ k) ^ 2 := h
    _ ≤ ((2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ)) * (1 + ‖ξ‖ ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_right hle hsq
    _ = (2 : ℝ) ^ (2 * k) * (multiIndexCount (n := n) k : ℝ) * (1 + ‖ξ‖ ^ k) ^ 2 := by ring

/-! ### 与 Bessel 权 `w_k` 的互相控制 -/

/-- `w_k(\xi)^2 \le 2^k (1+\|\xi\|^k)^2`：对应 LaTeX `eq:Fourier-Hk-222`。 -/
theorem fourierWeight_sq_le (k : ℕ) (ξ : fourierEuc n) :
    fourierWeight (k : ℝ) ξ ^ 2 ≤ (2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) ^ 2 := by
  have hk : (0 : ℝ) ≤ ‖ξ‖ ^ k := pow_nonneg (norm_nonneg ξ) k
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  have hfun : (‖ξ‖ ^ 2) ^ k = (‖ξ‖ ^ k) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have h3 : (‖ξ‖ ^ k) ^ 2 ≤ (1 + ‖ξ‖ ^ k) ^ 2 := by
    apply pow_le_pow_left₀ hk
    linarith
  rw [fourierWeight_nat_eq_sqrt, Real.sq_sqrt (by positivity)]
  rcases le_or_gt (‖ξ‖ ^ 2) 1 with h | h
  · have h1 : (1 + ‖ξ‖ ^ 2) ^ k ≤ (2 : ℝ) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have h2 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ k) ^ 2 := by nlinarith
    calc (1 + ‖ξ‖ ^ 2) ^ k ≤ (2 : ℝ) ^ k := h1
      _ = (2 : ℝ) ^ k * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) ^ 2 := by
          apply mul_le_mul_of_nonneg_left h2 hp
  · have h1 : (1 + ‖ξ‖ ^ 2) ^ k ≤ (2 * ‖ξ‖ ^ 2) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have h2 : (2 * ‖ξ‖ ^ 2) ^ k = (2 : ℝ) ^ k * (‖ξ‖ ^ k) ^ 2 := by
      rw [mul_pow, hfun]
    calc (1 + ‖ξ‖ ^ 2) ^ k ≤ (2 * ‖ξ‖ ^ 2) ^ k := h1
      _ = (2 : ℝ) ^ k * (‖ξ‖ ^ k) ^ 2 := h2
      _ ≤ (2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) ^ 2 := mul_le_mul_of_nonneg_left h3 hp

/-- **LaTeX 引理 5.9 `\label{lemma:ch05-Bessel权性质-3}` 的右半**
（`\eqref{eq:ch05-Bessel权-多项式控制}` 的第二个不等号）：
`2 w_k(ξ) ≤ 2^{k/2+1}(1+‖ξ‖^k)`。

由上面的平方形式 `fourierWeight_sq_le`（`w_k² ≤ 2^k(1+‖ξ‖^k)²`）开方得到；
左半（`1+‖ξ‖^k ≤ 2w_k`）见 `FourierHs.lean` 的
`one_add_norm_pow_le_two_mul_fourierWeight`。 -/
theorem two_mul_fourierWeight_le (k : ℕ) (ξ : fourierEuc n) :
    2 * fourierWeight (k : ℝ) ξ ≤ (2 : ℝ) ^ ((k : ℝ) / 2 + 1) * (1 + ‖ξ‖ ^ k) := by
  have h := fourierWeight_sq_le (n := n) k ξ
  have hw : (0 : ℝ) ≤ fourierWeight (k : ℝ) ξ :=
    le_of_lt (fourierWeight_pos (k : ℝ) ξ)
  have hQ : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ k := by positivity
  have h2 : Real.sqrt ((2 : ℝ) ^ k) = (2 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hsq : fourierWeight (k : ℝ) ξ ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * (1 + ‖ξ‖ ^ k) := by
    have h1 : Real.sqrt (fourierWeight (k : ℝ) ξ ^ 2)
        ≤ Real.sqrt ((2 : ℝ) ^ k * (1 + ‖ξ‖ ^ k) ^ 2) := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq hw, Real.sqrt_mul (by positivity), Real.sqrt_sq hQ, h2] at h1
    exact h1
  calc 2 * fourierWeight (k : ℝ) ξ
      ≤ 2 * ((2 : ℝ) ^ ((k : ℝ) / 2) * (1 + ‖ξ‖ ^ k)) := by linarith
    _ = (2 : ℝ) ^ ((k : ℝ) / 2 + 1) * (1 + ‖ξ‖ ^ k) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        ring

/-- `(1+\|\xi\|^k)^2 \le 4 w_k(\xi)^2`：对应 LaTeX `eq:Fourier-Hk-211`。 -/
theorem one_add_norm_pow_sq_le_four_mul_fourierWeight_sq (k : ℕ) (ξ : fourierEuc n) :
    (1 + ‖ξ‖ ^ k) ^ 2 ≤ 4 * fourierWeight (k : ℝ) ξ ^ 2 := by
  have h := one_add_norm_pow_le_two_mul_fourierWeight (n := n) (k := k) ξ
  have h0 : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ k := by positivity
  have hw : (0 : ℝ) ≤ fourierWeight (k : ℝ) ξ := fourierWeight_nonneg _ _
  nlinarith

/-- **按阶数分组与 `|y|^{2k}` 的数值反例**：$|y|^{2k}=\sum_{|\alpha|=k}|y^\alpha|^2$
一般不成立（笔记中没有 `remark:ch05-阶数分组`；对应的不等式是 `eq:齐次控制`，
`section-08.tex:423`，`lemma:多项式等价` 证明的 Step 2）。取 $n=2$、$k=2$、$y=(1,1)\in\mathbb R^2$：左边 $|y|^4=4$，右边
$y_1^4+y_1^2y_2^2+y_2^4=1+1+1=3$。

三个合取项分别是：按阶数分组的和取值为 `3`、`‖y‖^4 = 4`（即 `|y|^4`，其中
`4 = 2·2 = 2k`）、以及两者**不相等**（即 `|y|^{2k}` 与 `\sum_{|\alpha|=k}|y^\alpha|^2`
的等号一般不成立）。`multiIndexLevel 2 2` 的三个多重指标 `(2,0)`、`(1,1)`、`(0,2)`
由证明中的 `hset` 显式列出。 -/
theorem orderGrouping_counterexample :
    polyLevelSum (n := 2) 2 (!₂[1,1] : fourierEuc 2) = 3 ∧
      ‖(!₂[1,1] : fourierEuc 2)‖ ^ 4 = 4 ∧
      polyLevelSum (n := 2) 2 (!₂[1,1] : fourierEuc 2) ≠
        ‖(!₂[1,1] : fourierEuc 2)‖ ^ 4 := by
  -- `|α| = 2` 的多重指标恰为 `(2,0)`、`(1,1)`、`(0,2)`
  have hset : multiIndexLevel (n := 2) 2 = ({![2,0], ![1,1], ![0,2]} : Finset (Fin 2 → ℕ)) := by
    ext α
    rw [mem_multiIndexLevel, Fin.sum_univ_two]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hle : α 0 ≤ 2 := by omega
      have h1 : α 1 = 2 - α 0 := by omega
      interval_cases h0 : α 0
      · right; right; funext i; fin_cases i <;> simp [h0, h1]
      · right; left; funext i; fin_cases i <;> simp [h0, h1]
      · left; funext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl | rfl) <;> simp
  -- 每项 `∏ i, ‖1‖ ^ (2 * α i) = 1`，故和等于指标个数 `3`
  have hsum : polyLevelSum (n := 2) 2 (!₂[1,1] : fourierEuc 2) = 3 := by
    rw [polyLevelSum, hset]
    simp
  -- `‖y‖^2 = 1^2 + 1^2 = 2`
  have hnorm2 : ‖(!₂[1,1] : fourierEuc 2)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [Fin.sum_univ_two]
  have hnorm : ‖(!₂[1,1] : fourierEuc 2)‖ ^ 4 = 4 := by
    have h : ‖(!₂[1,1] : fourierEuc 2)‖ ^ 4
        = (‖(!₂[1,1] : fourierEuc 2)‖ ^ 2) ^ 2 := by ring
    rw [h, hnorm2]
    norm_num
  exact ⟨hsum, hnorm, by rw [hsum, hnorm]; norm_num⟩

end

end LeanProject.PDE
