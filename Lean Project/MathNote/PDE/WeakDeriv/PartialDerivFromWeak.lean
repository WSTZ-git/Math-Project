import MathNote.PDE.WeakDeriv.SliceFormula

/-!
# 弱导数 + 连续性 ⟹ 经典可微性（有限维 telescoping）

对应笔记 `Chapter-05/section-04.tex` 的
`\label{corollary:ch05-Wkinfty代表元}` 的 `(⟹)` 方向。

## 内容

`WeakDeriv/SliceFormula.lean` 的 `ext_slice_formula_of_continuous` 给出：若 `wᵢ` 是
`Φ` 沿 `eᵢ` 的局部弱导数且二者连续，则 `Φ` 沿 `eᵢ` 的每条线段满足积分公式。
本文件把这条**分析**信息翻译成**经典可微性**（纯有限维微积分，与 Sobolev 空间无关）：

* `ext_hasFDerivAt_of_slice_formula`：若对每个坐标方向 `i`、每个 `y ∈ Ω`、每个 `t`
  （线段落在 `Ω` 内）都有
  `Φ (y + t eᵢ) - Φ y = ∫_0^t wᵢ (y + s eᵢ) ds`，且每个 `wᵢ` 在 `Ω` 上连续，
  则 `Φ` 在 `x ∈ Ω` 处 Fréchet 可微，且
  `fderiv Φ x = ∑ i, wᵢ x • projᵢ`；
* `ext_fderiv_single_eq_of_slice_formula`：其坐标形式
  `(fderiv Φ x) eᵢ = wᵢ x`。

## 证明（有限维 telescoping）

把 `h` 按坐标顺序拆成 `h = ∑ k, h_k e_k`，令
`Q_k = x + ∑_{i<k} hᵢ eᵢ`（`Q_0 = x`，`Q_n = x + h`），则

`Φ (x+h) - Φ x = ∑_{k<n} [Φ (Q_{k+1}) - Φ (Q_k)]`（`Finset.sum_range_sub`）。

每一步用线段公式：

`Φ (Q_{k+1}) - Φ (Q_k) - h_k w_k x = ∫_0^{h_k} (w_k (Q_k + s e_k) - w_k x) ds`，

故 `|·| ≤ |h_k| · ε`，其中 `ε` 由 `w_k` 在 `x` 处的连续性给出
（中间点 `Q_k + s e_k` 与 `x` 的距离 `≤ (n+1)‖h‖`）。求和并用
`∑_i |hᵢ| ≤ n ‖h‖` 即得 `‖Φ (x+h) - Φ x - L h‖ ≤ c ‖h‖`，即 `o(‖h‖)`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

set_option linter.style.haveILetI false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 沿坐标顺序的截断求和 -/

/-- 零阶截断为空。 -/
theorem sum_filter_lt_zero {E : Type*} [AddCommMonoid E] {n : ℕ} (c : Fin n → E) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < 0), c i) = 0 := by
  simp

/-- `n` 阶截断是整和。 -/
theorem sum_filter_lt_self {E : Type*} [AddCommMonoid E] {n : ℕ} (c : Fin n → E) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < n), c i) = ∑ i, c i := by
  congr 1
  ext i
  simp

/-- 逐坐标累加：`∑_{i<k+1} = ∑_{i<k} + c k`。 -/
theorem sum_filter_lt_succ {E : Type*} [AddCommMonoid E] {n : ℕ} (c : Fin n → E)
    (k : ℕ) (hk : k < n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k + 1), c i)
      = (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), c i) + c ⟨k, hk⟩ := by
  have hIns : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k + 1))
      = insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Fin.ext h')
    · rintro (rfl | hi)
      · exact Nat.lt_succ_self k
      · exact Nat.lt_succ_of_lt hi
  have hNot : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k) := by
    simp
  rw [hIns, Finset.sum_insert hNot]
  exact add_comm _ _

/-- **沿坐标顺序的 telescoping**：把 `Φ (x + ∑ i, c i) - Φ x` 拆成逐坐标的差。 -/
theorem telescope_coord {E : Type*} [NormedAddCommGroup E] {Φ : E → ℝ} {x : E} {n : ℕ}
    (c : Fin n → E) :
    Φ (x + ∑ i, c i) - Φ x = ∑ k ∈ Finset.range n,
      (Φ (x + ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k + 1), c i)
        - Φ (x + ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), c i)) := by
  have h := Finset.sum_range_sub
    (fun k => Φ (x + ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), c i)) n
  rw [sum_filter_lt_self c, sum_filter_lt_zero c] at h
  simpa using h.symm

/-! ## 2. 主定理：线段公式 ⟹ Fréchet 可微 -/

set_option maxHeartbeats 4000000 in
/-- **弱导数 + 连续性 ⟹ Fréchet 可微**：设 `Ω` 开，`wᵢ` 在 `Ω` 上连续，且 `Φ` 沿每个
坐标方向的线段满足积分公式（`ext_slice_formula_of_continuous` 的结论），则 `Φ` 在
`x ∈ Ω` 处可微，且 `fderiv Φ x = ∑ i, wᵢ x • projᵢ`。

这一步是纯有限维微积分：不需要 Sobolev 空间、不需要可积性、不需要凸性。 -/
theorem ext_hasFDerivAt_of_slice_formula {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hw : ∀ i, ContinuousOn (w i) Ω)
    (hform : ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ), y ∈ Ω →
      (∀ s ∈ Set.uIcc 0 t, y + s • EuclideanSpace.single i 1 ∈ Ω) →
      Φ (y + t • EuclideanSpace.single i 1) - Φ y
        = ∫ s in (0 : ℝ)..t, w i (y + s • EuclideanSpace.single i 1))
    [NeZero n] {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    HasFDerivAt Φ
      (∑ i, (w i x) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  classical
  have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  haveI := hne
  -- ## 记号的固定（避免 `EuclideanSpace.single` 的标量域歧义）
  set e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1 with he
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i, (w i x) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) with hL
  have hLapp : ∀ v : EuclideanSpace ℝ (Fin n), L v = ∑ i, w i x * v i := by
    intro v
    simp only [hL, sum_apply, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
  have hform' : ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ), y ∈ Ω →
      (∀ s ∈ Set.uIcc 0 t, y + s • e i ∈ Ω) →
      Φ (y + t • e i) - Φ y = ∫ s in (0 : ℝ)..t, w i (y + s • e i) := by
    intro i y t hy hs
    have h := hform i y t hy (by simpa only [he] using hs)
    simpa only [he] using h
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  -- ## 1. 两个小常数：开性半径与连续性半径
  obtain ⟨δΩ, hδΩpos, hδΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hεpos : 0 < c / ((n : ℝ) + 1) := by positivity
  have hcont : ∀ i : Fin n, ∃ δ : ℝ, 0 < δ ∧
      ∀ y : EuclideanSpace ℝ (Fin n), ‖y - x‖ < δ → |w i y - w i x| < c / ((n : ℝ) + 1) := by
    intro i
    exact Metric.continuousAt_iff.mp ((hw i).continuousAt (hΩ.mem_nhds hx)) _ hεpos
  choose δw hδwpos hδw using hcont
  set δw' : ℝ := Finset.univ.inf' Finset.univ_nonempty δw with hδw'def
  have hδw'pos : 0 < δw' := by
    rw [hδw'def]
    exact (Finset.lt_inf'_iff _).2 (fun i _ => hδwpos i)
  have hδw'le : ∀ i : Fin n, δw' ≤ δw i := by
    intro i
    rw [hδw'def]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  refine Metric.eventually_nhds_iff.2 ⟨min δΩ δw' / ((n : ℝ) + 2), by positivity, ?_⟩
  intro h hh
  have hhnorm : ‖h‖ < min δΩ δw' / ((n : ℝ) + 2) := by simpa using hh
  have hsmall : ‖h‖ * ((n : ℝ) + 2) < min δΩ δw' := by
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have := (lt_div_iff₀ hden).mp hhnorm
    linarith
  have hmid : ((n : ℝ) + 1) * ‖h‖ < min δΩ δw' := by
    have hnn : (0 : ℝ) ≤ ‖h‖ := norm_nonneg h
    have h4 : ((n : ℝ) + 1) * ‖h‖ ≤ ((n : ℝ) + 2) * ‖h‖ := by nlinarith
    have h5 : ((n : ℝ) + 2) * ‖h‖ < min δΩ δw' := by rw [mul_comm]; exact hsmall
    linarith
  -- ## 2. 沿坐标顺序的链 `Q k = x + ∑_{i<k} hᵢ eᵢ`
  set cvec : Fin n → EuclideanSpace ℝ (Fin n) := fun i => h i • e i with hcvec
  set Q : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
    x + ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), cvec i with hQ
  have hcsum : (∑ i, cvec i) = h := by
    simp only [hcvec, he]
    exact lipRep_sum_single h
  have hQ0 : Q 0 = x := by
    simp only [hQ, sum_filter_lt_zero, add_zero]
  have hQn : Q n = x + h := by
    simp only [hQ, sum_filter_lt_self, hcsum]
  have hQstep : ∀ (k : ℕ) (hk : k < n), Q (k + 1) = Q k + cvec ⟨k, hk⟩ := by
    intro k hk
    simp only [hQ, sum_filter_lt_succ cvec k hk]
    abel
  -- ## 3. 链上各点到 `x` 的距离
  have hQbound : ∀ k : ℕ, ‖Q k - x‖ ≤ (n : ℝ) * ‖h‖ := by
    intro k
    have hsub : Q k - x
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), cvec i := by
      simp only [hQ, add_sub_cancel_left]
    rw [hsub]
    calc ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), cvec i‖
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), ‖cvec i‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), |h i| := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [hcvec, norm_smul, he]
          simp
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), ‖h‖ :=
          Finset.sum_le_sum (fun i _ => abs_coord_le_norm i h)
      _ = ((Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).card : ℝ) * ‖h‖ := by
          simp
      _ ≤ (n : ℝ) * ‖h‖ := by
          have hcard : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).card ≤ n := by
            simpa using Finset.card_le_univ
              (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k))
          have hcℝ : ((Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).card : ℝ) ≤ n := by
            exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcℝ (norm_nonneg h)
  have hmem : ∀ k ≤ n, Q k ∈ Ω := by
    intro k _
    apply hδΩ
    have h1 : ‖Q k - x‖ ≤ ((n : ℝ) + 1) * ‖h‖ := by
      have hnn : (0 : ℝ) ≤ ‖h‖ := norm_nonneg h
      have h2 : (n : ℝ) * ‖h‖ ≤ ((n : ℝ) + 1) * ‖h‖ := by nlinarith
      linarith [hQbound k]
    have h1' : ‖Q k - x‖ < δΩ :=
      lt_of_lt_of_le (lt_of_le_of_lt h1 hmid) (min_le_left δΩ δw')
    simpa [Metric.mem_ball, dist_eq_norm] using h1'
  -- ## 4. 线段上各点与 `x` 的距离
  have hkey : ∀ (k : ℕ) (hk : k < n) (s : ℝ), s ∈ Set.uIcc 0 (h ⟨k, hk⟩) →
      ‖Q k + s • e ⟨k, hk⟩ - x‖ < min δΩ δw' := by
    intro k hk s hs
    have hb : |s| ≤ ‖h‖ := by
      have h1 : |s| ≤ |h ⟨k, hk⟩| := by
        rw [abs_le]
        constructor
        · rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith [neg_abs_le (h ⟨k, hk⟩), abs_nonneg (h ⟨k, hk⟩)]
          · linarith [neg_abs_le (h ⟨k, hk⟩), abs_nonneg (h ⟨k, hk⟩)]
        · rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · linarith [le_abs_self (h ⟨k, hk⟩), abs_nonneg (h ⟨k, hk⟩)]
          · linarith [le_abs_self (h ⟨k, hk⟩), abs_nonneg (h ⟨k, hk⟩)]
      exact h1.trans (abs_coord_le_norm (⟨k, hk⟩ : Fin n) h)
    have h2 : ‖Q k + s • e ⟨k, hk⟩ - x‖ ≤ ((n : ℝ) + 1) * ‖h‖ := by
      have hab : Q k + s • e ⟨k, hk⟩ - x = (Q k - x) + s • e ⟨k, hk⟩ := by abel
      rw [hab]
      calc ‖(Q k - x) + s • e ⟨k, hk⟩‖
          ≤ ‖Q k - x‖ + ‖s • e ⟨k, hk⟩‖ := norm_add_le _ _
        _ = ‖Q k - x‖ + |s| := by
            rw [norm_smul]
            simp [he]
        _ ≤ (n : ℝ) * ‖h‖ + ‖h‖ := add_le_add (hQbound k) hb
        _ = ((n : ℝ) + 1) * ‖h‖ := by ring
    linarith
  have hsegmem : ∀ (k : ℕ) (hk : k < n) (s : ℝ), s ∈ Set.uIcc 0 (h ⟨k, hk⟩) →
      Q k + s • e ⟨k, hk⟩ ∈ Ω := by
    intro k hk s hs
    exact hδΩ (lt_of_lt_of_le (hkey k hk s hs) (min_le_left δΩ δw'))
  -- ## 5. 每一步的线段公式与估计
  have hstep : ∀ (k : ℕ) (hk : k < n),
      Φ (Q (k + 1)) - Φ (Q k) - (h ⟨k, hk⟩) * w ⟨k, hk⟩ x
        = ∫ s in (0 : ℝ)..(h ⟨k, hk⟩),
            (w ⟨k, hk⟩ (Q k + s • e ⟨k, hk⟩) - w ⟨k, hk⟩ x) := by
    intro k hk
    have h0 := hform' ⟨k, hk⟩ (Q k) (h ⟨k, hk⟩) (hmem k (le_of_lt hk))
      (fun s hs => hsegmem k hk s hs)
    rw [hQstep k hk]
    simp only [hcvec]
    rw [h0]
    have hcont_int : IntervalIntegrable
        (fun s : ℝ => w ⟨k, hk⟩ (Q k + s • e ⟨k, hk⟩)) volume 0 (h ⟨k, hk⟩) :=
      ContinuousOn.intervalIntegrable
        ((hw ⟨k, hk⟩).comp (by fun_prop) (fun s hs => hsegmem k hk s hs))
    rw [intervalIntegral.integral_sub hcont_int intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp
  have hbound : ∀ (k : ℕ) (hk : k < n),
      |Φ (Q (k + 1)) - Φ (Q k) - (h ⟨k, hk⟩) * w ⟨k, hk⟩ x|
        ≤ |h ⟨k, hk⟩| * (c / ((n : ℝ) + 1)) := by
    intro k hk
    rw [hstep k hk]
    have hle : ∀ s ∈ Set.uIoc (0 : ℝ) (h ⟨k, hk⟩),
        ‖w ⟨k, hk⟩ (Q k + s • e ⟨k, hk⟩) - w ⟨k, hk⟩ x‖ ≤ c / ((n : ℝ) + 1) := by
      intro s hs
      have hs' : s ∈ Set.uIcc 0 (h ⟨k, hk⟩) := Set.uIoc_subset_uIcc hs
      rw [Real.norm_eq_abs]
      exact le_of_lt (hδw ⟨k, hk⟩ _
        (lt_of_lt_of_le (lt_of_lt_of_le (hkey k hk s hs') (min_le_right δΩ δw'))
          (hδw'le ⟨k, hk⟩)))
    calc |∫ s in (0 : ℝ)..(h ⟨k, hk⟩),
            (w ⟨k, hk⟩ (Q k + s • e ⟨k, hk⟩) - w ⟨k, hk⟩ x)|
        = ‖∫ s in (0 : ℝ)..(h ⟨k, hk⟩),
            (w ⟨k, hk⟩ (Q k + s • e ⟨k, hk⟩) - w ⟨k, hk⟩ x)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ (c / ((n : ℝ) + 1)) * |(h ⟨k, hk⟩) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = |h ⟨k, hk⟩| * (c / ((n : ℝ) + 1)) := by rw [sub_zero]; ring
  -- ## 6. 求和
  have htel : Φ (x + h) - Φ x = ∑ k ∈ Finset.range n,
      (Φ (Q (k + 1)) - Φ (Q k)) := by
    have h := telescope_coord (Φ := Φ) (x := x) cvec
    rw [hcsum] at h
    rw [h]
  have hLsum : L h = ∑ k ∈ Finset.range n,
      (if hk : k < n then (h ⟨k, hk⟩) * w ⟨k, hk⟩ x else 0) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => if hk : k < n then (h ⟨k, hk⟩) * w ⟨k, hk⟩ x else 0) n]
    simp only [dite_eq_left (Fin.is_lt _), Fin.eta]
    rw [hLapp]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hsplit : Φ (Q n) - Φ x - L h = ∑ k ∈ Finset.range n,
      (Φ (Q (k + 1)) - Φ (Q k) -
        (if hk : k < n then (h ⟨k, hk⟩) * w ⟨k, hk⟩ x else 0)) := by
    rw [hQn, Finset.sum_sub_distrib, ← htel, hLsum]
  have hsumle : ∑ k ∈ Finset.range n,
        |Φ (Q (k + 1)) - Φ (Q k) -
          (if hk : k < n then (h ⟨k, hk⟩) * w ⟨k, hk⟩ x else 0)|
      ≤ ∑ k ∈ Finset.range n,
          (if hk : k < n then |h ⟨k, hk⟩| * (c / ((n : ℝ) + 1)) else 0) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [dite_eq_left (Finset.mem_range.mp hk), dite_eq_left (Finset.mem_range.mp hk)]
    exact hbound k (Finset.mem_range.mp hk)
  have hRHS : ∑ k ∈ Finset.range n,
        (if hk : k < n then |h ⟨k, hk⟩| * (c / ((n : ℝ) + 1)) else 0)
      = (c / ((n : ℝ) + 1)) * ∑ i : Fin n, |h i| := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => if hk : k < n then |h ⟨k, hk⟩| * (c / ((n : ℝ) + 1)) else 0) n]
    simp only [dite_eq_left (Fin.is_lt _), Fin.eta]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hcoord : ∑ i : Fin n, |h i| ≤ (n : ℝ) * ‖h‖ := by
    calc ∑ i : Fin n, |h i| ≤ ∑ i : Fin n, ‖h‖ :=
          Finset.sum_le_sum (fun i _ => abs_coord_le_norm i h)
      _ = (n : ℝ) * ‖h‖ := by simp
  -- ## 7. 收尾
  calc ‖Φ (x + h) - Φ x - L h‖
      = |Φ (x + h) - Φ x - L h| := Real.norm_eq_abs _
    _ = |∑ k ∈ Finset.range n, (Φ (Q (k + 1)) - Φ (Q k) -
          (if hk : k < n then (h ⟨k, hk⟩) * w ⟨k, hk⟩ x else 0))| := by
        rw [← hQn, hsplit]
    _ ≤ ∑ k ∈ Finset.range n, |Φ (Q (k + 1)) - Φ (Q k) -
          (if hk : k < n then (h ⟨k, hk⟩) * w ⟨k, hk⟩ x else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n,
          (if hk : k < n then |h ⟨k, hk⟩| * (c / ((n : ℝ) + 1)) else 0) := hsumle
    _ = (c / ((n : ℝ) + 1)) * ∑ i : Fin n, |h i| := hRHS
    _ ≤ (c / ((n : ℝ) + 1)) * ((n : ℝ) * ‖h‖) := by
        gcongr
    _ ≤ c * ‖h‖ := by
        have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hden]; linarith
        have hnn : (0 : ℝ) ≤ ‖h‖ := norm_nonneg h
        have hcc : (0 : ℝ) ≤ c := le_of_lt hc
        calc (c / ((n : ℝ) + 1)) * ((n : ℝ) * ‖h‖)
            = c * ‖h‖ * ((n : ℝ) / ((n : ℝ) + 1)) := by
              field_simp
          _ ≤ c * ‖h‖ * 1 := by gcongr
          _ = c * ‖h‖ := by ring

/-- **`fderiv` 的坐标分量**：在 `ext_hasFDerivAt_of_slice_formula` 的假设下，
`(fderiv Φ x) eᵢ = wᵢ x`。 -/
theorem ext_fderiv_single_eq_of_slice_formula {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hw : ∀ i, ContinuousOn (w i) Ω)
    (hform : ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) (t : ℝ), y ∈ Ω →
      (∀ s ∈ Set.uIcc 0 t, y + s • EuclideanSpace.single i 1 ∈ Ω) →
      Φ (y + t • EuclideanSpace.single i 1) - Φ y
        = ∫ s in (0 : ℝ)..t, w i (y + s • EuclideanSpace.single i 1))
    [NeZero n] {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (i : Fin n) :
    (fderiv ℝ Φ x) (EuclideanSpace.single i 1) = w i x := by
  have h := ext_hasFDerivAt_of_slice_formula hΩ hw hform hx
  rw [h.fderiv]
  have hval : (∑ j, (w j x) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      (EuclideanSpace.single i 1) = ∑ j, w j x * (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin n)) j := by
    simp only [sum_apply, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]
  rw [hval, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end LeanProject.PDE
