import MathNote.PDE.Ch05.S02h_Radial
import MathNote.PDE.WeakDeriv.Ch05RadialGeneralP
import MathNote.PDE.WeakDeriv.LocalFundLemma
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.Inequalities.SobolevInequality

/-!
# §2 环境 14（必要性）：径向奇异函数

对应 LaTeX：`contents/Chapter-05/section-02.tex:809-1036`，
`\label{example:ch05-径向奇异}`。完整断言：

> 对 `α > 0`、`n ≥ 1`、`1 ≤ p ≤ ∞`，
> `u(x) = ‖x‖^{-α} ∈ W^{1,p}(B⁰(0,1))` ⟺ `1 ≤ p < n` 且 `0 < α < (n-p)/p`。

`S02h_Radial.lean` 已交付**充分性**。本文件交付**必要性**，即
`u ∈ W^{1,p}` ⟹ `(α+1)p < n`（`p < ∞` 时；`p = ∞` 时直接无解）。

## 笔记的必要性论证（第 982–1035 行）

1. 设 `u ∈ W^{1,p}(U)`，一阶弱导数 `v = (v_1,…,v_n) ∈ L^p(U)`。
2. 对支集避开原点的 `ψ ∈ C_c^∞(U∖{0})`，把 `ψ` 在原点补零后仍是
   `C_c^∞(U)` 的试验函数，故 `∫_U u D_iψ = -∫_U v_iψ`；
   另一方面 `u` 在 `U∖{0}` 上光滑，由经典分部积分
   `∫_{U∖{0}} u D_iψ = -∫_{U∖{0}} g_iψ`，`g_i = -α x_i‖x‖^{-α-2}`。
3. 相减得 `∫_{U∖{0}} (v_i - g_i)ψ = 0` 对一切 `ψ ∈ C_c^∞(U∖{0})`，
   由变分法基本原理（环境 6）得 `v_i = g_i` 于 `U∖{0}` 几乎处处。
4. 于是 `∫_U |g_i|^p = ∫_U |v_i|^p < ∞`。但直接计算
   `∫_{B⁰(0,1)} |g_i|^p = α^p ∫ |x_i|^p ‖x‖^{-(α+2)p}` 当 `(α+1)p ≥ n` 时发散，
   矛盾。故 `(α+1)p < n`。
5. `p = ∞`：`u, v_i ∈ L^∞`，而 `|U| < ∞`，故 `u, v_i ∈ L^n`，即 `u ∈ W^{1,n}`，
   套用 `p = n`（有限）的结论得 `(α+1)n < n`，与 `α > 0` 矛盾。

## 第 4 步的关键计算（本文件的第 1–3 节）

笔记在 `align:ch05-径向奇异-梯度可积性`（第 863–872 行）用极坐标算出
`g ∈ L^p ⟺ (α+1)p < n`。本库的极坐标公式
（`MeasureTheory.integrableOn_fun_norm_addHaar`）只覆盖**径向**函数，
而 `|g_i|^p = α^p |x_i|^p ‖x‖^{-(α+2)p}` 的权 `|x_i|^p` 不是径向的。
因此不能直接套用；这里改用**伸缩 + 一个固定小球**：

* 取 `z = (1/2)e_i`、`B_z = B(z, 1/8)`。在 `B_z` 上 `|x_i| ≥ 3/8`、`‖x‖ ≤ 5/8`
  （第 1 节）。
* 对 `k ∈ ℕ` 令 `A_k = (1/2)^k • B_z`。这些球两两不交、全在 `B⁰(0,1)` 内，
  且 `vol(A_k) = (1/2)^{kn} vol(B_z)`（`MeasureTheory.Measure.addHaar_smul`）。
* 在 `A_k` 上 `|x_i| ≥ (1/2)^k · 3/8`、`‖x‖ ≤ (1/2)^k · 5/8`，故
  `|x_i|^p ‖x‖^{-(α+2)p} ≥ ((1/2)^k)^{-(α+1)p} · (3/8)^p`。
  乘以测度得
  `∫_{A_k} |g_i|^p ≥ α^p (3/8)^p vol(B_z) · ((1/2)^k)^{n-(α+1)p} ≥ d > 0`
  （因为 `(α+1)p ≥ n` 时指数 `n-(α+1)p ≤ 0`，而 `(1/2)^k ≤ 1`）。
* 若 `|g_i|^p` 在 `B⁰(0,1)` 上可积，则 `N·d ≤ ∫_{B⁰(0,1)} |g_i|^p` 对一切 `N`
  成立（有限并的积分 = 各项积分之和，再与全球比较），矛盾。

这就是笔记第 1010–1013 行的「由梯度可积性推指数不等式」，只是把径向极坐标换成了
伸缩测度，绕开了非径向权。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Pointwise Function

set_option maxHeartbeats 1500000

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 固定小球上的坐标与范数估计 -/

/-- `|a| - |b| ≤ |a + b|`（三角不等式的下界形式）。 -/
theorem abs_sub_abs_le_abs_add' (a b : ℝ) : |a| - |b| ≤ |a + b| := by
  have h := abs_add_le (a + b) (-b)
  rw [show a + b + -b = a by ring, abs_neg] at h
  linarith

/-- 在球 `B(z, 1/8)`（`z = (1/2)e_i`）上：`3/8 ≤ |x_i|`、`3/8 ≤ ‖x‖ ≤ 5/8`。 -/
theorem radial_ball_coord_bounds [NeZero n] (i : Fin n)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball (EuclideanSpace.single i (1 / 2)) (1 / 8)) :
    (3 / 8 : ℝ) ≤ |x i| ∧ (3 / 8 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 8 := by
  have hzn : ‖(EuclideanSpace.single i (1 / 2) : EuclideanSpace ℝ (Fin n))‖ = 1 / 2 := by
    simp
  have hdist : ‖x - EuclideanSpace.single i (1 / 2)‖ < 1 / 8 := by
    rw [← dist_eq_norm]
    simpa [Metric.mem_ball, dist_comm] using hx
  -- 坐标下界
  have hcoord : |x i| ≥ 3 / 8 := by
    have h1 : |(x - EuclideanSpace.single i (1 / 2) : EuclideanSpace ℝ (Fin n)) i| ≤
        ‖x - EuclideanSpace.single i (1 / 2)‖ := abs_coord_le_norm_si _ i
    have h2 : (x - EuclideanSpace.single i (1 / 2) : EuclideanSpace ℝ (Fin n)) i
        = x i - 1 / 2 := by simp
    have h3 : |x i - 1 / 2| < 1 / 8 := by
      rw [h2] at h1
      linarith
    have h4 := abs_sub_abs_le_abs_add' (1 / 2) (x i - 1 / 2)
    rw [show (1 / 2 : ℝ) + (x i - 1 / 2) = x i by ring,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h4
    linarith
  -- 范数下界
  have hnormlow : ‖x‖ ≥ 3 / 8 := by
    have h1 : |‖(EuclideanSpace.single i (1 / 2) : EuclideanSpace ℝ (Fin n))‖ - ‖x‖| ≤
        ‖EuclideanSpace.single i (1 / 2) - x‖ := abs_norm_sub_norm_le _ _
    rw [hzn, norm_sub_rev] at h1
    have h2 : (1 / 2 : ℝ) - ‖x‖ ≤ ‖x - EuclideanSpace.single i (1 / 2)‖ := by
      rw [abs_le] at h1
      linarith [h1.1]
    linarith
  -- 范数上界
  have hnormup : ‖x‖ ≤ 5 / 8 := by
    have h1 : ‖(EuclideanSpace.single i (1 / 2) : EuclideanSpace ℝ (Fin n))
        + (x - EuclideanSpace.single i (1 / 2))‖ ≤
        ‖(EuclideanSpace.single i (1 / 2) : EuclideanSpace ℝ (Fin n))‖
          + ‖x - EuclideanSpace.single i (1 / 2)‖ := norm_add_le _ _
    rw [show (EuclideanSpace.single i (1 / 2) : EuclideanSpace ℝ (Fin n))
      + (x - EuclideanSpace.single i (1 / 2)) = x by abel, hzn] at h1
    linarith
  exact ⟨hcoord, hnormlow, hnormup⟩

/-! ## 2. 非径向权 |x_i|^p ‖x‖^{-(α+2)p} 在单位球上不可积 -/

/-- **非径向权的发散**（(α+1)p ≥ n）：∫_{B⁰(0,1)} |x_i|^p ‖x‖^{-(α+2)p} = +∞。

证明见文件头「第 4 步的关键计算」：在伸缩球 A_k = (1/2)^k • B(z,1/8) 上
被积函数有与 k 无关的正下界乘测度，得 ∫_{A_k} ≥ d > 0；若全球可积，
则任意 N 个 A_k 上的积分之和 ≥ N·d 而有界，矛盾。 -/
theorem not_integrableOn_ball_coord_rpow [NeZero n] {α p : ℝ} (hα : 0 < α)
    (hp : 1 ≤ p) (hαp : (n : ℝ) ≤ (α + 1) * p) (i : Fin n) :
    ¬ IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) =>
      |x i| ^ p * ‖x‖ ^ (-(α + 2) * p)) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  classical
  intro hInt
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  set z : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 / 2) with hz
  set Bz : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball z (1 / 8) with hBz
  set r : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k with hr
  set A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => r k • Bz with hA
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun x => |x i| ^ p * ‖x‖ ^ (-(α + 2) * p) with hF
  have hFnonneg : ∀ x, 0 ≤ F x := fun x => by
    rw [hF]
    positivity
  have hrpos : ∀ k, 0 < r k := fun k => by
    rw [hr]
    positivity
  have hrle1 : ∀ k, r k ≤ 1 := fun k => by
    rw [hr]
    exact pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1)
  have hBzmeas : MeasurableSet Bz := by
    rw [hBz]
    exact Metric.isOpen_ball.measurableSet
  have hBzpos : 0 < volume.real Bz := by
    rw [hBz, measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume z (by norm_num)).ne'
      (MeasureTheory.measure_ball_lt_top (μ := volume) (x := z) (r := 1 / 8)).ne
  have hAmeas : ∀ k, MeasurableSet (A k) := fun k => by
    rw [hA]
    exact hBzmeas.const_smul₀ (r k)
  -- A k 上的逐点估计
  have hAnorm : ∀ k (x : EuclideanSpace ℝ (Fin n)), x ∈ A k →
      r k * (3 / 8) ≤ ‖x‖ ∧ ‖x‖ ≤ r k * (5 / 8) ∧ r k * (3 / 8) ≤ |x i| := by
    intro k x hx
    rw [hA] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyb := radial_ball_coord_bounds (n := n) i hy
    have hxi : (r k • y) i = r k * y i := by
      simp [PiLp.smul_apply, smul_eq_mul]
    have hxnorm : ‖r k • y‖ = r k * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hrpos k).le]
    refine ⟨?_, ?_, ?_⟩
    · rw [hxnorm]
      exact mul_le_mul_of_nonneg_left hyb.2.1 (hrpos k).le
    · rw [hxnorm]
      exact mul_le_mul_of_nonneg_left hyb.2.2 (hrpos k).le
    · rw [hxi, abs_mul, abs_of_nonneg (hrpos k).le]
      exact mul_le_mul_of_nonneg_left hyb.1 (hrpos k).le
  have hAsub : ∀ k, A k ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro k x hx
    rw [Metric.mem_ball, dist_zero_right]
    have h1 := (hAnorm k x hx).2.1
    have h2 : r k * (5 / 8) ≤ 5 / 8 := by
      nlinarith [hrle1 k]
    linarith
  -- A k 两两不交：落在不同的范数环带里
  have hmul : ∀ k l : ℕ, k < l → r l ≤ r k * (1 / 2) := by
    intro k l hkl
    have hsplit : r l = r (k + 1) * (1 / 2) ^ (l - (k + 1)) := by
      change (1 / 2 : ℝ) ^ l = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2) ^ (l - (k + 1))
      rw [← pow_add]
      congr 1
      omega
    have hrk : r (k + 1) = r k * (1 / 2) := by
      change (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2)
      ring
    have hpow : (1 / 2 : ℝ) ^ (l - (k + 1)) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    rw [hsplit, hrk]
    calc r k * (1 / 2) * (1 / 2) ^ (l - (k + 1)) ≤ r k * (1 / 2) * 1 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = r k * (1 / 2) := by ring
  have hAdisj : Pairwise (Disjoint on A) := by
    intro k l hkl
    rcases lt_or_gt_of_ne hkl with hlt | hlt
    · refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
      have h1 := (hAnorm k x hx).1
      have h2 := (hAnorm l x hx').2.1
      have h3 := hmul k l hlt
      nlinarith [hrpos k]
    · refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
      have h1 := (hAnorm l x hx').1
      have h2 := (hAnorm k x hx).2.1
      have h3 := hmul l k hlt
      nlinarith [hrpos l]
  -- 测度
  have hAvol : ∀ k, volume (A k) = ENNReal.ofReal ((r k) ^ (n : ℝ)) * volume Bz := by
    intro k
    rw [hA]
    have h := MeasureTheory.Measure.addHaar_smul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (r k) Bz
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    rw [hfin] at h
    simpa [abs_of_nonneg (pow_nonneg (hrpos k).le n), Real.rpow_natCast] using h
  have hAreal : ∀ k, volume.real (A k) = (r k) ^ (n : ℝ) * volume.real Bz := by
    intro k
    rw [measureReal_def, hAvol k, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (hrpos k).le (n : ℝ))]
    rfl
  -- 每个 A k 上的积分有与 k 无关的正下界
  have hlow : ∀ k, (3 / 8 : ℝ) ^ p * volume.real Bz ≤ ∫ x in A k, F x := by
    intro k
    set c : ℝ := (3 / 8 : ℝ) ^ p * (r k) ^ (-(α + 1) * p) with hc
    have hc0 : 0 ≤ c := by
      rw [hc]
      positivity
    have hpt : ∀ x ∈ A k, c ≤ F x := by
      intro x hx
      obtain ⟨hxlow, hxup, hxcoord⟩ := hAnorm k x hx
      have h3 : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hxlow
      have hExp : -(α + 2) * p ≤ 0 := by nlinarith
      have h4 : (r k * (5 / 8)) ^ (-(α + 2) * p) ≤ ‖x‖ ^ (-(α + 2) * p) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hxup hExp
      have h5 : (r k * (3 / 8)) ^ p ≤ |x i| ^ p :=
        Real.rpow_le_rpow (by positivity) hxcoord hp0.le
      have h6 : (r k * (3 / 8)) ^ p * (r k * (5 / 8)) ^ (-(α + 2) * p)
          = c * ((5 / 8 : ℝ) ^ (-(α + 2) * p)) := by
        rw [hc]
        rw [Real.mul_rpow (hrpos k).le (by norm_num : (0 : ℝ) ≤ 3 / 8),
          Real.mul_rpow (hrpos k).le (by norm_num : (0 : ℝ) ≤ 5 / 8)]
        have hrr : (r k) ^ p * (r k) ^ (-(α + 2) * p) = (r k) ^ (-(α + 1) * p) := by
          rw [← Real.rpow_add (hrpos k)]
          congr 1
          ring
        calc (r k ^ p * (3 / 8) ^ p) * (r k ^ (-(α + 2) * p) * (5 / 8) ^ (-(α + 2) * p))
            = (r k ^ p * r k ^ (-(α + 2) * p))
                * ((3 / 8) ^ p * (5 / 8) ^ (-(α + 2) * p)) := by ring
          _ = (r k) ^ (-(α + 1) * p)
                * ((3 / 8) ^ p * (5 / 8) ^ (-(α + 2) * p)) := by rw [hrr]
          _ = ((3 / 8) ^ p * (r k) ^ (-(α + 1) * p))
                * (5 / 8) ^ (-(α + 2) * p) := by ring
      have h7 : 1 ≤ (5 / 8 : ℝ) ^ (-(α + 2) * p) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) hExp
      have h8 : c ≤ c * (5 / 8 : ℝ) ^ (-(α + 2) * p) := by
        calc c = c * 1 := by ring
          _ ≤ c * (5 / 8 : ℝ) ^ (-(α + 2) * p) :=
              mul_le_mul_of_nonneg_left h7 hc0
      rw [hF]
      calc c ≤ c * (5 / 8 : ℝ) ^ (-(α + 2) * p) := h8
        _ = (r k * (3 / 8)) ^ p * (r k * (5 / 8)) ^ (-(α + 2) * p) := h6.symm
        _ ≤ |x i| ^ p * ‖x‖ ^ (-(α + 2) * p) :=
            mul_le_mul h5 h4 (by positivity) (by positivity)
    have hIntAk : IntegrableOn F (A k) := hInt.mono_set (hAsub k)
    have hconst : (∫ x in A k, c) = c * volume.real (A k) := by
      rw [setIntegral_const, smul_eq_mul]
      ring
    haveI : IsFiniteMeasure (volume.restrict (A k)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (hAsub k)).trans_lt (MeasureTheory.measure_ball_lt_top)⟩
    have hmono : (∫ x in A k, c) ≤ ∫ x in A k, F x := by
      refine integral_mono_ae ?_ hIntAk ?_
      · exact integrable_const c
      · filter_upwards [ae_restrict_mem (μ := volume) (hAmeas k)] with x hx
        exact hpt x hx
    have hcalc : (3 / 8 : ℝ) ^ p * volume.real Bz ≤ c * volume.real (A k) := by
      rw [hAreal k, hc]
      have hexp : (n : ℝ) - (α + 1) * p ≤ 0 := by linarith
      have hr1 : 1 ≤ (r k) ^ ((n : ℝ) - (α + 1) * p) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hrpos k) (hrle1 k) hexp
      have hrw : (r k) ^ (-(α + 1) * p) * (r k) ^ (n : ℝ)
          = (r k) ^ ((n : ℝ) - (α + 1) * p) := by
        rw [← Real.rpow_add (hrpos k)]
        congr 1
        ring
      have hvol0 : 0 ≤ volume.real Bz := hBzpos.le
      have hA32 : 0 ≤ (3 / 8 : ℝ) ^ p := by positivity
      have hstep : (3 / 8 : ℝ) ^ p * volume.real Bz
          ≤ (3 / 8 : ℝ) ^ p * volume.real Bz
            * ((r k) ^ (-(α + 1) * p) * (r k) ^ (n : ℝ)) := by
        have h1 : 1 ≤ (r k) ^ (-(α + 1) * p) * (r k) ^ (n : ℝ) := by
          rw [hrw]
          exact hr1
        calc (3 / 8 : ℝ) ^ p * volume.real Bz
            = (3 / 8 : ℝ) ^ p * volume.real Bz * 1 := by ring
          _ ≤ (3 / 8 : ℝ) ^ p * volume.real Bz
                * ((r k) ^ (-(α + 1) * p) * (r k) ^ (n : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      have hEq : (3 / 8 : ℝ) ^ p * volume.real Bz
            * ((r k) ^ (-(α + 1) * p) * (r k) ^ (n : ℝ))
          = (3 / 8 : ℝ) ^ p * (r k) ^ (-(α + 1) * p)
            * ((r k) ^ (n : ℝ) * volume.real Bz) := by ring
      exact hstep.trans_eq hEq
    calc (3 / 8 : ℝ) ^ p * volume.real Bz ≤ c * volume.real (A k) := hcalc
      _ = ∫ x in A k, c := hconst.symm
      _ ≤ ∫ x in A k, F x := hmono
  -- 部分和：N · d ≤ ∫ F
  have hpartial : ∀ N : ℕ, (N : ℝ) * ((3 / 8 : ℝ) ^ p * volume.real Bz)
      ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, F x := by
    intro N
    set d : ℝ := (3 / 8 : ℝ) ^ p * volume.real Bz with hd
    have hUnion : (∫ x in (⋃ k ∈ Finset.range N, A k), F x)
        = ∑ k ∈ Finset.range N, ∫ x in A k, F x :=
      integral_biUnion_finset (Finset.range N) (fun k _ => hAmeas k)
        (fun k hk l hl hkl => hAdisj hkl) (fun k _ => hInt.mono_set (hAsub k))
    have hsumlow : ∑ k ∈ Finset.range N, d ≤ ∑ k ∈ Finset.range N, ∫ x in A k, F x :=
      Finset.sum_le_sum (fun k _ => hlow k)
    have hsumconst : ∑ k ∈ Finset.range N, d = N * d := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsub : (⋃ k ∈ Finset.range N, A k) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      intro x hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨k, hx'⟩ := hx
      exact hAsub k (Set.mem_iUnion.mp hx').choose_spec
    calc (N : ℝ) * d = ∑ k ∈ Finset.range N, d := hsumconst.symm
      _ ≤ ∑ k ∈ Finset.range N, ∫ x in A k, F x := hsumlow
      _ = ∫ x in (⋃ k ∈ Finset.range N, A k), F x := hUnion.symm
      _ ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, F x :=
          setIntegral_mono_set hInt (Filter.Eventually.of_forall hFnonneg)
            (Filter.Eventually.of_forall (fun x hx => hsub hx))
  -- N → ∞
  have hdpos : 0 < (3 / 8 : ℝ) ^ p * volume.real Bz := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, F x)
      / ((3 / 8 : ℝ) ^ p * volume.real Bz))
  rw [div_lt_iff₀ hdpos] at hN
  linarith [hpartial N]

/-! ## 3. 径向函数的经典梯度 -/

/-- `‖x‖^{-α}` 在 `x ≠ 0` 处的 Fréchet 导数。 -/
theorem hasFDerivAt_norm_rpow_neg {α : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ (-α))
      (((-α / 2) * ‖x‖ ^ (-α - 2)) • (2 • innerSL ℝ x)) x := by
  have hsq : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) :=
    contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞))
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x := by
    have h := (hsq.differentiable (by simp) x).hasFDerivAt
    rwa [fderiv_norm_sq_apply] at h
  have hne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2) ^ (-α / 2))
      (((-α / 2) * (‖x‖ ^ 2) ^ (-α / 2 - 1)) • (2 • innerSL ℝ x)) x :=
    h1.rpow_const (Or.inl hne)
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) => (‖y‖ ^ 2) ^ (-α / 2))
      = fun y => ‖y‖ ^ (-α) := by
    funext y
    rw [norm_sq_rpow_eq]
    congr 1
    ring
  have hder : (((-α / 2) * (‖x‖ ^ 2) ^ (-α / 2 - 1)) • (2 • innerSL ℝ x))
      = (((-α / 2) * ‖x‖ ^ (-α - 2)) • (2 • innerSL ℝ x)) := by
    rw [norm_sq_rpow_eq]
    congr 2
    ring
  rw [hfun, hder] at h2
  exact h2

/-- 径向函数沿坐标方向的经典偏导数。 -/
theorem fderiv_norm_rpow_neg_apply {α : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (i : Fin n) :
    (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ (-α)) x)
      (EuclideanSpace.single i 1) = -α * ‖x‖ ^ (-α - 2) * x i := by
  rw [(hasFDerivAt_norm_rpow_neg hx).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul]
  have hstar : (starRingEnd ℝ) (x i) = x i := by simp
  rw [hstar]
  ring

/-! ## 4. `ρu` 的全局光滑性 -/

/-- 光滑紧支撑因子 `ρ`（`tsupport ρ ⊆ U`）乘 `U` 上的 `C^∞` 函数仍全局 `C^∞`。 -/
theorem contDiff_mul_of_contDiffOn_of_tsupport_subset
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ (↑(⊤ : ℕ∞)) u U)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ)
    (hρs : tsupport ρ ⊆ U) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ρ x * u x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport ρ
  · exact hρ.contDiffAt.mul (hu.contDiffAt (hU.mem_nhds (hρs hx)))
  · have hev : ρ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hzero : (fun y => ρ y * u y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hev] with y hy
      have hy0 : ρ y = 0 := by simpa using hy
      rw [hy0, zero_mul]
    have hzero' : (fun y => ρ y * u y) =ᶠ[𝓝[Set.univ] x] (fun _ => 0) := by
      rwa [nhdsWithin_univ]
    exact ContDiffWithinAt.congr_of_eventuallyEq contDiffAt_const hzero' hzero.self_of_nhds

/-- `‖x‖^{-α}` 在除去原点的开集上 `C^∞`。 -/
theorem contDiffOn_norm_rpow_neg {α : ℝ} :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α))
      {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} := by
  have hsq : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2)
      {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} :=
    (contDiff_norm_sq (𝕜 := ℝ) (n := (⊤ : ℕ∞))).contDiffOn
  have hne : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | x ≠ 0}, ‖x‖ ^ 2 ≠ 0 := fun x hx =>
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin n) => (‖x‖ ^ 2) ^ (-α / 2))
      {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} := hsq.rpow_const_of_ne hne
  refine h.congr ?_
  intro x _
  rw [norm_sq_rpow_eq]
  congr 1
  ring

/-! ## 5. 支集避开原点时的经典分部积分 -/

/-- **经典分部积分**（`0 ∉ tsupport φ`）：`∫ ‖x‖^{-α} D_iφ = -∫ (-α x_i‖x‖^{-α-2}) φ`。

把 `ρu`（`ρ ≡ 1` 于 `tsupport φ`、`tsupport ρ` 避开原点）全局化后用
`hasWeakDeriv_of_contDiff`，再在 `tsupport φ` 上把 `ρu` 换回 `u`。 -/
theorem integral_radial_singular_classical [NeZero n] {α : ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφc : HasCompactSupport φ) (hφ0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (i : Fin n) :
    ∫ x, ‖x‖ ^ (-α) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = -∫ x, (-α * ‖x‖ ^ (-α - 2) * x i) * φ x := by
  classical
  have hΩ : IsOpen {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} := isOpen_ne
  have hφsupp : tsupport φ ⊆ {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} := fun x hx h0 =>
    hφ0 (h0 ▸ hx)
  obtain ⟨V, hVo, hKV, -, ρ, hρcd, hρc, hρs, -, -, hρV⟩ :=
    exists_smoothPartitionOfUnity_compact hΩ hφc.isCompact hφsupp
  have hu : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α))
      {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} := contDiffOn_norm_rpow_neg
  have hρu : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ρ x * ‖x‖ ^ (-α)) :=
    contDiff_mul_of_contDiffOn_of_tsupport_subset hΩ hu hρcd hρs
  have hwd := hasWeakDeriv_of_contDiff hρu i
  have hmain := hwd.integral_eq_neg hφ hφc
  have hleft : (∫ x, (ρ x * ‖x‖ ^ (-α)) * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      = ∫ x, ‖x‖ ^ (-α) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    by_cases hx : x ∈ tsupport φ
    · rw [hρV x (hKV hx)]
      ring
    · have hzero : (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
        have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
        rw [Filter.EventuallyEq.fderiv_eq hev]
        simp
      rw [hzero]
      ring
  have hright : (∫ x, (fderiv ℝ (fun y => ρ y * ‖y‖ ^ (-α)) x)
        (EuclideanSpace.single i 1) * φ x)
      = ∫ x, (-α * ‖x‖ ^ (-α - 2) * x i) * φ x := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    by_cases hx : x ∈ tsupport φ
    · have hx0 : x ≠ 0 := hφsupp hx
      have hρx : ρ x = 1 := hρV x (hKV hx)
      have hdρ : (fderiv ℝ ρ x) (EuclideanSpace.single i 1) = 0 := by
        have hev : ρ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
          filter_upwards [hVo.mem_nhds (hKV hx)] with y hy
          exact hρV y hy
        rw [Filter.EventuallyEq.fderiv_eq hev]
        simp
      have hρd : DifferentiableAt ℝ ρ x := hρcd.differentiable (by simp) x
      have hud : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ (-α)) x :=
        (hasFDerivAt_norm_rpow_neg hx0).differentiableAt
      have hpt : (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => ρ y * ‖y‖ ^ (-α)) x)
            (EuclideanSpace.single i 1)
          = ρ x * (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ (-α)) x)
              (EuclideanSpace.single i 1)
            + (fderiv ℝ ρ x) (EuclideanSpace.single i 1) * ‖x‖ ^ (-α) := by
        rw [show (fun y : EuclideanSpace ℝ (Fin n) => ρ y * ‖y‖ ^ (-α))
          = ((ρ : EuclideanSpace ℝ (Fin n) → ℝ)
            * (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ (-α))) from rfl]
        rw [fderiv_mul hρd hud]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hpt, hρx, hdρ, fderiv_norm_rpow_neg_apply hx0 i]
      ring
    · have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hzero, mul_zero]
      ring
  rw [hleft, hright] at hmain
  exact hmain

/-! ## 6. 梯度分量不属于 `L^p`（`(α+1)p ≥ n`） -/

/-- 弱梯度分量 `g_i(x) = -α x_i‖x‖^{-α-2}` 的 `p` 次范数等于
`α^p |x_i|^p ‖x‖^{-(α+2)p}`（逐点）。 -/
theorem norm_radial_grad_rpow {α p : ℝ} (hα : 0 < α) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖-α * ‖x‖ ^ (-α - 2) * x i‖ ^ p
      = α ^ p * (|x i| ^ p * ‖x‖ ^ (-(α + 2) * p)) := by
  have hA : 0 ≤ ‖x‖ ^ (-α - 2) := Real.rpow_nonneg (norm_nonneg x) _
  have habs : |(-α * ‖x‖ ^ (-α - 2) * x i)| = α * ‖x‖ ^ (-α - 2) * |x i| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hα, abs_of_nonneg hA]
  rw [Real.norm_eq_abs, habs]
  rw [mul_assoc α, Real.mul_rpow hα.le (mul_nonneg hA (abs_nonneg _)),
    Real.mul_rpow hA (abs_nonneg _), ← Real.rpow_mul (norm_nonneg x)]
  rw [show (-α - 2) * p = -(α + 2) * p by ring]
  ring

/-- **梯度分量不属于 `L^p`**（`(α+1)p ≥ n`）：`g_i(x) = -α x_i‖x‖^{-α-2}` 在单位球上
不 `L^p`。由 `not_integrableOn_ball_coord_rpow` 与逐点恒等式
`|g_i|^p = α^p |x_i|^p ‖x‖^{-(α+2)p}` 得到。 -/
theorem not_memLp_radial_grad [NeZero n] {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hαp : (n : ℝ) ≤ (α + 1) * p) (i : Fin n) :
    ¬ MemLp (fun x : EuclideanSpace ℝ (Fin n) => -α * ‖x‖ ^ (-α - 2) * x i)
      (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  intro hm
  have hp0' : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0').ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0'.le
  have hm' : Measurable (fun x : EuclideanSpace ℝ (Fin n) => -α * ‖x‖ ^ (-α - 2) * x i) := by
    measurability
  have hInt : Integrable
      (fun x => ‖-α * ‖x‖ ^ (-α - 2) * x i‖ ^ (ENNReal.ofReal p).toReal)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    (integrable_norm_rpow_iff hm'.aestronglyMeasurable hp0 hptop).mpr hm
  rw [htoReal] at hInt
  have hInt2 : Integrable
      (fun x => α ^ p * (|x i| ^ p * ‖x‖ ^ (-(α + 2) * p)))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    hInt.congr (Filter.Eventually.of_forall (fun x => norm_radial_grad_rpow hα i x))
  have hInt3 : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) => |x i| ^ p * ‖x‖ ^ (-(α + 2) * p))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    have hαp0 : α ^ p ≠ 0 := (Real.rpow_pos_of_pos hα p).ne'
    have h := hInt2.const_mul ((α ^ p)⁻¹)
    refine h.congr (Filter.Eventually.of_forall (fun x => ?_))
    field_simp
  exact not_integrableOn_ball_coord_rpow hα hp hαp i hInt3

/-! ## 7. 环境 14 的必要性（`p < ∞`） -/

/-- **必要性（`p < ∞`）**：`α > 0`、`1 ≤ p < ∞`、`(α+1)p ≥ n` 时
`u(x) = ‖x‖^{-α} ∉ W^{1,p}(B⁰(0,1))`。

按笔记第 982–1018 行：若 `u ∈ W^{1,p}`，取其弱梯度 `v`；`v` 与经典梯度 `g` 在
`U∖{0}` 上几乎处处相等（变分法基本原理），故 `g ∈ L^p`；但 `g` 的 `p` 次范数
在球上不可积，矛盾。 -/
theorem radial_singular_not_memWkp_of_le [NeZero n] {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hαp : (n : ℝ) ≤ (α + 1) * p) :
    ¬ MemWkp (ENNReal.ofReal p) 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x => ‖x‖ ^ (-α)) := by
  classical
  intro hu
  set U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 with hUdef
  have hU : IsOpen U := Metric.isOpen_ball
  -- 每个方向取一个弱导数
  have hv : ∀ i : Fin n, ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      extHasWeakDerivOn (fun x => ‖x‖ ^ (-α)) v U i ∧
        MemLp v (ENNReal.ofReal p) (volume.restrict U) := by
    intro i
    obtain ⟨v, hvweak, hvLp⟩ := hu.2 [i] (by simp)
    obtain ⟨h, h0, hg0⟩ := hvweak
    have h0' : h = fun x => ‖x‖ ^ (-α) := h0
    rw [h0'] at hg0
    exact ⟨v, hg0, hvLp⟩
  -- 取定一个方向
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  obtain ⟨v, hvweak, hvLp⟩ := hv i
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => -α * ‖x‖ ^ (-α - 2) * x i with hg
  -- Ω = U \ {0}
  set Ω : Set (EuclideanSpace ℝ (Fin n)) := U \ {0} with hΩdef
  have hΩ : IsOpen Ω := by
    rw [hΩdef]
    exact hU.sdiff isClosed_singleton
  have hΩmeas : MeasurableSet Ω := hΩ.measurableSet
  -- Ω 上的局部可积性
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hLIv : LocallyIntegrableOn v Ω :=
    (ext_locallyIntegrableOn_of_memLp hvLp hP1).mono_set Set.sdiff_subset
  have hLIg : LocallyIntegrableOn g Ω := by
    have h1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ (-α - 2)) Ω :=
      continuous_norm.continuousOn.rpow_const
        (fun x hx => Or.inl (norm_ne_zero_iff.mpr hx.2))
    have h2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) => x i) Ω := by
      fun_prop
    have h3 : ContinuousOn g Ω := by
      have := (h1.mul h2).const_mul (-α)
      simpa [hg, mul_assoc] using this
    exact h3.locallyIntegrableOn hΩmeas
  -- `v - g` 是 `Ω` 上的零分布
  have hzero : (fun x => v x - g x) =ᵐ[volume.restrict Ω] 0 := by
    refine ext_ae_eq_zero_of_forall_integral_mul_eq_zero hΩ (hLIv.sub hLIg) ?_
    intro ψ hψ hψc hψsub
    have hψU : tsupport ψ ⊆ U := fun x hx => (hψsub hx).1
    have hψ0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport ψ := fun hx => (hψsub hx).2 rfl
    have h1 := hvweak ψ hψ hψc hψU
    have h2 := integral_radial_singular_classical (n := n) (α := α) hψ hψc hψ0 i
    have hIv : Integrable (fun x => v x * ψ x) :=
      ext_integrable_mul_of_locallyIntegrableOn hLIv hψ hψc hψsub
    have hIg : Integrable (fun x => g x * ψ x) :=
      ext_integrable_mul_of_locallyIntegrableOn hLIg hψ hψc hψsub
    have hveq : ∫ x, v x * ψ x = ∫ x, g x * ψ x := by linarith
    have hpt : (fun x => (v x - g x) * ψ x) = fun x => v x * ψ x - g x * ψ x := by
      funext x
      ring
    rw [hpt, integral_sub hIv hIg, hveq]
    ring
  -- 把 `Ω` 上的 a.e. 相等搬到 `U`（差一个零测集 `{0}`）
  have hset : Ω =ᵐ[volume] U := by
    rw [hΩdef, MeasureTheory.ae_eq_set]
    constructor
    · simp
    · refine measure_mono_null ?_ (measure_singleton (0 : EuclideanSpace ℝ (Fin n)))
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
      by_contra hx0
      exact hx.2 ⟨hx.1, hx0⟩
  have hrestrict : volume.restrict Ω = volume.restrict U := Measure.restrict_congr_set hset
  have hzeroU : (fun x => v x - g x) =ᵐ[volume.restrict U] 0 := by
    rw [← hrestrict]
    exact hzero
  have hvg : v =ᵐ[volume.restrict U] g := by
    filter_upwards [hzeroU] with x hx
    have hx' : v x - g x = 0 := hx
    linarith
  have hgLp : MemLp g (ENNReal.ofReal p) (volume.restrict U) := by
    rw [memLp_iff] at hvLp ⊢
    rwa [eLpNorm_congr_ae hvg] at hvLp
  exact not_memLp_radial_grad hα hp hαp i hgLp

/-! ## 8. 环境 14 的必要性（`p = ∞`） -/

/-- **必要性（`p = ∞`）**：`α > 0` 时 `u(x) = ‖x‖^{-α} ∉ W^{1,∞}(B⁰(0,1))`。

笔记第 1020–1035 行：`u, v_i ∈ L^∞`，而 `|U| < ∞`，故 `u, v_i ∈ L^n`，
即 `u ∈ W^{1,n}`；套用 `p = n`（有限）的结论得 `(α+1)n < n`，与 `α > 0` 矛盾。 -/
theorem radial_singular_not_memWkp_top [NeZero n] {α : ℝ} (hα : 0 < α) :
    ¬ MemWkp (⊤ : ℝ≥0∞) 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      (fun x => ‖x‖ ^ (-α)) := by
  classical
  intro hu
  set U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 with hUdef
  have hUmeas : MeasurableSet U := Metric.isOpen_ball.measurableSet
  haveI : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact MeasureTheory.measure_ball_lt_top⟩
  -- `W^{1,∞} ⊆ W^{1,n}`（有限测度上 `L^∞ ⊆ L^n`）
  have hu' : MemWkp (ENNReal.ofReal (n : ℝ)) 1 U (fun x => ‖x‖ ^ (-α)) := by
    refine ⟨hu.1, fun is his => ?_⟩
    obtain ⟨g, hg, hgLp⟩ := hu.2 is his
    exact ⟨g, hg, hgLp.mono_exponent le_top⟩
  -- 有限 `p = n` 的必要性
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hpn : (n : ℝ) ≤ (α + 1) * (n : ℝ) := by nlinarith
  have hnot := radial_singular_not_memWkp_of_le (n := n) (p := (n : ℝ)) hα hn1 hpn
  exact hnot hu'

/-! ## 9. 完整断言（有限 `p`）：`W^{1,p}` 归属的充要条件 -/

/-- **`example:ch05-径向奇异` 的充要条件（`1 ≤ p < ∞`）**：
`u(x) = ‖x‖^{-α} ∈ W^{1,p}(B⁰(0,1))` 当且仅当 `p < n` 且 `0 < α < (n-p)/p`
（`α > 0`、`1 ≤ p` 为假设）。

充分性：`S02h_Radial.example_ch05_radial_singular_suff`；
必要性：`radial_singular_not_memWkp_of_le`（`(α+1)p ≥ n` 时矛盾）。 -/
theorem example_ch05_radial_singular_iff [NeZero n] {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) :
    MemWkp (ENNReal.ofReal p) 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun x => ‖x‖ ^ (-α)) ↔
      p < (n : ℝ) ∧ α < ((n : ℝ) - p) / p := by
  constructor
  · intro hu
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    -- `(α+1)p < n`（否则与必要性矛盾）
    have hlt : (α + 1) * p < (n : ℝ) := by
      by_contra hcon
      exact radial_singular_not_memWkp_of_le hα hp (le_of_not_gt hcon) hu
    refine ⟨?_, ?_⟩
    · nlinarith
    · rw [lt_div_iff₀ hp0]
      nlinarith
  · rintro ⟨hpn, hαp⟩
    exact example_ch05_radial_singular_suff hα hp hpn hαp

end LeanProject.PDE
