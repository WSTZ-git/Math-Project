import MathNote.PDE.Ch05.S09j_Dual

/-!
# 第 5 章 §9 定理 4：空间弱导数与时间弱导数交换（第 35 条）

对应 LaTeX：`contents/Chapter-05/section-09.tex`
（`theorem:ch05-更好空间映射`，L327–379；`Step 2` L358–370、`Step 3` L372–376）。

笔记在 `Step 2` 里写

```text
d/dt ∫_V |Dū|² = 2∫_V Dū·Dū'
```

在 `Step 3` 里令 `v := D^αu` 并断言 `v' ∈ L²(0,T;L²(U))`。两处都默认了

> **(第 35 条)** 若 `w'` 是 `w` 的时间弱导数，则 `D^αw'` 是 `t ↦ D^αw(t)` 的时间弱导数。

本文件补这一条。做法与笔记要求的一致：对二元试验函数 `φ(t)ψ(x)`
（`φ ∈ C_c^∞(0,T)`、`ψ ∈ C_c^∞(ℝⁿ)`）作**二维分部积分**

* 先 `x`：对 a.e. `t` 用 `w(t)` 的 `α` 阶空间弱导数，
  `∫_ℝⁿ (D^αw(t))·ψ = (-1)^{|α|} ∫_ℝⁿ w(t)·D^αψ`；
* 后 `t`：对固定试验函数 `D^αψ` 用 `w` 的时间弱导数，
  `∫_0^T φ'(t)⟨[w(t)],[D^αψ]⟩ = -∫_0^T φ(t)⟨[w'(t)],[D^αψ]⟩`

再把第二条反过来用一次（`w'` 的 `α` 阶空间弱导数），合并两次符号；
最后用 `C_c^∞(ℝⁿ)` 在 `L²` 中稠密把「与一切试验函数配对相等」提升为 `L²` 中的等式。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 时间弱导数推过连续线性算子 | `HasWeakDerivTime.map_clm` |
| `L²` 内积的积分表示（两个 `toLp` 之间） | `inner_toLp_toLp_eq_integral` |
| 内积与 Bochner 积分交换 | `inner_integral_smul_eq` |
| **二维分部积分（先 `x` 后 `t`）** | `twoDim_byParts` |
| **第 35 条主结论：`D^αw'` 是 `D^αw` 的时间弱导数** | `hasWeakDerivTime_derivRep` |
| 与一切试验函数配对相等 ⟹ `L²` 中相等 | `ext_of_inner_testFunction` |
| `Step 2` 的**零阶部分**（定理 2 用于 `X = L²`） | `exists_energyIdentity_L2` |

## 关于陈述的一个必要补充

第 35 条的原文只假设 `w ∈ L²(0,T;H^k(V))`、`w' ∈ L²(0,T;L²(V))`。要让
`D^αw'` 作为 `L²` 函数**存在**，必须（且只需）再假设 `w'` 也有 `α` 阶空间弱导数。
这一条在 `Step 3` 里由 `u' ∈ L²(0,T;H^m(U))` 提供；而 `Step 2` 的 `m = 0` 情形
只有 `ū' ∈ L²(0,T;L²)`，此时 `Dū'` 一般不存在（反例见下面 §4 的说明）。
`Step 2` 需要的是**另一条**事实：`d/dt‖Dū‖² = -2⟪[Δū],[ū']⟫`，只在**配对层面**
用到 `ū'`（`Δū` 由 `ū(t) ∈ H²` 提供）。本文件只交付了 `Step 2` 的零阶部分；
一阶部分（含对 `t` 磨光、取 `t₀`、`ε → 0`）由 `S09p_EnergyId.lean` 完成，路线见下面 §4 的说明。
-/

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

local notation "L2v" => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## 0. 工具：时间弱导数推过连续线性算子 -/

section PushCLM

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **时间弱导数推过连续线性算子**：若 `v` 是 `u` 的时间弱导数，`L` 连续线性，
则 `L ∘ v` 是 `L ∘ u` 的时间弱导数。

证明：`L (∫ φ' • u) = ∫ φ' • L(u)`（连续线性算子与 Bochner 积分交换，
`ContinuousLinearMap.integral_comp_comm`），再把 `L` 作用到弱导数恒等式两端。
两个可积性由 `MemLpTime 2` 与检验函数（及其导数）的有界性给出。 -/
theorem HasWeakDerivTime.map_clm {T : ℝ} {u v : ℝ → X}
    (hu : MemLpTime 2 T u) (hv : MemLpTime 2 T v)
    (h : HasWeakDerivTime T u v) (L : X →L[ℝ] Y) :
    HasWeakDerivTime T (fun t => L (u t)) (fun t => L (v t)) := by
  intro φ hφcd hφc hφsupp
  -- ── 检验函数与导数的界 ──
  obtain ⟨Cφ, hCφ0, hφbd, hφ'bd⟩ := exists_bound_testFunction hφcd hφc
  have hφmem : MemLp φ ∞ (volume.restrict (Set.Ioo 0 T)) :=
    memLp_top_of_bound hφcd.continuous.aestronglyMeasurable Cφ
      (Filter.Eventually.of_forall hφbd)
  have hφ'mem : MemLp (deriv φ) ∞ (volume.restrict (Set.Ioo 0 T)) :=
    memLp_top_of_bound (hφcd.continuous_deriv (by simp)).aestronglyMeasurable Cφ
      (Filter.Eventually.of_forall hφ'bd)
  -- ── 可积性 ──
  have hu_int : Integrable u (volume.restrict (Set.Ioo 0 T)) := hu.integrable (by norm_num)
  have hv_int : Integrable v (volume.restrict (Set.Ioo 0 T)) := hv.integrable (by norm_num)
  have hAint : Integrable (fun t => deriv φ t • u t) (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.smul_of_top_right hu_int hφ'mem
  have hBint : Integrable (fun t => φ t • v t) (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.smul_of_top_right hv_int hφmem
  -- ── 三步重写 ──
  have hstep1 : (∫ t in Set.Ioo 0 T, deriv φ t • L (u t))
      = ∫ t in Set.Ioo 0 T, L (deriv φ t • u t) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    exact (map_smul L (deriv φ t) (u t)).symm
  have hstep2 : (∫ t in Set.Ioo 0 T, L (deriv φ t • u t))
      = L (∫ t in Set.Ioo 0 T, deriv φ t • u t) :=
    ContinuousLinearMap.integral_comp_comm L hAint
  have hstep3 : (∫ t in Set.Ioo 0 T, L (φ t • v t))
      = ∫ t in Set.Ioo 0 T, φ t • L (v t) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    exact map_smul L (φ t) (v t)
  calc (∫ t in Set.Ioo 0 T, deriv φ t • L (u t))
      = ∫ t in Set.Ioo 0 T, L (deriv φ t • u t) := hstep1
    _ = L (∫ t in Set.Ioo 0 T, deriv φ t • u t) := hstep2
    _ = L (-(∫ t in Set.Ioo 0 T, φ t • v t)) := by rw [h φ hφcd hφc hφsupp]
    _ = -(L (∫ t in Set.Ioo 0 T, φ t • v t)) := by rw [map_neg]
    _ = -(∫ t in Set.Ioo 0 T, L (φ t • v t)) := by
          rw [(ContinuousLinearMap.integral_comp_comm L hBint).symm]
    _ = -(∫ t in Set.Ioo 0 T, φ t • L (v t)) := by rw [hstep3]

end PushCLM

/-! ## 1. `L²(ℝⁿ)` 内积的积分表示与积分交换 -/

section InnerTools

/-- **两个 `toLp` 之间的内积**：`⟪[f],[g]⟫ = ∫ f·g`。 -/
theorem inner_toLp_toLp_eq_integral {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hg : MemLp g 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x := by
  rw [real_inner_comm, inner_toLp_eq_integral_vol (y := hg.toLp g) hf]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hg] with x hx
  rw [hx, mul_comm]

/-- **内积与 Bochner 积分交换**：`⟪∫ c • F, y⟫ = ∫ c(t)·⟪F(t), y⟫`。

证明：`innerSL ℝ y` 是连续线性映射，故与 Bochner 积分交换。 -/
theorem inner_integral_smul_eq {μ : Measure ℝ} {F : ℝ → L2v} {c : ℝ → ℝ} {y : L2v}
    (h : Integrable (fun t => c t • F t) μ) :
    ⟪(∫ t, c t • F t ∂μ), y⟫ = ∫ t, c t * ⟪F t, y⟫ ∂μ := by
  have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ y) h
  simp only [innerSL_apply_apply, ContinuousLinearMap.map_smul, smul_eq_mul] at hcomm
  rw [real_inner_comm, ← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  show c t * ⟪y, F t⟫ = c t * ⟪F t, y⟫
  rw [real_inner_comm y (F t)]

/-- `toLp` 与「先取类再取代表元」的相容性：`[f]` 的代表元就是 `f`。 -/
theorem toLp_coeFn_eq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (hf.toLp f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] f :=
  MemLp.coeFn_toLp hf

/-- **与全部 `C_c^∞` 试验函数配对相等 ⟹ `L²` 中相等**。

证明：若 `X - Y ≠ 0`，设 `‖X - Y‖ = r > 0`；由 `C_c^∞(ℝⁿ)` 在 `L²` 中稠密，
存在试验函数 `ψ` 使 `‖(X - Y) - [ψ]‖ ≤ r/2`；于是
`r² = ⟪X-Y, X-Y⟫ = ⟪X-Y, (X-Y) - [ψ]⟫ ≤ r·(r/2)`，矛盾。 -/
theorem ext_of_inner_testFunction {X Y : L2v}
    (h : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ψ →
        ⟪X, h1ZeroLpVol ψ⟫ = ⟪Y, h1ZeroLpVol ψ⟫) :
    X = Y := by
  have hsub : X - Y = 0 := by
    by_contra hne
    have hpos : 0 < ‖X - Y‖ := norm_pos_iff.mpr hne
    -- 对一切试验函数，`⟪X - Y, [ψ]⟫ = 0`
    have hzero : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
        TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ψ →
          ⟪X - Y, h1ZeroLpVol ψ⟫ = 0 := by
      intro ψ hψ
      rw [inner_sub_left, h ψ hψ, sub_self]
    -- 稠密逼近：每一步给 `‖X - Y‖ ≤ ε`
    have hsmall : ∀ ε : ℝ, 0 < ε → ‖X - Y‖ ≤ ε := by
      intro ε hε
      have hXYmem : MemLp ((X - Y : L2v) : EuclideanSpace ℝ (Fin n) → ℝ) 2
          (volume : Measure (EuclideanSpace ℝ (Fin n))) := Lp.memLp (X - Y)
      have hXYmem' : MemLp ((X - Y : L2v) : EuclideanSpace ℝ (Fin n) → ℝ) 2
          (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) := by
        rw [Measure.restrict_univ]
        exact hXYmem
      obtain ⟨ψ, hψtest, hψε⟩ :=
        hmz_testFunction_dense_L2 (Ω := Set.univ) isOpen_univ hXYmem' (ε := ε) hε
      rw [Measure.restrict_univ] at hψε
      have hψmem : MemLp ψ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
        memLp_of_testFunction_univ hψtest
      -- `X - Y = [(X-Y)]`，故 `‖(X-Y) - [ψ]‖ = ‖[(X-Y) - ψ]‖ ≤ ε`
      have hrepr : X - Y = hXYmem.toLp ((X - Y : L2v) : EuclideanSpace ℝ (Fin n) → ℝ) :=
        (Lp.toLp_coeFn (X - Y) hXYmem).symm
      have hdist : ‖(X - Y) - hψmem.toLp ψ‖ ≤ ε := by
        rw [hrepr, norm_toLp_sub_toLp hXYmem hψmem]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hψε).trans_eq
          (ENNReal.toReal_ofReal hε.le)
      have hψeq : h1ZeroLpVol ψ = hψmem.toLp ψ := h1ZeroLpVol_eq_toLp hψmem
      have hz : ⟪X - Y, hψmem.toLp ψ⟫ = 0 := by
        rw [← hψeq]
        exact hzero ψ hψtest
      have hinner : ⟪X - Y, (X - Y) - hψmem.toLp ψ⟫ = ⟪X - Y, X - Y⟫ := by
        rw [inner_sub_right, hz, sub_zero]
      calc ‖X - Y‖ = ‖X - Y‖ ^ 2 / ‖X - Y‖ := by
            field_simp
        _ = ⟪X - Y, X - Y⟫ / ‖X - Y‖ := by rw [real_inner_self_eq_norm_sq]
        _ = ⟪X - Y, (X - Y) - hψmem.toLp ψ⟫ / ‖X - Y‖ := by rw [hinner]
        _ ≤ ‖X - Y‖ * ‖(X - Y) - hψmem.toLp ψ‖ / ‖X - Y‖ := by
            gcongr
            exact real_inner_le_norm _ _
        _ ≤ ‖X - Y‖ * ε / ‖X - Y‖ := by gcongr
        _ = ε := by field_simp
    have hle : ‖X - Y‖ ≤ ‖X - Y‖ / 2 := hsmall (‖X - Y‖ / 2) (by positivity)
    have hzero' : ‖X - Y‖ = 0 := by linarith
    exact hpos.ne' hzero'
  exact sub_eq_zero.mp hsub

end InnerTools

/-! ## 2. 二维分部积分（先 `x` 后 `t`）

对二元试验函数 `φ(t)ψ(x)`：先对 a.e. `t` 用 `w(t)` 的 `α` 阶空间弱导数，
再对固定试验函数 `D^αψ` 用 `w` 的时间弱导数。 -/

section TwoDim

variable {T : ℝ} {w w' g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {α : MultiIndex n}

/-- **二维分部积分**（第 35 条的核心恒等式）：

```text
∫_0^T φ'(t) ⟨[D^αw(t)], [ψ]⟩ dt = -(-1)^{|α|} ∫_0^T φ(t) ⟨[w'(t)], [D^αψ]⟩ dt .
```

证明按笔记要求的顺序：

1. **先 `x`**：对 a.e. `t`（其实对每个 `t`）用 `HasWeakDerivMulti` 的分部积分，
   `⟨[D^αw(t)],[ψ]⟩ = (-1)^{|α|}⟨[w(t)],[D^αψ]⟩`；
2. **后 `t`**：`t ↦ ⟨[w(t)],[D^αψ]⟩` 的时间弱导数（同乘 `φ'` 再积分）由
   `HasWeakDerivTime.map_clm` 给出（作用连续线性映射 `innerSL ℝ [D^αψ]`）。 -/
theorem twoDim_byParts
    (hw : ∀ t, MemLp (w t) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hw' : ∀ t, MemLp (w' t) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hg : ∀ t, MemLp (g t) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hTw : MemLpTime 2 T fun t => (hw t).toLp (w t))
    (hTw' : MemLpTime 2 T fun t => (hw' t).toLp (w' t))
    (hTg : MemLpTime 2 T fun t => (hg t).toLp (g t))
    (hwk : ∀ t, HasWeakDerivMulti (w t) α (g t))
    (hderiv : HasWeakDerivTime T (fun t => (hw t).toLp (w t))
      (fun t => (hw' t).toLp (w' t)))
    {φ : ℝ → ℝ} (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ)
    (hφsupp : Function.support φ ⊆ Set.Ioo 0 T)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ψ) :
    (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x, g t x * ψ x))
      = -((-1 : ℝ) ^ α.length * ∫ t in Set.Ioo 0 T, φ t * (∫ x, w' t x *
          iterDeriv ψ α.reverse x)) := by
  -- ── 试验函数 `D^αψ` ──
  have hDψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv ψ α.reverse) :=
    contDiff_iterDeriv hψ.1 α.reverse
  have hDψc : HasCompactSupport (iterDeriv ψ α.reverse) :=
    hasCompactSupport_iterDeriv hψ.2.1 α.reverse
  have hDψtest : TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (iterDeriv ψ α.reverse) := ⟨hDψcd, hDψc, Set.subset_univ _⟩
  have hψmem : MemLp ψ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    memLp_of_testFunction_univ hψ
  have hDψmem : MemLp (iterDeriv ψ α.reverse) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    memLp_of_testFunction_univ hDψtest
  -- ── 检验函数的界 ──
  obtain ⟨Cφ, hCφ0, hφbd, hφ'bd⟩ := exists_bound_testFunction hφcd hφc
  have hφmem : MemLp φ ∞ (volume.restrict (Set.Ioo 0 T)) :=
    memLp_top_of_bound hφcd.continuous.aestronglyMeasurable Cφ
      (Filter.Eventually.of_forall hφbd)
  have hφ'mem : MemLp (deriv φ) ∞ (volume.restrict (Set.Ioo 0 T)) :=
    memLp_top_of_bound (hφcd.continuous_deriv (by simp)).aestronglyMeasurable Cφ
      (Filter.Eventually.of_forall hφ'bd)
  -- ── 可积性 ──
  have hg_int : Integrable (fun t => deriv φ t • (hg t).toLp (g t))
      (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.smul_of_top_right (hTg.integrable (by norm_num)) hφ'mem
  have hw_int : Integrable (fun t => deriv φ t • (hw t).toLp (w t))
      (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.smul_of_top_right (hTw.integrable (by norm_num)) hφ'mem
  have hw'_int : Integrable (fun t => φ t • (hw' t).toLp (w' t))
      (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.smul_of_top_right (hTw'.integrable (by norm_num)) hφmem
  -- ── Step A：`先 x`（逐 `t`） ──
  have hA : ∀ t, (∫ x, g t x * ψ x)
      = (-1 : ℝ) ^ α.length * (∫ x, w t x * iterDeriv ψ α.reverse x) := by
    intro t
    have hbp := hasWeakDerivMulti_integral_byParts α (g t) (hwk t) ψ hψ.1 hψ.2.1
    -- `∫ w·D^αψ = (-1)^|α| ∫ g·ψ`，两边乘 `(-1)^|α|`
    have hsq : ((-1 : ℝ) ^ α.length) * ((-1 : ℝ) ^ α.length) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨α.length, by ring⟩
    calc (∫ x, g t x * ψ x)
        = ((-1 : ℝ) ^ α.length * (-1 : ℝ) ^ α.length) * ∫ x, g t x * ψ x := by
          rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ α.length * ((-1 : ℝ) ^ α.length * ∫ x, g t x * ψ x) := by ring
      _ = (-1 : ℝ) ^ α.length * (∫ x, w t x * iterDeriv ψ α.reverse x) := by
          rw [hbp]
  -- ── Step B：把 `∫ x, g t x * ψ x` 与内积挂钩 ──
  have hB : ∀ t, ⟪(hg t).toLp (g t), hψmem.toLp ψ⟫ = ∫ x, g t x * ψ x :=
    fun t => inner_toLp_toLp_eq_integral (hg t) hψmem
  have hB' : ∀ t, ⟪(hw t).toLp (w t), hDψmem.toLp (iterDeriv ψ α.reverse)⟫
      = ∫ x, w t x * iterDeriv ψ α.reverse x :=
    fun t => inner_toLp_toLp_eq_integral (hw t) hDψmem
  have hB'' : ∀ t, ⟪(hw' t).toLp (w' t), hDψmem.toLp (iterDeriv ψ α.reverse)⟫
      = ∫ x, w' t x * iterDeriv ψ α.reverse x :=
    fun t => inner_toLp_toLp_eq_integral (hw' t) hDψmem
  -- ── Step C：`∫ φ'·⟨[g],[ψ]⟩ = ⟪∫φ'•[g], [ψ]⟫` ──
  have hC : (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x, g t x * ψ x))
      = ⟪(∫ t in Set.Ioo 0 T, deriv φ t • (hg t).toLp (g t)), hψmem.toLp ψ⟫ := by
    rw [inner_integral_smul_eq hg_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show deriv φ t * (∫ x, g t x * ψ x)
      = deriv φ t * ⟪(hg t).toLp (g t), hψmem.toLp ψ⟫
    rw [hB t]
  -- ── Step D：`∫ φ'·⟨[w],[D^αψ]⟩ = -∫ φ·⟨[w'],[D^αψ]⟩`（时间弱导数） ──
  have hD : (∫ t in Set.Ioo 0 T, deriv φ t *
        (∫ x, w t x * iterDeriv ψ α.reverse x))
      = -(∫ t in Set.Ioo 0 T, φ t * (∫ x, w' t x * iterDeriv ψ α.reverse x)) := by
    -- 用 `hderiv` 把时间弱导数与试验函数 `D^αψ` 配对
    have hpair : ⟪(∫ t in Set.Ioo 0 T, deriv φ t • (hw t).toLp (w t)),
        hDψmem.toLp (iterDeriv ψ α.reverse)⟫
        = ⟪-(∫ t in Set.Ioo 0 T, φ t • (hw' t).toLp (w' t)),
          hDψmem.toLp (iterDeriv ψ α.reverse)⟫ := by
      rw [hderiv φ hφcd hφc hφsupp]
    rw [inner_integral_smul_eq hw_int, inner_neg_left,
      inner_integral_smul_eq hw'_int] at hpair
    have e1 : (∫ t in Set.Ioo 0 T, deriv φ t * ⟪(hw t).toLp (w t),
          hDψmem.toLp (iterDeriv ψ α.reverse)⟫)
        = ∫ t in Set.Ioo 0 T, deriv φ t * (∫ x, w t x * iterDeriv ψ α.reverse x) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show deriv φ t * ⟪(hw t).toLp (w t), hDψmem.toLp (iterDeriv ψ α.reverse)⟫
        = deriv φ t * (∫ x, w t x * iterDeriv ψ α.reverse x)
      rw [hB' t]
    have e2 : (∫ t in Set.Ioo 0 T, φ t * ⟪(hw' t).toLp (w' t),
          hDψmem.toLp (iterDeriv ψ α.reverse)⟫)
        = ∫ t in Set.Ioo 0 T, φ t * (∫ x, w' t x * iterDeriv ψ α.reverse x) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show φ t * ⟪(hw' t).toLp (w' t), hDψmem.toLp (iterDeriv ψ α.reverse)⟫
        = φ t * (∫ x, w' t x * iterDeriv ψ α.reverse x)
      rw [hB'' t]
    rw [e1, e2] at hpair
    exact hpair
  -- ── Step E：把 Step A 代进 `hAC` ──
  have hAC : (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x, g t x * ψ x))
      = (-1 : ℝ) ^ α.length * (∫ t in Set.Ioo 0 T, deriv φ t *
          (∫ x, w t x * iterDeriv ψ α.reverse x)) := by
    rw [show (fun t => deriv φ t * (∫ x, g t x * ψ x))
        = (fun t => (-1 : ℝ) ^ α.length *
            (deriv φ t * (∫ x, w t x * iterDeriv ψ α.reverse x))) from by
      funext t
      rw [hA t]
      ring]
    rw [integral_const_mul]
  rw [hAC, hD]
  ring

end TwoDim

/-! ## 3. 第 35 条：`D^αw'` 是 `D^αw` 的时间弱导数 -/

section Commute

variable {T : ℝ} {w w' g g' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {α : MultiIndex n}

/-- **第 35 条（主结论）**：设

* 对每个 `t`，`g t`、`g' t` 分别是 `w t`、`w' t` 的 `α` 阶空间弱导数；
* `[w']` 是 `[w]` 的时间弱导数；
* 四族函数都属于 `L²(0,T;L²(ℝⁿ))`；

则 `[g']` 是 `[g]` 的时间弱导数，即**空间弱导数与时间弱导数交换**：
`(D^αw)' = D^αw'`。

证明：对二元试验函数作 `twoDim_byParts`（先 `x` 后 `t`），再用 `w'` 一侧的
空间分部积分把 `⟨[w'],[D^αψ]⟩` 换成 `(-1)^{|α|}⟨[g'],[ψ]⟩`，
两次 `(-1)^{|α|}` 抵消；最后用 `C_c^∞` 在 `L²` 中稠密（`ext_of_inner_testFunction`）。 -/
theorem hasWeakDerivTime_derivRep
    (hw : ∀ t, MemLp (w t) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hw' : ∀ t, MemLp (w' t) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hg : ∀ t, MemLp (g t) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hg' : ∀ t, MemLp (g' t) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hTw : MemLpTime 2 T fun t => (hw t).toLp (w t))
    (hTw' : MemLpTime 2 T fun t => (hw' t).toLp (w' t))
    (hTg : MemLpTime 2 T fun t => (hg t).toLp (g t))
    (hTg' : MemLpTime 2 T fun t => (hg' t).toLp (g' t))
    (hwk : ∀ t, HasWeakDerivMulti (w t) α (g t))
    (hwk' : ∀ t, HasWeakDerivMulti (w' t) α (g' t))
    (hderiv : HasWeakDerivTime T (fun t => (hw t).toLp (w t))
      (fun t => (hw' t).toLp (w' t))) :
    HasWeakDerivTime T (fun t => (hg t).toLp (g t)) (fun t => (hg' t).toLp (g' t)) := by
  intro φ hφcd hφc hφsupp
  -- ── 与任意试验函数 `ψ` 配对 ──
  have key : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ψ →
        ⟪(∫ t in Set.Ioo 0 T, deriv φ t • (hg t).toLp (g t)), h1ZeroLpVol ψ⟫
          = ⟪-(∫ t in Set.Ioo 0 T, φ t • (hg' t).toLp (g' t)), h1ZeroLpVol ψ⟫ := by
    intro ψ hψ
    have hψmem : MemLp ψ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      memLp_of_testFunction_univ hψ
    have hψeq : h1ZeroLpVol ψ = hψmem.toLp ψ := h1ZeroLpVol_eq_toLp hψmem
    rw [hψeq]
    -- 左侧
    have hDψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv ψ α.reverse) :=
      contDiff_iterDeriv hψ.1 α.reverse
    have hDψc : HasCompactSupport (iterDeriv ψ α.reverse) :=
      hasCompactSupport_iterDeriv hψ.2.1 α.reverse
    have hDψmem : MemLp (iterDeriv ψ α.reverse) 2
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      memLp_of_testFunction_univ ⟨hDψcd, hDψc, Set.subset_univ _⟩
    -- `w'` 一侧的空间分部积分：`∫ w'·D^αψ = (-1)^|α| ∫ g'·ψ`
    have hbp' : ∀ t, (∫ x, w' t x * iterDeriv ψ α.reverse x)
        = (-1 : ℝ) ^ α.length * (∫ x, g' t x * ψ x) := by
      intro t
      have hp := hasWeakDerivMulti_integral_byParts α (g' t) (hwk' t) ψ hψ.1 hψ.2.1
      rw [hp]
    -- 可积性
    obtain ⟨Cφ, hCφ0, hφbd, hφ'bd⟩ := exists_bound_testFunction hφcd hφc
    have hφmem : MemLp φ ∞ (volume.restrict (Set.Ioo 0 T)) :=
      memLp_top_of_bound hφcd.continuous.aestronglyMeasurable Cφ
        (Filter.Eventually.of_forall hφbd)
    have hφ'mem : MemLp (deriv φ) ∞ (volume.restrict (Set.Ioo 0 T)) :=
      memLp_top_of_bound (hφcd.continuous_deriv (by simp)).aestronglyMeasurable Cφ
        (Filter.Eventually.of_forall hφ'bd)
    have hg_int : Integrable (fun t => deriv φ t • (hg t).toLp (g t))
        (volume.restrict (Set.Ioo 0 T)) :=
      Integrable.smul_of_top_right (hTg.integrable (by norm_num)) hφ'mem
    have hg'_int : Integrable (fun t => φ t • (hg' t).toLp (g' t))
        (volume.restrict (Set.Ioo 0 T)) :=
      Integrable.smul_of_top_right (hTg'.integrable (by norm_num)) hφmem
    -- 左端化为标量积分
    have hleft : ⟪(∫ t in Set.Ioo 0 T, deriv φ t • (hg t).toLp (g t)),
        hψmem.toLp ψ⟫
        = ∫ t in Set.Ioo 0 T, deriv φ t * (∫ x, g t x * ψ x) := by
      rw [inner_integral_smul_eq hg_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show deriv φ t * ⟪(hg t).toLp (g t), hψmem.toLp ψ⟫
        = deriv φ t * (∫ x, g t x * ψ x)
      rw [inner_toLp_toLp_eq_integral (hg t) hψmem]
    -- 右端化为标量积分
    have hright : ⟪-(∫ t in Set.Ioo 0 T, φ t • (hg' t).toLp (g' t)), hψmem.toLp ψ⟫
        = -(∫ t in Set.Ioo 0 T, φ t * (∫ x, g' t x * ψ x)) := by
      rw [inner_neg_left, inner_integral_smul_eq hg'_int]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show φ t * ⟪(hg' t).toLp (g' t), hψmem.toLp ψ⟫
        = φ t * (∫ x, g' t x * ψ x)
      rw [inner_toLp_toLp_eq_integral (hg' t) hψmem]
    -- 标量恒等式：二维分部积分 + `w'` 一侧的空间分部积分
    have hswap : (∫ t in Set.Ioo 0 T, φ t * (∫ x, w' t x * iterDeriv ψ α.reverse x))
        = (-1 : ℝ) ^ α.length * (∫ t in Set.Ioo 0 T, φ t * (∫ x, g' t x * ψ x)) := by
      rw [show (fun t => φ t * (∫ x, w' t x * iterDeriv ψ α.reverse x))
          = (fun t => (-1 : ℝ) ^ α.length *
              (φ t * (∫ x, g' t x * ψ x))) from by
        funext t
        rw [hbp' t]
        ring]
      rw [integral_const_mul]
    have hscal : (∫ t in Set.Ioo 0 T, deriv φ t * (∫ x, g t x * ψ x))
        = -(∫ t in Set.Ioo 0 T, φ t * (∫ x, g' t x * ψ x)) := by
      have h2 := twoDim_byParts hw hw' hg hTw hTw' hTg hwk hderiv hφcd hφc hφsupp hψ
      rw [h2, hswap]
      have hsq : (-1 : ℝ) ^ α.length * (-1 : ℝ) ^ α.length = 1 := by
        rw [← pow_add]
        exact Even.neg_one_pow ⟨α.length, by ring⟩
      rw [← mul_assoc, hsq, one_mul]
    rw [hleft, hright, hscal]
  exact ext_of_inner_testFunction key

end Commute

/-! ## 4. 定理 4 的 `Step 2`：零阶部分（`X = L²(ℝⁿ)` 上的定理 2）

`Step 2` 要把 `‖ū(t)‖_{H¹}² = ‖ū(t)‖²_{L²} + ‖Dū(t)‖²_{L²}` 的两部分分别控制：

* **零阶部分**（本节）：对 `X = L²(ℝⁿ)` 用定理 2（抽象微积分），
  `t ↦ ‖[ū(t)]‖²_{L²}` 绝对连续，且
  `‖[ū(t)]‖² = ‖[ū(s)]‖² + 2∫_s^t ⟪[ū'(τ)],[ū(τ)]⟫ dτ`；
* **一阶部分**：`t ↦ ‖Dū(t)‖²_{L²}`。这一部分**不能**同样用定理 2：它需要
  `t ↦ [Dū(t)]` 在 `L²` 中的时间弱导数属于 `L²(0,T;L²)`，而
  `ū ∈ L²(0,T;H²)`、`ū' ∈ L²(0,T;L²)` **不蕴含** `ū' ∈ L²(0,T;H¹)`，
  故 `[Dū']` 未必存在（构造：取 `f_k` 使 `‖f_k‖_{L²}=1`、
  `‖Df_k‖ = 2^{k/2}`、`‖f_k‖_{H²}=2^k`（`‖Df_k‖² ≤ ‖f_k‖‖Δf_k‖` 允许），
  `c_k` 取宽度 `4^{-k}` 的磨光脉冲、峰值 `√(2^{-k}·4^{-k})`、支集两两不交，
  `ū(t) = Σ_k c_k(t)f_k`；则 `‖ū‖²_{L²(0,T;H²)} = Σ_k 2^{-3k}`、
  `∫_0^T‖ū'‖² = Σ_k 2^{-k}` 都有限，而 `∫_0^T‖ū'‖²_{H¹} = Σ_k 2^{-k}·2^{k} = ∞`）。
  正确的形式是笔记第 361–362 行的

  ```text
  d/dt‖Dū‖² = 2∫_V Dū·(Dū)' = -2∫_V Δū·ū' ,
  ```

  右端 `-2⟪[Δū(t)],[ū'(t)]⟫` 由 `ū(t) ∈ H²`、`ū'(t) ∈ L²` 直接可算；
  把它从 `t₀` 积到 `t` 需要 `t ↦ ⟪[Δū(t)],[ū'(t)]⟫` 的 `L¹` 可积性（已具备），
  再取 `t₀` 使 `‖Dū(t₀)‖² ≤ (1/T)∫_0^T‖Dū‖²`（第 2 条的修正）。
  这一部分后由 `S09p_EnergyId.lean` 完成。 -/

section Step2Zero

variable {T : ℝ}

/-- **`Step 2` 的零阶部分**：`t ↦ ‖[ū(t)]‖²_{L²(ℝⁿ)}` 在 `[0,T]` 上绝对连续，
且满足配对恒等式
`‖[ū(t)]‖² = ‖[ū(s)]‖² + 2∫_s^t ⟪[ū'(τ)],[ū(τ)]⟫ dτ`（`0 ≤ s ≤ t ≤ T`）。

这是 `otherSpaces.osp_hilbertMoreCalculus`（定理 2 的 `X` 为实 Hilbert 空间版本）
在 `X = L²(ℝⁿ)` 上的直接实例化：输入恰为 `ū ∈ W^{1,2}(0,T;L²)`，即
`MemLpTime 2 T [ū]`、`HasWeakDerivTime T [ū] [ū']`、`MemLpTime 2 T [ū']`。 -/
theorem exists_energyIdentity_L2 (hT : 0 < T)
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hv : ∀ t, MemLp (v t) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (huT : MemLpTime 2 T fun t => (hu t).toLp (u t))
    (hvT : MemLpTime 2 T fun t => (hv t).toLp (v t))
    (hderiv : HasWeakDerivTime T (fun t => (hu t).toLp (u t))
      (fun t => (hv t).toLp (v t))) :
    ∃ ut : ℝ → L2v, MemCTime T ut ∧
      (fun t => (hu t).toLp (u t)) =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
      AbsolutelyContinuousOnInterval (fun t => ‖ut t‖ ^ 2) 0 T ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ‖ut t‖ ^ 2 = ‖ut s‖ ^ 2 + ∫ τ in s..t, 2 * ⟪(hv τ).toLp (v τ), ut τ⟫ := by
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hW : MemW1pTime 2 T (fun t => (hu t).toLp (u t)) :=
    ⟨huT, fun t => (hv t).toLp (v t), hderiv, hvT⟩
  obtain ⟨ut, hC, hme, hAC, _hderiv, hFTC, _hb⟩ :=
    osp_hilbertMoreCalculus (X := L2v) hT hW hderiv hvT
  exact ⟨ut, hC, hme, hAC, hFTC⟩

end Step2Zero

end ch05s09

end LeanProject.PDE
