import MathNote.PDE.Ch05.S09e_Bridge2

/-!
# 第 5 章 §9 定理 4：`E` 作为 `L²` 连续线性算子，以及 `ū' = E(u')`

对应 LaTeX：contents/Chapter-05/section-09.tex，`theorem:ch05-更好空间映射`（L327–379）。

笔记第 356 行的原话是：

> ……并有估计 ‖ū'‖ ≤ C‖u'‖。**这只要考虑 `t` 变量中的差商**，回忆差商中的方法，
> 并注意 `E` 是从 `L²(U)` 到 `L²(V)` 的**有界线性算子**，即得。

`S09d`／`S09e` 的路线是「差商 ⟹ 弱导数 ⟹ 用 `E` 的 Lipschitz 性把差商收敛搬到 `ū`」，
它需要 `W^{1,2}(0,T;X)` 的时间弱导数与差商极限的两个方向（`S09e` 已补第一方向，
第二方向「弱导数 ⟹ 差商收敛」未补）。

本文件走笔记那句话的字面路线，**绕过差商**：把 `E` 组装成 `L²(U) → L²(ℝⁿ)` 的
连续线性算子，然后直接把时间弱导数的积分恒等式**推过** `E`——连续线性算子与
Bochner 积分交换，故对检验函数 `φ` 有

```text
∫ φ' • [E(u(t))] = E(∫ φ' • [u(t)]) = E(-(∫ φ • [u'(t)])) = -(∫ φ • [E(u'(t))])，
```

右端正是「`E(u')` 是 `E(u)` 的时间弱导数」。这条路线完全不需要差商。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| `E` 作用在 `L²(U)` 的等价类上 | `extOpLpFun`、`extOpLpFun_coeFn` |
| 加法性／齐次性 | `extOpLpFun_add`、`extOpLpFun_smul` |
| `L²` 范数估计（`Lipschitz`） | `extOpLpFun_norm_le`、`extOpLpConst`、`extOpCLM_norm_apply_le` |
| **连续线性算子 `E : L²(U) →L[ℝ] L²(ℝⁿ)`** | `extOpLpLM`、`extOpCLM` |
| `E` 与 `MemLp.toLp` 的相容性 | `extOpCLM_toLp` |
| **弱导数推过 `E`** | `weakDerivTime_extOp` |
| `ū ∈ L²(0,T;L²(ℝⁿ))` 及范数估计 | `extOp_memLpTime` |
| `t ↦ [ū(t)]` 的强可测性 | `extOp_aestronglyMeasurable_toLp` |
| 每时刻的 `H^{m+1}` 成员性与范数估计 | `extOp_memWkpOn_uniform`、`extOp_memWkpOn_uniform_succ` |
| **`ū' = E(u')`（含 `‖ū'‖ ≤ C‖u'‖`）** | `hasWeakDerivTime_extOp` |

## 与笔记的对应

* `‖ū'‖ ≤ C‖u'‖` 是 `extOp_memLpTime`（常数取 `extOpLpConst`，与 `u'`、`T` 无关）；
* `ū' = E(u')` 是 `weakDerivTime_extOp`（取 `u := u`、`v := u'`）；
* `ū ∈ L²(0,T;H^{m+2}(V))` 的**半范数**部分与 `E` 在 `W^{m+2,2}` 上的有界性
  是 `extOp_memWkpOn_uniform_succ`（逐时刻成立，常数与 `t` 无关）；
  把它升成 `t` 上的 `L²` 函数需要 `t ↦ ‖ū(t)‖_{H^{m+2}}` 的可测性，
  本库缺此基础设施（见文件末节）。
-/

set_option maxHeartbeats 4000000

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

namespace ch05s09

variable {n : ℕ}

/-! ## 1. `E` 在 `L²` 等价类上的定义与线性 -/

section CLM

variable [NeZero n] {m : ℕ}

/-- **`E` 作用在 `L²(U)` 的等价类上**：`[u] ↦ [E u]`。

良定义性由 `extOp_ae_eq_of_ae_eq` 给出（`u = v` 于 `U` 上几乎处处 ⟹ `Eu = Ev` 于
全空间几乎处处），可测性由 `extOp_aestronglyMeasurable` 给出，
`L²` 成员性由 `extOp_memLp` 给出。 -/
noncomputable def extOpLpFun (D : ExtOpData (n := n) m)
    (f : Lp ℝ 2 (volume.restrict D.U)) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (extOp_memLp D (Lp.memLp f)).toLp (D.op ⇑f)

/-- `extOpLpFun` 的代表元就是显式公式 `D.op`。 -/
theorem extOpLpFun_coeFn (D : ExtOpData (n := n) m)
    (f : Lp ℝ 2 (volume.restrict D.U)) :
    ⇑(extOpLpFun D f) =ᵐ[volume] D.op ⇑f :=
  MemLp.coeFn_toLp _

/-- **`E` 在 `L²(U)` 上对加法线性。** -/
theorem extOpLpFun_add (D : ExtOpData (n := n) m)
    (f g : Lp ℝ 2 (volume.restrict D.U)) :
    extOpLpFun D (f + g) = extOpLpFun D f + extOpLpFun D g := by
  refine Lp.ext ?_
  have h₁ := extOpLpFun_coeFn D (f + g)
  have h₂ := extOp_ae_eq_of_ae_eq D (Lp.memLp (f + g)).aestronglyMeasurable
    ((Lp.memLp f).add (Lp.memLp g)).aestronglyMeasurable (Lp.memLp (f + g))
    ((Lp.memLp f).add (Lp.memLp g)) (Lp.coeFn_add f g)
  have h₃ := extOpLpFun_coeFn D f
  have h₄ := extOpLpFun_coeFn D g
  have h₅ := Lp.coeFn_add (extOpLpFun D f) (extOpLpFun D g)
  filter_upwards [h₁, h₂, h₃, h₄, h₅] with x e₁ e₂ e₃ e₄ e₅
  simp only [Pi.add_apply] at e₅ ⊢
  rw [e₁, e₂, e₅, e₃, e₄]
  exact congrFun (extOp_add D ⇑f ⇑g) x

/-- **`E` 在 `L²(U)` 上对实数数乘线性。** -/
theorem extOpLpFun_smul (D : ExtOpData (n := n) m) (c : ℝ)
    (f : Lp ℝ 2 (volume.restrict D.U)) :
    extOpLpFun D (c • f) = c • extOpLpFun D f := by
  refine Lp.ext ?_
  have h₁ := extOpLpFun_coeFn D (c • f)
  have h₂ := extOp_ae_eq_of_ae_eq D (Lp.memLp (c • f)).aestronglyMeasurable
    ((Lp.memLp f).const_smul c).aestronglyMeasurable (Lp.memLp (c • f))
    ((Lp.memLp f).const_smul c) (Lp.coeFn_smul c f)
  have h₃ := extOpLpFun_coeFn D f
  have h₄ := Lp.coeFn_smul c (extOpLpFun D f)
  filter_upwards [h₁, h₂, h₃, h₄] with x e₁ e₂ e₃ e₄
  simp only [Pi.smul_apply] at e₄ ⊢
  rw [e₁, e₂, e₄, e₃]
  exact congrFun (extOp_smul D c ⇑f) x

/-- `E` 作为 `L²(U) → L²(ℝⁿ)` 的**线性映射**。 -/
noncomputable def extOpLpLM (D : ExtOpData (n := n) m) :
    Lp ℝ 2 (volume.restrict D.U) →ₗ[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) where
  toFun := extOpLpFun D
  map_add' := extOpLpFun_add D
  map_smul' := extOpLpFun_smul D

/-- **`E` 的 `L²` 范数估计**（任取 `‖E‖` 的一个界），由 `extOp_eLpNorm_le` 取 `p = 2`。 -/
theorem extOpLpFun_norm_le (D : ExtOpData (n := n) m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp ℝ 2 (volume.restrict D.U), ‖extOpLpFun D f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := extOp_eLpNorm_le (p := 2) D (by norm_num) (by norm_num)
  refine ⟨C, hC0, fun f => ?_⟩
  have h1 : ‖extOpLpFun D f‖ = (eLpNorm (D.op ⇑f) 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (extOpLpFun_coeFn D f)]
  have hfin : ENNReal.ofReal C * eLpNorm ⇑f 2 (volume.restrict D.U) ≠ ⊤ :=
    ne_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).eLpNorm_lt_top)
  rw [h1]
  refine (ENNReal.toReal_mono hfin (hC ⇑f (Lp.memLp f))).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0, ← Lp.norm_def]

/-- `E` 的 `L²` 范数估计中的常数。 -/
noncomputable def extOpLpConst (D : ExtOpData (n := n) m) : ℝ :=
  Classical.choose (extOpLpFun_norm_le D)

theorem extOpLpConst_nonneg (D : ExtOpData (n := n) m) : 0 ≤ extOpLpConst D :=
  (Classical.choose_spec (extOpLpFun_norm_le D)).1

theorem extOpLpFun_norm_le_const (D : ExtOpData (n := n) m)
    (f : Lp ℝ 2 (volume.restrict D.U)) : ‖extOpLpFun D f‖ ≤ extOpLpConst D * ‖f‖ :=
  (Classical.choose_spec (extOpLpFun_norm_le D)).2 f

/-- **扩张算子 `E` 作为 `L²(U) → L²(ℝⁿ)` 的连续线性算子**
（笔记第 356 行「`E` 是从 `L²(U)` 到 `L²(V)` 的有界线性算子」的算子层形式）。 -/
noncomputable def extOpCLM (D : ExtOpData (n := n) m) :
    Lp ℝ 2 (volume.restrict D.U) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (extOpLpLM D).mkContinuous (extOpLpConst D) (extOpLpFun_norm_le_const D)

/-- `extOpCLM` 的底层函数就是 `extOpLpFun`。 -/
theorem extOpCLM_apply (D : ExtOpData (n := n) m)
    (f : Lp ℝ 2 (volume.restrict D.U)) : extOpCLM D f = extOpLpFun D f := rfl

/-- `extOpCLM` 的范数估计（逐点形式，便于下游使用）。 -/
theorem extOpCLM_norm_apply_le (D : ExtOpData (n := n) m)
    (f : Lp ℝ 2 (volume.restrict D.U)) : ‖extOpCLM D f‖ ≤ extOpLpConst D * ‖f‖ :=
  extOpLpFun_norm_le_const D f

/-- **`E` 与 `MemLp.toLp` 相容**：把属 `L²(U)` 的函数先取类再作用 `E`，
等于先作用 `E` 再取类。这是「`E` 作用在 `L²` 等价类上」的良定义性在证明中的用法。 -/
theorem extOpCLM_toLp (D : ExtOpData (n := n) m)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 (volume.restrict D.U)) :
    extOpCLM D (hu.toLp u) = (extOp_memLp D hu).toLp (D.op u) := by
  rw [extOpCLM_apply]
  refine Lp.ext ?_
  have h₁ := extOpLpFun_coeFn D (hu.toLp u)
  have h₂ := extOp_ae_eq_of_ae_eq D (Lp.memLp (hu.toLp u)).aestronglyMeasurable
    hu.aestronglyMeasurable (Lp.memLp (hu.toLp u)) hu (MemLp.coeFn_toLp hu)
  have h₃ := MemLp.coeFn_toLp (extOp_memLp D hu)
  filter_upwards [h₁, h₂, h₃] with x e₁ e₂ e₃
  rw [e₁, e₂, e₃]

end CLM

/-! ## 2. 把时间弱导数推过 `E`

笔记第 356 行的第二个内容是 `ū' = E(u')`。做法：对检验函数 `φ`，`WeakDerivTime` 的
恒等式是 `L²(U)` 中的一个等式；连续线性算子与 Bochner 积分交换
（`ContinuousLinearMap.integral_comp_comm`），故把 `E` 作用到恒等式两端即得 `L²(ℝⁿ)`
中的对应恒等式，右端的被积函数正是 `φ • [E(u'(t))]`。 -/

/-- 检验函数与其导数的公共界（`WeakDerivTime` 的证明里反复用到）。 -/
theorem exists_bound_testFunction {φ : ℝ → ℝ}
    (hφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ t, ‖φ t‖ ≤ C) ∧ (∀ t, ‖deriv φ t‖ ≤ C) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := otherSpaces.osp_exists_bound_of_hasCompactSupport hφc hφcd.continuous
  obtain ⟨C₂, hC₂0, hC₂⟩ := otherSpaces.osp_exists_bound_of_hasCompactSupport hφc.deriv
    (hφcd.continuous_deriv (by simp))
  exact ⟨max C₁ C₂, le_max_of_le_left hC₁0, fun t => (hC₁ t).trans (le_max_left _ _),
    fun t => (hC₂ t).trans (le_max_right _ _)⟩

/-- **弱导数推过 `E`**（笔记 `theorem:ch05-更好空间映射` 第 356 行）。

设 `[u]`、`[u']` 属于 `L²(0,T;L²(U))`，且 `[u']` 是 `[u]` 在 `L²(U)` 中的时间弱导数，
则 `[E(u')]` 是 `[E(u)]` 在 `L²(ℝⁿ)` 中的时间弱导数。

证明只有一步实质内容：`E` 是连续线性算子，故与 Bochner 积分交换；把 `E` 作用到
`WeakDerivTime` 的恒等式两端即得。 -/
theorem weakDerivTime_extOp [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m) {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume.restrict D.U))
    (hv : ∀ t, MemLp (v t) 2 (volume.restrict D.U))
    (huT : otherSpaces.MemLpTime 2 T fun t => (hu t).toLp (u t))
    (hvT : otherSpaces.MemLpTime 2 T fun t => (hv t).toLp (v t))
    (hderiv : otherSpaces.HasWeakDerivTime T (fun t => (hu t).toLp (u t))
      (fun t => (hv t).toLp (v t))) :
    otherSpaces.HasWeakDerivTime T
      (fun t => (extOp_memLp D (hu t)).toLp (D.op (u t)))
      (fun t => (extOp_memLp D (hv t)).toLp (D.op (v t))) := by
  intro φ hφcd hφc hφsupp
  -- ── 检验函数与导数的界 ──
  obtain ⟨Cφ, hCφ0, hφbd, hφ'bd⟩ := exists_bound_testFunction hφcd hφc
  have hφmem : MemLp φ ∞ (volume.restrict (Set.Ioo 0 T)) :=
    memLp_top_of_bound hφcd.continuous.aestronglyMeasurable Cφ
      (Filter.Eventually.of_forall hφbd)
  have hφ'mem : MemLp (deriv φ) ∞ (volume.restrict (Set.Ioo 0 T)) :=
    memLp_top_of_bound (hφcd.continuous_deriv (by simp)).aestronglyMeasurable Cφ
      (Filter.Eventually.of_forall hφ'bd)
  -- ── 被积函数的可积性 ──
  have hu_int : Integrable (fun t => (hu t).toLp (u t)) (volume.restrict (Set.Ioo 0 T)) :=
    huT.integrable (by norm_num)
  have hv_int : Integrable (fun t => (hv t).toLp (v t)) (volume.restrict (Set.Ioo 0 T)) :=
    hvT.integrable (by norm_num)
  have hAint : Integrable (fun t => deriv φ t • (hu t).toLp (u t))
      (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.smul_of_top_right hu_int hφ'mem
  have hBint : Integrable (fun t => φ t • (hv t).toLp (v t))
      (volume.restrict (Set.Ioo 0 T)) :=
    Integrable.smul_of_top_right hv_int hφmem
  -- ── Step 1：`E` 与 `∫ φ' • [u]` 交换 ──
  have hEA : extOpCLM D (∫ t in Set.Ioo 0 T, deriv φ t • (hu t).toLp (u t))
      = ∫ t in Set.Ioo 0 T, extOpCLM D (deriv φ t • (hu t).toLp (u t)) :=
    (ContinuousLinearMap.integral_comp_comm (extOpCLM D) hAint).symm
  -- ── Step 2：逐点把 `E(φ' • [u(t)])` 写成 `φ' • [E(u(t))]` ──
  have hA_pt : ∀ t, extOpCLM D (deriv φ t • (hu t).toLp (u t))
      = deriv φ t • (extOp_memLp D (hu t)).toLp (D.op (u t)) := by
    intro t
    rw [ContinuousLinearMap.map_smul, extOpCLM_toLp D (hu t)]
  -- ── Step 3：同上，`E` 与 `∫ φ • [v]` 交换 ──
  have hEB : extOpCLM D (∫ t in Set.Ioo 0 T, φ t • (hv t).toLp (v t))
      = ∫ t in Set.Ioo 0 T, extOpCLM D (φ t • (hv t).toLp (v t)) :=
    (ContinuousLinearMap.integral_comp_comm (extOpCLM D) hBint).symm
  have hB_pt : ∀ t, extOpCLM D (φ t • (hv t).toLp (v t))
      = φ t • (extOp_memLp D (hv t)).toLp (D.op (v t)) := by
    intro t
    rw [ContinuousLinearMap.map_smul, extOpCLM_toLp D (hv t)]
  -- ── Step 4：把 `E` 作用到弱导数恒等式两端 ──
  have hkey : extOpCLM D (∫ t in Set.Ioo 0 T, deriv φ t • (hu t).toLp (u t))
      = -(extOpCLM D (∫ t in Set.Ioo 0 T, φ t • (hv t).toLp (v t))) := by
    rw [hderiv φ hφcd hφc hφsupp, map_neg]
  have stepA : (∫ t in Set.Ioo 0 T, extOpCLM D (deriv φ t • (hu t).toLp (u t)))
      = ∫ t in Set.Ioo 0 T, deriv φ t • (extOp_memLp D (hu t)).toLp (D.op (u t)) :=
    integral_congr_ae (Filter.Eventually.of_forall hA_pt)
  have stepB : (∫ t in Set.Ioo 0 T, extOpCLM D (φ t • (hv t).toLp (v t)))
      = ∫ t in Set.Ioo 0 T, φ t • (extOp_memLp D (hv t)).toLp (D.op (v t)) :=
    integral_congr_ae (Filter.Eventually.of_forall hB_pt)
  -- ── 组装 ──
  calc (∫ t in Set.Ioo 0 T, deriv φ t • (extOp_memLp D (hu t)).toLp (D.op (u t)))
      = ∫ t in Set.Ioo 0 T, extOpCLM D (deriv φ t • (hu t).toLp (u t)) := stepA.symm
    _ = extOpCLM D (∫ t in Set.Ioo 0 T, deriv φ t • (hu t).toLp (u t)) := hEA.symm
    _ = -(extOpCLM D (∫ t in Set.Ioo 0 T, φ t • (hv t).toLp (v t))) := hkey
    _ = -(∫ t in Set.Ioo 0 T, extOpCLM D (φ t • (hv t).toLp (v t))) := by rw [hEB]
    _ = -(∫ t in Set.Ioo 0 T, φ t • (extOp_memLp D (hv t)).toLp (D.op (v t))) := by rw [stepB]

/-! ## 3. `ū = E u`、`ū' = E(u')` 的 `L²(0,T)` 层结论与范数估计 -/

/-- **`ū = E u ∈ L²(0,T;L²(ℝⁿ))`，且 `‖ū‖ ≤ C‖u‖`**：
`t ↦ [E(u(t))]` 属于 `L²(0,T;L²(ℝⁿ))`，且其 `L²(0,T)` 范数被 `t ↦ [u(t)]` 的
同一范数乘 `extOpLpConst D` 控制（常数与 `u`、`T` 无关）。

证明：`extOpCLM` 连续，故把强可测的 `t ↦ [u(t)]` 送成强可测的 `t ↦ [E(u(t))]`；
逐点范数估计给出 `L²` 界。 -/
theorem extOp_memLpTime [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m) {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume.restrict D.U))
    (huT : otherSpaces.MemLpTime 2 T fun t => (hu t).toLp (u t)) :
    otherSpaces.MemLpTime 2 T (fun t => (extOp_memLp D (hu t)).toLp (D.op (u t))) ∧
      eLpNorm (fun t => ‖(extOp_memLp D (hu t)).toLp (D.op (u t))‖) 2
          (volume.restrict (Set.Ioo 0 T))
        ≤ ENNReal.ofReal (extOpLpConst D) *
            eLpNorm (fun t => ‖(hu t).toLp (u t)‖) 2 (volume.restrict (Set.Ioo 0 T)) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioo 0 T) with hμ
  have hg : AEStronglyMeasurable (fun t => (hu t).toLp (u t)) μ := huT.aestronglyMeasurable
  have hout : AEStronglyMeasurable (fun t => (extOp_memLp D (hu t)).toLp (D.op (u t))) μ := by
    have h1 : AEStronglyMeasurable (fun t => extOpCLM D ((hu t).toLp (u t))) μ :=
      (extOpCLM D).continuous.comp_aestronglyMeasurable hg
    refine h1.congr ?_
    filter_upwards with t
    exact extOpCLM_toLp D (hu t)
  have hpt : ∀ t, ‖(extOp_memLp D (hu t)).toLp (D.op (u t))‖
      ≤ extOpLpConst D * ‖(hu t).toLp (u t)‖ := by
    intro t
    rw [← extOpCLM_toLp D (hu t)]
    exact extOpCLM_norm_apply_le D _
  refine ⟨MemLp.of_le_mul huT hout (Filter.Eventually.of_forall hpt), ?_⟩
  have h1 : eLpNorm (fun t => (extOp_memLp D (hu t)).toLp (D.op (u t))) 2 μ
      ≤ eLpNorm (fun t => extOpLpConst D * ‖(hu t).toLp (u t)‖) 2 μ :=
    eLpNorm_mono_real hout hpt
  have h2 : eLpNorm (fun t => extOpLpConst D * ‖(hu t).toLp (u t)‖) 2 μ
      = ENNReal.ofReal (extOpLpConst D) *
          eLpNorm (fun t => ‖(hu t).toLp (u t)‖) 2 μ := by
    have hfun : (fun t => extOpLpConst D * ‖(hu t).toLp (u t)‖)
        = extOpLpConst D • (fun t => ‖(hu t).toLp (u t)‖) := by
      funext t
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hfun, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (extOpLpConst_nonneg D)]
  rw [h2] at h1
  rwa [← eLpNorm_norm _ hout] at h1

/-- **`t ↦ [E(u(t))]` 强可测**：`E` 连续，故保持 `L²(ℝⁿ)` 值函数的强可测性。 -/
theorem extOp_aestronglyMeasurable_toLp [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m) {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume.restrict D.U))
    (hmeas : AEStronglyMeasurable (fun t => (hu t).toLp (u t))
      (volume.restrict (Set.Ioo 0 T))) :
    AEStronglyMeasurable (fun t => (extOp_memLp D (hu t)).toLp (D.op (u t)))
      (volume.restrict (Set.Ioo 0 T)) := by
  have h1 : AEStronglyMeasurable (fun t => extOpCLM D ((hu t).toLp (u t)))
      (volume.restrict (Set.Ioo 0 T)) :=
    (extOpCLM D).continuous.comp_aestronglyMeasurable hmeas
  refine h1.congr ?_
  filter_upwards with t
  exact extOpCLM_toLp D (hu t)

/-- **`E` 在 `W^{m+1,2}` 上的有界性，常数与函数无关**（笔记的 `‖ū‖ ≤ C‖u‖`）。

对固定的 `E`（`ExtOpData` 固定），存在一个常数使**每个** `u ∈ W^{m+1,2}(U)` 的
`Eu` 都属于 `W^{m+1,2}(ℝⁿ)` 且范数被控制；特别地，每个时刻 `ū(t) = E(u(t))`
（若 `u(t) ∈ H^{m+1}(U)`）都满足同一估计，常数不随 `t` 变化。 -/
theorem extOp_memWkpOn_uniform [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc 2 (m + 1) D.U u),
      ∃ h : MemWkpOn 2 (m + 1) Set.univ (D.op u),
        wkpENorm 2 (m + 1) Set.univ (D.op u) h
          ≤ ENNReal.ofReal C * wkpENormLoc 2 (m + 1) D.U u hu :=
  extOp_memWkpOn (p := 2) (by norm_num) (by norm_num) D hUb hC1

/-- **笔记第 1 步的 `H^{m+2}` 层**：反射阶取 `m+1` 时，`E` 把 `H^{m+2}(U)` 送到
`H^{m+2}(ℝⁿ)`，且 `‖E u‖_{H^{m+2}} ≤ C‖u‖_{H^{m+2}(U)}`，常数与 `u` 无关。 -/
theorem extOp_memWkpOn_uniform_succ [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc 2 (m + 1 + 1) D.U u),
      ∃ h : MemWkpOn 2 (m + 1 + 1) Set.univ (D.op u),
        wkpENorm 2 (m + 1 + 1) Set.univ (D.op u) h
          ≤ ENNReal.ofReal C * wkpENormLoc 2 (m + 1 + 1) D.U u hu :=
  extOp_memWkpOn (p := 2) (by norm_num) (by norm_num) D hUb hC1

/-- **`ū' = E(u')`，附 `‖ū'‖ ≤ C‖u'‖`**（笔记第 356 行的两项内容合写）。

设 `[u']` 是 `[u]` 在 `L²(U)` 中的时间弱导数，则 `ū' = E u'` 属于 `L²(0,T;L²(ℝⁿ))`、
是 `ū = E u` 的时间弱导数，且
`‖ū'‖_{L²(0,T;L²(ℝⁿ))} ≤ C‖u'‖_{L²(0,T;L²(U))}`，其中 `C = extOpLpConst D`
只依赖区域与 `E`，不依赖 `u`、`u'`、`T`。 -/
theorem hasWeakDerivTime_extOp [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m) {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume.restrict D.U))
    (hv : ∀ t, MemLp (v t) 2 (volume.restrict D.U))
    (huT : otherSpaces.MemLpTime 2 T fun t => (hu t).toLp (u t))
    (hvT : otherSpaces.MemLpTime 2 T fun t => (hv t).toLp (v t))
    (hderiv : otherSpaces.HasWeakDerivTime T (fun t => (hu t).toLp (u t))
      (fun t => (hv t).toLp (v t))) :
    otherSpaces.MemLpTime 2 T (fun t => (extOp_memLp D (hv t)).toLp (D.op (v t))) ∧
      eLpNorm (fun t => ‖(extOp_memLp D (hv t)).toLp (D.op (v t))‖) 2
          (volume.restrict (Set.Ioo 0 T))
        ≤ ENNReal.ofReal (extOpLpConst D) *
            eLpNorm (fun t => ‖(hv t).toLp (v t)‖) 2 (volume.restrict (Set.Ioo 0 T)) ∧
      otherSpaces.HasWeakDerivTime T
        (fun t => (extOp_memLp D (hu t)).toLp (D.op (u t)))
        (fun t => (extOp_memLp D (hv t)).toLp (D.op (v t))) :=
  ⟨(extOp_memLpTime D hv hvT).1, (extOp_memLpTime D hv hvT).2,
    weakDerivTime_extOp D hu hv huT hvT hderiv⟩

end ch05s09

end LeanProject.PDE
