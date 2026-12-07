import MathNote.PDE.Ch05.S04b_QuantExt
import MathNote.PDE.Extension.ExtensionExists

/-!
# 第 5 章 §4 跨界面偶反射的定量 `L^p` 估计

对应 LaTeX：`contents/Chapter-05/section-04.tex`

* `\textbf{Step 2}`：L2551–2582（`eq:ch05-统一-反射`、`eq:ch05-统一-反射估计`）；
* `eq:ch05-统一-反射估计`：`‖\overline{u_i'}‖_{W^{k,p}(B_i)} ≤ C_0‖u_i'‖_{W^{k,p}(B_i^+)}`。

## 为什么要补这一条

`theorem:ch05-扩张定理` 的 Step 2 对**未截断**的 `u_i' = u∘Ψ_i^{-1}`（只定义在
`B_i^+ = B_i ∩ {0 < y_t}` 上）作高阶反射，得到 `\overline{u_i'} ∈ W^{k,p}(B_i)`
与 `eq:ch05-统一-反射估计`；截断 `v_i = ζ_i \overline u_i`（`ζ_i ∈ C_c^∞(W_i)`）
留到 Step 3，那时 `ζ_i` 跨界面无妨。

反射估计的另一端只有 `B_i^+`，因此**不需要**输入函数的支撑含于开半空间 —— 这正是
笔记的球版本与半空间版本的共同点。但库中两份反射结论都不足以量化 Step 2：

* `ext_exists_reflectHalfSpace_loc_norm`（`S04_Extension.lean`）要求
  `tsupport u ⊆ {0 < x_t}`（反射的**输入**必须支撑在开半空间内）；
* `ext_exists_halfspaceOn_reflection_memWkp`（`WeakDerivOn.lean`）不要求支撑条件，
  但只给归属、不给常数。

逐片组装时的输入是 `χ · w`：`χ` 是目标侧截断函数，其支撑须覆盖界面上的一段，
故**必然跨界面**（`tsupport χ ∩ H ⊆ Ψ''(U ∩ V')`，而不是 `tsupport χ ⊆ H`），
它不满足前者的支撑条件。本文件补上这条缺口的定量形式。

## 主定理

`ext_exists_halfspaceOn_reflection_norm`：设 `H = {0 < x_t}`。只要

* `u ∈ L^p(H)`、`g_i ∈ L^p(H)`，
* `u` 在**整个**开半空间 `H` 上有局部弱导数 `g_i`（`extHasWeakDerivOn`），

则偶反射

```
ū y = if 0 ≤ y_t then u y else u (extShear 1 y)
```

属于 `W^{1,p}(ℝⁿ)`（笔记载体）、在 `H` 上等于 `u`，且

```
‖ū‖_{W^{1,p}(ℝⁿ)} ≤ 2 (‖u‖_{L^p(H)} + ∑_i ‖g_i‖_{L^p(H)}).
```

对 `u` 在 `H` 外的取值**没有任何要求**，也**不需要任何支撑条件**；常数 `2` 与 `u`
无关，对 `1 ≤ p ≤ ∞` 统一成立（`p = ∞` 时换元系数 `1^{1/p} = 1`）。

## 证明结构（与 `WeakDerivOn.ext_exists_halfspaceOn_reflection_memWkp` 逐步对应）

1. **拆分与延拓**：`ū = 1_{H_0} u + 1_{H_0ᶜ}(u∘R)`，`H_0 = {0 ≤ x_t}`，
   `R = extShear 1`（关于界面的法向反射）；
2. **弱导数**：候选导数 `G_i = 1_{H_0} g_i + 1_{H_0ᶜ}(s_i · g_i∘R)`（`i = t` 取奇、
   其余取偶，`|s_i| = 1`），用对称化试验函数 `Ψ = φ + s_i·(φ∘R)` 与半空间分部积分
   （`ext_integral_halfspaceOn_eq_neg`）验证 `HasWeakDeriv ū (G_i) i`；
3. **范数**：`‖ū‖_{L^p} ≤ ‖u‖_{L^p(H_0)} + ‖u∘R‖_{L^p(H_0ᶜ)}`，而
   `‖u∘R‖_{L^p(H_0ᶜ)} ≤ 1^{1/p}‖u‖_{L^p(H)}`（`ext_eLpNorm_comp_extShear_le`），
   `‖G_i‖_{L^p} ≤ ‖g_i‖_{L^p(H)} + |s_i|·1·‖g_i‖_{L^p(H)}`；逐多指标加起来即得常数 `2`。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 射流半范数在 `k = 1` 的显式展开 | `extJetENorm_one_eq` |
| **跨界面偶反射的定量估计** | `ext_exists_halfspaceOn_reflection_norm` |
| 题设形式：`χ` 截断后的反射 | `ext_exists_reflectHalfSpace_mul_norm` |
| 支撑含于 `Ω ⊆ H` 的拉平片的反射 | `ext_exists_reflection_of_support_subset` |
-/

open MeasureTheory
open scoped Topology ENNReal Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 射流半范数在 `k = 1` 时的显式展开 -/

/-- 射流半范数在 `k = 1` 时展开为「零阶项 + 一阶项之和」。
（`k = 1` 时 `listsUpTo 1` 恰为 `[]` 与诸 `[i]`，见 `sum_listsUpTo_one`。） -/
theorem extJetENorm_one_eq {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} :
    extJetENorm p 1 Ω G = eLpNorm (G []) p (volume.restrict Ω)
      + ∑ i : Fin n, eLpNorm (G [i]) p (volume.restrict Ω) := by
  rw [extJetENorm]
  refine (Finset.sum_attach (listsUpTo (n := n) 1)
    (fun l => eLpNorm (G l) p (volume.restrict Ω))).trans ?_
  exact sum_listsUpTo_one (f := fun l => eLpNorm (G l) p (volume.restrict Ω))

/-! ## 2. 跨界面偶反射的定量估计（`\textbf{Step 2}` 的定量形式） -/

set_option maxHeartbeats 4000000 in
/-- **跨界面偶反射的定量 `L^p` 估计**（LaTeX `eq:ch05-统一-反射估计` 的半空间模型）。

`H = {0 < x_t}`、`u, g_i ∈ L^p(H)`、`u` 在整个 `H` 上有局部弱导数 `g_i`。则偶反射
`ū y = if 0 ≤ y_t then u y else u (extShear 1 y)` 满足

* `ū ∈ W^{1,p}(ℝⁿ)`（笔记载体 `MemWkpOn`）、`ū = u` 于 `H`；
* `‖ū‖_{W^{1,p}(ℝⁿ)} ≤ 2(‖u‖_{L^p(H)} + ∑_i ‖g_i‖_{L^p(H)})`。

常数 `2` 与 `u` 无关、对 `1 ≤ p ≤ ∞` 统一。**不需要** `tsupport u ⊆ H`：反射只读
`u` 在 `H` 上的值，`H` 外的取值任意（这正是逐片组装所需的「跨界面」情形）。 -/
theorem ext_exists_halfspaceOn_reflection_norm [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
      | 0 < x (lastCoord (n := n))}))
    (hg : ∀ i, MemLp (g i) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
      | 0 < x (lastCoord (n := n))}))
    (hweak : ∀ i, extHasWeakDerivOn u (g i)
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} i) :
    ∃ hv : MemWkpOn p 1 Set.univ
        (fun y => if 0 ≤ y (lastCoord (n := n)) then u y else u (extShear (1 : ℝ) y)),
      Set.EqOn (fun y => if 0 ≤ y (lastCoord (n := n)) then u y
          else u (extShear (1 : ℝ) y)) u
          {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} ∧
        wkpENorm p 1 Set.univ
            (fun y => if 0 ≤ y (lastCoord (n := n)) then u y
              else u (extShear (1 : ℝ) y)) hv
          ≤ ENNReal.ofReal 2 *
            (eLpNorm u p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
                | 0 < x (lastCoord (n := n))})
              + ∑ i : Fin n, eLpNorm (g i) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
                  | 0 < x (lastCoord (n := n))})) := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hHdef
  set H0 : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x (lastCoord (n := n))} with hH0def
  have hH0mem : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ H0 ↔ 0 ≤ x (lastCoord (n := n)) := by
    intro x; rw [hH0def]; exact Iff.rfl
  have hHmeas : MeasurableSet H := by
    rw [hHdef]
    exact measurableSet_lt measurable_const (by fun_prop)
  have hH0meas : MeasurableSet H0 := by
    rw [hH0def]
    exact measurableSet_le measurable_const (by fun_prop)
  have hH0c : H0ᶜ = {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} := by
    rw [hH0def]
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hHle : volume.restrict H0 = volume.restrict H := by
    rw [hHdef, hH0def]
    exact ext_restrict_le_lt
  -- 反射 `R = extShear 1`
  have hRinv : ∀ x : EuclideanSpace ℝ (Fin n),
      extShear (1 : ℝ) (extShear (1 : ℝ) x) = x := fun x => by
    simpa using extShear_extShear_inv (n := n) (a := 1) one_ne_zero x
  have hRhyper : ∀ x : EuclideanSpace ℝ (Fin n),
      x (lastCoord (n := n)) = 0 → extShear (1 : ℝ) x = x := fun x hx =>
    extShear_eq_of_coord_zero (1 : ℝ) hx
  -- 反射对单向量 `eᵢ` 的作用（给出 `s_i`）
  have hS : ∀ i : Fin n, extShear (1 : ℝ) (EuclideanSpace.single i 1)
      = (if i = lastCoord (n := n) then (-1 : ℝ) else 1) • EuclideanSpace.single i 1 := by
    intro i
    by_cases hi : i = lastCoord (n := n)
    · subst hi
      rw [extShear_single_self, if_pos rfl]
    · rw [extShear_single_of_ne (1 : ℝ) hi, if_neg hi, one_smul]
  -- 延拓函数
  set v : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => if 0 ≤ y (lastCoord (n := n)) then u y else u (extShear (1 : ℝ) y) with hvdef
  set G : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i y =>
    if 0 ≤ y (lastCoord (n := n)) then g i y
    else (if i = lastCoord (n := n) then (-1 : ℝ) else 1) * g i (extShear (1 : ℝ) y)
    with hGdef
  -- ── `v` 的逐点分解（Step 1）
  have hveq : ∀ y : EuclideanSpace ℝ (Fin n), H0.indicator u y
      + H0ᶜ.indicator (fun z => u (extShear (1 : ℝ) z)) y = v y := by
    intro y
    by_cases hy : y ∈ H0
    · have hy' : 0 ≤ y (lastCoord (n := n)) := (hH0mem y).1 hy
      have hyn : y ∉ H0ᶜ := fun hc => hc hy
      show H0.indicator u y + H0ᶜ.indicator (fun z => u (extShear (1 : ℝ) z)) y = v y
      rw [Set.indicator_of_mem hy, Set.indicator_of_notMem hyn, add_zero]
      show u y = (if 0 ≤ y (lastCoord (n := n)) then u y else u (extShear (1 : ℝ) y))
      rw [if_pos hy']
    · have hy' : ¬ (0 ≤ y (lastCoord (n := n))) := fun hc => hy ((hH0mem y).2 hc)
      have hyn : y ∈ H0ᶜ := hy
      show H0.indicator u y + H0ᶜ.indicator (fun z => u (extShear (1 : ℝ) z)) y = v y
      rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hyn, zero_add]
      show u (extShear (1 : ℝ) y)
        = (if 0 ≤ y (lastCoord (n := n)) then u y else u (extShear (1 : ℝ) y))
      rw [if_neg hy']
  have hvLp : MemLp v p volume := by
    have h1 : MemLp (H0.indicator u) p volume :=
      (memLp_indicator_iff_restrict hH0meas.nullMeasurableSet).2 (by rw [hHle]; exact hu)
    have h2 : MemLp (H0ᶜ.indicator (fun y => u (extShear (1 : ℝ) y))) p volume := by
      refine (memLp_indicator_iff_restrict hH0meas.nullMeasurableSet.compl).2 ?_
      rw [hH0c]
      exact ext_memLp_comp_extShear (n := n) (a := 1) one_pos hu
    have h3 : MemLp (fun y => H0.indicator u y
        + H0ᶜ.indicator (fun z => u (extShear (1 : ℝ) z)) y) p volume := h1.add h2
    exact MemLp.ae_eq (Filter.Eventually.of_forall hveq) h3
  -- ── `G i` 的逐点分解（Step 1）
  have hGeq : ∀ (i : Fin n) (y : EuclideanSpace ℝ (Fin n)), H0.indicator (g i) y
      + H0ᶜ.indicator (fun z => (if i = lastCoord (n := n) then (-1 : ℝ) else 1)
        * g i (extShear (1 : ℝ) z)) y = G i y := by
    intro i y
    by_cases hy : y ∈ H0
    · have hy' : 0 ≤ y (lastCoord (n := n)) := (hH0mem y).1 hy
      have hyn : y ∉ H0ᶜ := fun hc => hc hy
      show H0.indicator (g i) y + H0ᶜ.indicator (fun z =>
          (if i = lastCoord (n := n) then (-1 : ℝ) else 1) * g i (extShear (1 : ℝ) z)) y = G i y
      rw [Set.indicator_of_mem hy, Set.indicator_of_notMem hyn, add_zero]
      show g i y = (if 0 ≤ y (lastCoord (n := n)) then g i y
        else (if i = lastCoord (n := n) then (-1 : ℝ) else 1) * g i (extShear (1 : ℝ) y))
      rw [if_pos hy']
    · have hy' : ¬ (0 ≤ y (lastCoord (n := n))) := fun hc => hy ((hH0mem y).2 hc)
      have hyn : y ∈ H0ᶜ := hy
      show H0.indicator (g i) y + H0ᶜ.indicator (fun z =>
          (if i = lastCoord (n := n) then (-1 : ℝ) else 1) * g i (extShear (1 : ℝ) z)) y = G i y
      rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hyn, zero_add]
      show (if i = lastCoord (n := n) then (-1 : ℝ) else 1) * g i (extShear (1 : ℝ) y)
        = (if 0 ≤ y (lastCoord (n := n)) then g i y
          else (if i = lastCoord (n := n) then (-1 : ℝ) else 1) * g i (extShear (1 : ℝ) y))
      rw [if_neg hy']
  have hGLp : ∀ i, MemLp (G i) p volume := by
    intro i
    have h1 : MemLp (H0.indicator (g i)) p volume :=
      (memLp_indicator_iff_restrict hH0meas.nullMeasurableSet).2 (by rw [hHle]; exact hg i)
    have h2 : MemLp (H0ᶜ.indicator
        (fun y => (if i = lastCoord (n := n) then (-1 : ℝ) else 1)
          * g i (extShear (1 : ℝ) y))) p volume := by
      refine (memLp_indicator_iff_restrict hH0meas.nullMeasurableSet.compl).2 ?_
      rw [hH0c]
      exact (ext_memLp_comp_extShear (n := n) (a := 1) one_pos (hg i)).const_mul _
    have h3 : MemLp (fun y => H0.indicator (g i) y
        + H0ᶜ.indicator (fun z => (if i = lastCoord (n := n) then (-1 : ℝ) else 1)
          * g i (extShear (1 : ℝ) z)) y) p volume := h1.add h2
    exact MemLp.ae_eq (Filter.Eventually.of_forall (hGeq i)) h3
  -- ── `v` 与 `u` 在 `H` 上相等
  have hEqOn : Set.EqOn v u H := by
    intro y hy
    have hy' : (0 : ℝ) < y (lastCoord (n := n)) := hy
    show (if 0 ≤ y (lastCoord (n := n)) then u y else u (extShear (1 : ℝ) y)) = u y
    rw [if_pos hy'.le]
  -- ── 每个方向 `i` 的弱导数（Step 2；与 `ext_exists_halfspaceOn_reflection_memWkp` 相同）
  have hweak' : ∀ i, HasWeakDeriv v (G i) i := by
    intro i
    -- 系数 `c = s_i`
    set c : ℝ := if i = lastCoord (n := n) then (-1 : ℝ) else 1 with hcdef
    have hcc : c * c = 1 := by
      rw [hcdef]
      split <;> norm_num
    -- 对称化试验函数
    have hmain : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
        HasCompactSupport φ →
        ∫ y, v y * (fderiv ℝ φ y) (EuclideanSpace.single i 1) = -∫ y, G i y * φ y := by
      intro φ hφ hcφ
      -- 导数与支撑
      have hRderiv : ∀ x : EuclideanSpace ℝ (Fin n), HasFDerivAt
          (fun y => φ (extShear (1 : ℝ) y))
          ((fderiv ℝ φ (extShear (1 : ℝ) x)).comp (extShear (1 : ℝ))) x := by
        intro x
        have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => extShear (1 : ℝ) y)
            (extShear (1 : ℝ)) x := (extShear (1 : ℝ)).hasFDerivAt
        exact ((hφ.differentiable (by simp) (extShear (1 : ℝ) x)).hasFDerivAt).comp x h1
      have hD : ∀ x, (fderiv ℝ (fun y => φ (extShear (1 : ℝ) y)) x)
            (EuclideanSpace.single i 1)
          = c * (fderiv ℝ φ (extShear (1 : ℝ) x)) (EuclideanSpace.single i 1) := by
        intro x
        rw [(hRderiv x).fderiv]
        have hs : (extShear (1 : ℝ)) (EuclideanSpace.single i 1)
            = c • EuclideanSpace.single i 1 := by
          rw [hS i, hcdef]
        rw [ContinuousLinearMap.comp_apply, hs, ContinuousLinearMap.map_smul, smul_eq_mul]
      set Ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ y + c * φ (extShear (1 : ℝ) y)
        with hΨdef
      have hΨcd : ContDiff ℝ (↑(⊤ : ℕ∞)) Ψ := by
        rw [hΨdef]
        exact hφ.add (contDiff_const.mul (hφ.comp (extShear (1 : ℝ)).contDiff))
      have hΨc : HasCompactSupport Ψ := by
        rw [hΨdef]
        have h1 : HasCompactSupport (fun y => c * φ (extShear (1 : ℝ) y)) :=
          (ext_hasCompactSupport_comp_shear hcφ (a := 1) one_ne_zero).mul_left (f := fun _ => c)
        exact hcφ.add h1
      have hΨderiv : ∀ x, (fderiv ℝ Ψ x) (EuclideanSpace.single i 1)
          = (fderiv ℝ φ x) (EuclideanSpace.single i 1)
            + (fderiv ℝ φ (extShear (1 : ℝ) x)) (EuclideanSpace.single i 1) := by
        intro x
        have h1 : HasFDerivAt Ψ (fderiv ℝ φ x
            + c • ((fderiv ℝ φ (extShear (1 : ℝ) x)).comp (extShear (1 : ℝ)))) x := by
          have h2 : HasFDerivAt (fun y => φ y) (fderiv ℝ φ x) x :=
            (hφ.differentiable (by simp) x).hasFDerivAt
          have h3 : HasFDerivAt (fun y => c * φ (extShear (1 : ℝ) y))
              (c • ((fderiv ℝ φ (extShear (1 : ℝ) x)).comp (extShear (1 : ℝ)))) x :=
            (hRderiv x).const_mul c
          exact h2.add h3
        rw [h1.fderiv]
        have hs : (extShear (1 : ℝ)) (EuclideanSpace.single i 1)
            = c • EuclideanSpace.single i 1 := by
          rw [hS i, hcdef]
        have hcc' : c * (c * (fderiv ℝ φ (extShear (1 : ℝ) x)) (EuclideanSpace.single i 1))
            = (fderiv ℝ φ (extShear (1 : ℝ) x)) (EuclideanSpace.single i 1) := by
          rw [← mul_assoc, hcc, one_mul]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.comp_apply, hs, ContinuousLinearMap.map_smul, smul_eq_mul, hcc']
      have hΨb : i = lastCoord (n := n) → ∀ x, x (lastCoord (n := n)) = 0 → Ψ x = 0 := by
        intro hi x hx
        have hc1 : c = -1 := by rw [hcdef, if_pos hi]
        have hRx : extShear (1 : ℝ) x = x := hRhyper x hx
        rw [hΨdef]
        simp only [hRx, hc1]
        ring
      -- 可积性条件
      have hDφc : Continuous (fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) :=
        continuous_fderiv_apply hφ _
      have hDφs : HasCompactSupport (fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) :=
        hasCompactSupport_fderiv_apply hcφ _
      have hDRc : Continuous
          (fun y => (fderiv ℝ φ (extShear (1 : ℝ) y)) (EuclideanSpace.single i 1)) :=
        (continuous_fderiv_apply hφ _).comp (extShear (1 : ℝ)).continuous
      have hDRs : HasCompactSupport
          (fun y => (fderiv ℝ φ (extShear (1 : ℝ) y)) (EuclideanSpace.single i 1)) :=
        ext_hasCompactSupport_comp_shear hDφs (a := 1) one_ne_zero
      -- LHS 恒等式
      have hI2 := ext_integrableOn_mul_of_memLp_halfspace (n := n) hp1 hu hDφc hDφs
      have hI3 := ext_integrableOn_mul_of_memLp_halfspace (n := n) hp1 hu hDRc hDRs
      have hLHS : ∫ y, v y * (fderiv ℝ φ y) (EuclideanSpace.single i 1)
          = ∫ y in H, u y * ((fderiv ℝ φ y) (EuclideanSpace.single i 1)
            + (fderiv ℝ φ (extShear (1 : ℝ) y)) (EuclideanSpace.single i 1)) := by
        have hI : Integrable (fun y => (if 0 ≤ y (lastCoord (n := n)) then u y
            else (1 : ℝ) * u (extShear (1 : ℝ) y))
              * (fderiv ℝ φ y) (EuclideanSpace.single i 1)) := by
          have h0 : MemLp (fun y => if 0 ≤ y (lastCoord (n := n)) then u y
              else (1 : ℝ) * u (extShear (1 : ℝ) y)) p volume := by
            have hv1 : (fun y => if 0 ≤ y (lastCoord (n := n)) then u y
                else (1 : ℝ) * u (extShear (1 : ℝ) y)) = v := by
              rw [hvdef]
              funext y
              by_cases hy : 0 ≤ y (lastCoord (n := n)) <;> simp [hy]
            rw [hv1]
            exact hvLp
          exact ext_integrable_mul_of_memLp_compact (n := n) hp1 h0 hDφc hDφs
        have h := ext_integral_piecewise_extShear (n := n) (f := u)
          (ψ := fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) (c := 1) hI hI2 hI3
        simpa only [one_mul] using h
      -- RHS 恒等式
      have hIg2 := ext_integrableOn_mul_of_memLp_halfspace (n := n) hp1 (hg i) hφ.continuous hcφ
      have hIg3 : IntegrableOn (fun y => g i y * φ (extShear (1 : ℝ) y))
          {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} :=
        ext_integrableOn_mul_of_memLp_halfspace (n := n) hp1 (hg i)
          (hφ.continuous.comp (extShear (1 : ℝ)).continuous)
          (ext_hasCompactSupport_comp_shear hcφ (a := 1) one_ne_zero)
      have hRHS : ∫ y, G i y * φ y
          = ∫ y in H, g i y * Ψ y := by
        have hI : Integrable (fun y => (if 0 ≤ y (lastCoord (n := n)) then g i y
            else c * g i (extShear (1 : ℝ) y)) * φ y) := by
          have h0 : MemLp (fun y => if 0 ≤ y (lastCoord (n := n)) then g i y
              else c * g i (extShear (1 : ℝ) y)) p volume := by
            have hG1 : (fun y => if 0 ≤ y (lastCoord (n := n)) then g i y
                else c * g i (extShear (1 : ℝ) y)) = G i := by
              rw [hGdef, hcdef]
            rw [hG1]
            exact hGLp i
          exact ext_integrable_mul_of_memLp_compact (n := n) hp1 h0 hφ.continuous hcφ
        have h := ext_integral_piecewise_extShear (n := n) (f := g i) (ψ := φ) (c := c)
          hI hIg2 hIg3
        have hΨeq : ∀ y, Ψ y = φ y + c * φ (extShear (1 : ℝ) y) := fun y => by rw [hΨdef]
        refine h.trans ?_
        refine integral_congr_ae ?_
        filter_upwards with y
        rw [hΨeq y]
      -- 步 B（半空间分部积分）
      have hIuB : IntegrableOn u (H ∩ tsupport Ψ) := by
        haveI : IsFiniteMeasure (volume.restrict (H ∩ tsupport Ψ)) :=
          ⟨by
            have h1 : volume (H ∩ tsupport Ψ) ≤ volume (tsupport Ψ) :=
              measure_mono Set.inter_subset_right
            simpa using lt_of_le_of_lt h1 hΨc.isCompact.measure_lt_top⟩
        have h1 : MemLp u p (volume.restrict (H ∩ tsupport Ψ)) :=
          MemLp.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl) hu
        exact memLp_one_iff_integrable.mp (h1.mono_exponent hp1)
      have hSB := ext_integral_halfspaceOn_eq_neg (n := n) (u := u) (g := g i) (i := i)
        (hweak i) hΨcd hΨc hΨb
        (ext_integrableOn_mul_of_memLp_halfspace (n := n) hp1 hu
          (continuous_fderiv_apply hΨcd _) (hasCompactSupport_fderiv_apply hΨc _))
        (ext_integrableOn_mul_of_memLp_halfspace (n := n) hp1 (hg i) hΨcd.continuous hΨc)
        hIuB
      have hstep : ∫ y in H, u y * ((fderiv ℝ φ y) (EuclideanSpace.single i 1)
            + (fderiv ℝ φ (extShear (1 : ℝ) y)) (EuclideanSpace.single i 1))
          = ∫ y in H, u y * (fderiv ℝ Ψ y) (EuclideanSpace.single i 1) := by
        refine integral_congr_ae ?_
        filter_upwards with x
        rw [hΨderiv x]
      rw [hLHS, hRHS, hstep, hSB]
    exact ⟨hvLp.locallyIntegrable hp1, (hGLp i).locallyIntegrable hp1, hmain⟩
  -- ── `v ∈ W^{1,p}(ℝⁿ)`（Step 3 的归属部分）
  have hvmem : MemWkpOn p 1 Set.univ v := by
    intro is his
    match is, his with
    | [], _ => exact ⟨v, rfl, by simpa only [Measure.restrict_univ] using hvLp⟩
    | [i], _ => exact ⟨G i, ⟨v, rfl, hweak' i⟩,
        by simpa only [Measure.restrict_univ] using hGLp i⟩
    | _ :: _ :: _, his => exact absurd his (by simp)
  -- ── 范数估计（Step 4）：零阶
  have hvn : eLpNorm v p volume
      ≤ eLpNorm u p (volume.restrict H) + eLpNorm u p (volume.restrict H) := by
    have huH : MemLp u p (volume.restrict H) := hu
    have hcomp := ext_eLpNorm_comp_extShear_le (n := n) (p := p) hp1 (a := 1) one_pos
      (w := u) huH
    calc eLpNorm v p volume
        = eLpNorm (fun y => H0.indicator u y
            + H0ᶜ.indicator (fun z => u (extShear (1 : ℝ) z)) y) p volume :=
          (eLpNorm_congr_ae (Filter.Eventually.of_forall hveq)).symm
      _ ≤ eLpNorm (H0.indicator u) p volume
            + eLpNorm (H0ᶜ.indicator (fun z => u (extShear (1 : ℝ) z))) p volume :=
          eLpNorm_add_le (f := H0.indicator u)
            (g := H0ᶜ.indicator (fun z => u (extShear (1 : ℝ) z))) hp1
      _ = eLpNorm u p (volume.restrict H0)
            + eLpNorm (fun z => u (extShear (1 : ℝ) z)) p (volume.restrict H0ᶜ) := by
          rw [eLpNorm_indicator_eq_eLpNorm_restrict hH0meas.nullMeasurableSet,
            eLpNorm_indicator_eq_eLpNorm_restrict hH0meas.nullMeasurableSet.compl]
      _ = eLpNorm u p (volume.restrict H)
            + eLpNorm (fun z => u (extShear (1 : ℝ) z)) p (volume.restrict H0ᶜ) := by
          rw [hHle]
      _ ≤ eLpNorm u p (volume.restrict H) + eLpNorm u p (volume.restrict H) := by
          refine add_le_add le_rfl ?_
          rw [hH0c]
          calc eLpNorm (fun z => u (extShear (1 : ℝ) z)) p
                (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
              ≤ (ENNReal.ofReal (1 : ℝ)⁻¹) ^ (1 / p).toReal *
                  eLpNorm u p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
                    | 0 < x (lastCoord (n := n))}) := hcomp
            _ = eLpNorm u p (volume.restrict H) := by
                rw [← hHdef]
                simp
  -- ── 范数估计（Step 4）：一阶
  have hGn : ∀ i, eLpNorm (G i) p volume
      ≤ eLpNorm (g i) p (volume.restrict H) + eLpNorm (g i) p (volume.restrict H) := by
    intro i
    have hgiH : MemLp (g i) p (volume.restrict H) := hg i
    have hcomp := ext_eLpNorm_comp_extShear_le (n := n) (p := p) hp1 (a := 1) one_pos
      (w := g i) hgiH
    have hspos : |(if i = lastCoord (n := n) then (-1 : ℝ) else 1)| = 1 := by
      split <;> norm_num
    calc eLpNorm (G i) p volume
        = eLpNorm (fun y => H0.indicator (g i) y
            + H0ᶜ.indicator (fun z => (if i = lastCoord (n := n) then (-1 : ℝ) else 1)
              * g i (extShear (1 : ℝ) z)) y) p volume :=
          (eLpNorm_congr_ae (Filter.Eventually.of_forall (hGeq i))).symm
      _ ≤ eLpNorm (H0.indicator (g i)) p volume
            + eLpNorm (H0ᶜ.indicator (fun z => (if i = lastCoord (n := n) then (-1 : ℝ) else 1)
              * g i (extShear (1 : ℝ) z))) p volume :=
          eLpNorm_add_le (f := H0.indicator (g i))
            (g := H0ᶜ.indicator (fun z => (if i = lastCoord (n := n) then (-1 : ℝ) else 1)
              * g i (extShear (1 : ℝ) z))) hp1
      _ = eLpNorm (g i) p (volume.restrict H0)
            + eLpNorm (fun z => (if i = lastCoord (n := n) then (-1 : ℝ) else 1)
                * g i (extShear (1 : ℝ) z)) p (volume.restrict H0ᶜ) := by
          rw [eLpNorm_indicator_eq_eLpNorm_restrict hH0meas.nullMeasurableSet,
            eLpNorm_indicator_eq_eLpNorm_restrict hH0meas.nullMeasurableSet.compl]
      _ = eLpNorm (g i) p (volume.restrict H)
            + eLpNorm (fun z => (if i = lastCoord (n := n) then (-1 : ℝ) else 1)
                * g i (extShear (1 : ℝ) z)) p (volume.restrict H0ᶜ) := by
          rw [hHle]
      _ ≤ eLpNorm (g i) p (volume.restrict H) + eLpNorm (g i) p (volume.restrict H) := by
          refine add_le_add le_rfl ?_
          rw [hH0c]
          have hsmul : (fun z => (if i = lastCoord (n := n) then (-1 : ℝ) else 1)
              * g i (extShear (1 : ℝ) z))
              = (if i = lastCoord (n := n) then (-1 : ℝ) else 1)
                • (fun z => g i (extShear (1 : ℝ) z)) := rfl
          rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, hspos,
            ENNReal.ofReal_one, one_mul]
          calc eLpNorm (fun z => g i (extShear (1 : ℝ) z)) p
                (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
              ≤ (ENNReal.ofReal (1 : ℝ)⁻¹) ^ (1 / p).toReal *
                  eLpNorm (g i) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
                    | 0 < x (lastCoord (n := n))}) := hcomp
            _ = eLpNorm (g i) p (volume.restrict H) := by
                rw [← hHdef]
                simp
  -- ── 组装：相干弱导数族与射流半范数
  set Gfull : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun is =>
    match is with
    | [] => v
    | [i] => G i
    | _ => 0 with hGfulldef
  have hGfull0 : Gfull [] = v := rfl
  have hGfull1 : ∀ i : Fin n, Gfull [i] = G i := fun i => rfl
  have hGmulti : ∀ is : MultiIndex n, is.length ≤ 1 → HasWeakDerivMulti v is (Gfull is) := by
    intro is his
    match is, his with
    | [], _ => exact rfl
    | [i], _ => exact hasWeakDerivMulti_singleton (hweak' i)
    | _ :: _ :: _, his => exact absurd his (by simp)
  have hjet : wkpENorm p 1 Set.univ v hvmem = extJetENorm p 1 Set.univ Gfull :=
    extJetENorm_eq_wkpENorm hGmulti hvmem
  refine ⟨hvmem, hEqOn, ?_⟩
  rw [hjet, extJetENorm_one_eq, hGfull0, Measure.restrict_univ]
  have hsum : ∑ i : Fin n, eLpNorm (Gfull [i]) p volume
      = ∑ i : Fin n, eLpNorm (G i) p volume :=
    Finset.sum_congr rfl (fun i _ => by rw [hGfull1 i])
  rw [hsum]
  calc eLpNorm v p volume + ∑ i : Fin n, eLpNorm (G i) p volume
      ≤ (eLpNorm u p (volume.restrict H) + eLpNorm u p (volume.restrict H))
          + ∑ i : Fin n, (eLpNorm (g i) p (volume.restrict H)
            + eLpNorm (g i) p (volume.restrict H)) :=
        add_le_add hvn (Finset.sum_le_sum (fun i _ => hGn i))
    _ = ENNReal.ofReal 2 *
          (eLpNorm u p (volume.restrict H)
            + ∑ i : Fin n, eLpNorm (g i) p (volume.restrict H)) := by
        have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
        rw [Finset.sum_add_distrib, h2]
        ring

/-! ## 3. 题设形式：`χ` 乘反射的定量估计

本节把上面的反射估计与「乘紧支撑光滑因子」的定量估计
（`ext_exists_wkpENorm_truncation_le`，缺口 2）串起来，给出题目所要求的
`v = χ · (反射延拓 u)` 的估计：

`‖χ·ū‖_{W^{1,p}(ℝⁿ)} ≤ C(χ) ‖u‖_{W^{1,p}(H)}`，`C(χ)` 只依赖 `χ` 与 `p`。

具体常数：`C(χ) = 2 · C'(χ)`，其中 `2` 是上面反射定理的显式常数（与 `u` 无关），
`C'(χ)` 是 `ext_exists_wkpENorm_truncation_le` 的常数，由 `‖χ‖_∞ ≤ M` 与
`‖∂_iχ‖_∞ ≤ M_i` 取 `M + ∑_i M_i` 得到，也与 `u` 无关。

注意：这里的 `χ ∈ C_c^∞(ℝⁿ)` **可以跨界面**，`u` 也**不需要**紧支撑于 `H` ——
这正是「跨界面」情形与 `ext_exists_reflectHalfSpace_loc_norm` 的差别。 -/
theorem ext_exists_reflectHalfSpace_mul_norm [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemWkpOnLoc p 1 {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} u)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχc : HasCompactSupport χ) :
    ∃ (C : ℝ) (hv : MemWkpOn p 1 Set.univ
        (fun x => χ x * (if 0 ≤ x (lastCoord (n := n)) then u x
          else u (extShear (1 : ℝ) x)))), 0 ≤ C ∧
      wkpENorm p 1 Set.univ
          (fun x => χ x * (if 0 ≤ x (lastCoord (n := n)) then u x
            else u (extShear (1 : ℝ) x))) hv
        ≤ ENNReal.ofReal C * wkpENormLoc p 1
            {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} u hu := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hHdef
  have hHopen : IsOpen H := by rw [hHdef]; exact isOpen_lt continuous_const (by fun_prop)
  -- `u` 的射流
  set J : ExtWkpJet p 1 H u := extWkpJetOf hu with hJdef
  have huLp : MemLp u p (volume.restrict H) := by
    have h := J.memLp ([] : MultiIndex n) (by simp)
    rwa [J.nil] at h
  have hgLp : ∀ i : Fin n, MemLp (J.jet [i]) p (volume.restrict H) :=
    fun i => J.memLp [i] (by simp)
  have hgweak : ∀ i : Fin n, extHasWeakDerivOn u (J.jet [i]) H i := by
    intro i
    have h := J.step ([] : MultiIndex n) i (by simp)
    rwa [J.nil] at h
  -- 反射的定量估计
  obtain ⟨hv, -, hvn⟩ :=
    ext_exists_halfspaceOn_reflection_norm (n := n) (p := p) hp1 huLp hgLp hgweak
  -- 局部半范数的展开
  have hloc : wkpENormLoc p 1 H u hu
      = eLpNorm u p (volume.restrict H)
        + ∑ i : Fin n, eLpNorm (J.jet [i]) p (volume.restrict H) := by
    rw [wkpENormLoc_eq_jet hHopen hp1 hu J, wkpENormLocJet_one_eq, J.nil]
  -- 乘 `χ` 的定量估计
  obtain ⟨C', hv', hC'0, hC'⟩ :=
    ext_exists_wkpENorm_truncation_le (n := n) (p := p) hp1 isOpen_univ hv hχ hχc
      (Set.subset_univ _)
  refine ⟨2 * C', hv', mul_nonneg two_pos.le hC'0, ?_⟩
  calc wkpENorm p 1 Set.univ
        (fun x => χ x * (if 0 ≤ x (lastCoord (n := n)) then u x
          else u (extShear (1 : ℝ) x))) hv'
      ≤ ENNReal.ofReal C' * wkpENorm p 1 Set.univ
          (fun y => if 0 ≤ y (lastCoord (n := n)) then u y
            else u (extShear (1 : ℝ) y)) hv := hC'
    _ ≤ ENNReal.ofReal C' * (ENNReal.ofReal 2 *
          (eLpNorm u p (volume.restrict H)
            + ∑ i : Fin n, eLpNorm (J.jet [i]) p (volume.restrict H))) := by
        exact mul_le_mul' le_rfl hvn
    _ = ENNReal.ofReal (2 * C') * wkpENormLoc p 1 H u hu := by
        rw [hloc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring

/-! ## 3.5 支撑含于 `Ω ⊆ H` 的拉平片的反射（逐片组装的边界片）

逐片组装时，拉平后的边界片 `w = (θu)∘Ψ^{-1}` 的支撑含于
`Ω = Ψ''(U ∩ V) ⊆ H`（因为 `θ` 的支撑含于 `U`），故它在 `H` 上只在 `Ω` 内可能非零。
下面把上一节的定量反射适用到这种「支撑含于子集」的输入：
先用上一节的两个工具把 `L^p` 归属与局部弱导数从 `Ω` 升到 `H`，再用主定理。 -/

/-- **支撑含于 `Ω ⊆ H` 的拉平片的定量反射**。

`Ω` 开、`Ω ⊆ H = {0 < x_t}`；`w`、`g_i` 在 `Ω` 上有 `L^p` 归属与局部弱导数恒等式，
且二者均紧支撑、支撑含于 `Ω`。则偶反射

```
ū y = if 0 ≤ y_t then w y else w (extShear 1 y)
```

属于 `W^{1,p}(ℝⁿ)`、在 `Ω` 上等于 `w`，且

```
‖ū‖_{W^{1,p}(ℝⁿ)} ≤ 2 (‖w‖_{L^p(Ω)} + ∑_i ‖g_i‖_{L^p(Ω)}).
```

这是 `ext_exists_halfspaceOn_reflection_norm` 在「支撑含于 `Ω`」情形下的推论：
`L^p` 归属用 `ext_memLp_restrict_of_eq_zero_off`（在 `H \ Ω` 上函数为 `0`），
局部弱导数用 `extHasWeakDerivOn.of_tsupport_subset`（取 `U := Ω`，`Ω ∩ H = Ω`）。 -/
theorem ext_exists_reflection_of_support_subset [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hΩH : Ω ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))})
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : MemLp w p (volume.restrict Ω)) (hwc : HasCompactSupport w) (hws : tsupport w ⊆ Ω)
    (hg : ∀ i, MemLp (g i) p (volume.restrict Ω)) (hgc : ∀ i, HasCompactSupport (g i))
    (hgs : ∀ i, tsupport (g i) ⊆ Ω)
    (hweak : ∀ i, extHasWeakDerivOn w (g i) Ω i) :
    ∃ hv : MemWkpOn p 1 Set.univ
        (fun y => if 0 ≤ y (lastCoord (n := n)) then w y else w (extShear (1 : ℝ) y)),
      Set.EqOn (fun y => if 0 ≤ y (lastCoord (n := n)) then w y
          else w (extShear (1 : ℝ) y)) w Ω ∧
        wkpENorm p 1 Set.univ
            (fun y => if 0 ≤ y (lastCoord (n := n)) then w y
              else w (extShear (1 : ℝ) y)) hv
          ≤ ENNReal.ofReal 2 * (eLpNorm w p (volume.restrict Ω)
              + ∑ i : Fin n, eLpNorm (g i) p (volume.restrict Ω)) := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hHdef
  have hHmeas : MeasurableSet H := by
    rw [hHdef]
    exact measurableSet_lt measurable_const (by fun_prop)
  have hΩmeas : MeasurableSet Ω := hΩo.measurableSet
  have hΩH' : Ω ⊆ H := by rw [hHdef]; exact hΩH
  -- 支撑搬运：`L^p` 归属从 `Ω` 升到 `H`
  have hLpOf : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f p (volume.restrict Ω) →
      tsupport f ⊆ Ω → MemLp f p (volume.restrict H) := by
    intro f hf hfs
    refine ext_memLp_restrict_of_eq_zero_off hΩmeas hHmeas hΩH' ?_ hf
    intro x hxH hxΩ
    exact image_eq_zero_of_notMem_tsupport (fun hc => hxΩ (hfs hc))
  -- 半范数在两个限制测度下相同
  have hnormOf : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, tsupport f ⊆ Ω →
      eLpNorm f p (volume.restrict H) = eLpNorm f p (volume.restrict Ω) := by
    intro f hfs
    exact ext_eLpNorm_restrict_congr_of_tsupport_subset hΩmeas hHmeas hΩH' hfs
  -- 局部弱导数从 `Ω` 升到 `H`
  have hweakH : ∀ i, extHasWeakDerivOn w (g i) H i := by
    intro i
    have h : extHasWeakDerivOn w (g i) (Ω ∩ H) i := by
      rw [Set.inter_eq_left.mpr hΩH']
      exact hweak i
    exact extHasWeakDerivOn.of_tsupport_subset hΩo hwc (hgc i) hws (hgs i) h
  obtain ⟨hv, hEqH, hvn⟩ :=
    ext_exists_halfspaceOn_reflection_norm (n := n) (p := p) hp1
      (hLpOf w hw hws) (fun i => hLpOf (g i) (hg i) (hgs i)) hweakH
  refine ⟨hv, hEqH.mono hΩH', ?_⟩
  have hsum : ∑ i : Fin n, eLpNorm (g i) p (volume.restrict H)
      = ∑ i : Fin n, eLpNorm (g i) p (volume.restrict Ω) :=
    Finset.sum_congr rfl (fun i _ => hnormOf (g i) (hgs i))
  calc wkpENorm p 1 Set.univ
        (fun y => if 0 ≤ y (lastCoord (n := n)) then w y
          else w (extShear (1 : ℝ) y)) hv
      ≤ ENNReal.ofReal 2 * (eLpNorm w p (volume.restrict H)
          + ∑ i : Fin n, eLpNorm (g i) p (volume.restrict H)) := hvn
    _ = ENNReal.ofReal 2 * (eLpNorm w p (volume.restrict Ω)
          + ∑ i : Fin n, eLpNorm (g i) p (volume.restrict Ω)) := by
        rw [hnormOf w hws, hsum]

/-! ## 笔记问题备忘

`\textbf{Step 2}`（L2551–2582，含 `eq:ch05-统一-反射` 与 `eq:ch05-统一-反射估计`）
**未发现数学问题**。

有一点需要说明，以免把形式化的困难误当成笔记的错误：笔记的反射是对**未截断**的
`u_i' = u∘Ψ_i^{-1}` 在球 `B_i` 上做的，`eq:ch05-统一-反射估计` 的左端是
`‖\overline{u_i'}‖_{W^{k,p}(B_i)}`、右端只有 `‖u_i'‖_{W^{k,p}(B_i^+)}`，
**没有任何支撑条件**；跨界面截断 `ζ_i ∈ C_c^∞(W_i)` 发生在 `\textbf{Step 3}`，
此时 `\overline u_i` 已是 `W^{k,p}(B_i)` 中的函数，乘 `ζ_i` 只用到 Leibniz 公式。

因此「`χ` 跨界面使定量反射不可用」不是笔记的缺口，而是库里
`ext_exists_reflectHalfSpace_loc_norm` 多加的 `tsupport ⊆ {0 < x_t}` 造成的：
本文件的 `ext_exists_halfspaceOn_reflection_norm` 去掉该条件（常数 `2`），
与笔记的球版本在这一点上一致。 -/

end LeanProject.PDE
