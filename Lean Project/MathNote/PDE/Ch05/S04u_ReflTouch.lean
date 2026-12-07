import MathNote.PDE.Ch05.S04t_BndPiece
import MathNote.PDE.WeakDeriv.SobolevInftyLocComplete

/-!
# 第 5 章 §4 支撑触及界面的高阶反射（`S04u`）

对应 LaTeX：`contents/Chapter-05/section-04.tex`

* `lemma:ch05-高阶反射`：L1942–2143（`eq:ch05-反射矩条件`、`eq:ch05-反射估计`）；
* `theorem:ch05-扩张定理` 的 `\textbf{Step 2}`：L2551–2626（`eq:ch05-统一-反射`、
  `eq:ch05-统一-反射估计`）。

## 本文件补的内容

`S04t` 的边界片要求 `tsupport w ⊆ Ω`（支撑离界面有正距离）。但组装
`theorem:ch05-扩张定理` 的边界片是 `w = χ·(u∘Ψ^{-1})`，`χ` 必须在
`Ψ '' (U ∩ tsupport θ)` 上等于 `1`，该集合的闭包触及界面 `{y_t = 0}`，故
`tsupport w` 必然触及界面。此时 `w` 的零延拓在界面有跳跃，`S04t` §1 的零延拓不适用。

本文件在**局部载体**上直接验证 Evans 的反射公式

`w̄(x', x_t) = ∑_{j=1}^{k+1} c_j w(x', -x_t/j)`（`x_t < 0`），

系数由矩条件 `∑_j c_j (-1/j)^m = 1`（`m = 0,…,k`）给出。关键是**界面边界项相消**：
半空间分部积分在 `i = t` 时留下边界项 `∫_{y_t=0} (g is) Ψ`，而 Evans 的试验函数
`Ψ = φ + ∑_j e_j κ_j (φ∘A_j⁻¹)` 由矩条件保证 `Ψ|_{y_t=0} = 0`，边界项因此消失。

## 与 `S04j`/`S04_Extension` 的差别

现有 `ext_hasWeakDeriv_reflFamily`（`S04_Extension`）的输入是**全空间**弱导数
`HasWeakDeriv (g is) (g (i::is)) i`；本文件 §2 把它换成开半空间 `{0 < y_t}` 上的
**局部**恒等式 `extHasWeakDerivOn`，用 `ext_integral_halfspaceOn_eq_neg`
（`WeakDerivOn.lean` 的「步 B」）作半空间分部积分。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 反射族在固定阶的积分拼接（`ψ` 任意） | `ext_integral_reflFamily_gen` |
| `∫ G is ∂ᵢφ` 的拼接（局部版） | `ext_integral_reflFamily_loc` |
| `∫ G (i::is) φ` 的拼接（局部版） | `ext_integral_reflFamily_succ_loc` |
| 半空间上 `Lᵖ` 在界面邻域的 `L¹` 归属 | `ext_integrableOn_of_memLp_halfspace_inter` |
| **局部载体上的反射族逐方向弱导数** | `ext_hasWeakDeriv_reflFamily_loc` |
| **局部载体上的高阶反射（一般 `k`，支撑可触及界面）** | `ext_exists_reflect_halfspaceOn_loc_k` |
| 射流在 `u` 的支撑外 a.e. 为零 | `ExtWkpJet.ae_eq_zero_sdiff_tsupport` |
| 射流的紧支撑截断 | `extJetClip`、`extClipJet` |
| **载体提升：`Ω` 上的局部载体 ⟹ 开半空间上的局部载体** | `extMemWkpOnLoc.exists_halfSpace_carrier` |
| **边界片（支撑触及界面，定量）** | `ext_exists_reflect_local_piece_k_touch` |
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 局部载体上的半空间分部积分的可积性输入 -/

/-- **`Lᵖ` 函数在 `H ∩ tsupport ψ` 上可积**（`H = {0 < y_t}` 开半空间，`ψ` 紧支撑）。

`H ∩ tsupport ψ` 含于紧集 `tsupport ψ`（故测度有限），在有限测度集上 `Lᵖ ⊆ L¹`。 -/
theorem ext_integrableOn_of_memLp_halfspace_inter [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f p (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hc : HasCompactSupport ψ) :
    IntegrableOn f ({x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}
      ∩ tsupport ψ) volume := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hHdef
  haveI : IsFiniteMeasure (volume.restrict (H ∩ tsupport ψ)) :=
    ⟨by
      have h1 : volume (H ∩ tsupport ψ) ≤ volume (tsupport ψ) := measure_mono Set.inter_subset_right
      simpa using lt_of_le_of_lt h1 hc.isCompact.measure_lt_top⟩
  have h1 : MemLp f p (volume.restrict (H ∩ tsupport ψ)) :=
    MemLp.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl) hf
  exact memLp_one_iff_integrable.mp (h1.mono_exponent hp1)

/-! ## 2. 反射族的积分拼接（把 `HasWeakDeriv` 换成局部可积性）

`S04_Extension` 的 `ext_integral_reflFamily` 与 `ext_integral_reflFamily_succ` 的证明
只用到了 `hchain` 的两条局部可积性。这里把它们合并成一条**对任意试验函数 `ψ`**
的恒等式，两条旧结论都成为它的特例：

* 取 `ψ = ∂ᵢφ`：由 `ext_fderiv_extReflTest` 得 `∫ G is ∂ᵢφ = ∫_H (g is) ∂ᵢΨ`；
* 取 `ψ = φ`：由 `ext_reflCoeff_cons` 与 `extReflKappa` 的显式形式得
  `∫ G (i::is) φ = ∫_H (g (i::is)) Ψ`。 -/

set_option maxHeartbeats 2000000 in
/-- **反射族在固定阶的积分拼接**：对任意光滑紧支撑的 `ψ`，
```
∫ extReflFamily m c g is · ψ
  = ∫_{0<y_t} (g is) · (ψ + ∑_j e_j (j+1) · ψ ∘ A_j)
```
其中 `e_j = extReflCoeff c is j`、`A_j = extShear (j+1)`。

证明完全按笔记 `\textbf{Step 4}` 的变量替换：把 `{y_t < 0}` 上的第 `j` 项用剪切
`A_j⁻¹ = extShear (1/(j+1))` 搬回 `{0 < y_t}`（Jacobi 行列式 `(j+1)`）。 -/
theorem ext_integral_reflFamily_gen [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n}
    (hgLI : LocallyIntegrable (g is) volume)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hcψ : HasCompactSupport ψ) :
    ∫ x, extReflFamily m c g is x * ψ x
      = ∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))},
          g is x * (ψ x + ∑ j : Fin (m + 1),
            (extReflCoeff c is j * ((j : ℝ) + 1)) * ψ (extShear (((j : ℝ) + 1)) x)) := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x (lastCoord (n := n))} with hH
  set H0 : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hH0
  have hHmem : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ H ↔ 0 ≤ x (lastCoord (n := n)) := by
    intro x; rw [hH]; exact Iff.rfl
  have hHmeas : MeasurableSet H := by
    rw [hH]
    exact measurableSet_le measurable_const (by fun_prop)
  have hHle : volume.restrict H = volume.restrict H0 := by
    rw [hH, hH0]; exact ext_restrict_le_lt
  -- 全局可积性
  have hLI : LocallyIntegrable (extReflFamily m c g is) volume :=
    ext_locallyIntegrable_reflFamily hgLI
  have hIntAll : Integrable (fun x => extReflFamily m c g is x * ψ x) volume :=
    hLI.integrable_smul_right_of_hasCompactSupport hψ.continuous hcψ
  -- 下半支逐项可积
  have hIntTerm : ∀ j : Fin (m + 1), IntegrableOn
      (fun x => extReflCoeff c is j * ((g is) (extShear (((j : ℝ) + 1)⁻¹) x) * ψ x))
      Hᶜ volume := by
    intro j
    have hLIj : LocallyIntegrable
        (fun x => (g is) (extShear (((j : ℝ) + 1)⁻¹) x)) volume :=
      ext_locallyIntegrable_comp_extShear (by positivity) hgLI
    exact ((hLIj.integrable_smul_right_of_hasCompactSupport hψ.continuous hcψ).const_mul _).integrableOn
  -- 上半支与下半支的逐点形式
  have hHae : (fun x => extReflFamily m c g is x * ψ x) =ᵐ[volume.restrict H]
      (fun x => g is x * ψ x) := by
    filter_upwards [ae_restrict_mem hHmeas] with x hx
    rw [ext_extReflFamily_apply, if_pos ((hHmem x).1 hx)]
  have hHcae : (fun x => extReflFamily m c g is x * ψ x) =ᵐ[volume.restrict Hᶜ]
      (fun x => ∑ j : Fin (m + 1),
        extReflCoeff c is j * ((g is) (extShear (((j : ℝ) + 1)⁻¹) x) * ψ x)) := by
    filter_upwards [ae_restrict_mem hHmeas.compl] with x hx
    have hx' : ¬ (0 ≤ x (lastCoord (n := n))) := fun h => hx ((hHmem x).2 h)
    rw [ext_extReflFamily_apply, if_neg hx', Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  -- 逐项换元
  have hsub : ∀ j : Fin (m + 1),
      ∫ x in Hᶜ, extReflCoeff c is j * ((g is) (extShear (((j : ℝ) + 1)⁻¹) x) * ψ x)
        = extReflCoeff c is j * ((j : ℝ) + 1) *
            (∫ x in H0, g is x * ψ (extShear (((j : ℝ) + 1)) x)) := by
    intro j
    have hbj : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hcomp : Continuous (fun y : EuclideanSpace ℝ (Fin n) => ψ (extShear (((j : ℝ) + 1)) y)) :=
      hψ.continuous.comp (extShear _).continuous
    have hsupp : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) =>
        ψ (extShear (((j : ℝ) + 1)) y)) :=
      ext_hasCompactSupport_comp_shear hcψ hbj
    have hInt : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) =>
        g is y * ψ (extShear (((j : ℝ) + 1)) y))
        {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} volume :=
      (hgLI.integrable_smul_right_of_hasCompactSupport hcomp hsupp).integrableOn
    have hHc : Hᶜ = {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} := by
      rw [hH]
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hHc, integral_const_mul]
    have hcongr : (fun x => (g is) (extShear (((j : ℝ) + 1)⁻¹) x) * ψ x)
        = (fun x => (fun y => g is y * ψ (extShear (((j : ℝ) + 1)) y))
            (extShear (((j : ℝ) + 1)⁻¹) x)) := by
      funext x
      simp only
      rw [extShear_extShear_inv hbj]
    rw [hcongr, ext_integral_comp_extShear (a := ((j : ℝ) + 1)⁻¹) (by positivity) hInt]
    rw [inv_inv, ← hHle]
    ring
  have hHcSum : ∫ x in Hᶜ, extReflFamily m c g is x * ψ x
      = ∑ j : Fin (m + 1), extReflCoeff c is j * ((j : ℝ) + 1) *
          ∫ x in H0, g is x * ψ (extShear (((j : ℝ) + 1)) x) := by
    rw [integral_congr_ae hHcae, integral_finsetSum _ (fun j _ => hIntTerm j)]
    exact Finset.sum_congr rfl (fun j _ => hsub j)
  -- 线性性
  have hIntF : IntegrableOn (fun x => g is x * ψ x) H0 volume :=
    (hgLI.integrable_smul_right_of_hasCompactSupport hψ.continuous hcψ).integrableOn
  have hIntD : ∀ j : Fin (m + 1), IntegrableOn
      (fun x => extReflCoeff c is j * ((j : ℝ) + 1) * (g is x * ψ (extShear (((j : ℝ) + 1)) x)))
      H0 volume := by
    intro j
    have hbj : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hcomp : Continuous (fun y : EuclideanSpace ℝ (Fin n) => ψ (extShear (((j : ℝ) + 1)) y)) :=
      hψ.continuous.comp (extShear _).continuous
    have hsupp : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) =>
        ψ (extShear (((j : ℝ) + 1)) y)) :=
      ext_hasCompactSupport_comp_shear hcψ hbj
    exact ((hgLI.integrable_smul_right_of_hasCompactSupport hcomp hsupp).const_mul _).integrableOn
  have hlin : ∫ x in H0, g is x * (ψ x + ∑ j : Fin (m + 1),
        (extReflCoeff c is j * ((j : ℝ) + 1)) * ψ (extShear (((j : ℝ) + 1)) x))
      = (∫ x in H0, g is x * ψ x)
        + ∑ j : Fin (m + 1), extReflCoeff c is j * ((j : ℝ) + 1) *
            (∫ x in H0, g is x * ψ (extShear (((j : ℝ) + 1)) x)) := by
    have hfun : (fun x => g is x * (ψ x + ∑ j : Fin (m + 1),
          (extReflCoeff c is j * ((j : ℝ) + 1)) * ψ (extShear (((j : ℝ) + 1)) x)))
        = (fun x => g is x * ψ x + ∑ j : Fin (m + 1),
            extReflCoeff c is j * ((j : ℝ) + 1) * (g is x * ψ (extShear (((j : ℝ) + 1)) x))) := by
      funext x
      rw [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hfun, integral_add hIntF (integrable_finsetSum _ (fun j _ => hIntD j)),
      integral_finsetSum _ (fun j _ => hIntD j)]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [integral_const_mul])
  -- 拼接
  have hsplit : ∫ x, extReflFamily m c g is x * ψ x
      = (∫ x in H, extReflFamily m c g is x * ψ x)
        + ∫ x in Hᶜ, extReflFamily m c g is x * ψ x := by
    have h := integral_add_measure (μ := volume.restrict H) (ν := volume.restrict Hᶜ)
      (f := fun x => extReflFamily m c g is x * ψ x)
      hIntAll.integrableOn hIntAll.integrableOn
    rw [Measure.restrict_add_restrict_compl (μ := volume) hHmeas] at h
    exact h
  rw [hsplit, integral_congr_ae hHae, hHle, hHcSum, hlin]

/-- **`∫ G is · ∂ᵢφ` 的积分拼接（局部版）**。 -/
theorem ext_integral_reflFamily_loc [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n} {i : Fin n}
    (hgLI : LocallyIntegrable (g is) volume)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hcφ : HasCompactSupport φ) :
    ∫ x, extReflFamily m c g is x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))},
          g is x * (fderiv ℝ (extReflTest c φ is i) x) (EuclideanSpace.single i 1) := by
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    ext_contDiff_fderiv_apply (n := n) hφ (EuclideanSpace.single i 1)
  have hFc : HasCompactSupport (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    hasCompactSupport_fderiv_apply hcφ (EuclideanSpace.single i 1)
  rw [ext_integral_reflFamily_gen (is := is) hgLI hF hFc]
  congr 1
  funext x
  rw [ext_fderiv_extReflTest hφ x]

/-- **`∫ G (i::is) · φ` 的积分拼接（局部版）**。 -/
theorem ext_integral_reflFamily_succ_loc [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n} {i : Fin n}
    (hgLI : LocallyIntegrable (g (i :: is)) volume)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hcφ : HasCompactSupport φ) :
    ∫ x, extReflFamily m c g (i :: is) x * φ x
      = ∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))},
          g (i :: is) x * extReflTest c φ is i x := by
  have hkey : ∀ x, (φ x + ∑ j : Fin (m + 1),
        (extReflCoeff c (i :: is) j * ((j : ℝ) + 1)) * φ (extShear (((j : ℝ) + 1)) x))
      = extReflTest c φ is i x := by
    intro x
    rw [ext_extReflTest_apply]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by
      have hbj : ((j : ℝ) + 1) ≠ 0 := by positivity
      rw [ext_reflCoeff_cons (c := c) (i := i) (is := is) j]
      field_simp)
  rw [ext_integral_reflFamily_gen (is := (i :: is)) hgLI hφ hcφ]
  rw [show (fun x => g (i :: is) x * (φ x + ∑ j : Fin (m + 1),
        (extReflCoeff c (i :: is) j * ((j : ℝ) + 1)) * φ (extShear (((j : ℝ) + 1)) x)))
      = (fun x => g (i :: is) x * extReflTest c φ is i x) from by
    funext x; rw [hkey x]]

/-! ## 3. 局部载体上的反射族：逐方向弱导数 -/

/-- **局部载体上的反射族逐方向弱导数**（`\textbf{Step 2}` 的核心）。

输入是开半空间 `H⁰ = {0 < y_t}` 上的**局部**恒等式
`extHasWeakDerivOn (g is) (g (i::is)) H⁰ i`（而非 `S04_Extension` 版本要求的全空间
`HasWeakDeriv`），输出是反射族的**全空间**弱导数。

证明按 Evans：取对称化试验函数 `Ψ = extReflTest c φ is i`，则

* `∫ G is ∂ᵢφ = ∫_{H⁰} (g is) ∂ᵢΨ`（`ext_integral_reflFamily_loc`）；
* `∫ G (i::is) φ = ∫_{H⁰} (g (i::is)) Ψ`（`ext_integral_reflFamily_succ_loc`）；
* `i = t` 时 `Ψ` 在界面 `{y_t = 0}` 上为零（`ext_reflTest_eq_zero_on_hyperplane`，
  由矩条件 `hmatch`），故 `ext_integral_halfspaceOn_eq_neg` 的边界项消失，
  给出 `∫_{H⁰} (g is) ∂ᵢΨ = -∫_{H⁰} (g (i::is)) Ψ`。 -/
theorem ext_hasWeakDeriv_reflFamily_loc [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p)
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n} {i : Fin n}
    (hlen : is.length ≤ m)
    (hgLI : LocallyIntegrable (g is) volume) (hgLI' : LocallyIntegrable (g (i :: is)) volume)
    (hgLp : MemLp (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
      | 0 < x (lastCoord (n := n))}))
    (hgLp' : MemLp (g (i :: is)) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
      | 0 < x (lastCoord (n := n))}))
    (hstep : extHasWeakDerivOn (g is) (g (i :: is))
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} i) :
    HasWeakDeriv (extReflFamily m c g is) (extReflFamily m c g (i :: is)) i := by
  refine ⟨ext_locallyIntegrable_reflFamily hgLI,
    ext_locallyIntegrable_reflFamily hgLI', ?_⟩
  intro φ hφ hcφ
  rw [ext_integral_reflFamily_loc (is := is) (i := i) hgLI hφ hcφ,
    ext_integral_reflFamily_succ_loc (is := is) (i := i) hgLI' hφ hcφ]
  refine ext_integral_halfspaceOn_eq_neg (i := i) hstep (ext_reflTest_contDiff hφ)
    (ext_reflTest_hasCompactSupport hcφ)
    (ext_reflTest_eq_zero_on_hyperplane (c := c) hmatch hlen) ?_ ?_ ?_
  · -- `(g is)·∂ᵢΨ` 在 `H⁰` 上可积
    have hcont : Continuous (fun y => (fderiv ℝ (extReflTest c φ is i) y)
        (EuclideanSpace.single i 1)) :=
      (ext_contDiff_fderiv_apply (n := n) (ext_reflTest_contDiff hφ)
        (EuclideanSpace.single i 1)).continuous
    exact ext_integrableOn_mul_of_memLp_halfspace hp1 hgLp hcont
      (hasCompactSupport_fderiv_apply (ext_reflTest_hasCompactSupport hcφ) _)
  · -- `(g (i::is))·Ψ` 在 `H⁰` 上可积
    exact ext_integrableOn_mul_of_memLp_halfspace hp1 hgLp'
      (ext_reflTest_contDiff hφ).continuous (ext_reflTest_hasCompactSupport hcφ)
  · -- `(g is)` 在 `H⁰ ∩ tsupport Ψ` 上可积
    exact ext_integrableOn_of_memLp_halfspace_inter hp1 hgLp
      (ext_reflTest_hasCompactSupport hcφ)

/-! ## 4. 局部载体上的高阶反射（一般 `k`，支撑可触及界面） -/

set_option maxHeartbeats 4000000 in
/-- **局部载体上的高阶反射（一般 `k`，支撑可触及界面）** —— 本文件的主题。

设 `1 ≤ p`、`m : ℕ`（阶数 `k = m+1`）。输入是开半空间 `H⁰ = {0 < y_t}` 上的一族
相容弱导数 `g is`（`|is| ≤ m+1`），满足

* `g [] = u`；
* `g is` 整体局部可积（由 §5 的紧支撑截断提供）；
* `g is ∈ Lᵖ(H⁰)`；
* `extHasWeakDerivOn (g is) (g (i::is)) H⁰ i`（**局部**恒等式，界面处不要求任何东西）。

则存在反射系数 `c`（Vandermonde 矩条件），使 Evans 的高阶反射
`w̄ = reflectHalfSpace m c u` 满足

* `w̄ ∈ W^{m+1,p}(ℝⁿ)`（全空间载体 `MemWkpOn`）；
* `w̄ = u` 于**整个**开半空间 `H⁰`；
* `‖w̄‖ ≤ (1 + ∑_j |c_j|(j+1)^{1/p}) · ∑_{|is|≤m+1} ‖g is‖_{Lᵖ(H⁰)}`。

这就是 `S04t` 文末缺口所说的「Evans 的系数匹配 + 界面边界项相消」在局部载体上的版本。 -/
theorem ext_exists_reflect_halfspaceOn_loc_k [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLI : ∀ is : MultiIndex n, is.length ≤ m + 1 → LocallyIntegrable (g is) volume)
    (hgLp : ∀ is : MultiIndex n, is.length ≤ m + 1 →
      MemLp (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
        | 0 < x (lastCoord (n := n))}))
    (hstep : ∀ (is : MultiIndex n) (i : Fin n), (i :: is).length ≤ m + 1 →
      extHasWeakDerivOn (g is) (g (i :: is))
        {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} i) :
    ∃ c : Fin (m + 1) → ℝ,
      ∃ hū : MemWkpOn p (m + 1) Set.univ (reflectHalfSpace m c (g [])),
        Set.EqOn (reflectHalfSpace m c (g [])) (g [])
            {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} ∧
          wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c (g [])) hū
            ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| *
                ((j : ℝ) + 1) ^ (1 / p.toReal)) *
              ∑ is ∈ (listsUpTo (n := n) (m + 1)).attach,
                eLpNorm (g is.1) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
                  | 0 < x (lastCoord (n := n))}) := by
  classical
  obtain ⟨c, hmatch⟩ := ext_exists_reflectCoeff_neg m
  -- 候选导数族
  set G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := extReflFamily m c g with hGdef
  have hG0 : G [] = reflectHalfSpace m c (g []) := ext_extReflFamily_nil m c rfl
  -- 相邻两阶的全空间弱导数
  have hstepG : ∀ (is : MultiIndex n) (i : Fin n), is.length ≤ m →
      HasWeakDeriv (G is) (G (i :: is)) i := by
    intro is i hlen
    exact ext_hasWeakDeriv_reflFamily_loc (m := m) (c := c) hp1 hmatch hlen
      (hgLI is (by omega)) (hgLI (i :: is) (by simp only [List.length_cons]; omega))
      (hgLp is (by omega))
      (hgLp (i :: is) (by simp only [List.length_cons]; omega))
      (hstep is i (by simp only [List.length_cons]; omega))
  -- 各阶 `Lᵖ` 归属
  have hLp : ∀ is : MultiIndex n, is.length ≤ m + 1 → MemLp (G is) p volume := by
    intro is hlen
    refine ext_memLp_reflFamily (m := m) (c := c) ?_
    rw [ext_restrict_le_lt]
    exact hgLp is hlen
  have hū : MemWkpOn p (m + 1) Set.univ (reflectHalfSpace m c (g [])) :=
    memWkpOn_of_hasWeakDeriv hG0 hstepG hLp
  refine ⟨c, hū, ?_, ?_⟩
  · intro x hx
    exact if_pos hx.le
  · -- 范数：射流半范数 + `extJetENorm_reflFamily_le`
    have hmulti : ∀ is : MultiIndex n, is.length ≤ m + 1 →
        HasWeakDerivMulti (reflectHalfSpace m c (g [])) is (G is) := by
      intro is
      induction is with
      | nil => intro _; exact hG0
      | cons i is ih =>
          intro his
          have hlen : is.length ≤ m := by simp only [List.length_cons] at his; omega
          have hlen' : is.length ≤ m + 1 := by omega
          exact ⟨G is, ih hlen', hstepG is i hlen⟩
    have hL : wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c (g [])) hū
        = extJetENorm p (m + 1) Set.univ G :=
      extJetENorm_eq_wkpENorm hmulti hū
    have hR : extJetENorm p (m + 1) {x : EuclideanSpace ℝ (Fin n)
          | 0 ≤ x (lastCoord (n := n))} g
        = ∑ is ∈ (listsUpTo (n := n) (m + 1)).attach,
            eLpNorm (g is.1) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
              | 0 < x (lastCoord (n := n))}) := by
      rw [extJetENorm]
      refine Finset.sum_congr rfl (fun is _ => ?_)
      rw [ext_restrict_le_lt]
    rw [hL, ← hR]
    simpa only [hGdef] using
      (extJetENorm_reflFamily_le (m := m) (c := c) hp1 (k := m + 1) (le_refl (m + 1))
        (fun is hlen => by rw [ext_restrict_le_lt]; exact hgLp is hlen))


end LeanProject.PDE

