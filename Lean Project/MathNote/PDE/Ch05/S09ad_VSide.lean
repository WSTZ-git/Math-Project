import MathNote.PDE.Ch05.S09ac_L2W

/-!
# 第 5 章 §9 定理 4：**V 侧的阶解耦**（`hΦV`／`hVext` 的消去）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`，
`\textbf{Step 1`（笔记 L370）：

```text
又 E 在 H² 尺度上连续，把强可测的 t↦u(t) 送成强可测的 t↦ū(t)，故 ū ∈ L²(0,T;H²(V))。
```

## 一、这一环要补什么

`S09ac_L2W` 已在 **W 侧**（射流阶 `q = m+2`、`D : ExtOpData (m+1)`）无条件证成
`ExtJetL2Layer`，即 `theorem4_ii'` 的 `hΦW`。V 侧（射流阶 `q = m`）缺的是：

* `hVext`：`E` 把 `W^{m,2}(U)` 送进 `W^{m,2}(ℝⁿ)`；
* `hΦV`：`ExtJetL2Layer (q := m) α`，即**同阶**的定量界
  `‖D^α(Eu)‖_{L²} ≤ C‖u‖_{W^{m,2}(U)}`（常数与 `u`、`t` 无关）。

而库里只有 `S04w.extOp_memWkpOn`：`D : ExtOpData M` 只给**阶 `M+1`** 的
成员性与定量界——对 `D : ExtOpData (m+1)` 就是阶 `m+2`，比 V 侧需要的阶 `m` 高两级。

## 二、为什么不需要新数学（阶解耦）

`S04w` 的整条逐片估计只用 `D` 的**固定数据**与两条阶数相关的输入：

1. **卡**：`D.Ψcd : ContDiffOn ℝ (M+1)`。射流阶 `k` 的链式法则只需要
   `ContDiffOn ℝ k`，即 `k ≤ M+1`（`ContDiffOn.of_le`）；
2. **反射层**：`reflectHalfSpace M D.c` 的反射阶是 `M`（`D.c : Fin (M+1)`），
   而它支撑的射流阶可以低到任意 `k`：反射公式 `extReflFamily M c g` 的 `step`
   只要求 `is.length ≤ M`，故「反射阶 `M`、射流阶 `k ≤ M+1`」成立
   （`ext_hasWeakDeriv_reflFamily_loc`、`ext_memLp_reflFamily`、
   `extJetENorm_reflFamily_le` 三者的阶数前提都只是 `k ≤ M+1`）。

其余组件（`extMemWkpOnLoc.exists_halfSpace_jet`、`ext_exists_comp_loc_le_k`、
`ext_exists_comp_truncation_le_k`、`ext_exists_truncation_jet_le_kcf`、
`ext_exists_interior_piece_k`、`extCompConstK`）对射流阶**完全参数化**。
故把 `extOp_memWkpOn` 的整条证明里的射流阶 `M+1` 换成任意 `k ≤ M+1`
（`1 ≤ k`，`k = 0` 走 `extOp_eLpNorm_le`）即得 V 侧所需的阶 `m` 版本。

## 三、本文件交付

| 内容 | Lean 声明 |
|---|---|
| 反射层：反射阶 `K`、射流阶 `k`（`k ≤ K+1`）的定量反射 | `ext_reflect_halfspaceOn_loc_gen` |
| 边界片：射流阶 `k ≤ K+1` 的整条组装（定义层 `D.piece i u`） | `extOp_piece_memWkp_le_gen` |
| 算子层：`‖D.op u‖_{W^{k,2}} ≤ C‖u‖_{W^{k,2}(U)}`（`1 ≤ k`） | `extOp_memWkpOn_gen` |
| 阶 `0` 的版本（`extOp_eLpNorm_le` 的半范数形式） | `extOp_memWkpOn_zero` |
| **V 侧定量界**（`D : ExtOpData (m+1)`、射流阶 `m`，含 `m = 0`） | `extOp_memWkpOn_V` |
| **`hΦV`** | `extJetL2Layer_V` |
| **`theorem4_ii'` 的三条假设全部消去** | `theorem4_ii'_full` |

## 四、陈述对照（§2.5.2）

`extOp_memWkpOn_V` 的结论逐字是 `S09ac.extJetL2Layer_of_bound` 的定量假设
（即 `S04w.extOp_memWkpOn` 在射流阶 `m` 处的形式）：

```text
∃ C > 0, ∀ u ∈ W^{m,2}(U) 的射流, ∃ h : Eu ∈ W^{m,2}(ℝⁿ),
  ‖Eu‖_{W^{m,2}(ℝⁿ)} ≤ C·‖u‖_{W^{m,2}(U)}
```

它与笔记 L370「每个 t 有 `‖ū(t)‖_{H²(V)} ≤ C‖u(t)‖_{H²(U)}`，且右端常数与 `t` 无关」
逐句一致；常数 `C` 不出现 `u`、`t`（量词顺序：`C` 在 `∀ u` 之前）。
`theorem4_ii'_full` 与 `S09aa.theorem4_ii'` 的结论逐字相同，只删去
`hΦW`／`hΦV`／`hVext` 三条假设。
-/

set_option maxHeartbeats 8000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

local notation "L2out" => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## 1. 反射层：反射阶 `K`、射流阶 `k` 的解耦

`S04v.ext_reflect_halfspaceOn_loc_k_fixed` 的形式是「反射阶 `m`、射流阶 `m+1`」。
V 侧需要「反射阶 `K`、射流阶 `k`」（`k ≤ K+1`）：反射公式本身的阶数是 `K`
（`c : Fin (K+1)`、矩条件 `l ≤ K`），而 `step` 只要求 `is.length ≤ K`，
故射流阶降到 `k` 时逐条前提仍成立。证明与 `S04v` 的完全同构，只把 `m+1` 换成 `k`。 -/

set_option maxHeartbeats 4000000 in
/-- **固定反射系数的高阶反射（反射阶 `K`、射流阶 `k ≤ K+1`）**：输入 `g` 是 `w` 在
开半空间 `H⁰ = {0 < x_t}` 上的 `k` 阶弱导数族（相容），输出
`reflectHalfSpace K c (g [])` 在 `ℝⁿ` 上的 `k` 阶成员性与**定量**估计，常数
`1 + ∑_j |c_j|(j+1)^{1/p}` 只依赖反射阶 `K`、系数 `c` 与 `p`，与输入无关。 -/
theorem ext_reflect_halfspaceOn_loc_gen [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {K k : ℕ} (hk : k ≤ K + 1)
    {c : Fin (K + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ K → ∑ j : Fin (K + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLI : ∀ is : MultiIndex n, is.length ≤ k → LocallyIntegrable (g is) volume)
    (hgLp : ∀ is : MultiIndex n, is.length ≤ k →
      MemLp (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
        | 0 < x (lastCoord (n := n))}))
    (hstep : ∀ (is : MultiIndex n) (i : Fin n), (i :: is).length ≤ k →
      extHasWeakDerivOn (g is) (g (i :: is))
        {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} i) :
    ∃ hū : MemWkpOn p k Set.univ (reflectHalfSpace K c (g [])),
      Set.EqOn (reflectHalfSpace K c (g [])) (g [])
          {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} ∧
        wkpENorm p k Set.univ (reflectHalfSpace K c (g [])) hū
          ≤ ENNReal.ofReal (1 + ∑ j : Fin (K + 1), |c j| *
              ((j : ℝ) + 1) ^ (1 / p.toReal)) *
            ∑ is ∈ (listsUpTo (n := n) k).attach,
              eLpNorm (g is.1) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
                | 0 < x (lastCoord (n := n))}) := by
  classical
  set G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := extReflFamily K c g with hGdef
  have hG0 : G [] = reflectHalfSpace K c (g []) := ext_extReflFamily_nil K c rfl
  -- 单方向的弱导数：反射阶 `K` 的矩条件 + 输入射流的 `step`
  -- （`is.length ≤ K` 由 `(i :: is).length ≤ k ≤ K+1` 给出）
  have hstepG : ∀ (is : MultiIndex n) (i : Fin n), (i :: is).length ≤ k →
      HasWeakDeriv (G is) (G (i :: is)) i := by
    intro is i hlen
    have hlen' : is.length + 1 ≤ k := by
      simpa only [List.length_cons] using hlen
    exact ext_hasWeakDeriv_reflFamily_loc (m := K) (c := c) hp1 hmatch (by omega)
      (hgLI is (by omega)) (hgLI (i :: is) hlen)
      (hgLp is (by omega)) (hgLp (i :: is) hlen) (hstep is i hlen)
  have hLp : ∀ is : MultiIndex n, is.length ≤ k → MemLp (G is) p volume := by
    intro is hlen
    refine ext_memLp_reflFamily (m := K) (c := c) ?_
    rw [ext_restrict_le_lt]
    exact hgLp is hlen
  -- `k` 阶多指标弱导数（按 `is` 的结构归纳）
  have hmulti : ∀ is : MultiIndex n, is.length ≤ k →
      HasWeakDerivMulti (reflectHalfSpace K c (g [])) is (G is) := by
    intro is
    induction is with
    | nil => intro _; exact hG0
    | cons i is ih =>
        intro his
        have hlen : is.length ≤ k := by
          simp only [List.length_cons] at his; omega
        exact ⟨G is, ih hlen, hstepG is i his⟩
  have hū : MemWkpOn p k Set.univ (reflectHalfSpace K c (g [])) := by
    intro is his
    exact ⟨G is, hmulti is his, by simpa using hLp is his⟩
  refine ⟨hū, ?_, ?_⟩
  · intro x hx
    exact if_pos hx.le
  · have hL : wkpENorm p k Set.univ (reflectHalfSpace K c (g [])) hū
        = extJetENorm p k Set.univ G :=
      extJetENorm_eq_wkpENorm hmulti hū
    have hR : extJetENorm p k {x : EuclideanSpace ℝ (Fin n)
          | 0 ≤ x (lastCoord (n := n))} g
        = ∑ is ∈ (listsUpTo (n := n) k).attach,
            eLpNorm (g is.1) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
              | 0 < x (lastCoord (n := n))}) := by
      rw [extJetENorm]
      refine Finset.sum_congr rfl (fun is _ => ?_)
      rw [ext_restrict_le_lt]
    rw [hL, ← hR]
    simpa only [hGdef] using
      (extJetENorm_reflFamily_le (m := K) (c := c) hp1 (k := k) hk
        (fun is hlen => by rw [ext_restrict_le_lt]; exact hgLp is hlen))

/-! ## 2. 边界片：射流阶 `k ≤ K+1` 的整条组装

`S04w.extOp_piece_memWkp_le` 的逐句平移：射流阶 `m+1 → k`、数据阶 `m → K`。
唯一非机械的两处是卡与反射层的阶数前提（`of_le` 与 `ext_reflect_halfspaceOn_loc_gen`），
其余（拉回、截断、载体提升、反射、外层复合、单位分解求和）逐字不动。 -/
set_option maxHeartbeats 4000000 in
/-- **边界片（射流阶 `k ≤ K+1`，定义层 `D.piece i u`）**：`S04w.extOp_piece_memWkp_le`
在射流阶 `k` 处的平移。

`D : ExtOpData K` 的固定数据（卡 `Ψ_l` 到 `C^{K+1}`、反射系数 `c : Fin (K+1)`、
矩条件 `l ≤ K`）全部够用到射流阶 `k ≤ K+1`：卡的阶数用 `ContDiffOn.of_le` 降到 `k`，
反射层用 `ext_reflect_halfspaceOn_loc_gen`（反射阶 `K`、射流阶 `k`）。
其余组件（拉回 `ext_exists_comp_loc_le_k`、截断 `ext_exists_truncation_jet_le_kcf`、
载体提升 `exists_halfSpace_jet`、外层复合 `ext_exists_comp_truncation_le_k`、
内部片 `ext_exists_interior_piece_k`）本来就对射流阶完全参数化。 -/
theorem extOp_piece_memWkp_le_gen [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {K k : ℕ} (hk : k ≤ K + 1) (hk1 : 1 ≤ k)
    (D : ExtOpData (n := n) K) (i : Fin D.N)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc p k D.U u),
      ∃ h : MemWkpOn p k Set.univ (D.piece i u),
        wkpENorm p k Set.univ (D.piece i u) h
          ≤ ENNReal.ofReal C * wkpENormLoc p k D.U u hu := by
  classical
  cases hji : D.j i with
  | none =>
      -- ── 内部片：`θ·u`，直接用 `S04i` 的内部片估计 ──
      have hθU : tsupport (D.θ i) ⊆ D.U := by simpa [hji] using D.θs i
      obtain ⟨C, hC0, hC⟩ :=
        ext_exists_interior_piece_k (n := n) (p := p) hp1 (k := k) D.Uopen
          (D.θcd i) (D.θc i) hθU
      refine ⟨C, hC0, fun u hu => ?_⟩
      have hpiece : D.piece i u = fun x => D.θ i x * u x := by
        funext x
        simp only [ExtOpData.piece, hji]
      obtain ⟨h, hle⟩ := hC u hu
      rw [hpiece]
      exact ⟨h, hle⟩
  | some l =>
      -- ── 边界片：复现 `S04v` §3 的估计链 ──
      -- 第 1 步：目标侧的截断
      have hχcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (D.χ i) := D.χcd i
      have hχc : HasCompactSupport (D.χ i) := D.χc i
      have hχs : tsupport (D.χ i) ⊆ (D.Ψ l).target := D.χs i l hji
      have hθs : tsupport (D.θ i) ⊆ D.V l := by simpa [hji] using D.θs i
      have hSk : tsupport (D.θ i) ⊆ (D.Ψ l).source := hθs.trans (D.Vsub l)
      -- 第 2 步：加厚 U₀、半空间 B 与受限卡 Θ = Ψ.symm|_B
      obtain ⟨ε, hε0, hε⟩ := hχc.isCompact.exists_cthickening_subset_open
        (D.Ψ l).open_target hχs
      set H0 : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < y (lastCoord (n := n))} with hH0def
      have hH0open : IsOpen H0 := isOpen_lt continuous_const (by fun_prop)
      set U0 : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport (D.χ i)) with hU0def
      set B : Set (EuclideanSpace ℝ (Fin n)) := U0 ∩ H0 with hBdef
      have hU0open : IsOpen U0 := Metric.isOpen_thickening
      have hBopen : IsOpen B := hU0open.inter hH0open
      have hBU0 : B ⊆ U0 := Set.inter_subset_left
      have hBH0 : B ⊆ H0 := Set.inter_subset_right
      have hχU0 : tsupport (D.χ i) ⊆ U0 := Metric.self_subset_thickening hε0 _
      have hU0tgt : U0 ⊆ (D.Ψ l).target :=
        (Metric.thickening_subset_cthickening ε _).trans hε
      have hBtgt : B ⊆ (D.Ψ l).target := hBU0.trans hU0tgt
      set Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
        (D.Ψ l).symm.restrOpen B hBopen with hΘdef
      have hΘsrc : Θ.source = B := by
        rw [hΘdef, OpenPartialHomeomorph.restrOpen_source]
        exact Set.inter_eq_self_of_subset_right hBtgt
      have hΘtgt : Θ.target = (D.Ψ l).source ∩ (D.Ψ l) ⁻¹' B := by
        rw [hΘdef, OpenPartialHomeomorph.restrOpen_toPartialEquiv,
          PartialEquiv.restr_target]
        simp
      have hΘcoe : ⇑Θ = ⇑(D.Ψ l).symm := rfl
      have hΘcoes : ⇑Θ.symm = ⇑(D.Ψ l) := rfl
      have hΩH : Θ.source ⊆ H0 := by
        rw [hΘsrc]
        exact hBH0
      have hΘcd : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source := by
        rw [hΘsrc, hΘcoe]
        exact ((D.Ψscd l).of_le (by exact_mod_cast hk)).mono (fun y hy => hU0tgt (hBU0 hy))
      have h1cd : ContDiffOn ℝ 1 (⇑(D.Ψ l)) (D.Ψ l).source :=
        (D.Ψcd l).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le K))
      have hΘsymmcd : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target := by
        rw [hΘcoes]
        exact h1cd.mono (fun y hy => hy.1)
      have hΘtgtU : Θ.target ⊆ D.U := by
        intro y hy
        rw [hΘtgt] at hy
        obtain ⟨hysrc, hyB⟩ := hy
        have hymem : (D.Ψ l) y ∈ (D.Ψ l) '' (D.U ∩ D.V l) := by
          rw [D.flat l]
          exact ⟨hBtgt hyB, hBH0 hyB⟩
        obtain ⟨x, hxUV, hxy⟩ := hymem
        have h1 : (D.Ψ l).symm ((D.Ψ l) y) = y := (D.Ψ l).left_inv hysrc
        have h2 : (D.Ψ l).symm ((D.Ψ l) x) = x := (D.Ψ l).left_inv (D.Vsub l hxUV.2)
        rw [← h1, ← hxy, h2]
        exact hxUV.1
      -- 第 3 步：行列式界与卡的 k 阶导数界
      set Kc : Set (EuclideanSpace ℝ (Fin n)) :=
        (D.Ψ l).symm '' Metric.cthickening ε (tsupport (D.χ i)) with hKcdef
      have hKcpt : IsCompact Kc :=
        (hχc.isCompact.cthickening (r := ε)).image_of_continuousOn
          ((D.Ψscd l).continuousOn.mono hε)
      have hKsrc : Kc ⊆ (D.Ψ l).source := by
        rintro y ⟨z, hz, rfl⟩
        exact (D.Ψ l).map_target (hε hz)
      obtain ⟨Cdet, hCdet0, hCdet⟩ :=
        ext_exists_det_fderiv_bound (Ψ := ⇑(D.Ψ l)) (D.Ψ l).open_source h1cd hKcpt hKsrc
      have hCbd : ∀ y ∈ Θ.symm.source,
          ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det| ≤ ENNReal.ofReal Cdet := by
        intro y hy
        have hy' : y ∈ Θ.target := by rwa [OpenPartialHomeomorph.symm_source] at hy
        rw [hΘtgt] at hy'
        obtain ⟨hysrc, hyB⟩ := hy'
        have hyK : y ∈ Kc := by
          refine ⟨(D.Ψ l) y, ?_, ?_⟩
          · exact Metric.thickening_subset_cthickening ε _ (hBU0 hyB)
          · exact (D.Ψ l).left_inv hysrc
        rw [hΘcoes]
        exact ENNReal.ofReal_le_ofReal (hCdet y hyK)
      have hBtgt' : closure B ⊆ (D.Ψ l).target :=
        (closure_mono hBU0).trans ((Metric.closure_thickening_subset_cthickening ε _).trans hε)
      have hBcpt : IsCompact (closure B) :=
        (hχc.isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
          ((closure_mono hBU0).trans (Metric.closure_thickening_subset_cthickening ε _))
      have hex : ∀ (γ : MultiIndex n), γ.length ≤ k → ∀ l' : Fin n, ∃ Mb : ℝ, 0 ≤ Mb ∧
          ∀ x ∈ closure B, |iterDeriv (fun y => ((D.Ψ l).symm : EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n)) y l') γ x| ≤ Mb := by
        intro γ hγ l'
        have hcd : ContDiffOn ℝ (k : ℕ∞)
            (fun y => (D.Ψ l).symm y l') (D.Ψ l).target := by
          rw [ext_phi_component_eq l']
          exact (ContinuousLinearMap.contDiff _).comp_contDiffOn
            ((D.Ψscd l).of_le (by exact_mod_cast hk))
        have hcont : ContDiffOn ℝ ((0 : ℕ) : ℕ∞)
            (fun x => iterDeriv (fun y => (D.Ψ l).symm y l') γ x) (D.Ψ l).target :=
          ext_contDiffOn_iterDeriv_fin (D.Ψ l).open_target hcd γ 0 (by simpa using hγ)
        have hcont' : ContinuousOn (fun x => iterDeriv (fun y => (D.Ψ l).symm y l') γ x)
            (D.Ψ l).target := by
          simpa using hcont.continuousOn
        obtain ⟨Mb, hMb⟩ := hBcpt.exists_bound_of_continuousOn (hcont'.mono hBtgt')
        exact ⟨max Mb 0, le_max_right _ _, fun x hx => (hMb x hx).trans (le_max_left _ _)⟩
      set Mf : MultiIndex n → Fin n → ℝ := fun γ l' =>
        if h : γ.length ≤ k then Classical.choose (hex γ h l') else 0 with hMfdef
      have hMfnonneg : ∀ (γ : MultiIndex n) (hγ : γ.length ≤ k) (l' : Fin n),
          0 ≤ Mf γ l' := by
        intro γ hγ l'
        simp only [hMfdef]
        rw [dite_eq_left hγ]
        exact (Classical.choose_spec (hex γ hγ l')).1
      set M : ℝ := ∑ γ ∈ listsUpTo (n := n) k, ∑ l' : Fin n, Mf γ l' with hMdef
      have hM0 : 0 ≤ M :=
        Finset.sum_nonneg (fun γ hγ =>
          Finset.sum_nonneg (fun l' _ => hMfnonneg γ (mem_listsUpTo.mp hγ) l'))
      have hMb : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
          ∀ (l' : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
            |iterDeriv (fun y => Θ y l') γ x| ≤ M := by
        intro γ _ hγk l' x hx
        have hx' : x ∈ closure B := subset_closure (by rwa [hΘsrc] at hx)
        have hfun : (fun y => Θ y l') = (fun y => (D.Ψ l).symm y l') := by rw [hΘcoe]
        have h1 : |iterDeriv (fun y => Θ y l') γ x| ≤ Classical.choose (hex γ hγk l') := by
          rw [hfun]
          exact (Classical.choose_spec (hex γ hγk l')).2 x hx'
        have h2 : Classical.choose (hex γ hγk l') ≤ Mf γ l' := by
          simp only [hMfdef]
          rw [dite_eq_left hγk]
        have h3 : Mf γ l' ≤ ∑ l'' : Fin n, Mf γ l'' :=
          Finset.single_le_sum (f := fun l'' : Fin n => Mf γ l'')
            (fun l'' _ => hMfnonneg γ hγk l'') (Finset.mem_univ l')
        have h4 : (∑ l'' : Fin n, Mf γ l'') ≤ M :=
          Finset.single_le_sum
            (f := fun γ' : MultiIndex n => ∑ l'' : Fin n, Mf γ' l'')
            (fun γ' hmem => Finset.sum_nonneg (fun l'' _ => hMfnonneg γ' (mem_listsUpTo.mp hmem) l''))
            (mem_listsUpTo.mpr hγk)
        exact h1.trans (h2.trans (h3.trans h4))
      -- 第 4 步：截断常数与固定反射系数
      have hdχ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv (D.χ i) γ) :=
        fun γ => contDiff_iterDeriv hχcd γ
      have hdχc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv (D.χ i) γ) :=
        fun γ => hasCompactSupport_iterDeriv hχc γ
      choose Mder hMder0 hMder using fun γ : MultiIndex n =>
        ext_exists_abs_bound_of_continuous (hdχ γ).continuous (hdχc γ)
      set Ctr : ℝ := ∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ)
        with hCtrdef
      have hCtr0 : 0 ≤ Ctr :=
        Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))
      have hComp0 : 0 ≤ extCompConstK n k M := by
        rw [extCompConstK]
        exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j))
      have hD0 : 0 ≤ Cdet ^ (1 / p.toReal) := Real.rpow_nonneg hCdet0 _
      set Cf : ℝ := 1 + ∑ j : Fin (K + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal)
        with hCfdef
      have hCf0 : 0 ≤ Cf := by
        rw [hCfdef]
        have hnn : (0 : ℝ) ≤ ∑ j : Fin (K + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal) :=
          Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))
        linarith
      obtain ⟨Cpf, hCpf0, hCpf⟩ :=
        ext_exists_comp_truncation_le_k (n := n) (p := p) hp1 hp
          (k := k) (hk1)
          (D.Ψ l) (D.Vsub l |> fun h => D.hVo l) (D.Vsub l)
          ((D.Ψcd l).of_le (by exact_mod_cast hk)) ((D.Ψscd l).of_le (by exact_mod_cast hk))
          (D.θcd i) (D.θc i) hθs
      -- 第 5 步：逐 `u` 的估计
      refine ⟨Cpf * (Cf * (Ctr * (extCompConstK n k M * Cdet ^ (1 / p.toReal)))),
        ?_, fun u hu => ?_⟩
      · exact mul_nonneg hCpf0 (mul_nonneg hCf0 (mul_nonneg hCtr0 (mul_nonneg hComp0 hD0)))
      · -- 复合估计（拉回）
        obtain ⟨hcomp, hcomple⟩ :=
          ext_exists_comp_loc_le_k (k := k) Θ hΘcd hΘsymmcd hCbd ENNReal.ofReal_ne_top
            hp1 hp D.Uopen hUb hC1 hu hΘtgtU hM0 hMb
        -- 截断（显式常数 `Ctr`）
        let Jt : ExtWkpJet p k Θ.source (fun x => D.χ i x * u (Θ x)) :=
          extTruncJetKcf hp1 (extWkpJetOf hcomp) hχcd hχc
        have htrunc : extMemWkpOnLoc p k Θ.source (fun x => D.χ i x * u (Θ x)) :=
          Jt.extMemWkpOnLoc
        have htrle : wkpENormLoc p k Θ.source (fun x => D.χ i x * u (Θ x)) htrunc
            ≤ ENNReal.ofReal Ctr * wkpENormLoc p k Θ.source (fun x => u (Θ x)) hcomp := by
          have h1 : wkpENormLoc p k Θ.source (fun x => D.χ i x * u (Θ x)) htrunc
              = wkpENormLocJet p k Θ.source Jt :=
            wkpENormLoc_eq_jet Θ.open_source hp1 htrunc Jt
          have h2 : wkpENormLoc p k Θ.source (fun x => u (Θ x)) hcomp
              = wkpENormLocJet p k Θ.source (extWkpJetOf hcomp) :=
            wkpENormLoc_eq_jet Θ.open_source hp1 hcomp (extWkpJetOf hcomp)
          obtain ⟨-, -, hle⟩ :=
            ext_exists_truncation_jet_le_kcf (p := p) hp1 Θ.open_source (extWkpJetOf hcomp)
              hχcd hχc hMder0 hMder
          rw [h1, h2]
          exact hle
        -- 把 `w = halfFun` 作为 `Θ.source = B` 上的局部载体
        set w : EuclideanSpace ℝ (Fin n) → ℝ := D.halfFun i l u with hwdef
        have hPsymmU : ∀ y ∈ B, (D.Ψ l).symm y ∈ D.U := by
          intro y hy
          have hyU0 : y ∈ Metric.thickening ε (tsupport (D.χ i)) := hy.1
          have hyH : y ∈ H0 := hy.2
          have hytgt : y ∈ (D.Ψ l).target := hU0tgt hyU0
          have hymem : y ∈ (D.Ψ l) '' (D.U ∩ D.V l) := by
            rw [D.flat l]
            exact ⟨hytgt, hyH⟩
          obtain ⟨x, hxUV, hxy⟩ := hymem
          rw [← hxy, (D.Ψ l).left_inv (D.Vsub l hxUV.2)]
          exact hxUV.1
        have hae : (fun x => D.χ i x * u (Θ x)) =ᵐ[volume.restrict Θ.source] w := by
          filter_upwards [ae_restrict_mem Θ.open_source.measurableSet] with y hy
          have hyB : y ∈ B := by rwa [hΘsrc] at hy
          have hyH : y ∈ H0 := hBH0 hyB
          have hyH' : 0 < y (lastCoord (n := n)) := by
            rw [hH0def] at hyH
            exact hyH
          show D.χ i y * u (Θ y) = w y
          rw [hwdef]
          simp only [ExtOpData.halfFun]
          rw [if_pos hyH', Set.indicator_of_mem (hPsymmU y hyB)]
          rfl
        have hwB : extMemWkpOnLoc p k Θ.source w :=
          extMemWkpOnLoc_congr Θ.open_source hp1 hae htrunc
        have hwsupH : Function.support w ⊆ H0 := by
          intro y hy
          rw [hwdef] at hy
          simp only [ExtOpData.halfFun, Function.mem_support, ne_eq] at hy
          by_cases hyh : 0 < y (lastCoord (n := n))
          · exact hyh
          · rw [if_neg hyh] at hy
            exact absurd rfl hy
        have hwsupχ : Function.support w ⊆ Function.support (D.χ i) := by
          intro y hy
          rw [hwdef] at hy
          simp only [ExtOpData.halfFun, Function.mem_support, ne_eq] at hy
          by_cases hyh : 0 < y (lastCoord (n := n))
          · rw [if_pos hyh] at hy
            intro h0
            rw [h0, zero_mul] at hy
            exact hy rfl
          · rw [if_neg hyh] at hy
            exact absurd rfl hy
        have hwtsup : tsupport w ⊆ tsupport (D.χ i) := closure_mono hwsupχ
        have hwc : HasCompactSupport w :=
          hχc.isCompact.of_isClosed_subset (isClosed_tsupport w) hwtsup
        have hwsub : tsupport w ∩ H0 ⊆ Θ.source := by
          intro y hy
          rw [hΘsrc]
          exact ⟨hχU0 (hwtsup hy.1), hy.2⟩
        obtain ⟨G, hGsup, hGle⟩ :=
          extMemWkpOnLoc.exists_halfSpace_jet (H := H0) (Ω := Θ.source) hp1 hH0open
            Θ.open_source hΩH hwB hwc hwsupH hwsub
        have hGLI : ∀ (is : MultiIndex n), is.length ≤ k → LocallyIntegrable (G.jet is) volume := by
          intro is his
          have hsuppH : Function.support (G.jet is) ⊆ H0 := (hGsup is).trans hΩH
          have hind : H0.indicator (G.jet is) = G.jet is := by
            funext x
            by_cases hx : x ∈ H0
            · rw [Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx]
              by_contra h
              exact hx (hsuppH (Function.mem_support.mpr (Ne.symm h)))
          have hvol : MemLp (G.jet is) p volume := by
            rw [← hind]
            exact (memLp_indicator_iff_restrict hH0open.measurableSet.nullMeasurableSet).mpr
              (G.memLp is his)
          exact hvol.locallyIntegrable hp1
        -- 反射（固定系数）
        obtain ⟨hR, hEq, hRle⟩ :=
          ext_reflect_halfspaceOn_loc_gen (p := p) (K := K) (k := k) hp1 hk
            (D.cmatch) (g := G.jet) hGLI
            (fun is his => G.memLp is his) (fun is i' his => G.step is i' his)
        -- 推回：反射后的函数写成 `reflect (G.jet [])`，最后再用 `G.nil` 换回 `halfFun`
        obtain ⟨hP, hPle⟩ := hCpf (reflectHalfSpace K D.c (G.jet [])) hR
        have hpiecEq : D.piece i u
            = fun x => D.θ i x * reflectHalfSpace K D.c (G.jet []) ((D.Ψ l) x) := by
          funext x
          simp only [ExtOpData.piece, hji, G.nil, hwdef]
        rw [hpiecEq]
        refine ⟨hP, ?_⟩
        · 
          -- 范数链条
          have hsum : (∑ is ∈ (listsUpTo (n := n) k).attach,
                eLpNorm (G.jet is.1) p (volume.restrict H0))
              = wkpENormLoc p k H0 w G.extMemWkpOnLoc := by
            rw [wkpENormLoc_eq_jet hH0open hp1 G.extMemWkpOnLoc G, wkpENormLocJet]
            exact Finset.sum_attach (s := listsUpTo (n := n) k)
              (f := fun is => eLpNorm (G.jet is) p (volume.restrict H0))
          have hweq : wkpENormLoc p k Θ.source w hwB
              = wkpENormLoc p k Θ.source (fun x => D.χ i x * u (Θ x)) htrunc :=
            ext_wkpENormLoc_congr_ae (Ω := Θ.source)
              (u := fun x => D.χ i x * u (Θ x)) (v := w) Θ.open_source hp1 hae htrunc hwB
          have hRbound : wkpENorm p k Set.univ (reflectHalfSpace K D.c (G.jet [])) hR
              ≤ ENNReal.ofReal Cf * wkpENormLoc p k Θ.source w hwB := by
            have hsplit : wkpENorm p k Set.univ (reflectHalfSpace K D.c (G.jet [])) hR
                ≤ ENNReal.ofReal Cf * (∑ is ∈ (listsUpTo (n := n) k).attach,
                    eLpNorm (G.jet is.1) p (volume.restrict H0)) := by
              have h := hRle
              rw [show (∑ j : Fin (K + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal)) = Cf - 1
                from by rw [hCfdef]; ring] at h
              rw [show (1 : ℝ) + (Cf - 1) = Cf from by ring] at h
              exact h
            calc wkpENorm p k Set.univ (reflectHalfSpace K D.c (G.jet [])) hR
                ≤ ENNReal.ofReal Cf * (∑ is ∈ (listsUpTo (n := n) k).attach,
                    eLpNorm (G.jet is.1) p (volume.restrict H0)) := hsplit
              _ = ENNReal.ofReal Cf * wkpENormLoc p k H0 w G.extMemWkpOnLoc := by
                  rw [hsum]
              _ ≤ ENNReal.ofReal Cf * wkpENormLoc p k Θ.source w hwB :=
                  mul_le_mul' le_rfl hGle
          have hpow : ENNReal.ofReal (Cdet ^ (1 / p.toReal))
              = ENNReal.ofReal Cdet ^ (1 / p.toReal) :=
            (ENNReal.ofReal_rpow_of_nonneg (x := Cdet) (p := 1 / p.toReal) hCdet0
              (by positivity : (0 : ℝ) ≤ 1 / p.toReal)).symm
          have hD : 0 ≤ extCompConstK n k M * Cdet ^ (1 / p.toReal) :=
            mul_nonneg hComp0 hD0
          calc wkpENorm p k Set.univ
                  (fun x => D.θ i x * reflectHalfSpace K D.c (G.jet []) ((D.Ψ l) x)) hP
              ≤ ENNReal.ofReal Cpf * wkpENorm p k Set.univ
                  (reflectHalfSpace K D.c (G.jet [])) hR := hPle
            _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf *
                  wkpENormLoc p k Θ.source w hwB) :=
                mul_le_mul' le_rfl hRbound
            _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf *
                  (ENNReal.ofReal Ctr * wkpENormLoc p k Θ.source
                    (fun x => u (Θ x)) hcomp)) := by
                rw [hweq]
                exact mul_le_mul' le_rfl (mul_le_mul' le_rfl htrle)
            _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf *
                  (ENNReal.ofReal Ctr * (ENNReal.ofReal (extCompConstK n k M) *
                    (ENNReal.ofReal Cdet ^ (1 / p.toReal) *
                      wkpENormLoc p k D.U u hu)))) :=
                mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hcomple))
            _ = ENNReal.ofReal (Cpf * (Cf * (Ctr * (extCompConstK n k M *
                    Cdet ^ (1 / p.toReal))))) * wkpENormLoc p k D.U u hu := by
                rw [← hpow]
                rw [← mul_assoc (ENNReal.ofReal (extCompConstK n k M))
                  (ENNReal.ofReal (Cdet ^ (1 / p.toReal))) (wkpENormLoc p k D.U u hu)]
                rw [← ENNReal.ofReal_mul hComp0]
                rw [ext_ofReal_mul_four hCpf0 hCf0 hCtr0 hD]

/-! ## 3. 算子层：射流阶 `k ≤ K+1` 的 `W^{k,2}` 定量界

`S04w.extOp_memWkpOn` 的平移（射流阶 `m+1 → k`），把逐片的定量估计按有限和拼起来。 -/

set_option maxHeartbeats 4000000 in
/-- **扩张算子的 `W^{k,p}` 有界性（射流阶 `k ≤ K+1`）**：
存在只依赖固定数据的常数 `C > 0`，使每个 `u ∈ W^{k,p}(U)` 的**固定公式** `E u`
属于 `W^{k,p}(ℝⁿ)` 且 `‖E u‖ ≤ C‖u‖`。 -/
theorem extOp_memWkpOn_gen [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {K k : ℕ} (hk : k ≤ K + 1) (hk1 : 1 ≤ k)
    (D : ExtOpData (n := n) K)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc p k D.U u),
      ∃ h : MemWkpOn p k Set.univ (D.op u),
        wkpENorm p k Set.univ (D.op u) h
          ≤ ENNReal.ofReal C * wkpENormLoc p k D.U u hu := by
  classical
  have hpiece : ∀ i : Fin D.N, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p k D.U u),
        ∃ h : MemWkpOn p k Set.univ (D.piece i u),
          wkpENorm p k Set.univ (D.piece i u) h
            ≤ ENNReal.ofReal C * wkpENormLoc p k D.U u hu :=
    fun i => extOp_piece_memWkp_le_gen (p := p) hp1 hp hk hk1 D i hUb hC1
  choose C hC0 hC using hpiece
  refine ⟨(∑ i : Fin D.N, C i) + 1, by
    have h1 : (0 : ℝ) ≤ ∑ i : Fin D.N, C i := Finset.sum_nonneg (fun i _ => hC0 i)
    linarith, fun u hu => ?_⟩
  choose hP hPle using fun i => hC i u hu
  have hsumMem : MemWkpOn p k Set.univ (fun x => ∑ i : Fin D.N, D.piece i u x) :=
    ext_memWkpOn_sum Finset.univ (fun i => D.piece i u) (fun i _ => hP i)
  refine ⟨hsumMem, ?_⟩
  refine (ext_wkpENorm_finset_sum_le_k (n := n) hp1 Finset.univ (g := hP) hsumMem).trans ?_
  have h2 : (∑ i : Fin D.N, wkpENorm p k Set.univ (D.piece i u) (hP i))
      ≤ ∑ i : Fin D.N, ENNReal.ofReal (C i) * wkpENormLoc p k D.U u hu :=
    Finset.sum_le_sum (fun i _ => hPle i)
  refine h2.trans ?_
  rw [← Finset.sum_mul]
  have hsumC : ENNReal.ofReal (∑ i : Fin D.N, C i)
      = ∑ i : Fin D.N, ENNReal.ofReal (C i) :=
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hC0 i)
  rw [← hsumC]
  refine mul_le_mul' ?_ le_rfl
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (0 : ℝ) ≤ ∑ i : Fin D.N, C i := Finset.sum_nonneg (fun i _ => hC0 i)
  linarith

/-! ## 4. V 侧：`D : ExtOpData (m+1)` 在射流阶 `m` 处的定量界

V 侧要的是 `D` 的阶 `m+1` 减一级（射流阶 `m`）。`m ≥ 1` 时由
`extOp_memWkpOn_gen`（`k = m ≤ (m+1)+1`）给出；`m = 0` 时射流阶是 `0`，
此时整条逐片组装退化为 `L²` 尺度估计，由 `S04w.extOp_eLpNorm_le` 给出。 -/

set_option maxHeartbeats 4000000 in
/-- **阶 `0` 的局部半范数就是 `L²(U)` 半范数**：`wkpENormLoc 2 0` 的求和只有一个
多指标 `[]`，其代表元就是 `u` 本身（射流的 `nil` 条件）。 -/
theorem wkpENormLoc_zero_eq [NeZero n] {K : ℕ} (D : ExtOpData (n := n) K)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc 2 0 D.U u) :
    wkpENormLoc 2 0 D.U u hu = eLpNorm u 2 (volume.restrict D.U) := by
  rw [wkpENormLoc_eq_jet D.Uopen (by norm_num : (1 : ℝ≥0∞) ≤ 2) hu (extWkpJetOf hu),
    wkpENormLocJet]
  have hcongr : ∀ is ∈ listsUpTo (n := n) 0,
      eLpNorm ((extWkpJetOf hu).jet is) 2 (volume.restrict D.U)
        = eLpNorm u 2 (volume.restrict D.U) := by
    intro l hl
    have hlen : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (mem_listsUpTo.mp hl))
    subst hlen
    rw [show (extWkpJetOf hu).jet [] = u from (extWkpJetOf hu).nil]
  rw [Finset.sum_congr rfl hcongr]
  have hcard : (listsUpTo (n := n) 0).card = 1 := by simp [listsUpTo, listsLen]
  rw [Finset.sum_const, hcard]
  simp

/-- **阶 `0` 的定量界**：`extOp_eLpNorm_le` 的半范数形式。 -/
theorem extOp_memWkpOn_zero [NeZero n] {K : ℕ} (D : ExtOpData (n := n) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc 2 0 D.U u),
      ∃ h : MemWkpOn 2 0 Set.univ (D.op u),
        wkpENorm 2 0 Set.univ (D.op u) h
          ≤ ENNReal.ofReal C * wkpENormLoc 2 0 D.U u hu := by
  obtain ⟨C, hC0, hC⟩ := extOp_eLpNorm_le (p := (2 : ℝ≥0∞)) D
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  refine ⟨C + 1, by linarith, fun u hu => ?_⟩
  -- `u ∈ L²(U)`（射流的 `[]` 阶）
  have huLp : MemLp u 2 (volume.restrict D.U) := by
    have h := (extWkpJetOf hu).memLp ([] : MultiIndex n) (Nat.zero_le 0)
    rwa [show (extWkpJetOf hu).jet [] = u from (extWkpJetOf hu).nil] at h
  -- `E u ∈ L²(ℝⁿ)`：`L²` 有界性 + 有限性
  have hopLp : MemLp (D.op u) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    lt_of_le_of_lt (hC u huLp) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top huLp)
  -- `E u ∈ W^{0,2}(ℝⁿ)`：只有 `[]` 阶
  have hopMem : MemWkpOn 2 0 Set.univ (D.op u) := by
    intro is his
    have his' : is = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp his)
    subst his'
    exact ⟨D.op u, rfl, by simpa using hopLp⟩
  refine ⟨hopMem, ?_⟩
  rw [wkpENorm_zero_eq, wkpENormLoc_zero_eq D hu]
  calc eLpNorm (D.op u) 2 (volume.restrict Set.univ)
      = eLpNorm (D.op u) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
        rw [Measure.restrict_univ]
    _ ≤ ENNReal.ofReal C * eLpNorm u 2 (volume.restrict D.U) := hC u huLp
    _ ≤ ENNReal.ofReal (C + 1) * eLpNorm u 2 (volume.restrict D.U) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

/-- **V 侧的定量界**：`D : ExtOpData (m+1)`、射流阶 `m`（含 `m = 0`）。 -/
theorem extOp_memWkpOn_V [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc 2 m D.U u),
      ∃ h : MemWkpOn 2 m Set.univ (D.op u),
        wkpENorm 2 m Set.univ (D.op u) h
          ≤ ENNReal.ofReal C * wkpENormLoc 2 m D.U u hu := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact extOp_memWkpOn_zero D
  · exact extOp_memWkpOn_gen (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
      (K := m + 1) (k := m) (by omega) hm D hUb hC1

/-- `E` 在阶 `m` 上的成员性（`hVext` 的逐时刻形式）。 -/
theorem extOp_memWkpOn_V_mem [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc 2 m D.U u) :
    MemWkpOn 2 m Set.univ (D.op u) :=
  ((extOp_memWkpOn_V D hUb hC1).choose_spec.2 u hu).choose

/-! ## 5. `hΦV` 的消去 -/

/-- **定理 4 的 `hΦV`**：`D : ExtOpData (m+1)`、射流阶 `q = m` 时无条件成立。 -/
theorem extJetL2Layer_V [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    (α : ↥(listsUpTo (n := n) m)) : ExtJetL2Layer (D := D) (q := m) α :=
  extJetL2Layer_of_bound (D := D) (q := m) α (extOp_memWkpOn_V D hUb hC1)

/-! ## 6. `theorem4_ii'` 的三条假设全部消去 -/

set_option maxHeartbeats 4000000 in
/-- **`hΦW`／`hΦV`／`hVext` 均已从 `theorem4_ii'` 的假设中消去**。

与 `S09aa.theorem4_ii'` 逐字相同，只删去这三条假设：

* `hΦW` 由 `extJetL2Layer_W`（`S09ac`，`q = m+2`）无条件给出；
* `hΦV` 由 `extJetL2Layer_V`（本文件，`q = m`）无条件给出；
* `hVext` 由 `extOp_memWkpOn_V_mem`（本文件，阶 `m`）无条件给出。

结论与 `theorem4_ii'` 逐字相同（量词、常数、右端表达式不变）。 -/
theorem theorem4_ii'_full [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))
    (hT : 0 < T)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U)
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (Ju : (t : ℝ) → ExtWkpJet (2 : ℝ≥0∞) (m + 1 + 1) D.U (u t))
    (Jv : (t : ℝ) → ExtWkpJet (2 : ℝ≥0∞) m D.U (v t))
    (hmeasJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Ju t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJu : ∀ β : ↥(listsUpTo (n := n) (m + 1 + 1)),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Ju t).jet β.1)))
    (hmeasJv : ∀ β : ↥(listsUpTo (n := n) m),
      AEStronglyMeasurable (fun t => h1ZeroLp D.U ((Jv t).jet β.1))
        (volume.restrict (Set.Ioo 0 T)))
    (hLpJv : ∀ β : ↥(listsUpTo (n := n) m),
      MemLpTime 2 T (fun t => h1ZeroLp D.U ((Jv t).jet β.1)))
    (hcont : ∀ γ, γ.length ≤ m + 1 →
      ContinuousOn (fun s => h1ZeroLpVol (extWcurve D u γ s)) (Set.Icc 0 T))
    (hdW : ∀ α, α.length ≤ m → ∀ s γ, γ.length ≤ 2 →
      HasWeakDerivMulti (extWcurve D u α s) γ (extWcurve D u (γ ++ α) s))
    (hderiv : ∀ α, α.length ≤ m → HasWeakDerivTime T
      (fun s => h1ZeroLpVol (extWcurve D u α s))
      (fun s => h1ZeroLpVol (extVcurve D v α s)))
    (hder0 : ∀ t ∈ Set.Icc 0 T,
      ∀ γ : ↥(listsUpTo (n := n) (m + 1)),
        HasWeakDerivMulti (extWcurve D u ([] : MultiIndex n) t) γ.1
          (extWcurve D u γ.1 t)) :
    ∀ t ∈ Set.Icc 0 T,
      (hmENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1)
        (extWcurve D u ([] : MultiIndex n) t)).toReal
        ≤ ((listsUpTo (n := n) (m + 1)).card : ℝ) *
          Real.sqrt (totalBound T m (extWcurve D u) (extVcurve D v)) :=
  theorem4_ii' (T := T) (m := m) (n := n) hT D hUb hC1 Ju Jv
    hmeasJu hLpJu hmeasJv hLpJv
    (fun γ => extJetL2Layer_W D hUb hC1 γ)
    (fun α => extJetL2Layer_V D hUb hC1 α)
    (fun t => extOp_memWkpOn_V_mem D hUb hC1 (Jv t).extMemWkpOnLoc)
    hcont hdW hderiv hder0

end ch05s09

end LeanProject.PDE
