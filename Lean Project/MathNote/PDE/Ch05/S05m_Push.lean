import MathNote.PDE.Ch05.S05k_CkChart
import MathNote.PDE.Ch05.S04s_Fin
import MathNote.PDE.Ch05.S03c_GlobalApprox
import MathNote.PDE.Ch05.S04v_Asm
import MathNote.PDE.Ch05.S02i_ProductLeibniz

/-!
# 第 5 章 §5.5 (iii)⊇：局部载体的推前

对应 LaTeX：`contents/Chapter-05/section-05.tex`，Step 5 第 401–406 行：

> 令 `v_i(y) := (ζ_i u)(Ψ_i(y))`，`y ∈ B_i⁺`，并零延拓到 `ℝⁿ₊`。
> 由 `proposition:ch05-复合Wkp`，`v_i ∈ W^{k,p}(B_i⁺)`。

## 本文件交付的内容

1. **§一 局部载体乘紧支撑光滑乘子**（`extMemWkpOnLoc_mul_cutoff'`）：
   `ζ ∈ C_c^∞`、`u ∈ W^{k,p}(U)`（局部载体）⟹ `ζu ∈ W^{k,p}(U)`，
   **不要求 `tsupport ζ ⊆ U`**。Step 5 的 `ζ_i u` 正需要这一条：`ζ_i` 的支集落在
   `W_i` 上（跨过 `∂U`），不能过 `S00_Carrier` 的桥。
2. **§二 推前**（`ExtCkChart.exists_comp_pushforward`）：
   `v_i = (ζ_i u)∘Ψ_i ∈ W^{k,p}(B_i⁺)`，带与 `u` 无关的半范数界。
   用的是 `S04s_Fin` 的**局部载体复合估计** `ext_exists_comp_loc_le_k`
   （`proposition:ch05-复合Wkp` 的 Step 5–6 在局部载体上的形式），
   取 `U` 为**原始区域**、`Θ = Ψ_i|_{B_i⁺}`（`Θ.target = U ∩ W_i ⊆ U`），
   于是不必证明 `U ∩ W_i` 的 `C¹` 边界性。
3. **§三 支集**：`tsupport v_i ⊆ Φ_i '' tsupport ζ_i ⊆ B(0,r_i)`，
   即 `v_i` 的支集紧含于开球、与球面片有正距离（Step 8「与球面片有正距离」）。

## 与后续步骤的关系

`T_k⁺ v_i = 0`（Step 5 第二段）、`v_i ∈ X_k`、Step 7 的高阶零迹、Step 8 的
拼接与单位分解求和由 `S05n_Step8.lean`–`S05r_End.lean` 完成；本文件只补「局部载体的推前」这一卡点
及其支集信息。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 3200000
set_option linter.unusedVariables false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、局部载体乘紧支撑光滑乘子（无支集条件） -/

/-- **局部载体乘任意紧支撑光滑乘子**：`u ∈ W^{k,p}(U)`（局部载体）、
`ζ ∈ C_c^∞(ℝⁿ)` ⟹ `ζu ∈ W^{k,p}(U)`。

与 `S03c` 的 `extMemWkpOnLoc_mul_cutoff` 的差别：那里要求 `tsupport ζ ⊆ U`
（因为结论是**全空间**弱导数）；这里是局部载体，故无此要求。 -/
theorem extMemWkpOnLoc_mul_cutoff' {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp1 : 1 ≤ p) (hu : extMemWkpOnLoc p k U u)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) :
    extMemWkpOnLoc p k U (fun x => ζ x * u x) := by
  intro is his
  refine ⟨leib ζ (extWkpJetOf hu).jet is, ?_, ?_⟩
  · exact extHasWeakDerivMultiOn_leib_of_hasCompactSupport (U := U) hζ hζc hp1
      (fun t => extWkpJetOf_memLp hu t)
      (fun t i hle => (extWkpJetOf hu).step t i hle) (extWkpJetOf hu).nil is his
  · exact memLp_leib_of_hasCompactSupport (U := U) hζ hζc
      (fun t => extWkpJetOf_memLp hu t) is

/-- **全空间载体乘任意紧支撑光滑乘子**：u ∈ W^{k,p}(U)（MemWkpOn 载体：u 在**全空间**
有弱导数）、ζ ∈ C_c^∞(ℝⁿ) ⟹ ζu ∈ W^{k,p}(U)。

同样**不要求 	support ζ ⊆ U**：Leibniz 公式在全空间成立（u 的射流是全空间的弱导数链），
L^p 部分只需在 U 上估计（memLp_leib_of_hasCompactSupport）。
S05b 的 memWkpOn_truncation_general 是 	support ζ ⊆ U 的定量版本，此处不需要支集条件。 -/
theorem MemWkpOn.mul_cutoff [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p k U u)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) :
    MemWkpOn p k U (fun x => ζ x * u x) := by
  intro is his
  refine ⟨leib ζ (cbJet hu) is, ?_, ?_⟩
  · exact hasWeakDerivMulti_leib (k := k) hζ hζc (cbJet_locallyIntegrable hu hk)
      (cbJet_step hu) (cbJet_nil hu) is his
  · exact memLp_leib_of_hasCompactSupport (U := U) hζ hζc (fun t => by
      by_cases ht : t.length ≤ k
      · exact cbJet_memLp hu ht
      · rw [cbJet, dite_eq_right ht]
        exact MemLp.zero) is

/-! ## 二、拉平卡上的推前 -/

namespace ExtCkChart

variable {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}

/-- 拉平卡目标侧的**开半空间片** `B_i⁺ := B(0,r_i) ∩ {0 < y_t}`
（笔记 Step 5 第 373 行）。 -/
noncomputable def ballPlus [NeZero n] (C : ExtCkChart (n := n) k U x) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball 0 C.r ∩ {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))}

/-- `B_i⁺` 就是 `Φ_i '' (U ∩ W_i)`（`image_inter` 的改写）。 -/
theorem image_inter_ballPlus [NeZero n] (C : ExtCkChart (n := n) k U x) :
    C.toFun '' (U ∩ C.W) = C.ballPlus := C.image_inter

theorem open_ballPlus [NeZero n] (C : ExtCkChart (n := n) k U x) : IsOpen C.ballPlus :=
  Metric.isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))

/-- **推前用的开卡**：`Θ := Ψ_i|_{B_i⁺} : B_i⁺ → U ∩ W_i`。

与 `C.toOpenPartialHomeomorph.symm`（源是整个球 `B(0,r_i)`）相比，源被缩到
开半空间片 `B_i⁺`，于是 `Θ.target = U ∩ W_i ⊆ U`，可直接喂给局部载体复合估计
`ext_exists_comp_loc_le_k`（它要求 `Θ.target ⊆ U`，`U` 是 `u` 的定义域）。 -/
noncomputable def pushHomeomorph [NeZero n] (C : ExtCkChart (n := n) k U x)
    (hUo : IsOpen U) : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) where
  toFun := C.invFun
  invFun := C.toFun
  source := C.ballPlus
  target := U ∩ C.W
  map_source' := by
    intro y hy
    have hy' : y ∈ C.toFun '' (U ∩ C.W) := by
      rw [C.image_inter]
      exact hy
    obtain ⟨z, hz, hzy⟩ := hy'
    have hzy' : C.invFun y = z := by rw [← hzy, C.left_inv z]
    rw [hzy']
    exact hz
  map_target' := by
    intro y hy
    have hy' : C.toFun y ∈ C.toFun '' (U ∩ C.W) := ⟨y, hy, rfl⟩
    rw [C.image_inter] at hy'
    exact hy'
  left_inv' := by
    intro y _
    exact C.right_inv y
  right_inv' := by
    intro y _
    exact C.left_inv y
  open_source := C.open_ballPlus
  open_target := hUo.inter C.W_open
  continuousOn_toFun := C.contDiff_invFun.continuous.continuousOn
  continuousOn_invFun := C.contDiff_toFun.continuous.continuousOn

@[simp]
theorem pushHomeomorph_apply [NeZero n] (C : ExtCkChart (n := n) k U x) (hUo : IsOpen U)
    (y : EuclideanSpace ℝ (Fin n)) :
    (C.pushHomeomorph hUo : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y
      = C.invFun y := rfl

@[simp]
theorem pushHomeomorph_symm_apply [NeZero n] (C : ExtCkChart (n := n) k U x)
    (hUo : IsOpen U) (y : EuclideanSpace ℝ (Fin n)) :
    (C.pushHomeomorph hUo).symm y = C.toFun y := rfl

@[simp]
theorem pushHomeomorph_source [NeZero n] (C : ExtCkChart (n := n) k U x) (hUo : IsOpen U) :
    (C.pushHomeomorph hUo).source = C.ballPlus := rfl

@[simp]
theorem pushHomeomorph_target [NeZero n] (C : ExtCkChart (n := n) k U x) (hUo : IsOpen U) :
    (C.pushHomeomorph hUo).target = U ∩ C.W := rfl

/-- **局部载体的推前**（Step 5 第 406 行）：`u ∈ W^{k,p}(U)`、`ζ ∈ C_c^∞(ℝⁿ)`
⟹ `(ζu)∘Ψ_i ∈ W^{k,p}(B_i⁺)`，且

`‖(ζu)∘Ψ_i‖_{W^{k,p}(B_i⁺)} ≤ (#项数)·(1+M+⋯+M^k)·‖ζu‖_{W^{k,p}(U)}`，

其中 `M` 只依赖拉平卡（`Ψ_i` 在 `B(0,r_i)` 上的各阶导数界），与 `u` 无关。

证明：对 `Θ = Ψ_i|_{B_i⁺}` 用 `ext_exists_comp_loc_le_k`——它的假设是
`u ∈ W^{k,p}(U)`（局部载体）、`Θ.target ⊆ U`、`U` 开且有界、`∂U` 为 `C¹`、
`|det DΘ.symm| ≤ 1`、`Θ` 各阶导数有界。这里 `Θ.target = U ∩ W_i ⊆ U`，
`Θ.symm = Φ_i` 的行列式绝对值为 `1`（`det_toFun`），导数界由
`Ψ_i` 整体 `C^k` 与 `closedBall 0 r_i` 的紧性给出。 -/
theorem exists_comp_pushforward [NeZero n] (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) (C : ExtCkChart (n := n) k U x)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}
      (hu : extMemWkpOnLoc p k U u)
      {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
      (hζc : HasCompactSupport ζ),
      ∃ (hζu : extMemWkpOnLoc p k U (fun x => ζ x * u x)),
        ∃ hcomp : extMemWkpOnLoc p k C.ballPlus
            (fun y => ζ (C.invFun y) * u (C.invFun y)),
          wkpENormLoc p k C.ballPlus (fun y => ζ (C.invFun y) * u (C.invFun y)) hcomp
            ≤ ENNReal.ofReal (extCompConstK n k M)
                * wkpENormLoc p k U (fun x => ζ x * u x) hζu := by
  classical
  obtain ⟨M, hM0, hM⟩ :=
    exists_deriv_bound_on_compact (n := n) C.contDiff_invFun
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) C.r)
      ⟨0, Metric.mem_closedBall_self (le_of_lt C.r_pos)⟩
  refine ⟨M, hM0, ?_⟩
  intro u hu ζ hζ hζc
  have hζu : extMemWkpOnLoc p k U (fun x => ζ x * u x) :=
    extMemWkpOnLoc_mul_cutoff' hp1 hu hζ hζc
  refine ⟨hζu, ?_⟩
  set Θ := C.pushHomeomorph hUo with hΘdef
  have hΘcd : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source := by
    rw [show Θ.source = C.ballPlus from rfl]
    exact C.contDiff_invFun.contDiffOn
  have hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target := by
    rw [show Θ.target = U ∩ C.W from rfl]
    exact (C.contDiff_toFun.of_le (by exact_mod_cast hk)).contDiffOn
  have hCdet : ∀ y ∈ Θ.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det| ≤ (1 : ℝ≥0∞) := by
    intro y _
    have h : |(fderiv ℝ (⇑Θ.symm) y).det| = 1 := C.det_toFun y
    rw [h]
    simp
  have hTU : Θ.target ⊆ U := by
    rw [show Θ.target = U ∩ C.W from rfl]
    exact Set.inter_subset_left
  have hMbound : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (y : EuclideanSpace ℝ (Fin n)), y ∈ Θ.source →
        |iterDeriv (fun z => Θ z l) γ y| ≤ M := by
    intro γ hγ1 hγ2 l y hy
    rw [show Θ.source = C.ballPlus from rfl] at hy
    exact hM γ hγ1 hγ2 l y (Metric.ball_subset_closedBall hy.1)
  obtain ⟨hcomp, hle⟩ :=
    ext_exists_comp_loc_le_k Θ hΘcd hΘsymm hCdet (by simp) hp1 hp
      hUo hUb hC1 hζu hTU hM0 hMbound
  refine ⟨hcomp, ?_⟩
  refine hle.trans (le_of_eq ?_)
  rw [ENNReal.one_rpow, one_mul]

/-! ## 三、推前的支集：`v_i` 紧含于开球（Step 8 的「与球面片有正距离」） -/

/-- `v_i = (ζu)∘Ψ_i` 在 `Φ_i '' tsupport ζ` 之外为零。 -/
theorem pushforward_eq_zero_of_notMem [NeZero n] (C : ExtCkChart (n := n) k U x)
    {u ζ : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∉ C.toFun '' tsupport ζ) :
    ζ (C.invFun y) * u (C.invFun y) = 0 := by
  have hny : C.invFun y ∉ tsupport ζ :=
    fun hc => hy ⟨C.invFun y, hc, C.right_inv y⟩
  rw [image_eq_zero_of_notMem_tsupport hny, zero_mul]

/-- **推前的支集**：`tsupport ((ζu)∘Ψ_i) ⊆ Φ_i '' tsupport ζ`。 -/
theorem tsupport_pushforward_subset [NeZero n] (C : ExtCkChart (n := n) k U x)
    {u ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζc : HasCompactSupport ζ) :
    tsupport (fun y => ζ (C.invFun y) * u (C.invFun y)) ⊆ C.toFun '' tsupport ζ := by
  refine closure_minimal ?_ ?_
  · intro y hy
    by_contra hcon
    exact hy (C.pushforward_eq_zero_of_notMem hcon)
  · exact (hζc.isCompact.image C.contDiff_toFun.continuous).isClosed

/-- 推前的支集含于开球（`tsupport ζ ⊆ W_i` 时）：这正是笔记 Step 8
「`spt v_i` 与球面片 `∂B(0,r_i) ∩ {y_t > 0}` 有正距离」的来源。 -/
theorem tsupport_pushforward_subset_ball [NeZero n] (C : ExtCkChart (n := n) k U x)
    {u ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ C.W) :
    tsupport (fun y => ζ (C.invFun y) * u (C.invFun y)) ⊆ Metric.ball 0 C.r := by
  refine (C.tsupport_pushforward_subset (u := u) hζc).trans ?_
  calc C.toFun '' tsupport ζ ⊆ C.toFun '' C.W := Set.image_mono hζs
    _ = Metric.ball 0 C.r := C.image_ball

/-- 推前具紧支撑。 -/
theorem hasCompactSupport_pushforward [NeZero n] (C : ExtCkChart (n := n) k U x)
    {u ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζc : HasCompactSupport ζ) :
    HasCompactSupport (fun y => ζ (C.invFun y) * u (C.invFun y)) :=
  (hζc.isCompact.image C.contDiff_toFun.continuous).of_isClosed_subset
    (isClosed_tsupport _) (C.tsupport_pushforward_subset (u := u) hζc)

/-! ## 四、推前的全空间代表元与 X_k 归属（Step 5 第 406、481–485 行）

Step 5 需要 _i ∈ X_k（eq:ch05-证明-vi在Xk），其中

X_k := \overline{C^k_c(\overline{ℝⁿ₊})}^{W^{k,p}(ℝⁿ₊)}。

本节的载体把它读成「**全局** W^{k,p} 函数 + C_c^∞(ℝⁿ) 逼近序列」（MemXm）。
为此要把 _i 换成它在全空间的一个 W^{k,p} 代表元 V_i：

* V_i := (ζ_i·ũ)∘Ψ_i，其中 ũ 是 u 到全空间的定量延拓
  （extension_exists_norm_gen，需要 ∂U 为 C^k，正是笔记的假设）；
* V_i 紧支撑（支集只依赖 ζ_i）、且 V_i = v_i 于 B_i⁺（那里 ũ = u）。 -/

/-- **全空间代表元**：u ∈ W^{k,p}(U)、ζ ∈ C_c^∞ 且 	support ζ ⊆ W_i 时，存在
V_i ∈ W^{k,p}(ℝⁿ)（全空间载体）、紧支撑、V_i = (ζu)∘Ψ_i 于 B_i⁺。

证明：extension_exists_norm_gen 给出 ũ（ũ = u 于 U、ũ ∈ W^{k,p}(ℝⁿ)）；
ζũ 紧支撑、extMemWkpOnLoc → MemWkpOn（载体桥）；S05k 的
exists_comp_memWkp_symm 把 ζũ 拉成球上的局部载体，再用载体桥升回全空间。 -/
theorem exists_global_pushforward [NeZero n] (hk : 1 ≤ k)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hCk : IsCkBoundary U k) (C : ExtCkChart (n := n) k U x)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ C.W) :
    ∃ (V : EuclideanSpace ℝ (Fin n) → ℝ) (hV : MemWkpOn p k Set.univ V),
      HasCompactSupport V ∧
        (∀ y ∈ C.ballPlus, V y = ζ (C.invFun y) * u (C.invFun y)) ∧
        MemXm p k (lastCoord (n := n)) V := by
  classical
  -- ── 定量延拓 ũ（ũ = u 于 U，全空间载体）──
  have huloc : extMemWkpOnLoc p k U u := extMemWkpOnLoc.of_memWkpOn hu
  obtain ⟨_, _, hext⟩ := extension_exists_norm_gen (n := n) hUo hUb hk hCk hp1 hp
  obtain ⟨ũ, hũ, hũeq, -⟩ := hext u huloc
  -- ── ζũ 紧支撑，升为全空间 MemWkpOn ──
  have hζũ : extMemWkpOnLoc p k Set.univ (fun x => ζ x * ũ x) :=
    extMemWkpOnLoc_mul_cutoff' hp1 hũ hζ hζc
  have hcζũ : HasCompactSupport (fun x => ζ x * ũ x) := hζc.mul_right
  obtain ⟨_, _, hglob, -⟩ :=
    hζũ.exists_memWkpOn_norm_of_hasCompactSupport isOpen_univ hp1 hcζũ (Set.subset_univ _)
  have hglobW : MemWkpOn p k C.W (fun x => ζ x * ũ x) :=
    hglob.mono_set (Set.subset_univ C.W)
  -- ── 沿卡推前到球上 ──
  obtain ⟨_, _, hcomp⟩ := C.exists_comp_memWkp_symm (n := n) hk hp1 hp
  obtain ⟨hball, -⟩ := hcomp (fun x => ζ x * ũ x) hglobW
  -- ── 支集：只在 Φ '' tsupport ζ ⊆ ball 0 r 内非零 ──
  set V : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y => ζ (C.invFun y) * ũ (C.invFun y) with hVdef
  have hVc : HasCompactSupport V := C.hasCompactSupport_pushforward (u := ũ) hζc
  have hVs : tsupport V ⊆ Metric.ball 0 C.r :=
    C.tsupport_pushforward_subset_ball (u := ũ) hζc hζs
  -- ── 升回全空间 ──
  obtain ⟨_, _, hVglob, -⟩ :=
    hball.exists_memWkpOn_norm_of_hasCompactSupport Metric.isOpen_ball hp1 hVc hVs
  -- ── V = v_i 于 B_i⁺ ──
  have hVeq : ∀ y ∈ C.ballPlus, V y = ζ (C.invFun y) * u (C.invFun y) := by
    intro y hy
    have hy' : y ∈ C.toFun '' (U ∩ C.W) := by rw [C.image_inter]; exact hy
    obtain ⟨z, hz, hzy⟩ := hy'
    have hzy' : C.invFun y = z := by rw [← hzy, C.left_inv z]
    simp only [hVdef, hzy']
    rw [hũeq hz.1]
  -- ── V ∈ X_k：全空间 C_c^∞(ℝⁿ) 逼近 ──
  have hVH : MemWkpOn p k (traceHalfSpaceAt (lastCoord (n := n))) V :=
    hVglob.mono_set (Set.subset_univ _)
  have hVli : LocallyIntegrable V volume := by
    obtain ⟨g0, hg0, h0⟩ := hVglob [] (Nat.zero_le k)
    rw [show g0 = V from hg0, Measure.restrict_univ] at h0
    exact h0.locallyIntegrable hp1
  have hVmem : ∀ (α : MultiIndex n), α.length ≤ k → ∀ g,
      HasWeakDerivMulti V α g → MemLp g p volume := by
    intro α hα g hg
    obtain ⟨g', hg', hmem⟩ := hVglob α hα
    rw [Measure.restrict_univ] at hmem
    exact MemLp.ae_eq (HasWeakDerivMulti.ae_eq hg' hg) hmem
  obtain ⟨φ, hφtest, -, hφconv⟩ :=
    exists_testFunction_approx_of_hasCompactSupport_subset (p := p) hp1 hp (k := k)
      (Ω := Set.univ) (W := Set.univ) isOpen_univ isOpen_univ hVc (Set.subset_univ _)
      (Set.subset_univ _) hVli hVglob hVmem
  have hadm : XmAdmissible p k (lastCoord (n := n)) V φ := by
    refine ⟨fun j => ⟨(hφtest j).1, (hφtest j).2.1⟩, ?_⟩
    intro is his
    obtain ⟨g, hg, htend⟩ := hφconv is his
    refine ⟨g, hg, ?_⟩
    have htend' : Tendsto (fun m => eLpNorm (fun x => iterDeriv (φ m) is x - g x) p
        (volume.restrict Set.univ)) atTop (nhds 0) := htend
    rw [Measure.restrict_univ] at htend'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend'
      (fun m => bot_le)
      (fun m => eLpNorm_mono_measure _ Measure.restrict_le_self)
  exact ⟨V, hVglob, hVc, hVeq, hVH, ⟨φ, hadm⟩⟩

end ExtCkChart

end LeanProject.PDE
