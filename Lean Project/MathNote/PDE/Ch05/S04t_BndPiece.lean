import MathNote.PDE.Ch05.S04s_Fin
import MathNote.PDE.Ch05.S04j_ExtBnd
import MathNote.PDE.Ch05.S04_Extension

/-!
# 第 5 章 §4 边界片：平移砖与半空间反射（`S04t`）

对应 LaTeX：`contents/Chapter-05/section-04.tex`，`theorem:ch05-扩张定理`
（L2508–2918）的 `\textbf{Step 2}`。

## 本文件补的内容

* **§1 平移砖**：若 `w` 是开半空间内某个开集 `Ω` 上的 `W^{k,p}` 局部载体、紧支撑、
  且 `tsupport w ⊆ Ω`，则 `w` 的零延拓属于 `W^{k,p}(H)`（`Ω ⊆ H`、`H` 开），
  且半范数被 `‖w‖_{W^{k,p}(Ω)}` 控制。`tsupport w ⊆ Ω` 蕴含
  `dist(tsupport w, ∂H) > 0`（紧支撑时），即「支撑离界面有正距离」。
* **§2 边界片**：把 §1 的零延拓、载体桥、`S04j` 的高阶反射接起来，
  得到边界片的定量估计：`R ∈ W^{k,p}(ℝⁿ)`、`R = w` 于**整个**开半空间
  `{0 < y_t}`（不只是紧子集），且 `‖R‖ ≤ C‖w‖_{W^{k,p}(Ω)}`。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 带范数跟踪的载体桥 | `extMemWkpOnLoc.exists_memWkpOn_norm_of_hasCompactSupport` |
| **平移砖（一般开集 `Ω ⊆ H`）** | `extMemWkpOnLoc.exists_zeroExtend_halfSpace` |
| 平移砖（开半空间 `{0 < y_t}` 版） | `extMemWkpOnLoc.exists_zeroExtend_upperHalfSpace` |
| 平移砖（显式距离 `δ` 版） | `extMemWkpOnLoc.exists_zeroExtend_of_lastCoord_ge` |
| **边界片（全半空间相等，定量）** | `ext_exists_reflect_local_piece_k_univ` |

## 与「先平移 `δ` 再反射」路线的关系

把 `w` 沿法向平移 `δ` 后其支撑落在 `{δ ≤ y_t}` 内，但这会把 `w` 在界面另一侧
（`u∘Ψ^{-1}` 未定义处）的取值带进 `{0 < y_t < δ}`；平移后的函数在 `{y_t = δ}`
有跳跃，不是 `W^{k,p}` 局部载体，故该路线在 `y_t = δ` 处断掉。
本文件的边界片因此不使用平移，而是直接把 §1 的零延拓作用在
**支撑已经落在 `Ω` 内**的载体上；这与 `S04j` 的局部反射相容，且把相等范围从
紧集 `K ⊂⊂ Ω` 加强为整个开半空间。

## 状态

* **§1 已交付**：平移砖（含范数跟踪的载体桥作为副产品）。
* **§2 已交付**：边界片的定量形式（`R = w` 于整个开半空间）。
* **未交付**：支撑**触及**界面 `{y_t = 0}` 的边界片（`tsupport w ⊄ Ω`）。
  这时 `w` 的零延拓在界面有跳跃，§1 的零延拓不适用；需要把反射公式本身
  （Evans 的系数匹配 + 界面边界项相消）直接在局部载体上验证，约 400–600 行。
  该缺口与 §3 的组装主定理直接相关（见文末 §3）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 平移砖：支撑离开界面的局部载体，零延拓仍是局部载体 -/

/-- **带范数跟踪的载体桥**：`u` 紧支撑于开集 `Ω`（`tsupport u ⊆ Ω`）、
`u ∈ W^{k,p}(Ω)`（笔记载体）⟹ 存在全空间载体 `MemWkpOn p k ℝⁿ u`，且
`‖u‖_{W^{k,p}(ℝⁿ)} ≤ C·‖u‖_{W^{k,p}(Ω)}`，其中
`C = ∑_{|α|≤k} ∑_{σ} Mder(α∖σ)` 只依赖 `n, k` 与截断函数的导数界。

证明：取 `ζ ∈ C_c^∞(Ω)`、`ζ ≡ 1` 于 `tsupport u` 的邻域；用 `S04i` 的截断射流
`extTruncJetKcf`（乘子不要求支撑含于 `Ω`）给出 `ζ·u` 在 `Ω` 上的射流，其各阶支撑
含于 `tsupport ζ ⊆ Ω`；再用 `ext_exists_memWkpOn_univ_norm_of_jet_k` 升到全空间，
半范数用**同一个射流**计算；最后 `ζ·u = u`（在 `tsupport u` 上 `ζ = 1`，
在 `tsupport u` 外 `u = 0`）。 -/
theorem extMemWkpOnLoc.exists_memWkpOn_norm_of_hasCompactSupport {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : extMemWkpOnLoc p k Ω u)
    (hc : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ hg : MemWkpOn p k Set.univ u,
      wkpENorm p k Set.univ u hg ≤ ENNReal.ofReal C * wkpENormLoc p k Ω u h := by
  classical
  -- ── 第 1 步：半空间内部的截断 `ζ`（`ζ ≡ 1` 于 `tsupport u` 的邻域）
  obtain ⟨V, hVo, hKV, hVc, ζ, hζcd, hζc, hζs, hζ0, hζle, hζV⟩ :=
    exists_smoothPartitionOfUnity_compact hΩ hc.isCompact hsub
  -- ── 第 2 步：`ζ` 各阶导数的界
  have hdζ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv ζ γ) :=
    fun γ => contDiff_iterDeriv hζcd γ
  have hdζc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv ζ γ) :=
    fun γ => hasCompactSupport_iterDeriv hζc γ
  choose Mder hMder0 hMder using fun γ : MultiIndex n =>
    ext_exists_abs_bound_of_continuous (hdζ γ).continuous (hdζc γ)
  -- ── 第 3 步：`ζ·u` 的射流（乘子支撑不要求在 `Ω` 内），各阶支撑含于 `tsupport ζ`
  set J : ExtWkpJet p k Ω u := extWkpJetOf h with hJdef
  set Jt : ExtWkpJet p k Ω (fun x => ζ x * u x) := extTruncJetKcf hp1 J hζcd hζc with hJtdef
  obtain ⟨hJsupp, hJc, hJle⟩ :=
    ext_exists_truncation_jet_le_kcf (Ω := Ω) hp1 hΩ J hζcd hζc hMder0 hMder
  -- ── 第 4 步：过载体桥（射流版），半范数用同一个射流
  have hφc : HasCompactSupport (fun x => ζ x * u x) := hζc.mul_right
  have hφs : tsupport (fun x => ζ x * u x) ⊆ Ω :=
    (ext_tsupport_mul_subset_left (A := u) (ψ := ζ)).trans hζs
  obtain ⟨hglob, hglobeq⟩ :=
    ext_exists_memWkpOn_univ_norm_of_jet_k hp1 hΩ hφc hφs Jt
      (fun is his => (hJsupp is his).trans hζs) hJc
  -- ── 第 5 步：`ζ·u = u`
  have hζu : (fun x => ζ x * u x) = u := by
    funext x
    by_cases hx : x ∈ tsupport u
    · rw [hζV x (hKV hx), one_mul]
    · have hx0 : u x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hx0, mul_zero]
  have hkey : wkpENorm p k Set.univ (fun x => ζ x * u x) hglob
      ≤ ENNReal.ofReal (∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ))
          * wkpENormLoc p k Ω u h := by
    rw [hglobeq]
    exact hJle
  refine ⟨(∑ α ∈ listsUpTo (n := n) k, ∑ σ : Mask α, Mder (subIdx α σ)), ?_, ?_⟩
  · exact Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))
  · exact ⟨by simpa [hζu] using hglob, by simpa [hζu] using hkey⟩

/-- **平移砖**：`H` 开、`Ω ⊆ H` 开、`w ∈ W^{k,p}(Ω)`（笔记载体）、紧支撑、
`tsupport w ⊆ Ω`。则 `w` 的零延拓属于 `W^{k,p}(H)`（笔记载体），且
`‖w‖_{W^{k,p}(H)} ≤ C·‖w‖_{W^{k,p}(Ω)}`。

「零延拓」指在 `Ω` 外取零：由 `tsupport w ⊆ Ω`，`w` 本身在 `Ω` 外恒为零，
故零延拓与 `w` 作为函数相等。 -/
theorem extMemWkpOnLoc.exists_zeroExtend_halfSpace {p : ℝ≥0∞} {k : ℕ}
    {H Ω : Set (EuclideanSpace ℝ (Fin n))} (hH : IsOpen H) (hΩ : IsOpen Ω)
    (_hΩH : Ω ⊆ H) (hp1 : 1 ≤ p) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : extMemWkpOnLoc p k Ω w) (hc : HasCompactSupport w) (hsub : tsupport w ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ hHw : extMemWkpOnLoc p k H w,
      wkpENormLoc p k H w hHw ≤ ENNReal.ofReal C * wkpENormLoc p k Ω w hw := by
  obtain ⟨C, hC0, hg, hgle⟩ := hw.exists_memWkpOn_norm_of_hasCompactSupport hΩ hp1 hc hsub
  have hHmem : MemWkpOn p k H w := hg.mono_set (Set.subset_univ H)
  refine ⟨C, hC0, extMemWkpOnLoc.of_memWkpOn hHmem, ?_⟩
  rw [ext_wkpENormLoc_eq_wkpENorm hp1 hH _ hHmem]
  exact (ext_wkpENorm_mono_set (Set.subset_univ H) hg hHmem).trans hgle

/-- **平移砖（开半空间 `{0 < y_t}` 版）**：界面是 `{y_t = 0}`，
`Ω ⊆ {0 < y_t}` 开、`w` 是 `Ω` 上的局部载体、紧支撑、`tsupport w ⊆ Ω`。
则 `w` 的零延拓属于 `W^{k,p}({0 < y_t})`，半范数被控制。 -/
theorem extMemWkpOnLoc.exists_zeroExtend_upperHalfSpace [NeZero n] {p : ℝ≥0∞} {k : ℕ}
    (hp1 : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hΩH : Ω ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))})
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : extMemWkpOnLoc p k Ω w)
    (hc : HasCompactSupport w) (hsub : tsupport w ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ hHw : extMemWkpOnLoc p k
        {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} w,
      wkpENormLoc p k {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} w hHw
        ≤ ENNReal.ofReal C * wkpENormLoc p k Ω w hw :=
  hw.exists_zeroExtend_halfSpace
    (isOpen_lt continuous_const (by fun_prop)) hΩ hΩH hp1 hc hsub

/-- **平移砖（显式距离版）**：`tsupport w ⊆ {δ ≤ y_t}`（支撑离界面至少 `δ`）时，
零延拓属于 `W^{k,p}({0 < y_t})`。

`δ` 只出现在假设中（距离的正性由它给出），结论的常数与 `δ` 无关。 -/
theorem extMemWkpOnLoc.exists_zeroExtend_of_lastCoord_ge [NeZero n] {p : ℝ≥0∞} {k : ℕ}
    (hp1 : 1 ≤ p) {δ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hΩH : Ω ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))})
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : extMemWkpOnLoc p k Ω w)
    (hc : HasCompactSupport w) (hsub : tsupport w ⊆ Ω)
    (_hdist : ∀ x ∈ tsupport w, δ ≤ x (lastCoord (n := n))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ hHw : extMemWkpOnLoc p k
        {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} w,
      wkpENormLoc p k {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} w hHw
        ≤ ENNReal.ofReal C * wkpENormLoc p k Ω w hw :=
  hw.exists_zeroExtend_upperHalfSpace hp1 hΩ hΩH hc hsub

/-! ## 2. 边界片：零延拓 + 载体桥 + 高阶反射 -/

set_option maxHeartbeats 2000000 in
/-- **边界片（全半空间相等，定量）**：`1 ≤ k`、`Ω ⊆ {0 < y_t}` 开、
`w ∈ W^{k,p}(Ω)`（笔记载体）、紧支撑、`tsupport w ⊆ Ω`。则存在反射系数 `c` 与
`R = reflectHalfSpace (k-1) c w ∈ W^{k,p}(ℝⁿ)`（全空间载体），使

* `R = w` 于**整个**开半空间 `{0 < y_t}`（`S04j` 的局部反射只给紧集上的相等）；
* `‖R‖_{W^{k,p}(ℝⁿ)} ≤ C·‖w‖_{W^{k,p}(Ω)}`，`C` 只依赖 `k, p` 与反射系数。

证明（对应 `\textbf{Step 2}`，`eq:ch05-统一-反射`、`eq:ch05-统一-反射估计`）：

1. §1 的平移砖把 `w` 搬到开半空间 `H⁰ = {0 < y_t}` 上（局部载体，范数被控）；
2. 载体桥把 `w` 升到 `W^{k,p}(ℝⁿ)` 全空间载体（`tsupport w ⊆ H⁰`、紧支撑）；
3. `S04_Extension` 的高阶反射 `ext_exists_reflectHalfSpace_memWkp_norm`
   给出 `R ∈ W^{k,p}(ℝⁿ)`、`R = w` 于闭半空间 `{0 ≤ y_t}` 与范数界；
4. 闭半空间与开半空间的 `L^p` 半范数一致（`ext_restrict_le_lt`），
   把右端换回 `wkpENormLoc p k Ω w`，最后合并常数。 -/
theorem ext_exists_reflect_local_piece_k_univ [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    (hk : 1 ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hΩH : Ω ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))})
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : extMemWkpOnLoc p k Ω w)
    (hc : HasCompactSupport w) (hsub : tsupport w ⊆ Ω) :
    ∃ (C : ℝ) (R : EuclideanSpace ℝ (Fin n) → ℝ) (hR : MemWkpOn p k Set.univ R),
      0 ≤ C ∧ Set.EqOn R w {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} ∧
        wkpENorm p k Set.univ R hR ≤ ENNReal.ofReal C * wkpENormLoc p k Ω w hw := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  set H0 : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 < x (lastCoord (n := n))} with hH0def
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x (lastCoord (n := n))} with hHdef
  have hH0open : IsOpen H0 := isOpen_lt continuous_const (by fun_prop)
  have hH0H : H0 ⊆ H := by
    intro x hx
    have hx' : (0 : ℝ) < x (lastCoord (n := n)) := hx
    have hx'' : (0 : ℝ) ≤ x (lastCoord (n := n)) := le_of_lt hx'
    exact hx''
  -- ═══ 第 1 步：§1 的平移砖（`w` 在开半空间上的局部载体）
  obtain ⟨C₁, hC₁0, hH0w, hH0le⟩ :=
    hw.exists_zeroExtend_halfSpace hH0open hΩo hΩH hp1 hc hsub
  -- ═══ 第 2 步：过载体桥（`w` 的全空间载体）
  have hglob : MemWkpOn p (m + 1) Set.univ w :=
    extMemWkpOnLoc.memWkpOn_of_hasCompactSupport hH0open hp1 hH0w hc (hsub.trans hΩH)
  have hHmem : MemWkpOn p (m + 1) H w := hglob.mono_set (Set.subset_univ H)
  have hH0mem : MemWkpOn p (m + 1) H0 w := hglob.mono_set (Set.subset_univ H0)
  -- ═══ 第 3 步：`S04_Extension` 的高阶反射
  obtain ⟨c, hū, heq, hnorm⟩ :=
    ext_exists_reflectHalfSpace_memWkp_norm (n := n) (m := m) (p := p) hp1 hHmem
  set Cr : ℝ := 1 + ∑ j : Fin (m + 1), |c j| * ((j : ℝ) + 1) ^ (1 / p.toReal) with hCrdef
  have hCr0 : 0 ≤ Cr := by
    rw [hCrdef]
    have hnn : 0 ≤ ∑ j : Fin (m + 1), |c j| * ((j : ℝ) + 1) ^ (1 / p.toReal) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (by positivity) _))
    linarith
  -- ═══ 第 4 步：闭半空间 ↔ 开半空间的局部半范数
  have hRH : wkpENorm p (m + 1) H w hHmem = wkpENormLoc p (m + 1) H0 w hH0w := by
    set G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := (extWkpJetOfMemWkp hHmem).jet
      with hGdef
    have hG : ∀ (is : MultiIndex n), is.length ≤ m + 1 → HasWeakDerivMulti w is (G is) := by
      intro is his
      have hval : (extWkpJetOfMemWkp hHmem).jet is = Classical.choose (hHmem is his) :=
        dite_eq_left his
      rw [hGdef, hval]
      exact (Classical.choose_spec (hHmem is his)).1
    have e1 : wkpENorm p (m + 1) H w hHmem = extJetENorm p (m + 1) H G :=
      extJetENorm_eq_wkpENorm hG hHmem
    have e2 : wkpENorm p (m + 1) H0 w hH0mem = extJetENorm p (m + 1) H0 G :=
      extJetENorm_eq_wkpENorm hG hH0mem
    have e3 : extJetENorm p (m + 1) H G = extJetENorm p (m + 1) H0 G := by
      have hmeas : volume.restrict H = volume.restrict H0 := by
        rw [hHdef, hH0def]
        exact ext_restrict_le_lt
      simp only [extJetENorm, hmeas]
    have e4 : wkpENorm p (m + 1) H0 w hH0mem = wkpENormLoc p (m + 1) H0 w hH0w :=
      (ext_wkpENormLoc_eq_wkpENorm hp1 hH0open hH0w hH0mem).symm
    rw [e1, e3, ← e2, e4]
  -- ═══ 第 5 步：常数打包
  refine ⟨Cr * C₁, reflectHalfSpace m c w, hū, mul_nonneg hCr0 hC₁0, heq.mono hH0H, ?_⟩
  calc wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c w) hū
      ≤ ENNReal.ofReal Cr * wkpENorm p (m + 1) H w hHmem := by
        simpa only [hCrdef] using hnorm
    _ = ENNReal.ofReal Cr * wkpENormLoc p (m + 1) H0 w hH0w := by rw [hRH]
    _ ≤ ENNReal.ofReal Cr * (ENNReal.ofReal C₁ * wkpENormLoc p (m + 1) Ω w hw) :=
        mul_le_mul' le_rfl hH0le
    _ = ENNReal.ofReal (Cr * C₁) * wkpENormLoc p (m + 1) Ω w hw := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCr0]

/-! ## 3. 剩余缺口：支撑触及界面的边界片，与组装主定理

§2 的边界片要求 `tsupport w ⊆ Ω`，即支撑与界面有正距离。组装
`theorem:ch05-扩张定理` 时，边界片是 `w = χ·(u∘Ψ^{-1})`，其中 `χ` 必须在
`Ψ '' (U ∩ tsupport θ)` 上等于 `1`——该集合的闭包触及界面 `{y_t = 0}`
（`U` 的点可任意接近 `∂U`），故 `tsupport w` 必然触及界面，§2 不适用。

此时 `w` 的零延拓在界面有跳跃：`w = χ·(u∘Ψ^{-1})` 在 `{y_t → 0+}` 趋于非零值，
而在 `{y_t ≤ 0}` 取零。`w` 在开半空间 `{0 < y_t}` 上仍是 `W^{k,p}` 局部载体
（跳跃在开半空间的边界上，不可见），但**不是**全空间载体。
`S04j` 的局部反射只给紧集 `K ⊂⊂ Ω` 上的相等（`K` 必须离开界面），
不足以覆盖 `Ψ '' (U ∩ tsupport θ)`。

**平移不能消除这个跳跃**：把 `w` 沿法向平移 `δ` 后，其支撑落在 `{δ ≤ y_t}`，
但 `w` 在 `{y_t < 0}`（`u∘Ψ^{-1}` 未定义处）的取值被带进 `{0 < y_t < δ}`，
平移后的函数在 `{y_t = δ}` 出现新的跳跃，仍不是 `W^{k,p}` 局部载体；
平移回去后只能得到 `{y_t ≥ -δ}` 上的相等（其中 `{0 < y_t < δ}` 一段的值来自
未定义区），无法覆盖界面附近。

**正确补法**（约 400–600 行）：把 Evans 的反射公式直接在局部载体上验证——
对每个 `k` 阶候选导数族 `G is = extReflFamily (k-1) c J is`（上支取 `J`，
下支取各镜像 `extShear` 的加权和），证明逐方向的弱导数恒等式。
与现有 `ext_hasWeakDeriv_reflFamily` 的唯一差别是：半空间分部积分
`ext_integral_halfspace_eq_neg` 的输入从「全空间 `HasWeakDeriv`」换成
「开半空间上的局部恒等式 `extHasWeakDerivOn`」。后者的试验函数须支撑含于 `Ω`，
故需先用 `η_k(y) = smoothTransition (k·y_t - 1)` 把试验函数推离界面
（`tsupport (η_k ψ) ⊆ {1/k ≤ y_t} ∩ (紧集 ⊂ Ψ.target) ⊆ Ω`，`k` 充分大），
再用控制收敛取极限；`i = t` 的边界项恰由系数匹配条件
`∑_j c_j (-1/(j+1))^l = 1` 消去（这与 `S04c` 的 `k = 1` 版
`ext_exists_halfspaceOn_reflection_norm` 是同一机制）。

此砖交付后，组装（任务 3）按 `S04i` 的 `ext_assembly_from_pieces` 逐片代入即可：
内部片 `ext_exists_interior_piece_k`、边界片（上述砖 + `S04f` 的推前复合估计
`ext_exists_comp_truncation_le_k`）、求和 `ext_wkpENorm_finset_sum_le_k`。 -/

end LeanProject.PDE
