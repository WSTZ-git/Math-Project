import MathNote.PDE.Ch05.S04m_Gluing

/-!
# 第 5 章 §4 一般 `k` 的定量扩张定理：组装（`S04n`）

对应 LaTeX：`contents/Chapter-05/section-04.tex`，`theorem:ch05-扩张定理`（L2508–2918）。

## 本文件交付的内容

`S04_Extension.lean` 的半空间高阶反射 `ext_exists_reflectHalfSpace_memWkp_norm`
（LaTeX `lemma:ch05-高阶反射`）只处理**整体 `C^∞`** 的输入：它的候选导数族
`extCandidate m c u is` 要求 `u` 的各阶迭代导数整体 `C^∞`（`ext_contDiff_extLower`、
`ext_fderiv_extLower`、`ext_memLp_candidate` 全部假设 `ContDiff ℝ ⊤ u`）。

而 `theorem:ch05-扩张定理` 的 `\textbf{Step 2}` 里被反射的 `u_i' = u∘Ψ_i` 只到 `C^k`：
拉平卡 `Ψ_i` 只到 `C^k`（`∂U` 为 `C^k`），故 `u_i'` 至多 `C^k`（即便 `u` 光滑）。
本文件把反射的候选导数机制从 `C^∞` 降到 `C^k`：

* §1 `C^k` 函数的迭代导数是 `C^{k-|γ|}`（全局版，由 `S04k` 的区域版沿 `univ` 得到）；
* §2 下支候选导数的连续性、`C^1` 性与 `fderiv` 公式（`C^k` 版）；
* §3 候选导数族的逐方向弱导数（`C^k` 版，仍由界面匹配 + `hasWeakDeriv_piecewise`）；
* §4 候选导数的 `L^p` 归属（`C^k` 版）；
* §5 **主定理** `ext_exists_reflectHalfSpace_memWkp_of_contDiff_k`：
  `v ∈ C^k(ℝⁿ)`、紧支撑 ⟹ 存在反射系数 `c`，使 `reflectHalfSpace (k-1) c v`
  属于 `W^{k,p}(ℝⁿ)`（`1 ≤ p ≤ ∞`）、在闭半空间上与 `v` 相等。

§6 记录组装剩余的缺口（不含代码）。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| `C^k` 函数的迭代导数 `C^{k-\|γ\|}`（全局） | `ext_contDiff_iterDeriv_fin_univ` |
| 下支候选导数的连续性 | `ext_continuous_extLower_of_contDiff` |
| 下支候选导数的 `C^1` 性 | `ext_contDiff_one_extLower_of_contDiff` |
| 剪切链式法则（只须逐点可微） | `ext_fderiv_const_mul_comp_shear_of_differentiableAt` |
| 下支候选导数的 `fderiv` 公式（`C^k`） | `ext_fderiv_extLower_of_contDiff` |
| 候选导数族的逐方向弱导数（`C^k`） | `ext_hasWeakDeriv_candidate_of_contDiff` |
| 候选导数的 `L^p` 归属（`C^k`） | `ext_memLp_candidate_of_contDiff` |
| **`C^k` 输入的高阶反射** | `ext_exists_reflectHalfSpace_memWkp_of_contDiff_k` |
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 全局 `C^k` 函数的迭代导数 -/

/-- **`C^k` 函数的迭代导数仍是 `C^{k-|γ|}`**（全局版）。

由 `S04k` 的区域版 `ext_contDiffOn_iterDeriv_fin` 取 `U = univ` 得到。 -/
theorem ext_contDiff_iterDeriv_fin_univ {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (k : ℕ∞) u) :
    ∀ (is : MultiIndex n) (m : ℕ), is.length + m ≤ k →
      ContDiff ℝ (m : ℕ∞) (iterDeriv u is) := by
  intro is m hm
  have h : ContDiffOn ℝ (k : ℕ∞) u (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
    contDiffOn_univ.mpr hu
  have h' := ext_contDiffOn_iterDeriv_fin (U := Set.univ) isOpen_univ h is m hm
  exact contDiffOn_univ.mp h'

/-- `C^k` 函数（`k ≥ |is|`）的迭代导数连续。 -/
theorem ext_continuous_iterDeriv_of_contDiff {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (k : ℕ∞) u) {is : MultiIndex n} (his : is.length ≤ k) :
    Continuous (iterDeriv u is) := by
  have h : ContDiffOn ℝ (k : ℕ∞) u (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
    contDiffOn_univ.mpr hu
  have h' : ContDiffOn ℝ ((0 : ℕ) : ℕ∞) (iterDeriv u is)
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
    ext_contDiffOn_iterDeriv_fin (U := Set.univ) isOpen_univ h is 0 (by simpa using his)
  exact continuousOn_univ.mp (ContDiffOn.continuousOn h')

/-- `C^k` 函数（`|is| + 1 ≤ k`）的迭代导数是 `C^1`。 -/
theorem ext_contDiff_one_iterDeriv_of_contDiff {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (k : ℕ∞) u) {is : MultiIndex n} (his : is.length + 1 ≤ k) :
    ContDiff ℝ (1 : ℕ∞) (iterDeriv u is) :=
  ext_contDiff_iterDeriv_fin_univ hu is 1 his

/-! ## 2. 下支候选导数：连续性与 `C^1` -/

/-- **下支候选导数连续**（`C^k` 输入，`|is| ≤ k`）。 -/
theorem ext_continuous_extLower_of_contDiff [NeZero n] {k m : ℕ} {c : Fin (m + 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (k : ℕ∞) u)
    {is : MultiIndex n} (his : is.length ≤ k) :
    Continuous (extLower m c u is) := by
  have hc : Continuous (iterDeriv u is) := ext_continuous_iterDeriv_of_contDiff hu his
  have hsum : Continuous (fun x : EuclideanSpace ℝ (Fin n) => ∑ j : Fin (m + 1),
      (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
        iterDeriv u is (extShear (((j : ℝ) + 1)⁻¹) x)) := by
    refine continuous_finsetSum _ (fun j _ => ?_)
    exact continuous_const.mul (hc.comp (extShear (((j : ℝ) + 1)⁻¹)).continuous)
  exact hsum

/-- **下支候选导数 `C^1`**（`C^k` 输入，`|is| + 1 ≤ k`）。 -/
theorem ext_contDiff_one_extLower_of_contDiff [NeZero n] {k m : ℕ} {c : Fin (m + 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (k : ℕ∞) u)
    {is : MultiIndex n} (his : is.length + 1 ≤ k) :
    ContDiff ℝ (1 : ℕ∞) (extLower m c u is) := by
  refine ContDiff.sum (fun j _ => ?_)
  have h1 : ContDiff ℝ (1 : ℕ∞) (iterDeriv u is) :=
    ext_contDiff_one_iterDeriv_of_contDiff hu his
  have h2 : ContDiff ℝ (1 : ℕ∞)
      (fun x => iterDeriv u is (extShear (((j : ℝ) + 1)⁻¹) x)) :=
    h1.comp (ContinuousLinearMap.contDiff _)
  simpa only [smul_eq_mul] using ContDiff.const_smul
    (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) h2

/-- **剪切复合的 `fderiv` 公式**（只须被复合函数在镜像点逐点可微；
`ext_fderiv_const_mul_comp_shear` 要求整体 `C^∞`）。 -/
theorem ext_fderiv_const_mul_comp_shear_of_differentiableAt [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {a K : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g (extShear a x)) (v : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun y => K * g (extShear a y)) x) v
      = K * (fderiv ℝ g (extShear a x)) (extShear a v) := by
  have hderiv : HasFDerivAt (fun y => K * g (extShear a y))
      (K • ((fderiv ℝ g (extShear a x)).comp (extShear a))) x :=
    (hg.hasFDerivAt.comp x (ContinuousLinearMap.hasFDerivAt (extShear a))).const_mul K
  rw [hderiv.fderiv]
  simp [ContinuousLinearMap.comp_apply, smul_eq_mul]

/-- **下支候选导数的 `fderiv` 公式（`C^k` 输入）**：`|is| + 1 ≤ k` 时
`D_i(extLower m c u is) = extLower m c u (i :: is)`。 -/
theorem ext_fderiv_extLower_of_contDiff [NeZero n] {k m : ℕ} {c : Fin (m + 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (k : ℕ∞) u)
    {is : MultiIndex n} (his : is.length + 1 ≤ k) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (extLower m c u is) x) (EuclideanSpace.single i 1) =
      extLower m c u (i :: is) x := by
  classical
  have hg : ContDiff ℝ (1 : ℕ∞) (iterDeriv u is) :=
    ext_contDiff_one_iterDeriv_of_contDiff hu his
  have hgd : ∀ y : EuclideanSpace ℝ (Fin n), DifferentiableAt ℝ (iterDeriv u is) y :=
    fun y => hg.differentiable (by simp) y
  have hdiff : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))), DifferentiableAt ℝ
      (fun y => (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
        iterDeriv u is (extShear (((j : ℝ) + 1)⁻¹) y)) x := by
    intro j _
    exact ((hgd _).comp x (ContinuousLinearMap.hasFDerivAt (extShear _)).differentiableAt).const_mul _
  have hfun : extLower m c u is = ∑ j : Fin (m + 1),
      fun y => (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
        iterDeriv u is (extShear (((j : ℝ) + 1)⁻¹) y) := by
    funext y
    simp only [extLower, Finset.sum_apply]
  rw [hfun, fderiv_sum hdiff]
  simp only [sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [ext_fderiv_const_mul_comp_shear_of_differentiableAt (hgd _)]
  by_cases hi : i = lastCoord (n := n)
  · subst hi
    rw [extShear_single_self, ContinuousLinearMap.map_smul]
    simp only [smul_eq_mul, iterDeriv_cons, List.count_cons_self]
    rw [pow_succ]
    ring
  · rw [extShear_single_of_ne _ hi, List.count_cons_of_ne hi]
    simp only [iterDeriv_cons]

/-! ## 3. 候选导数族的逐方向弱导数（`C^k` 版） -/

/-- **候选导数族的逐方向弱导数**（`C^k` 输入）。

与 `ext_hasWeakDeriv_candidate` 相同，只把 `C^∞` 换成 `C^k`：
上支 `D^is u` 在 `|is| ≤ k-1` 时仍 `C^1`（§2），下支由 §2 的 `fderiv` 公式处理。 -/
theorem ext_hasWeakDeriv_candidate_of_contDiff [NeZero n] {k m : ℕ}
    {c : Fin (m + 1) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ (k : ℕ∞) u)
    (hmatch : ∀ l : ℕ, l ≤ m →
      ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {is : MultiIndex n} (hlen : is.length ≤ m) (hlenk : is.length + 1 ≤ k) (i : Fin n) :
    HasWeakDeriv (extCandidate m c u is) (extCandidate m c u (i :: is)) i := by
  have hg1 : ContDiff ℝ 1 (iterDeriv u is) :=
    (ext_contDiff_one_iterDeriv_of_contDiff hu hlenk).of_le (by simp)
  have hh1 : ContDiff ℝ 1 (extLower m c u is) :=
    (ext_contDiff_one_extLower_of_contDiff hu hlenk).of_le (by simp)
  have hm : ∀ x : EuclideanSpace ℝ (Fin n), x (lastCoord (n := n)) = 0 →
      iterDeriv u is x = extLower m c u is x := by
    intro x hx
    rw [ext_extLower_eq_of_coord_zero hmatch hlen hx]
  have hpiece := hasWeakDeriv_piecewise (i₀ := lastCoord (n := n)) (i := i) hg1 hh1 hm
  have hderiv_eq : (fun x => if 0 ≤ x (lastCoord (n := n)) then
        (fderiv ℝ (iterDeriv u is) x) (EuclideanSpace.single i 1)
      else (fderiv ℝ (extLower m c u is) x) (EuclideanSpace.single i 1)) =
      extCandidate m c u (i :: is) := by
    funext x
    by_cases hx : 0 ≤ x (lastCoord (n := n))
    · simp only [extCandidate, hx, if_true, iterDeriv_cons]
    · simp only [extCandidate, hx, if_false]
      rw [ext_fderiv_extLower_of_contDiff hu hlenk i x]
  rw [hderiv_eq] at hpiece
  have hfun : (fun x => if 0 ≤ x (lastCoord (n := n)) then iterDeriv u is x
      else extLower m c u is x) = extCandidate m c u is := rfl
  rw [← hfun]
  exact hpiece

/-! ## 4. 候选导数的 `L^p` 归属（`C^k` 版） -/

/-- **候选导数各阶都在 `L^p`**（`C^k` 输入，`|is| ≤ k`，连续 + 紧支撑 ⟹ 有界）。 -/
theorem ext_memLp_candidate_of_contDiff [NeZero n] {k m : ℕ} {c : Fin (m + 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (k : ℕ∞) u)
    (hc : HasCompactSupport u) {is : MultiIndex n} (his : is.length ≤ k)
    (p : ℝ≥0∞) :
    MemLp (extCandidate m c u is) p volume := by
  classical
  have hg : Continuous (iterDeriv u is) := ext_continuous_iterDeriv_of_contDiff hu his
  have hgc : HasCompactSupport (iterDeriv u is) := hasCompactSupport_iterDeriv hc is
  obtain ⟨Bg, hBg⟩ := hgc.exists_bound_of_continuous hg
  have hBg0 : 0 ≤ Bg := le_trans (norm_nonneg _) (hBg 0)
  have hLc : Continuous (extLower m c u is) := ext_continuous_extLower_of_contDiff hu his
  set M : ℝ := max Bg (∑ j : Fin (m + 1),
    ‖c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))‖ * Bg) with hM
  have hM0 : 0 ≤ M := le_trans hBg0 (le_max_left _ _)
  have hbound : ∀ x, ‖extCandidate m c u is x‖ ≤ M := by
    intro x
    by_cases hx : 0 ≤ x (lastCoord (n := n))
    · simp only [extCandidate, hx, if_true]
      exact (hBg x).trans (le_max_left _ _)
    · simp only [extCandidate, hx, if_false]
      have h1 : ‖extLower m c u is x‖ ≤
          ∑ j : Fin (m + 1),
            ‖c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))‖ * Bg := by
        simp only [extLower]
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hBg _) (norm_nonneg _)
      exact h1.trans (le_max_right _ _)
  have hmeas : AEStronglyMeasurable (extCandidate m c u is) volume := by
    have hH : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} := by
      exact measurableSet_le measurable_const
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) => x (lastCoord (n := n)))
    have h1 : Measurable (iterDeriv u is) := hg.measurable
    have h2 : Measurable (extLower m c u is) := hLc.measurable
    have h3 : Measurable (fun x =>
        if x ∈ {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}
          then iterDeriv u is x else extLower m c u is x) :=
      Measurable.ite hH h1 h2
    refine h3.aestronglyMeasurable.congr ?_
    filter_upwards with x
    by_cases hx : 0 ≤ x (lastCoord (n := n))
    · simp [extCandidate, hx]
    · simp [extCandidate, hx]
  have hsupp : HasCompactSupport (extCandidate m c u is) := by
    exact ext_hasCompactSupport_piecewise hgc (ext_hasCompactSupport_extLower hc is)
  exact memLp_of_bounded_of_hasCompactSupport hM0 hmeas hbound hsupp

/-! ## 5. 主定理：`C^k` 输入的高阶反射 -/

/-- **半空间高阶反射（`C^k` 输入）**（`lemma:ch05-高阶反射` 的 `C^k` 版）。

`v ∈ C^k(ℝⁿ)`（`k = m + 1`）、紧支撑时，存在反射系数 `c`（只依赖 `k`），使
`ū = reflectHalfSpace m c v` 属于 `W^{k,p}(ℝⁿ)`（`1 ≤ p ≤ ∞`），且在闭半空间
`{0 ≤ x_t}` 上与 `v` 相等。

与 `ext_exists_reflectHalfSpace_memWkp_of_contDiff` 的差别只在输入光滑性：
那里要求整体 `C^∞`，这里只到 `C^k`（扩张定理的拉平卡只到 `C^k`）。 -/
theorem ext_exists_reflectHalfSpace_memWkp_of_contDiff_k [NeZero n] {m : ℕ} {p : ℝ≥0∞}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ (((m + 1 : ℕ)) : ℕ∞) v)
    (hc : HasCompactSupport v) :
    ∃ c : Fin (m + 1) → ℝ,
      ∃ _hR : MemWkpOn p (m + 1) Set.univ (reflectHalfSpace m c v),
        Set.EqOn (reflectHalfSpace m c v) v
          {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} := by
  classical
  obtain ⟨c, hmatch⟩ := ext_exists_reflectCoeff_neg m
  refine ⟨c, ?_, ?_⟩
  · refine memWkpOn_of_hasWeakDeriv (G := extCandidate m c v)
      (ext_extCandidate_nil m c v) ?_ ?_
    · intro is i hlen
      have hlen' : is.length ≤ m := by simpa using hlen
      have hlenk : is.length + 1 ≤ m + 1 := by omega
      exact ext_hasWeakDeriv_candidate_of_contDiff (k := m + 1) hv hmatch hlen' hlenk i
    · intro is hlen
      exact ext_memLp_candidate_of_contDiff (k := m + 1) hv hc (by simpa using hlen) p
  · intro x hx
    exact if_pos hx


/-- **半空间高阶反射（`C^k` 输入，定量版）**。

`v ∈ C^k(ℝⁿ)`（`k = m + 1`）、紧支撑时，存在反射系数 `c` 与 `ū = reflectHalfSpace m c v`
使 `ū ∈ W^{k,p}(ℝⁿ)`（`1 ≤ p ≤ ∞`）、`ū = v` 于闭半空间 `{0 ≤ x_t}`，且
```
‖ū‖_{W^{k,p}(ℝⁿ)} ≤ (1 + ∑_j |c_j| (j+1)^{1/p}) · ‖v‖_{W^{k,p}(H)}，
```
右端用 `v` 的迭代导数在 `H = {0 ≤ x_t}` 上的射流半范数表示（与
`extJetENorm_reflFamily_le` 的形式一致）。 -/
theorem ext_exists_reflectHalfSpace_memWkp_norm_of_contDiff_k [NeZero n] {m : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ (((m + 1 : ℕ)) : ℕ∞) v) (hc : HasCompactSupport v) :
    ∃ c : Fin (m + 1) → ℝ,
      ∃ hR : MemWkpOn p (m + 1) Set.univ (reflectHalfSpace m c v),
        Set.EqOn (reflectHalfSpace m c v) v
            {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} ∧
          wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c v) hR
            ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| *
                ((j : ℝ) + 1) ^ (1 / p.toReal)) *
              extJetENorm p (m + 1)
                {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}
                (fun is => iterDeriv v is) := by
  classical
  obtain ⟨c, hmatch⟩ := ext_exists_reflectCoeff_neg m
  set G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := extCandidate m c v with hGdef
  have hG0 : G [] = reflectHalfSpace m c v := ext_extCandidate_nil m c v
  have hstep : ∀ (is : MultiIndex n) (i : Fin n), is.length ≤ m →
      HasWeakDeriv (G is) (G (i :: is)) i := by
    intro is i hlen
    have hlenk : is.length + 1 ≤ m + 1 := by omega
    exact ext_hasWeakDeriv_candidate_of_contDiff hv hmatch hlen hlenk i
  have hLp : ∀ is : MultiIndex n, is.length ≤ m + 1 → MemLp (G is) p volume :=
    fun is his => ext_memLp_candidate_of_contDiff hv hc his p
  have hR : MemWkpOn p (m + 1) Set.univ (reflectHalfSpace m c v) :=
    memWkpOn_of_hasWeakDeriv hG0 hstep hLp
  have hmulti : ∀ is : MultiIndex n, is.length ≤ m + 1 →
      HasWeakDerivMulti (reflectHalfSpace m c v) is (G is) := by
    intro is
    induction is with
    | nil => intro _; exact hG0
    | cons i is ih =>
        intro his
        have hlen : is.length ≤ m := by simp only [List.length_cons] at his; omega
        have hlen' : is.length ≤ m + 1 := by omega
        exact ⟨G is, ih hlen', hstep is i hlen⟩
  refine ⟨c, hR, ?_, ?_⟩
  · intro x hx
    exact if_pos hx
  · have hL : wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c v) hR
        = extJetENorm p (m + 1) Set.univ G := extJetENorm_eq_wkpENorm hmulti hR
    have hGid : G = extReflFamily m c (fun is => iterDeriv v is) := rfl
    rw [hL, hGid]
    refine extJetENorm_reflFamily_le (m := m) (c := c) (p := p) hp1
      (le_refl (m + 1)) (fun is his => ?_)
    have hcont : Continuous (iterDeriv v is) := ext_continuous_iterDeriv_of_contDiff hv his
    have hcomp : HasCompactSupport (iterDeriv v is) := hasCompactSupport_iterDeriv hc is
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuous hcont
    exact (memLp_of_bounded_of_hasCompactSupport (le_trans (norm_nonneg _) (hB 0))
      hcont.aestronglyMeasurable hB hcomp).mono_measure Measure.restrict_le_self

/-! ## 6. 组装剩余缺口

本节只作说明，不含代码（与 `S04l` §3、`S04m` 文末「剩余缺口」并列）。

### 6.1 本文件补齐的砖

`Step 2` 的反射对象只到 `C^k`，`C^∞` 版的候选导数机制不能套用。§1–§4 把
`extCandidate` 的连续性、`C^1` 性、`fderiv` 公式、`L^p` 归属全部降到 `C^k`，
§5 给出 `C^k` 输入的高阶反射（`1 ≤ p ≤ ∞`，含 `p = ∞` 的反射部分）。

注意：`ext_exists_reflectHalfSpace_memWkp_norm` 的**定量估计**可沿同一条路线加上：
只要把 §4 的 `ext_memLp_candidate_of_contDiff` 换成「连续 + 紧支撑 ⟹ 有界」的
显式界，再用 `extJetENorm_reflFamily_le`（`S04`）即可。

### 6.2 仍缺的砖（按依赖序）

0. **本文件 §5 的输入仍是「整体 `C^k`」**。`Step 2` 实际需要的形状是
   「`w = u_i'` 在**闭半球内部** `B_i^+` 上 `C^k` 且连续到界面、在 `B_i` 外为零」，
   它一般**不是**整体 `C^k` 函数（界面下方取零值会跳断）。两条补法：
   (i) 若 `u` 在 `closure U` 的某个邻域上 `C^k`，则 `w` 可沿界面 `C^k` 延拓，
   需要 Whitney 型延拓引理（库中无）；(ii) 把 §1–§4 的 `ContDiff ℝ k` 全部换成
   「闭半空间邻域上的 `ContDiffOn ℝ k`」（`O` 开、`H ⊆ O`、`tsupport v ⊆ O`），
   逐条重做（`ext_contDiffOn_iterDeriv_fin` 已给出 `ContDiffOn` 版，改造约 150 行）。

1. **局部载体的 `k` 阶推前**（`S04l` §3.1 的缺口）：`u ∈ W^{k,p}(U)`（笔记载体）
   沿拉平卡 `Ψ` 推到目标侧 `Ω = Ψ '' (U ∩ V)`。`S04k` 的复合定理要求
   `MemWkpOn p k Φ.target u`（**全空间**弱导数），而笔记载体只有开集上的局部恒等式。
   `k = 1` 的版本已由 `S04d` 的 `ext_exists_chart_target_jet_le` 交付；`k ≥ 2`
   不能用 `S04m` 的黏合直接得到：**黏合定理要求各片的弱导数支撑落在固定的紧集
   `K₀ ⊂⊂ Ω` 内**，而边界片的支撑逼近 `{y_n = 0}`，不存在这样的 `K₀`。
   可走的路线是「按试验函数局部化」：对每个 `φ ∈ C_c^∞(Ω)` 取 `ρ ∈ C_c^∞(Φ.target)`、
   `ρ ≡ 1` 于 `Ψ^{-1}(tsupport φ)` 的邻域，把 `ρ·u` 过载体桥升到全空间，
   用 `S04k` 的复合定理得恒等式，再用 `LocalUniqueness` 的射流比较把 `ρ·u`
   的导数换成 `u` 的局部导数（两者在 `{ρ = 1}` 上 a.e. 相等）。

2. **达到边界的反射**：上面的 `w` 紧支撑、支撑触及 `{y_n = 0}`。
   `S04j` 的 `ext_exists_reflect_local_piece_k` 只给 `R = w` 于紧集 `K ⊂⊂ Ω`，
   不足以覆盖 `Ψ '' (U ∩ tsupport θ)`；而 `w(· - δ e_n)` 的支撑虽在 `{y_n > δ}` 内，
   过载体桥时仍要求 `tsupport ⊆ Ω'`（`Ω'` 开），平移后支撑的闭包触及 `{y_n = δ}`，
   故桥的条件不成立。可行的补法只有：**把反射公式本身在局部载体上验证**——
   对 `φ ∈ C_c^∞(W_i)`，把 `\overline u_i` 的 `α` 阶积分恒等式搬到目标侧；
   下半支经剪切 `A_j` 落回 `B_i^+ = Ψ_i(U ∩ V)`，故所有试验函数都落回 `U ∩ V`
   （`A_j(B_i^-) ⊆ B_i^+`，球目标的径向对称性自动保证这一点）。
   这需要 (i) 拉平卡限制成**球目标**（`Ψ.restr` 到 `Ψ^{-1}(B(y₀,ρ))`，
   使剪切后的像仍在目标内）；(ii) `k` 阶的「试验函数在剪切下的迭代导数」簿记。

3. **组装本体**：`S04i` 的 `ext_assembly_from_pieces` 只需 1、2 交付后逐片代入。

4. **`p = ∞`**：反射（本文件 §5）与截断、载体桥、内部片对 `p = ∞` 统一；
   缺口在复合估计（`S04k` 主定理带 `p ≠ ⊤`）与 `W^{k,∞} → W^{k,2}` 的过渡，
   与 1 同源。

5. **固定有界线性算子层**：见 `S04l` §3.5。
-/

end LeanProject.PDE
