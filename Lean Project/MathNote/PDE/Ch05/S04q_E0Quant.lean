import MathNote.PDE.Ch05.S04p_Bridge
import MathNote.PDE.Ch05.S04l_ExtFinal
import MathNote.PDE.WeakDeriv.WkpComplete

/-!
# 第 5 章 §4 光滑延拓算子 `E₀` 的定量估计与主定理

对应 LaTeX：`contents/Chapter-05/section-04.tex`，`theorem:ch05-扩张定理`（L2508–2918）。

## 本文件补的两块原料

* **（i）`E₀` 的定量估计**：在紧支撑光滑函数上定义
  `E₀ v = θ₀·v + ∑_i θ_i·(R_i(ζ v) ∘ Ψ_i)`，其中 `R_i` 是固定系数的半空间反射
  （笔记 Step 2 的 `eq:ch05-统一-反射`），并证
  `‖E₀ v‖_{W^{k,p}(ℝⁿ)} ≤ C‖v‖_{W^{k,p}(U)}`（`1 ≤ p ≤ ∞`），`C` 只依赖 `n,k,p,U`。
* **（ii）定量密度序列**：把 `S03d` 的 `ε` 形式稠密性定理转成带**范数跟踪**的序列
  `‖v_m‖_{W^{k,p}(U)} ≤ ‖u‖_{W^{k,p}(U)} + N/(m+1)`。

主定理 `extension_exists_norm_gen` 在第三节（需要 (i)(ii) + `W^{k,p}` 的完备性）。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 光滑紧支撑函数的射流（各阶取经典导数） | `extSmoothJetK`、`extSmoothJetK_jet` |
| 局部半范数用经典导数计算 | `ext_wkpENormLoc_smooth_le`、`ext_wkpENormLoc_smooth_eq` |
| 射流半范数只看函数支撑上的值 | `extJetENorm_iterDeriv_eq_of_tsupport_subset` |
| **（ii）定量密度序列（带范数跟踪）** | `ext_exists_density_seq_norm` |
| 固定反射系数 | `extReflCoeffFixed`、`extReflCoeffFixed_spec` |
| 反射的定量估计（固定系数） | `ext_reflectHalfSpace_norm_fixed` |
| 反射对减法线性 | `ext_reflectHalfSpace_sub` |
| **（i）`E₀` 的定量估计** | `ext_exists_E0_norm` |

## 状态（收尾）

* **（i）已交付**：`ext_exists_E0_norm`。`E₀` 是显式公式
  `E₀ v = Σ_k P_k v`（内部片 `θ_k·v`；边界片 `θ_k·(reflect(χ_k·(v∘Ψ_i^{-1}))∘Ψ_i)`），
  反射系数固定（`extReflCoeffFixed`），
  故 `E₀ (v - w) = E₀ v - E₀ w`；对 `tsupport v ⊆ U` 的光滑紧支撑 `v` 有
  `‖E₀ v‖_{W^{k,p}(ℝⁿ)} ≤ C‖v‖_{W^{k,p}(U)}` 与逐点 `E₀ v = v` 于 `U`（`1 ≤ p < ∞`）。
* **（ii）已交付**：`ext_exists_density_seq_norm`。
* **（iii）未证成**，原因见文末 §6（`C_c^∞(U)` 在 `W^{k,p}(U)` 中不稠密，
  而 `E₀` 的定量估计只对 `tsupport ⊆ U` 的函数成立）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 光滑紧支撑函数的射流与半范数 -/

/-- **光滑紧支撑函数的射流**：`|α| ≤ k` 阶取经典迭代导数 `D^α v`，
其余阶取 `0`。它给出 `v` 在任意区域 `Ω` 上的一个 `W^{k,p}` 射流。 -/
noncomputable def extSmoothJetK {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) v)
    (hc : HasCompactSupport v) : ExtWkpJet p k Ω v where
  jet is := if is.length ≤ k then iterDeriv v is else 0
  nil := by
    have h : ([] : MultiIndex n).length ≤ k := Nat.zero_le k
    rw [if_pos h]
    exact iterDeriv_nil v
  memLp is his := by
    rw [if_pos his]
    exact (Continuous.memLp_of_hasCompactSupport (contDiff_iterDeriv hcd is).continuous
      (hasCompactSupport_iterDeriv hc is)).mono_measure Measure.restrict_le_self
  step is i his := by
    have h1 : is.length ≤ k := by
      simp only [List.length_cons] at his
      omega
    rw [if_pos h1, if_pos his]
    exact extHasWeakDerivOn.of_hasWeakDeriv
      (hasWeakDeriv_of_contDiff (contDiff_iterDeriv hcd is) i)

/-- `extSmoothJetK` 在 `|α| ≤ k` 处的射流就是经典导数。 -/
theorem extSmoothJetK_jet {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) v)
    (hc : HasCompactSupport v) {is : MultiIndex n} (his : is.length ≤ k) :
    (extSmoothJetK (p := p) (k := k) (Ω := Ω) hcd hc).jet is = iterDeriv v is := by
  show (if is.length ≤ k then iterDeriv v is else 0) = iterDeriv v is
  rw [if_pos his]

/-- **局部半范数可以用经典导数计算**（光滑紧支撑函数）。 -/
theorem ext_wkpENormLoc_smooth_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : extMemWkpOnLoc p k Ω v)
    (hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) v) (hc : HasCompactSupport v) :
    wkpENormLoc p k Ω v hv
      = ∑ is ∈ listsUpTo (n := n) k, eLpNorm (iterDeriv v is) p (volume.restrict Ω) := by
  rw [wkpENormLoc_eq_jet hΩ hp1 hv
    (extSmoothJetK (p := p) (k := k) (Ω := Ω) hcd hc)]
  rw [wkpENormLocJet]
  exact Finset.sum_congr rfl (fun is his =>
    congrArg (fun f => eLpNorm f p (volume.restrict Ω))
      (extSmoothJetK_jet hcd hc (mem_listsUpTo.mp his)))

/-! ## 2. 定量密度序列（范数跟踪）

`S03d` 的 `memWkpOn_exists_contDiffOn_approx` 只给误差 `< ε`，没有范数界。
本节的序列取 `ε = 1/(m+1)`，并额外记录
`‖v_m‖_{W^{k,p}(U)} ≤ ‖u‖_{W^{k,p}(U)} + N/(m+1)`（`N = #{α : |α| ≤ k}`）。

范数跟踪的推导只用三角不等式：
`‖D^α v_m‖ ≤ ‖D^α v_m − D^α u‖ + ‖D^α u‖ ≤ ε + ‖D^α u‖`，
对 `|α| ≤ k` 求和即得。 -/

/-- **定量密度序列**：`U` 有界开、`∂U` 为 `C¹`、`u ∈ W^{k,p}(U)`（`1 ≤ p < ∞`）时，
存在全空间 `C^∞` 紧支撑的 `v_m`，使

* `Σ_{|α|≤k} ‖D^α v_m − D^α u‖_{L^p(U)} < 1/(m+1)`（射流收敛）；
* `‖v_m‖_{W^{k,p}(U)} ≤ ‖u‖_{W^{k,p}(U)} + N/(m+1)`（**范数跟踪**，`N = #{α : |α| ≤ k}`）。 -/
theorem ext_exists_density_seq_norm [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p k U u) :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (v m)) ∧
      (∀ m, HasCompactSupport (v m)) ∧
      (∀ (m : ℕ) (α : MultiIndex n), α.length ≤ k →
        eLpNorm (fun x => iterDeriv (v m) α x - (extWkpJetOf hu).jet α x) p
          (volume.restrict U) < ENNReal.ofReal (1 / ((m : ℝ) + 1))) ∧
      ∀ m, ∃ hv : extMemWkpOnLoc p k U (v m),
        wkpENormLoc p k U (v m) hv
          ≤ wkpENormLoc p k U u hu
            + ENNReal.ofReal (((listsUpTo (n := n) k).card : ℝ) / ((m : ℝ) + 1)) := by
  classical
  have hpos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have hex : ∀ m : ℕ, ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) v ∧ HasCompactSupport v ∧
      (∑ α ∈ listsUpTo (n := n) k,
        eLpNorm (fun x => iterDeriv v α x - (extWkpJetOf hu).jet α x) p
          (volume.restrict U)) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    intro m
    obtain ⟨v, h1, h2, -, -, h5⟩ :=
      memWkpOn_exists_contDiffOn_approx (n := n) hUo hUb hC1 hp1 hp hu (hpos m)
    exact ⟨v, h1, h2, h5⟩
  choose v hcd hc hsum using hex
  -- ═══ 射流逐分量收敛 ═══
  have hsingle : ∀ (m : ℕ) (α : MultiIndex n), α.length ≤ k →
      eLpNorm (fun x => iterDeriv (v m) α x - (extWkpJetOf hu).jet α x) p
        (volume.restrict U) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    intro m α hα
    exact lt_of_le_of_lt
      (Finset.single_le_sum
        (s := listsUpTo (n := n) k)
        (f := fun β => eLpNorm (fun x => iterDeriv (v m) β x -
          (extWkpJetOf hu).jet β x) p (volume.restrict U))
        (fun _ _ => zero_le) (mem_listsUpTo.mpr hα))
      (hsum m)
  refine ⟨v, hcd, hc, hsingle, ?_⟩
  -- ═══ 范数跟踪 ═══
  intro m
  have hvm : extMemWkpOnLoc p k U (v m) :=
    extMemWkpOnLoc.of_memWkpOn
      (memWkpOn_of_contDiff_of_hasCompactSupport (hcd m) (hc m) p k U)
  refine ⟨hvm, ?_⟩
  rw [ext_wkpENormLoc_smooth_le hp1 hUo hvm (hcd m) (hc m)]
  -- 逐项三角不等式
  have hterm : ∀ α ∈ listsUpTo (n := n) k,
      eLpNorm (iterDeriv (v m) α) p (volume.restrict U)
        ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1))
          + eLpNorm ((extWkpJetOf hu).jet α) p (volume.restrict U) := by
    intro α hαmem
    have hα : α.length ≤ k := mem_listsUpTo.mp hαmem
    have hcongr : (iterDeriv (v m) α)
        = fun x => (iterDeriv (v m) α x - (extWkpJetOf hu).jet α x)
            + (extWkpJetOf hu).jet α x := by
      funext x
      ring
    rw [hcongr]
    exact (eLpNorm_add_le (μ := volume.restrict U) hp1).trans
      (add_le_add (hsingle m α hα).le le_rfl)
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_add_distrib]
  -- `Σ_{|α|≤k} ofReal ε = ofReal (N·ε)`
  have hsum1 : (∑ _α ∈ listsUpTo (n := n) k,
      ENNReal.ofReal (1 / ((m : ℝ) + 1)))
      = ENNReal.ofReal (((listsUpTo (n := n) k).card : ℝ) / ((m : ℝ) + 1)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    congr 1
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  -- `Σ_{|α|≤k} ‖D^α u‖ = ‖u‖_{W^{k,p}(U)}`
  have hsum2 : (∑ α ∈ listsUpTo (n := n) k,
      eLpNorm ((extWkpJetOf hu).jet α) p (volume.restrict U))
      = wkpENormLoc p k U u hu := rfl
  rw [hsum1, hsum2, add_comm]


/-! ## 3. 固定反射系数与半空间反射的定量估计

`S04_Extension.ext_exists_reflectHalfSpace_memWkp_norm` 的反射系数是**存在**量；
`E₀` 要作为对 `v` 线性的显式公式，反射系数必须**固定**（只依赖阶数 `m`）。
本节把该定理的证明照搬，把系数 `c` 与匹配条件提为参数。 -/

/-- **固定的反射系数**：只依赖阶数 `m` 的 Vandermonde 解。 -/
noncomputable def extReflCoeffFixed (m : ℕ) : Fin (m + 1) → ℝ :=
  Classical.choose (ext_exists_reflectCoeff_neg m)

/-- `extReflCoeffFixed` 满足法向匹配条件。 -/
theorem extReflCoeffFixed_spec (m : ℕ) :
    ∀ l : ℕ, l ≤ m →
      ∑ j : Fin (m + 1), extReflCoeffFixed m j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1 :=
  Classical.choose_spec (ext_exists_reflectCoeff_neg m)

/-- 三个非负实常数的 `ofReal` 乘积合并。 -/
theorem ext_ofReal_mul_three {a b c : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c)
    (X : ℝ≥0∞) :
    ENNReal.ofReal a * (ENNReal.ofReal b * (ENNReal.ofReal c * X))
      = ENNReal.ofReal (a * (b * c)) * X := by
  rw [← mul_assoc (ENNReal.ofReal b) (ENNReal.ofReal c) X, ← ENNReal.ofReal_mul hb,
    ← mul_assoc (ENNReal.ofReal a) (ENNReal.ofReal (b * c)) X,
    ← ENNReal.ofReal_mul _ha]

/-- **半空间高阶反射的定量估计（固定系数）**：`H = {0 ≤ x_t}`、`u ∈ W^{m+1,p}(H)`
（`1 ≤ p ≤ ∞`）时，`ū = reflectHalfSpace m c u ∈ W^{m+1,p}(ℝⁿ)`、`ū = u` 于 `H`，且
`‖ū‖ ≤ (1 + Σ_j |c_j| (j+1)^{1/p}) ‖u‖_{W^{m+1,p}(H)}`。

与 `ext_exists_reflectHalfSpace_memWkp_norm` 的证明逐行相同，只是系数不再由存在性取出。 -/
theorem ext_reflectHalfSpace_norm_fixed [NeZero n] {m : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {c : Fin (m + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p (m + 1) {x : EuclideanSpace ℝ (Fin n)
      | 0 ≤ x (lastCoord (n := n))} u) :
    ∃ hū : MemWkpOn p (m + 1) Set.univ (reflectHalfSpace m c u),
      Set.EqOn (reflectHalfSpace m c u) u
          {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} ∧
        wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c u) hū
          ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| *
              ((j : ℝ) + 1) ^ (1 / p.toReal)) *
            wkpENorm p (m + 1) {x : EuclideanSpace ℝ (Fin n)
              | 0 ≤ x (lastCoord (n := n))} u hu := by
  classical
  set G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := extReflFamily m c (msV hu) with hGdef
  have hG0 : G [] = reflectHalfSpace m c u := ext_extReflFamily_nil m c (msV_spec_nil hu)
  have hstep : ∀ (is : MultiIndex n) (i : Fin n), is.length ≤ m →
      HasWeakDeriv (G is) (G (i :: is)) i := by
    intro is i hlen
    exact ext_hasWeakDeriv_reflFamily (m := m) (c := c) hmatch hlen
      (msV_chain hu (by simp only [List.length_cons]; omega))
  have hLp : ∀ is : MultiIndex n, is.length ≤ m + 1 → MemLp (G is) p volume := by
    intro is hlen
    exact ext_memLp_reflFamily (m := m) (c := c) (msV_mem hu (by omega))
  have hū : MemWkpOn p (m + 1) Set.univ (reflectHalfSpace m c u) :=
    memWkpOn_of_hasWeakDeriv hG0 hstep hLp
  refine ⟨hū, ?_, ?_⟩
  · intro x hx
    exact if_pos hx
  · have hmulti : ∀ is : MultiIndex n, is.length ≤ m + 1 →
        HasWeakDerivMulti (reflectHalfSpace m c u) is (G is) := by
      intro is
      induction is with
      | nil => intro _; exact hG0
      | cons i is ih =>
          intro his
          have hlen : is.length ≤ m := by simp only [List.length_cons] at his; omega
          have hlen' : is.length ≤ m + 1 := by omega
          exact ⟨G is, ih hlen', hstep is i hlen⟩
    have hL : wkpENorm p (m + 1) Set.univ (reflectHalfSpace m c u) hū
        = extJetENorm p (m + 1) Set.univ G :=
      extJetENorm_eq_wkpENorm hmulti hū
    have hR : wkpENorm p (m + 1) {x : EuclideanSpace ℝ (Fin n)
          | 0 ≤ x (lastCoord (n := n))} u hu
        = extJetENorm p (m + 1) {x : EuclideanSpace ℝ (Fin n)
            | 0 ≤ x (lastCoord (n := n))} (msV hu) :=
      extJetENorm_eq_wkpENorm (fun is _ => msV_spec hu (by omega)) hu
    rw [hL, hR]
    exact extJetENorm_reflFamily_le (m := m) (c := c) hp1 (le_refl (m + 1))
      (fun is hlen => msV_mem hu (by omega))

/-- 固定系数反射对减法线性（逐点）。 -/
theorem ext_reflectHalfSpace_sub [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    reflectHalfSpace m c (f - g) x
      = reflectHalfSpace m c f x - reflectHalfSpace m c g x := by
  simp only [reflectHalfSpace]
  by_cases h : 0 ≤ x (lastCoord (n := n))
  · rw [if_pos h, if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h, if_neg h]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-! ## 4. 光滑紧支撑函数的射流半范数与支撑 -/

/-- **射流半范数只看函数支撑上的值**：`tsupport v ⊆ U` 时
`extJetENorm p k ℝⁿ (D^·v) = extJetENorm p k U (D^·v)`。 -/
theorem extJetENorm_iterDeriv_eq_of_tsupport_subset {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUm : MeasurableSet U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsupp : tsupport v ⊆ U) :
    extJetENorm p k Set.univ (iterDeriv v) = extJetENorm p k U (iterDeriv v) := by
  rw [extJetENorm, extJetENorm]
  refine Finset.sum_congr rfl (fun is _ => ?_)
  have hsupp' : Function.support (iterDeriv v is.1) ⊆ U :=
    (subset_tsupport _).trans ((tsupport_iterDeriv_subset (f := v) is.1).trans hsupp)
  have h := ext_eLpNorm_restrict_eq_of_support_subset (U := Set.univ) (O := U)
    MeasurableSet.univ hUm p hsupp'
  simpa only [Set.univ_inter] using h

/-- **光滑紧支撑函数的局部半范数就是射流半范数**。 -/
theorem ext_wkpENormLoc_smooth_eq {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : extMemWkpOnLoc p k Ω v)
    (hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) v) (hc : HasCompactSupport v) :
    wkpENormLoc p k Ω v hv = extJetENorm p k Ω (iterDeriv v) := by
  rw [ext_wkpENormLoc_smooth_le hp1 hΩ hv hcd hc]
  rw [extJetENorm]
  exact (Finset.sum_attach (s := listsUpTo (n := n) k)
    (f := fun is => eLpNorm (iterDeriv v is) p (volume.restrict Ω))).symm

/-- `wkpENorm` 与载体证明的选取无关。 -/
theorem ext_wkpENorm_congr_proof {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h1 h2 : MemWkpOn p k Ω u) : wkpENorm p k Ω u h1 = wkpENorm p k Ω u h2 := by
  have hG : ∀ is : MultiIndex n, is.length ≤ k → HasWeakDerivMulti u is (wkpRep h1 is) :=
    fun is his => (wkpRep_spec h1 his).1
  exact (extJetENorm_eq_wkpENorm hG h1).trans (extJetENorm_eq_wkpENorm hG h2).symm

/-! ## 5. 光滑延拓算子 `E₀` 的定量估计

按笔记 Step 2–3：拉平卡上「截断 → 反射 → 复合 → 单位分解求和」。
逐片公式（`k` 号片，`j k = some i`）：
`P_k v = θ_k · (reflect(χ_k · (v ∘ Ψ_i^{-1})) ∘ Ψ_i)`；
内部片（`j k = none`）：`P_k v = θ_k · v`；`E₀ v = Σ_k P_k v`。

`E₀` 的显式公式只用到固定数据（覆盖、单位分解、截断、反射系数），故对 `v` 线性。 -/

set_option maxHeartbeats 4000000 in
/-- **`E₀` 的定量估计**（`theorem:ch05-扩张定理` 的 Step 2–3，定量形式）。

`U` 有界开、`∂U` 为 `C^k`、`1 ≤ p < ∞` 时，存在显式公式给出的 `E₀` 与常数 `C > 0`
（只依赖 `n, k, p, U`），使对每个紧支撑光滑的 `v`（`tsupport v ⊆ U`）：

* `E₀ v ∈ W^{k,p}(ℝⁿ)` 且 `‖E₀ v‖_{W^{k,p}(ℝⁿ)} ≤ C‖v‖_{W^{k,p}(U)}`；
* `E₀ v = v` 于 `U`（**逐点**）；
* `E₀` 对 `v` 线性：`E₀ (v - w) = E₀ v - E₀ w`。 -/
theorem ext_exists_E0_norm [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {k : ℕ} (hk : 1 ≤ k) (hCk : IsCkBoundary U k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ (E0 : (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ)) (C : ℝ),
      0 < C ∧
      (∀ v, ContDiff ℝ (↑(⊤ : ℕ∞)) v → HasCompactSupport v → tsupport v ⊆ U →
        ∃ h : MemWkpOn p k Set.univ (E0 v),
          wkpENorm p k Set.univ (E0 v) h
            ≤ ENNReal.ofReal C * extJetENorm p k U (iterDeriv v)) ∧
      (∀ v, ∀ x ∈ U, E0 v x = v x) ∧
      (∀ v w, E0 (v - w) = E0 v - E0 w) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  -- ═══ Step 1（LaTeX L2525–2550）：`C^k` 边界的拉直覆盖 ═══
  obtain ⟨L, Ψ, V, hVo, hcov, hVsub, hΨcd, hΨscd, hflat⟩ :=
    ext_exists_boundaryFlatteningCover_data_k (n := n) hUo hUb hCk
  -- ═══ Step 3 前置（LaTeX L2627–2633）：`closure U` 的有限光滑单位分解 ═══
  have hKcpt : IsCompact (closure U) := hUb.isCompact_closure
  have hcov' : closure U ⊆ ⋃ o : Option (Fin L),
      (match o with | none => U | some i => V i) := by
    intro x hx
    have hx' : x ∈ U ∪ frontier U := by
      have h1 : x ∈ interior U ∪ frontier U := by
        rw [← closure_eq_interior_union_frontier]
        exact hx
      rwa [hUo.interior_eq] at h1
    rcases hx' with hxU | hxF
    · exact Set.mem_iUnion.2 ⟨none, hxU⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hxF)
      exact Set.mem_iUnion.2 ⟨some i, hi⟩
  have hWopen : ∀ o : Option (Fin L), IsOpen (match o with | none => U | some i => V i) := by
    intro o
    cases o with
    | none => simpa using hUo
    | some i => simpa using hVo i
  obtain ⟨N, j, θ, hθcd, hθc, hθs, hθsum⟩ :=
    ext_exists_partitionOfUnity_compact (W := fun o : Option (Fin L) =>
      match o with | none => U | some i => V i) hWopen hKcpt hcov'
  -- ═══ 逐片截断 `χ_k`（边界片：在 `Ψ_i '' tsupport θ_k` 的邻域上等于 1） ═══
  have hchi : ∀ k : Fin N, ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧ HasCompactSupport χ ∧
      ∀ i : Fin L, j k = some i → tsupport χ ⊆ (Ψ i).target ∧
        ∀ x ∈ tsupport (θ k), x ∈ U → χ ((Ψ i) x) = 1 := by
    intro k
    cases hjk : j k with
    | none =>
        refine ⟨0, contDiff_const, HasCompactSupport.zero, fun i hi => ?_⟩
        exact absurd hi (by simp)
    | some i =>
        have hSk : tsupport (θ k) ⊆ (Ψ i).source := by
          have h := hθs k
          rw [hjk] at h
          exact h.trans (hVsub i)
        have hKc : IsCompact ((Ψ i) '' tsupport (θ k)) :=
          (hθc k).image_of_continuousOn ((hΨcd i).continuousOn.mono hSk)
        have hKsub : (Ψ i) '' tsupport (θ k) ⊆ (Ψ i).target := by
          rintro y ⟨x, hx, rfl⟩
          exact (Ψ i).map_source (hSk hx)
        obtain ⟨Wχ, hWχo, hKWχ, -, χ, hχcd, hχc, hχs, -, -, hχone⟩ :=
          exists_smoothPartitionOfUnity_compact (U := (Ψ i).target) (Ψ i).open_target hKc hKsub
        refine ⟨χ, hχcd, hχc, fun i' hi' => ?_⟩
        have hii : i' = i := (Option.some.inj hi').symm
        subst hii
        exact ⟨hχs, fun x hx _ => hχone _ (hKWχ ⟨x, hx, rfl⟩)⟩
  choose χ hχcd hχc hχspec using hchi
  -- ═══ 逐片：函数 `P_k`、常数、线性性、定量估计、在 `U` 上的逐点公式 ═══
  have hk1 : 1 ≤ m + 1 := by omega
  have hpiece : ∀ k : Fin N,
      ∃ (P : (EuclideanSpace ℝ (Fin n) → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ)),
        (∀ v w : EuclideanSpace ℝ (Fin n) → ℝ, P (v - w) = P v - P w) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ v, ContDiff ℝ (↑(⊤ : ℕ∞)) v →
            HasCompactSupport v → tsupport v ⊆ U →
            ∃ h : MemWkpOn p (m + 1) Set.univ (P v),
              wkpENorm p (m + 1) Set.univ (P v) h
                ≤ ENNReal.ofReal C * extJetENorm p (m + 1) U (iterDeriv v)) ∧
        (∀ v, ∀ x ∈ U, P v x = θ k x * v x) := by
    intro k
    cases hjk : j k with
    | none =>
        -- ── 内部片（笔记 L2621–2625）──
        have hθU : tsupport (θ k) ⊆ U := by
          have h := hθs k
          rw [hjk] at h
          simpa using h
        obtain ⟨C, hC0, hC⟩ := ext_exists_interior_piece_k (n := n) hp1 hUo
          (hθcd k) (hθc k) hθU
        refine ⟨fun v x => θ k x * v x, ?_, ⟨C, hC0, ?_⟩, ?_⟩
        · intro v w
          funext x
          change θ k x * (v x - w x) = θ k x * v x - θ k x * w x
          ring
        · intro v hcd hc hsupp
          have hvU : extMemWkpOnLoc p (m + 1) U v :=
            extMemWkpOnLoc.of_memWkpOn
              (memWkpOn_of_contDiff_of_hasCompactSupport hcd hc p (m + 1) U)
          obtain ⟨h, hle⟩ := hC v hvU
          rw [ext_wkpENormLoc_smooth_eq hp1 hUo hvU hcd hc] at hle
          exact ⟨h, hle⟩
        · intro v x _
          rfl
    | some i =>
        -- ── 边界片（笔记 Step 2，`eq:ch05-统一-反射`）：拉回 → 反射 → 推前 ──
        have hθV : tsupport (θ k) ⊆ V i := by
          have h := hθs k
          rw [hjk] at h
          simpa using h
        -- 三个常数（先于 `v` 取定）
        obtain ⟨C₁, hC₁0, hC₁⟩ :=
          ext_exists_comp_truncation_le_k (n := n) hp1 hp hk1
            (Ψ i).symm ((Ψ i).open_target) (subset_refl _)
            (by rw [OpenPartialHomeomorph.symm_source]; exact hΨscd i)
            (by rw [OpenPartialHomeomorph.symm_target]; exact hΨcd i)
            (hχcd k) (hχc k) (hχspec k i hjk).1
        obtain ⟨C₂, hC₂0, hC₂⟩ :=
          ext_exists_comp_truncation_le_k (n := n) hp1 hp hk1
            (Ψ i) (hVo i) (hVsub i) (hΨcd i) (hΨscd i)
            (hθcd k) (hθc k) hθV
        have hfact0 : 0 ≤ 1 + ∑ jj : Fin (m + 1), |extReflCoeffFixed m jj| *
            ((jj : ℝ) + 1) ^ (1 / p.toReal) := by
          have hnn : 0 ≤ ∑ jj : Fin (m + 1), |extReflCoeffFixed m jj| *
              ((jj : ℝ) + 1) ^ (1 / p.toReal) :=
            Finset.sum_nonneg (fun jj _ => mul_nonneg (abs_nonneg _)
              (Real.rpow_nonneg (by positivity) _))
          linarith
        refine ⟨fun v x => θ k x * (reflectHalfSpace m (extReflCoeffFixed m)
            (fun y => χ k y * v ((Ψ i).symm y))) ((Ψ i) x), ?_, ?_, ?_⟩
        · -- 线性性
          intro v w
          funext x
          have hlin : (fun y => χ k y * (v - w) ((Ψ i).symm y))
              = (fun y => χ k y * v ((Ψ i).symm y))
                - (fun y => χ k y * w ((Ψ i).symm y)) := by
            funext y
            simp only [Pi.sub_apply]
            ring
          show θ k x * (reflectHalfSpace m (extReflCoeffFixed m)
                (fun y => χ k y * (v - w) ((Ψ i).symm y))) ((Ψ i) x)
              = θ k x * (reflectHalfSpace m (extReflCoeffFixed m)
                  (fun y => χ k y * v ((Ψ i).symm y))) ((Ψ i) x)
                - θ k x * (reflectHalfSpace m (extReflCoeffFixed m)
                  (fun y => χ k y * w ((Ψ i).symm y))) ((Ψ i) x)
          rw [hlin, ext_reflectHalfSpace_sub]
          ring
        · -- 定量估计
          refine ⟨C₁ * (1 + ∑ jj : Fin (m + 1), |extReflCoeffFixed m jj| *
            ((jj : ℝ) + 1) ^ (1 / p.toReal)) * C₂,
            mul_nonneg (mul_nonneg hC₁0 hfact0) hC₂0, fun v hcd hc hsupp => ?_⟩
          have hvuniv : MemWkpOn p (m + 1) Set.univ v :=
            memWkpOn_of_contDiff_of_hasCompactSupport hcd hc p (m + 1) Set.univ
          obtain ⟨hw, hwle⟩ := hC₁ v hvuniv
          have hwH : MemWkpOn p (m + 1) {x : EuclideanSpace ℝ (Fin n)
              | 0 ≤ x (lastCoord (n := n))}
              (fun y => χ k y * v ((Ψ i).symm y)) :=
            hw.mono_set (Set.subset_univ _)
          obtain ⟨hR, -, hRle⟩ :=
            ext_reflectHalfSpace_norm_fixed (n := n) (m := m) (p := p) hp1
              (extReflCoeffFixed_spec m) hwH
          obtain ⟨hP, hPle⟩ := hC₂ (reflectHalfSpace m (extReflCoeffFixed m)
            (fun y => χ k y * v ((Ψ i).symm y))) hR
          have hmono : wkpENorm p (m + 1) {x : EuclideanSpace ℝ (Fin n)
                | 0 ≤ x (lastCoord (n := n))} (fun y => χ k y * v ((Ψ i).symm y)) hwH
              ≤ wkpENorm p (m + 1) Set.univ
                  (fun y => χ k y * v ((Ψ i).symm y)) hw :=
            ext_wkpENorm_mono_set (Set.subset_univ _) hw hwH
          have hnorm_eq : wkpENorm p (m + 1) Set.univ v hvuniv
              = extJetENorm p (m + 1) U (iterDeriv v) := by
            have h1 : wkpENorm p (m + 1) Set.univ v hvuniv
                = extJetENorm p (m + 1) Set.univ (iterDeriv v) :=
              extJetENorm_eq_wkpENorm
                (fun is _ => hasWeakDerivMulti_iterDeriv hcd is) hvuniv
            rw [h1, extJetENorm_iterDeriv_eq_of_tsupport_subset hUo.measurableSet hsupp]
          have hconst : C₂ * ((1 + ∑ jj : Fin (m + 1), |extReflCoeffFixed m jj| *
              ((jj : ℝ) + 1) ^ (1 / p.toReal)) * C₁)
              = C₁ * (1 + ∑ jj : Fin (m + 1), |extReflCoeffFixed m jj| *
                ((jj : ℝ) + 1) ^ (1 / p.toReal)) * C₂ := by ring
          refine ⟨hP, ?_⟩
          calc wkpENorm p (m + 1) Set.univ
                  (fun x => θ k x * (reflectHalfSpace m (extReflCoeffFixed m)
                    (fun y => χ k y * v ((Ψ i).symm y))) ((Ψ i) x)) hP
              ≤ ENNReal.ofReal C₂ * wkpENorm p (m + 1) Set.univ
                  (reflectHalfSpace m (extReflCoeffFixed m)
                    (fun y => χ k y * v ((Ψ i).symm y))) hR := hPle
            _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (1 + ∑ jj : Fin (m + 1),
                  |extReflCoeffFixed m jj| * ((jj : ℝ) + 1) ^ (1 / p.toReal)) *
                wkpENorm p (m + 1) {x : EuclideanSpace ℝ (Fin n)
                  | 0 ≤ x (lastCoord (n := n))}
                  (fun y => χ k y * v ((Ψ i).symm y)) hwH) :=
                mul_le_mul' le_rfl hRle
            _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (1 + ∑ jj : Fin (m + 1),
                  |extReflCoeffFixed m jj| * ((jj : ℝ) + 1) ^ (1 / p.toReal)) *
                wkpENorm p (m + 1) Set.univ
                  (fun y => χ k y * v ((Ψ i).symm y)) hw) :=
                mul_le_mul' le_rfl (mul_le_mul' le_rfl hmono)
            _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal (1 + ∑ jj : Fin (m + 1),
                  |extReflCoeffFixed m jj| * ((jj : ℝ) + 1) ^ (1 / p.toReal)) *
                (ENNReal.ofReal C₁ * wkpENorm p (m + 1) Set.univ v hvuniv)) :=
                mul_le_mul' le_rfl (mul_le_mul' le_rfl hwle)
            _ = ENNReal.ofReal (C₁ * (1 + ∑ jj : Fin (m + 1),
                  |extReflCoeffFixed m jj| * ((jj : ℝ) + 1) ^ (1 / p.toReal)) * C₂) *
                wkpENorm p (m + 1) Set.univ v hvuniv := by
                rw [ext_ofReal_mul_three (c := C₁) hC₂0 hfact0 hC₁0, hconst]
            _ = ENNReal.ofReal (C₁ * (1 + ∑ jj : Fin (m + 1),
                  |extReflCoeffFixed m jj| * ((jj : ℝ) + 1) ^ (1 / p.toReal)) * C₂) *
                extJetENorm p (m + 1) U (iterDeriv v) := by rw [hnorm_eq]
        · -- 在 `U` 上的逐点公式
          intro v x hxU
          by_cases hxsupp : x ∈ tsupport (θ k)
          · have hθVi : x ∈ V i := hθV hxsupp
            have hxsrc : x ∈ (Ψ i).source := (hVsub i) hθVi
            have hH : 0 ≤ ((Ψ i) x) (lastCoord (n := n)) := by
              have hxUV : x ∈ U ∩ V i := ⟨hxU, hθVi⟩
              have h := hflat i
              have hmem : (Ψ i) x ∈ (Ψ i) '' (U ∩ V i) := ⟨x, hxUV, rfl⟩
              rw [h] at hmem
              exact le_of_lt hmem.2
            have hχ1 : χ k ((Ψ i) x) = 1 := (hχspec k i hjk).2 x hxsupp hxU
            have hsymm : (Ψ i).symm ((Ψ i) x) = x := (Ψ i).left_inv hxsrc
            have hRval : (reflectHalfSpace m (extReflCoeffFixed m)
                (fun y => χ k y * v ((Ψ i).symm y))) ((Ψ i) x) = v x := by
              simp only [reflectHalfSpace]
              rw [if_pos hH, hχ1, one_mul, hsymm]
            show θ k x * (reflectHalfSpace m (extReflCoeffFixed m)
              (fun y => χ k y * v ((Ψ i).symm y))) ((Ψ i) x) = θ k x * v x
            rw [hRval]
          · have h0 : θ k x = 0 := image_eq_zero_of_notMem_tsupport hxsupp
            show θ k x * (reflectHalfSpace m (extReflCoeffFixed m)
              (fun y => χ k y * v ((Ψ i).symm y))) ((Ψ i) x) = θ k x * v x
            rw [h0, zero_mul, zero_mul]
  -- ═══ 取定逐片的 `P_k`、常数，组装 `E₀` 与常数打包 ═══
  choose P hPlin hPnorm hPeq using hpiece
  choose Ck hCk0 hCk using hPnorm
  set Ctot : ℝ := (∑ k : Fin N, Ck k) + 1 with hCtotdef
  have hCtot0 : 0 < Ctot := by
    rw [hCtotdef]
    have h1 : (0 : ℝ) ≤ ∑ k : Fin N, Ck k := Finset.sum_nonneg (fun k _ => hCk0 k)
    linarith
  refine ⟨fun v x => ∑ k : Fin N, P k v x, Ctot, hCtot0, ?_, ?_, ?_⟩
  · intro v hcd hc hsupp
    have hPex : ∀ k : Fin N, ∃ h : MemWkpOn p (m + 1) Set.univ (P k v),
        wkpENorm p (m + 1) Set.univ (P k v) h
          ≤ ENNReal.ofReal (Ck k) * extJetENorm p (m + 1) U (iterDeriv v) :=
      fun k => hCk k v hcd hc hsupp
    choose hP hPle using hPex
    have hsumMem : MemWkpOn p (m + 1) Set.univ
        (fun x => ∑ k : Fin N, P k v x) :=
      ext_memWkpOn_sum Finset.univ (fun k => P k v) (fun k _ => hP k)
    refine ⟨hsumMem, ?_⟩
    refine (ext_wkpENorm_finset_sum_le_k (n := n) hp1 Finset.univ (g := hP)
      hsumMem).trans ?_
    have h2 : (∑ k : Fin N, wkpENorm p (m + 1) Set.univ (P k v) (hP k))
        ≤ ∑ k : Fin N, ENNReal.ofReal (Ck k) *
            extJetENorm p (m + 1) U (iterDeriv v) :=
      Finset.sum_le_sum (fun k _ => hPle k)
    refine h2.trans ?_
    rw [← Finset.sum_mul]
    have hsumC : ENNReal.ofReal (∑ k : Fin N, Ck k)
        = ∑ k : Fin N, ENNReal.ofReal (Ck k) :=
      ENNReal.ofReal_sum_of_nonneg (fun k _ => hCk0 k)
    rw [← hsumC]
    refine mul_le_mul' ?_ le_rfl
    have hle : (∑ k : Fin N, Ck k) ≤ Ctot := by
      rw [hCtotdef]
      linarith
    exact ENNReal.ofReal_le_ofReal hle
  · -- `E₀ v = v` 于 `U`（逐点）
    intro v x hxU
    have hxsum : ∑ k : Fin N, θ k x = 1 := hθsum x (subset_closure hxU)
    show (∑ k : Fin N, P k v x) = v x
    calc (∑ k : Fin N, P k v x) = ∑ k : Fin N, θ k x * v x :=
          Finset.sum_congr rfl (fun k _ => hPeq k v x hxU)
      _ = (∑ k : Fin N, θ k x) * v x := (Finset.sum_mul ..).symm
      _ = 1 * v x := by rw [hxsum]
      _ = v x := one_mul _
  · -- 线性性
    intro v w
    funext x
    show (∑ k : Fin N, P k (v - w) x) = (∑ k : Fin N, P k v x) - (∑ k : Fin N, P k w x)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact congrFun (hPlin k v w) x

/-! ## 6. 剩余缺口：为什么 `E₀` 还不足以证成主定理

本节只作说明，不含代码。

### 6.1 已交付的两块原料

* `ext_exists_E0_norm`：`E₀` 的显式公式、线性性、定量估计与 `EqOn`；
* `ext_exists_density_seq_norm`：带范数跟踪的定量密度序列。

### 6.2 `E₀` 的定量估计为什么只在 `tsupport v ⊆ U` 上成立

`E₀` 的边界片是 `θ_k·(R ∘ Ψ_i)`，其中 `R = reflect(χ_k·(v ∘ Ψ_i^{-1}))`。
估计链条为（`ext_exists_E0_norm` 的证明）：

```
‖θ_k·(R∘Ψ_i)‖_{W^{k,p}(ℝⁿ)}
  ≤ C₂ ‖R‖_{W^{k,p}(ℝⁿ)} ≤ C₂·C_refl ‖χ_k·(v∘Ψ_i^{-1})‖_{W^{k,p}(H)}
  ≤ C₂·C_refl·C₁ ‖v‖_{W^{k,p}(ℝⁿ)}；
```

最后一步把 `‖v‖_{W^{k,p}(ℝⁿ)}` 换成 `‖v‖_{W^{k,p}(U)}` 时用到了
`tsupport v ⊆ U`（`extJetENorm_iterDeriv_eq_of_tsupport_subset`）。
若 `v` 在 `U` 外有值，`v∘Ψ_i^{-1}` 在 `{y_t < 0}` 一侧的取值会进入估计，
而 `‖v‖_{W^{k,p}(U)}` 控制不了它们。

### 6.3 主定理的 Cauchy 路线需要「支撑含于 `U` 的密度序列」，而它不存在

按任务书设想，主定理应由「`E₀ v_m` 在 `W^{k,p}(ℝⁿ)` 中 Cauchy」得到。
但这要求对差 `v_m − v_l` 用 `E₀` 的估计，即要求 `tsupport (v_m − v_l) ⊆ U`。
**`k ≥ 1` 时这样的密度序列一般不存在**：`C_c^∞(U)` 在 `W^{k,p}(U)` 中不稠密，
其闭包是 `W^{k,p}_0(U)`。反例（与 `Approximation.lean` 定理 2 的注相同）：
`U = B(0,1)`、`u ≡ 1`，则 `u ∈ W^{k,p}(U)`（`memWkpOn_const`，`volume U < ∞`），
但若 `v_m ∈ C_c^∞(U)` 使 `‖v_m − u‖_{W^{k,p}(U)} → 0`，则由 `U` 上有界区域的
Poincaré 不等式 `‖v_m‖_{L^p(U)} ≤ C‖∇v_m‖_{L^p(U)} → 0`，与 `v_m → 1` 矛盾
（`(volume U)^{1/p} > 0`）。

`S03d`／`S04o` 的密度序列（`memWkpOn_exists_contDiffOn_approx` →
`memWkpOn_exists_contDiff_approx_seq_jet`）的逼近函数是
`v = Σ_o ζ_o v_o`，其中边界片的 `ζ_o` 支撑在 `∂U` 附近的球内，
故 `tsupport v ⊄ U`；这不是形式化选择，而是 Evans 的逼近定理本身的性质
（Evans 用的是 `u_m ∈ C^∞(\overline U)`，只要求「直到边界光滑」，不要求在 `U` 内有支撑）。

### 6.4 正确的补法（两条，均需新砖）

1. **把 `E₀` 的定义域改成 `C^∞(\overline U)` 并让估计只看到 `U` 上的值**。
   做法：边界片不再用 `χ_k·(v∘Ψ_i^{-1})`（它在 `{y_t<0}` 一侧也取值），
   而用 `w := (y ↦ if 0 ≤ y_t then χ_k y * v (Ψ_i^{-1} y) else 0)`，
   即**半空间版本**：只需 `w ∈ W^{k,p}(H)`，而 `H` 上的积分经换元只落在
   `U ∩ V_i`（超平面 `{y_t = 0}` 是零测集）。缺的砖是「半空间上的复合估计」
   （现有 `ext_exists_wkpENormLoc_comp_le_kck` 只对开集卡成立）；
   同时需要 `v` 在 `Ū` 的某个开邻域上 `C^∞`（`ContDiffOn`），
   而密度序列取自 `Approximation.exists_contDiffOn_approx_memWkp`（对任意开集成立），
   它给的正是「`U` 上光滑」的逼近，且 `‖D^α u_m‖_{L^p(U)}` 被控。
   注意该定理的逼近函数**不紧支撑**，故 `E₀` 的半空间版本必须不用紧支撑。
2. **或走逐片组装路线**（`S04l` §3.1–3.3）：用 `S04m` 的黏合
   （`ext_memWkpOn_of_gluing`）把 `(θ·u)∘Ψ^{-1}` 粘成 `Ω = target ∩ {y_t>0}`
   上的局部 `W^{k,p}` 函数，再用 `S04i` §7 的平移绕法得到「达到边界」的反射，
   最后拉回求和。这条路不需要 `E₀` 的线性性，也不需要密度序列的范数界，
   但需要 300–450 行的黏合与 150–200 行的平移反射。

两条都比本文件的 `E₀` 定量估计更重；本文件已把 `E₀` 的公式、线性性、
逐片估计与常数打包全部做完，剩下的只是「把边界片换成半空间版本」这一处分析砖。
-/

end LeanProject.PDE
