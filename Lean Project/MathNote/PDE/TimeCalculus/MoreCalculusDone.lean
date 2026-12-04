import MathNote.PDE.TimeCalculus.VStarSetIntegral

/-!
# Evans §5.9 `moreCalculus`：`C([0,T];L²)` 代表元的构造（路线 B）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更多微积分`）。

本文件按 `VStarSetIntegral.lean` 末尾 docstring 的**路线 B**（弱连续 + 范数连续，
不走时间磨光）关闭 `moreCalculus`：

1. `moreCalculus_data`：由 `osp_w1pTime_calculus` 在 `X = V* = H1ZeroSpace Ω →L[ℝ] ℝ`
   上取 `V*` 值曲线的连续代表元 `Vt`（`Vt =ᵐ ι ∘ U`，`U t = h1zMkTime Ω (u t)`），
   再由 `h1z_exists_ac_rep_l2Sq` 取 `‖⟦u⟧‖²` 的 `AC` 代表元 `G`；
2. `mcGood`：好点集 `S = {t ∈ (0,T) : u t ∈ H¹₀, G t = ‖⟦u t⟧‖², Vt t = ι(u t)}`，满测；
3. `mcGood_norm_sub_sq`：好点上 `‖⟦u t⟧ - ⟦u s⟧‖² = G t + G s - 2 (Vt t)(u s)`；
4. `mcGood_continuous`：好点上 `t ↦ ⟦u t⟧` 连续（本文件的第一交付）。

注：`Vt` 的构造是纯编码搬运——`osp_w1pTime_calculus` 对任意 Banach 空间 `X`
（只要求 `CompleteSpace X`）成立，`V*` 是 Banach 空间，故可直接实例化；
`HasWeakDerivTime` 与 `MemLpTime` 两条前提分别由
`h1z_gelfand_hasWeakDerivTime`、`h1z_memLpTime_vstarRep` 提供。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE
namespace otherSpaces

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}

/-- **`moreCalculus` 的数据层**：`V*` 值连续代表元 `Vt` 与能量函数 `G`。

* `Vt : ℝ → V*` 在 `[0,T]` 上连续、在 `(0,T)` 上 a.e. 等于 `ι ∘ U`
  （`U t = h1zMkTime Ω (u t)`、`ι = osp_gelfandEmbed`），且满足 `V*` 值的
  微积分基本定理 `Vt t = Vt s + ∫_s^t F`（`F = ospVStarDerivCurve Ω v`）；
* `G : ℝ → ℝ` 在 `[0,T]` 上绝对连续、a.e. 等于 `h1zL2Sq Ω u = ‖⟦u⟧‖²`、
  a.e. 导数 `G' = 2 v(u)`。 -/
theorem moreCalculus_data (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v) :
    ∃ Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ), MemCTime T Vt ∧
      (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
        =ᵐ[volume.restrict (Set.Ioo 0 T)] Vt ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        Vt t = Vt s + ∫ τ in s..t, ospVStarDerivCurve Ω v τ) ∧
      AbsolutelyContinuousOnInterval Vt 0 T ∧
      (∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → HasDerivAt Vt (ospVStarDerivCurve Ω v t) t) ∧
      ∃ G : ℝ → ℝ, ContinuousOn G (Set.Icc 0 T) ∧
        AbsolutelyContinuousOnInterval G 0 T ∧
        G =ᵐ[volume.restrict (Set.Ioo 0 T)] h1zL2Sq (n := n) Ω u ∧
        (∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → HasDerivAt G (2 * v t (u t)) t) := by
  classical
  obtain ⟨Vt, hC, heq, hFTC, hAC, hder, -⟩ :=
    osp_w1pTime_calculus (X := H1ZeroSpace Ω →L[ℝ] ℝ) hT (p := 2) (by norm_num) (by simp)
      (h1z_gelfand_memW1pTime hu hv hderiv)
      (h1z_gelfand_hasWeakDerivTime hu hv hderiv)
      (h1z_memLpTime_vstarRep hv)
  have hFTC' : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      Vt t = Vt s + ∫ τ in s..t, ospVStarDerivCurve Ω v τ := by
    intro s t hs hst htT
    simpa only [ospVStarDerivCurve_apply] using hFTC s t hs hst htT
  have hder' : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T →
      HasDerivAt Vt (ospVStarDerivCurve Ω v t) t := by
    filter_upwards [hder] with t ht hmem
    simpa only [ospVStarDerivCurve_apply] using ht hmem
  obtain ⟨G, hGac, hGae, hGder⟩ :=
    h1z_exists_ac_rep_l2Sq (T := T) hT hu hv hderiv (Vt := Vt) heq hAC hder'
  have hGcont : ContinuousOn G (Set.Icc 0 T) := by
    have h := hGac.continuousOn
    rwa [Set.uIcc_of_le hT.le] at h
  exact ⟨Vt, hC, heq, hFTC', hAC, hder', G, hGcont, hGac, hGae, hGder⟩

/-- **好点集** `S`：`t ∈ (0,T)` 且

* `u t ∈ H¹₀(Ω)`（`MemWkp0On 2 1 Ω (u t)`）；
* `G t = ‖⟦u t⟧‖²`（`h1zL2Sq Ω u t`）；
* `Vt t = ι (h1zMkTime Ω (u t))`（`Vt` 在该时刻确实等于 `u t` 的 Gelfand 嵌入）。

`mcGood_ae` 证明它满测；`mcGood_norm_sub_sq` 与 `mcGood_continuous` 说明
`t ↦ ⟦u t⟧` 在 `S` 上连续。 -/
noncomputable def mcGood (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (G : ℝ → ℝ)
    (Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)) : Set ℝ :=
  {t | t ∈ Set.Ioo 0 T ∧ MemWkp0On 2 1 Ω (u t) ∧
    G t = h1zL2Sq (n := n) Ω u t ∧
    Vt t = osp_gelfandEmbed Ω (h1zMkTime Ω (u t))}

/-- **好点集满测**。 -/
theorem mcGood_ae {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {G : ℝ → ℝ}
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)} (hu : MemL2H1ZeroTime Ω T u)
    (hGae : G =ᵐ[volume.restrict (Set.Ioo 0 T)] h1zL2Sq (n := n) Ω u)
    (hVtae : (fun t => osp_gelfandEmbed Ω (h1zMkTime Ω (u t)))
      =ᵐ[volume.restrict (Set.Ioo 0 T)] Vt) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), t ∈ mcGood Ω T u G Vt := by
  filter_upwards [hu.1, hGae, hVtae.symm, ae_restrict_mem measurableSet_Ioo]
    with t h1 h2 h3 h4
  exact ⟨h4, h1, h2, h3⟩

/-- **好点集稠密**：`S` 在 `[0,T]` 的每个点附近都有点（因为它满测）。 -/
theorem mcGood_dense {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {G : ℝ → ℝ}
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)} (hT : 0 < T)
    (hS : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), t ∈ mcGood Ω T u G Vt)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ mcGood Ω T u G Vt, |s - t₀| < δ := by
  classical
  -- 好点集的补集（在 `(0,T)` 内）是零测集
  have hSglob : ∀ᵐ t ∂volume, t ∈ Set.Ioo 0 T → t ∈ mcGood Ω T u G Vt :=
    (ae_restrict_iff' measurableSet_Ioo).mp hS
  have hcompl : ∀ᵐ t ∂volume, t ∉ ((Set.Ioo 0 T) \ mcGood Ω T u G Vt) := by
    filter_upwards [hSglob] with t ht hmem
    exact hmem.2 (ht hmem.1)
  have hnull : volume ((Set.Ioo 0 T) \ mcGood Ω T u G Vt) = 0 := by
    have h := (ae_iff (p := fun t => t ∉ ((Set.Ioo 0 T) \ mcGood Ω T u G Vt))).mp hcompl
    simpa only [not_not, Set.ofPred_mem_eq] using h
  -- 取一个含于 `(t₀-δ, t₀+δ) ∩ (0,T)` 的区间
  set a : ℝ := max 0 (t₀ - δ / 2) with hadef
  set b : ℝ := min T (t₀ + δ / 2) with hbdef
  have ha0 : 0 ≤ a := le_max_left _ _
  have hbT : b ≤ T := min_le_left _ _
  have hab : a < b := by
    rw [hadef, hbdef]
    rcases lt_or_eq_of_le ht₀.2 with hlt | heq
    · exact lt_of_le_of_lt (max_le ht₀.1 (by linarith)) (lt_min hlt (by linarith))
    · rw [heq]
      have hmin : min T (T + δ / 2) = T := min_eq_left (by linarith)
      rw [hmin]
      exact max_lt hT (by linarith)
  by_contra hcon
  push Not at hcon
  have hsub : Set.Ioo a b ⊆ (Set.Ioo 0 T) \ mcGood Ω T u G Vt := by
    intro s hsab
    refine ⟨⟨lt_of_le_of_lt ha0 hsab.1, lt_of_lt_of_le hsab.2 hbT⟩, ?_⟩
    intro hsS
    have h1 : t₀ - δ / 2 < s := lt_of_le_of_lt (le_max_right _ _) hsab.1
    have h2 : s < t₀ + δ / 2 := lt_of_lt_of_le hsab.2 (min_le_right _ _)
    have habs : |s - t₀| < δ := by
      rw [abs_lt]
      constructor <;> linarith
    linarith [hcon s hsS]
  have hzero : volume (Set.Ioo a b) = 0 := measure_mono_null hsub hnull
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero
  linarith

/-- **好点上的范数平方恒等式**：
`‖⟦u t⟧ - ⟦u s⟧‖² = G t + G s - 2 (Vt t)(u s)`。

证明只用 `Vt t = ι(u t)`（`t ∈ S`）与 `G = ‖⟦u·⟧‖²`（`s,t ∈ S`），
再用 `norm_sub_sq_real` 展开。 -/
theorem mcGood_norm_sub_sq {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {G : ℝ → ℝ}
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    {s t : ℝ} (hs : s ∈ mcGood Ω T u G Vt) (ht : t ∈ mcGood Ω T u G Vt) :
    ‖h1zToL2 Ω (h1zMkTime Ω (u t)) - h1zToL2 Ω (h1zMkTime Ω (u s))‖ ^ 2
      = G t + G s - 2 * (Vt t (h1zMkTime Ω (u s))) := by
  have hvt : Vt t = osp_gelfandEmbed Ω (h1zMkTime Ω (u t)) := ht.2.2.2
  have h1 : G t = ‖h1zToL2 Ω (h1zMkTime Ω (u t))‖ ^ 2 := by
    simpa only [h1zL2Sq] using ht.2.2.1
  have h2 : G s = ‖h1zToL2 Ω (h1zMkTime Ω (u s))‖ ^ 2 := by
    simpa only [h1zL2Sq] using hs.2.2.1
  rw [hvt, osp_gelfandEmbed_apply, norm_sub_sq_real, ← h1, ← h2]
  ring

/-- **第 1 步：好点上 `t ↦ ⟦u t⟧` 连续**。

对 `s ∈ S` 与 `ε > 0` 给出 `δ > 0`，使 `t ∈ S`、`|t - s| < δ` 时
`‖⟦u t⟧ - ⟦u s⟧‖ < ε`。

证明：由 `mcGood_norm_sub_sq`，`‖⟦u t⟧ - ⟦u s⟧‖² = G t + G s - 2 (Vt t)(u s)`；
右端是 `t` 的连续函数（`G` 连续、`Vt` 在 `V*` 中连续、求值 `W ↦ W(u s)` 连续），
在 `t = s` 处取值 `G s + G s - 2 (Vt s)(u s) = 2‖⟦u s⟧‖² - 2‖⟦u s⟧‖² = 0`。
故 `‖⟦u t⟧ - ⟦u s⟧‖² → 0`，取平方根即得。 -/
theorem mcGood_continuous {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {G : ℝ → ℝ}
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hGcont : ContinuousOn G (Set.Icc 0 T)) (hVtC : MemCTime T Vt)
    {s : ℝ} (hs : s ∈ mcGood Ω T u G Vt) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ mcGood Ω T u G Vt, |t - s| < δ →
        ‖h1zToL2 Ω (h1zMkTime Ω (u t)) - h1zToL2 Ω (h1zMkTime Ω (u s))‖ < ε := by
  intro ε hε
  obtain ⟨hs1, hs2⟩ := hs.1.1, hs.1.2
  have hGs : ContinuousAt G s := hGcont.continuousAt (Icc_mem_nhds hs1 hs2)
  have hVts : ContinuousAt Vt s := hVtC.continuousAt (Icc_mem_nhds hs1 hs2)
  have hFs : ContinuousAt (fun t => (Vt t) (h1zMkTime Ω (u s))) s :=
    hVts.clm_apply continuousAt_const
  have hRHS : ContinuousAt (fun t => G t + G s - 2 * ((Vt t) (h1zMkTime Ω (u s)))) s :=
    (hGs.add continuousAt_const).sub (hFs.const_mul 2)
  obtain ⟨δ, hδ, hδle⟩ := (Metric.continuousAt_iff.mp hRHS) (ε ^ 2) (by positivity)
  -- `s` 处的值
  have hval : (Vt s) (h1zMkTime Ω (u s)) = ‖h1zToL2 Ω (h1zMkTime Ω (u s))‖ ^ 2 := by
    rw [hs.2.2.2, osp_gelfandEmbed_apply, real_inner_self_eq_norm_sq]
  have hGsq : G s = ‖h1zToL2 Ω (h1zMkTime Ω (u s))‖ ^ 2 := by
    simpa only [h1zL2Sq] using hs.2.2.1
  have hzero : G s + G s - 2 * ((Vt s) (h1zMkTime Ω (u s))) = 0 := by
    rw [hval]
    linarith
  refine ⟨δ, hδ, fun t ht hdist => ?_⟩
  have hclose : |G t + G s - 2 * ((Vt t) (h1zMkTime Ω (u s)))| < ε ^ 2 := by
    have h := hδle (by simpa [Real.dist_eq] using hdist)
    simpa only [Real.dist_eq, hzero, sub_zero] using h
  have hid := mcGood_norm_sub_sq (T := T) hs ht
  have hnn : 0 ≤ G t + G s - 2 * ((Vt t) (h1zMkTime Ω (u s))) := by
    rw [← hid]; positivity
  have hsq : ‖h1zToL2 Ω (h1zMkTime Ω (u t)) - h1zToL2 Ω (h1zMkTime Ω (u s))‖ ^ 2
      < ε ^ 2 := by
    rw [← hid, abs_of_nonneg (by positivity)] at hclose
    exact hclose
  nlinarith [norm_nonneg (h1zToL2 Ω (h1zMkTime Ω (u t))
    - h1zToL2 Ω (h1zMkTime Ω (u s)))]

/-- **第 2a 步：Chebyshev 选点（局部积分版本）**。

记 `g t := ‖h1zMkTime Ω (u t)‖²`（在 `(0,T)` 上可积：`h1z_integrable_norm_sq_h1zMkTime`）、
`I := (max 0 (t₀ - d/2), min T (t₀ + d/2))`、`M := ∫_I g`。则存在 `s ∈ S`，
`|s - t₀| < d` 且 `g s ≤ 4M/d + 1`。

**为什么用局部积分 `M` 而不用全局 `∫_0^T g`**：`2b` 的 Cauchy 估计要的是
`‖W s‖ · ∫_{[s,t]} ‖v‖ → 0`；只有 `M = M(d) → 0`（`d → 0`，原函数连续性）才能把
`√(4M/d) · √d · ‖v‖_{L²} = 2√M ‖v‖` 压到 0。用全局常数只能得到常数级界，不够。

证明：`I ⊆ (0,T)`、`|I| ≥ d/2`（`a + d/2 ≤ b`）、`I ⊆ (t₀-d, t₀+d)`。若 `I ∩ S` 上
处处 `g > K := 4M/d + 1`，则由 `S` 满测得 `g > K` 关于 `volume.restrict I` 几乎处处成立，
故 `K·|I| ≤ ∫_I g = M`；但 `K·|I| ≥ (4M/d)(d/2) = 2M > M`（当 `M ≥ 0`），矛盾。 -/
theorem mcGood_exists_control {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {G : ℝ → ℝ}
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hS : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), t ∈ mcGood Ω T u G Vt)
    (hu : MemL2H1ZeroTime Ω T u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {d : ℝ} (hd : 0 < d) (hdT : d ≤ T) :
    ∃ s ∈ mcGood Ω T u G Vt, |s - t₀| < d ∧
      ‖h1zMkTime Ω (u s)‖ ^ 2 ≤
        4 * (∫ t in Set.Ioo (max 0 (t₀ - d / 2)) (min T (t₀ + d / 2)),
              ‖h1zMkTime Ω (u t)‖ ^ 2) / d + 1 := by
  classical
  set g : ℝ → ℝ := fun t => ‖h1zMkTime Ω (u t)‖ ^ 2 with hg
  have hgint : Integrable g (volume.restrict (Set.Ioo 0 T)) :=
    h1z_integrable_norm_sq_h1zMkTime hu
  have hgnn : ∀ t, 0 ≤ g t := fun t => by rw [hg]; positivity
  set a : ℝ := max 0 (t₀ - d / 2) with ha
  set b : ℝ := min T (t₀ + d / 2) with hb
  have ha0 : 0 ≤ a := le_max_left _ _
  have hbT : b ≤ T := min_le_left _ _
  have hab : a < b := by
    rw [ha, hb]
    rcases lt_or_eq_of_le ht₀.2 with hlt | heq
    · exact lt_of_le_of_lt (max_le ht₀.1 (by linarith)) (lt_min hlt (by linarith))
    · rw [heq]
      have hmin : min T (T + d / 2) = T := min_eq_left (by linarith)
      rw [hmin]
      exact max_lt (by linarith) (by linarith)
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 T := fun x hx =>
    ⟨lt_of_le_of_lt ha0 hx.1, lt_of_lt_of_le hx.2 hbT⟩
  -- 长度下界 `d/2 ≤ b - a`
  have haT : a ≤ T - d / 2 := by
    rw [ha]
    exact max_le (by linarith) (by linarith [ht₀.2])
  have hat₀ : a ≤ t₀ := by
    rw [ha]
    exact max_le ht₀.1 (by linarith)
  have hbge : a + d / 2 ≤ b := by
    rw [hb]
    exact le_min (by linarith) (by linarith)
  have hlen : d / 2 ≤ b - a := by linarith
  -- 局部积分 `M`
  set M : ℝ := ∫ t in Set.Ioo a b, g t with hM
  have hMnn : 0 ≤ M := by
    rw [hM]
    exact integral_nonneg hgnn
  set K : ℝ := 4 * M / d + 1 with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  by_contra hcon
  have hcon' : ∀ s, s ∈ mcGood Ω T u G Vt → |s - t₀| < d → g s ≤ K → False := by
    intro s hsS hdist hle
    exact hcon ⟨s, hsS, hdist, by simpa only [hg, hM, hK, ha, hb] using hle⟩
  have hgt : ∀ s ∈ Set.Ioo a b, s ∈ mcGood Ω T u G Vt → K < g s := by
    intro s hsI hsS
    have hdist : |s - t₀| < d := by
      have h1 : t₀ - d / 2 < s := lt_of_le_of_lt (le_max_right 0 (t₀ - d / 2)) hsI.1
      have h2 : s < t₀ + d / 2 :=
        lt_of_lt_of_le hsI.2 (min_le_right T (t₀ + d / 2))
      rw [abs_lt]
      constructor <;> linarith
    by_contra hle
    exact hcon' s hsS hdist (not_lt.mp hle)
  -- `g > K` 在 `I` 上几乎处处
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), K < g t := by
    have hSglob : ∀ᵐ t ∂volume, t ∈ Set.Ioo 0 T → t ∈ mcGood Ω T u G Vt :=
      (ae_restrict_iff' measurableSet_Ioo).mp hS
    have hS' : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), t ∈ mcGood Ω T u G Vt := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hSglob] with t ht hmem
      exact ht (hsub hmem)
    filter_upwards [hS', ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact hgt t hmem ht
  -- 积分下界 `K·(b-a) ≤ ∫_I g = M`
  have hI_int : Integrable g (volume.restrict (Set.Ioo a b)) :=
    hgint.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hconst_int : Integrable (fun _ : ℝ => K) (volume.restrict (Set.Ioo a b)) :=
    @integrable_const ℝ ℝ _ (volume.restrict (Set.Ioo a b)) _ hfin K
  have hmono : (∫ t, K ∂(volume.restrict (Set.Ioo a b)))
      ≤ ∫ t, g t ∂(volume.restrict (Set.Ioo a b)) :=
    integral_mono_ae hconst_int hI_int
      (by filter_upwards [hae] with t ht; exact le_of_lt ht)
  rw [integral_const] at hmono
  have hvol : (volume.restrict (Set.Ioo a b)).real Set.univ = b - a := by
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
  rw [hvol, smul_eq_mul] at hmono
  have hle : (b - a) * K ≤ M := hmono
  have hbignn : 0 ≤ K := le_of_lt hKpos
  have hdK : d / 2 * K ≤ (b - a) * K := mul_le_mul_of_nonneg_right hlen hbignn
  have hKval : d / 2 * K = 2 * M + d / 2 := by
    rw [hK]
    field_simp
    ring
  linarith

/-- **第 2a 步（序列形式）**：对任意步长序列 `d n > 0`、`d n ≤ T`、`d n → 0`，
存在好点序列 `s n → t₀`，`|s n - t₀| < d n`，且
`‖W (s n)‖² ≤ 4 M n / d n + 1`（`M n := ∫_{(t₀-d n/2, t₀+d n/2)∩(0,T)} ‖W‖²`）。

`2b` 将用 `d n = min (1/(n+1)) (T/2)`（于是 `4M n/d n + 1 ≤ 4M n (n+1) + 1`，量级 `O(n·M n)`），
并把 `M n → 0` 作为原函数连续性单独证明——这正是 Cauchy 估计里 `2√(M n)·‖v‖_{L²}` 的来源。 -/
theorem mcGood_exists_seq {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {G : ℝ → ℝ}
    {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hS : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), t ∈ mcGood Ω T u G Vt)
    (hu : MemL2H1ZeroTime Ω T u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (hdT : ∀ n, d n ≤ T) (hd0 : Tendsto d atTop (𝓝 0)) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ mcGood Ω T u G Vt) ∧
      Tendsto s atTop (𝓝 t₀) ∧
      (∀ n, |s n - t₀| < d n) ∧
      (∀ n, ‖h1zMkTime Ω (u (s n))‖ ^ 2 ≤
        4 * (∫ t in Set.Ioo (max 0 (t₀ - d n / 2)) (min T (t₀ + d n / 2)),
              ‖h1zMkTime Ω (u t)‖ ^ 2) / d n + 1) := by
  classical
  choose s hsS hdist hnorm using fun n : ℕ =>
    mcGood_exists_control (T := T) (t₀ := t₀) (d := d n) hS hu ht₀ (hd n) (hdT n)
  refine ⟨s, hsS, ?_, hdist, hnorm⟩
  have hstep : ∀ n : ℕ, |s n - t₀| ≤ d n := fun n => (hdist n).le
  have htend : Tendsto (fun n : ℕ => |s n - t₀|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg _) hstep hd0
  have h1 : Tendsto (fun n : ℕ => s n - t₀) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs, sub_zero] using htend
  have h2 : Tendsto (fun n : ℕ => (s n - t₀) + t₀) atTop (𝓝 (0 + t₀)) :=
    h1.add (tendsto_const_nhds (x := t₀))
  simpa only [sub_add_cancel, zero_add] using h2

/-- **第 2b-1 步：局部积分 `M(d) → 0`（原函数连续性）**。

记 `g t := ‖h1zMkTime Ω (u t)‖²`。则
`∫_{Ioo (max 0 (t₀-d/2)) (min T (t₀+d/2))} g → 0`（`d → 0⁺`）。

证明：`g` 在 `Ioo 0 T` 上可积，`Icc 0 T \ Ioo 0 T ⊆ {0,T}` 零测，故 `g` 在 `Icc 0 T`
上可积；由 `intervalIntegral.continuousOn_primitive_interval`，原函数
`Ψ s = ∫_0^s g` 在 `[0,T]` 上连续。而
`∫_{Ioo a b} g = ∫_{Ioc a b} g = ∫_a^b g = Ψ b - Ψ a`（`a ≤ b`），
`a = max 0 (t₀-d/2) → t₀`、`b = min T (t₀+d/2) → t₀`（`d → 0⁺`，用 `ht₀`），
故差 → `Ψ t₀ - Ψ t₀ = 0`。 -/
theorem mcGood_localIntegral_tendsto_zero {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hT : 0 < T) (hu : MemL2H1ZeroTime Ω T u) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    Tendsto (fun d : ℝ => ∫ t in Set.Ioo (max 0 (t₀ - d / 2)) (min T (t₀ + d / 2)),
        ‖h1zMkTime Ω (u t)‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  set g : ℝ → ℝ := fun t => ‖h1zMkTime Ω (u t)‖ ^ 2 with hg
  have hgint : Integrable g (volume.restrict (Set.Ioo 0 T)) :=
    h1z_integrable_norm_sq_h1zMkTime hu
  -- (1) `g` 在 `Icc 0 T` 上可积（端点 `{0,T}` 零测）
  have hnull : volume ((Set.Icc (0:ℝ) T) \ Set.Ioo 0 T) = 0 := by
    apply measure_mono_null _ (show volume (({0, T} : Set ℝ)) = 0 from ?_)
    · intro x hx
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢
      by_cases h0 : 0 < x
      · right
        by_contra hT'
        exact hx.2 ⟨h0, lt_of_le_of_ne hx.1.2 hT'⟩
      · left
        linarith [hx.1.1]
    · exact measure_union_null Real.volume_singleton Real.volume_singleton
  have hae : (Set.Icc (0:ℝ) T : Set ℝ) ≤ᵐ[volume] Set.Ioo 0 T := by
    rw [MeasureTheory.ae_subset]
    exact hnull
  have hgIcc : Integrable g (volume.restrict (Set.Icc 0 T)) :=
    hgint.mono_measure (Measure.restrict_mono' hae le_rfl)
  -- (2) 原函数在 `[0,T]` 上连续
  have hΨcont : ContinuousOn (fun s : ℝ => ∫ t in (0)..s, g t) (Set.Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := (0:ℝ)) (b := T) (f := g) (by rwa [Set.uIcc_of_le hT.le])
    rwa [Set.uIcc_of_le hT.le] at h
  -- (3) 集合积分 = 原函数差
  have hkey : ∀ d : ℝ, 0 < d → d ≤ T →
      (∫ t in Set.Ioo (max 0 (t₀ - d / 2)) (min T (t₀ + d / 2)), g t)
        = (∫ t in (0)..(min T (t₀ + d / 2)), g t)
            - ∫ t in (0)..(max 0 (t₀ - d / 2)), g t := by
    intro d hd hdT
    set a : ℝ := max 0 (t₀ - d / 2) with ha
    set b : ℝ := min T (t₀ + d / 2) with hb
    have ha0 : 0 ≤ a := le_max_left _ _
    have haT : a ≤ T := by
      rw [ha]
      exact max_le (le_of_lt hT) (by linarith [ht₀.2])
    have hab : a ≤ b := by
      have a_le : a ≤ t₀ := by
        rw [ha]
        exact max_le ht₀.1 (by linarith)
      have t_le_b : t₀ ≤ b := by
        rw [hb]
        exact le_min ht₀.2 (by linarith)
      exact le_trans a_le t_le_b
    have hbT : b ≤ T := by
      rw [hb]
      exact min_le_left _ _
    have hsub1 : Set.uIoc (0:ℝ) a ⊆ Set.Icc 0 T := by
      intro x hx
      rw [Set.uIoc_of_le ha0] at hx
      exact ⟨le_of_lt hx.1, le_trans hx.2 haT⟩
    have hsub2 : Set.uIoc a b ⊆ Set.Icc 0 T := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      exact ⟨le_trans ha0 (le_of_lt hx.1), le_trans hx.2 hbT⟩
    have hII1 : IntervalIntegrable g volume 0 a := by
      rw [intervalIntegrable_iff]
      exact Integrable.mono_measure hgIcc (Measure.restrict_mono hsub1 le_rfl)
    have hII2 : IntervalIntegrable g volume a b := by
      rw [intervalIntegrable_iff]
      exact Integrable.mono_measure hgIcc (Measure.restrict_mono hsub2 le_rfl)
    have h1 : (∫ t in Set.Ioo a b, g t) = ∫ t in a..b, g t := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    have h3 : (∫ t in a..b, g t) = (∫ t in (0)..b, g t) - ∫ t in (0)..a, g t := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals hII1 hII2
      linarith
    linarith [h1, h3]
  -- (4) `a d → t₀`、`b d → t₀`（在 `𝓝[Icc 0 T] t₀` 中）
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hhalf : Tendsto (fun d : ℝ => d / 2) (𝓝[>] (0:ℝ)) (𝓝 (0 / 2)) :=
    hid.div_const 2
  have ha_tend : Tendsto (fun d : ℝ => max 0 (t₀ - d / 2)) (𝓝[>] (0:ℝ)) (𝓝 t₀) := by
    have hb := (tendsto_const_nhds (x := t₀)).sub hhalf
    have h := (tendsto_const_nhds (x := (0:ℝ))).max hb
    simpa only [max_eq_right ht₀.1, zero_div, sub_zero] using h
  have hb_tend : Tendsto (fun d : ℝ => min T (t₀ + d / 2)) (𝓝[>] (0:ℝ)) (𝓝 t₀) := by
    have hb := (tendsto_const_nhds (x := t₀)).add hhalf
    have h := (tendsto_const_nhds (x := T)).min hb
    simpa only [min_eq_right ht₀.2, zero_div, add_zero] using h
  have ha_nhds : Tendsto (fun d : ℝ => max 0 (t₀ - d / 2)) (𝓝[>] (0:ℝ))
      (𝓝[Set.Icc 0 T] t₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨ha_tend, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : 0 < d := hd
    exact ⟨le_max_left _ _, max_le (le_of_lt hT) (by linarith [ht₀.2, hd'])⟩
  have hb_nhds : Tendsto (fun d : ℝ => min T (t₀ + d / 2)) (𝓝[>] (0:ℝ))
      (𝓝[Set.Icc 0 T] t₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hb_tend, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : 0 < d := hd
    exact ⟨le_min (le_of_lt hT) (by linarith [ht₀.1, hd']), min_le_left _ _⟩
  -- (5) 差 → 0
  have hΨat : Tendsto (fun s : ℝ => ∫ t in (0)..s, g t) (𝓝[Set.Icc 0 T] t₀)
      (𝓝 (∫ t in (0)..t₀, g t)) := hΨcont.continuousWithinAt ht₀
  have hlim : Tendsto (fun d : ℝ => (∫ t in (0)..(min T (t₀ + d / 2)), g t)
      - ∫ t in (0)..(max 0 (t₀ - d / 2)), g t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h1 := hΨat.comp hb_nhds
    have h2 := hΨat.comp ha_nhds
    have h := h1.sub h2
    simpa only [Pi.sub_apply, Function.comp_apply, sub_self] using h
  have hevT : ∀ᶠ d : ℝ in 𝓝[>] (0:ℝ), d ≤ T := by
    have h : Set.Iio T ∈ 𝓝 (0:ℝ) := Iio_mem_nhds hT
    have h' : Set.Iio T ∈ 𝓝[>] (0:ℝ) := nhdsWithin_le_nhds h
    filter_upwards [h'] with d hd
    exact le_of_lt hd
  refine Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin, hevT] with d hd hdT
  exact (hkey d hd hdT).symm

/-- **第 2b-1 步（序列形式）**：`M (d n) → 0`。这是 Cauchy 估计里
`2√(M n) · ‖F'‖_{L²}` 的来源；把 `d n → 0`（`d n > 0`）看作 `𝓝[>] 0` 中的收敛即可。 -/
theorem mcGood_localIntegral_tendsto_zero_seq {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hT : 0 < T) (hu : MemL2H1ZeroTime Ω T u) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Set.Ioo (max 0 (t₀ - d n / 2)) (min T (t₀ + d n / 2)),
        ‖h1zMkTime Ω (u t)‖ ^ 2) atTop (𝓝 0) := by
  have hd' : Tendsto d atTop (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hd0, Eventually.of_forall hd⟩
  exact (mcGood_localIntegral_tendsto_zero hT hu ht₀).comp hd'

/-- **第 2b-2 步：配对的 FTC**。

设 `Vt` 满足 `V*` 值 FTC `Vt t = Vt σ + ∫_σ^t F'`，`s ∈ S`、`W s := h1zMkTime Ω (u s)`。
则对 `0 ≤ σ ≤ t ≤ T`，
`Vt t (W s) = Vt σ (W s) + ∫_τ∈(σ,t) v τ (u s)`。

证明：把 `V*` 等式两端作用在 `W s` 上（`ContinuousLinearMap.add_apply`），
用 `intervalIntegral.integral_of_le` 把区间积分换成 `Ioc σ t` 上的集合积分，
再用 `ContinuousLinearMap.integral_apply` 把它压成标量积分；最后用
`h1zVStarRep_ae_apply hv`（a.e. `τ`、对一切 `p` 同时成立）与
`setIntegral_congr_ae` 把 `F' τ (W s)` 换成 `v τ (u s)`。
可积性用 `h1z_memLpTime_vstarRep` + 零测集 `Ioc σ t \ Ioo 0 T ⊆ {T}` 的
`Measure.restrict_mono'` 搬运。 -/
theorem mcGood_pair_ftc {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    {G : ℝ → ℝ} {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hv : MemL2Hneg1Time Ω T v)
    (hVtFTC : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      Vt t = Vt s + ∫ τ in s..t, ospVStarDerivCurve Ω v τ)
    {s : ℝ} (hs : s ∈ mcGood Ω T u G Vt) :
    ∀ σ t : ℝ, 0 ≤ σ → σ ≤ t → t ≤ T →
      Vt t (h1zMkTime Ω (u s)) = Vt σ (h1zMkTime Ω (u s)) + ∫ τ in σ..t, v τ (u s) := by
  classical
  intro σ t hσ hσt htT
  -- `F'` 在 `Ioo 0 T` 上可积
  have hF'int : Integrable (fun τ => ospVStarDerivCurve Ω v τ)
      (volume.restrict (Set.Ioo 0 T)) :=
    (h1z_memLpTime_vstarRep hv).integrable (by norm_num)
  -- `Ioc σ t` 与 `Ioo 0 T` 只差至多点 `{T}`
  have hnullI : volume (Set.Ioc σ t \ Set.Ioo 0 T) = 0 := by
    apply measure_mono_null _ (Real.volume_singleton (a := T))
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff] at hx ⊢
    have hxle : x ≤ T := le_trans hx.1.2 htT
    by_contra hne
    have hxlt : x < T := lt_of_le_of_ne hxle hne
    have hxpos : 0 < x := lt_of_le_of_lt hσ hx.1.1
    exact hx.2 ⟨hxpos, hxlt⟩
  have hae_sub : (Set.Ioc σ t : Set ℝ) ≤ᵐ[volume] Set.Ioo 0 T := by
    rw [MeasureTheory.ae_subset]
    exact hnullI
  have hIoc_int : Integrable (fun τ => ospVStarDerivCurve Ω v τ)
      (volume.restrict (Set.Ioc σ t)) :=
    hF'int.mono_measure (Measure.restrict_mono' hae_sub le_rfl)
  -- (1) 把 `V*` 等式作用在 `W` 上
  have h1 : Vt t (h1zMkTime Ω (u s))
      = Vt σ (h1zMkTime Ω (u s))
        + (∫ τ in σ..t, ospVStarDerivCurve Ω v τ) (h1zMkTime Ω (u s)) := by
    rw [hVtFTC σ t hσ hσt htT, add_apply]
  -- (2) 把 `V*` 值区间积分压成标量积分
  have h2 : (∫ τ in σ..t, ospVStarDerivCurve Ω v τ) (h1zMkTime Ω (u s))
      = ∫ τ in σ..t, ospVStarDerivCurve Ω v τ (h1zMkTime Ω (u s)) := by
    rw [intervalIntegral.integral_of_le hσt, intervalIntegral.integral_of_le hσt]
    exact ContinuousLinearMap.integral_apply hIoc_int (h1zMkTime Ω (u s))
  -- (3) 用 `MemL2Hneg1Time` 的 a.e. 配对把 `F' τ (W s)` 换成 `v τ (u s)`
  have hae' : ∀ᵐ τ ∂volume, τ ∈ Set.Ioc σ t →
      ospVStarDerivCurve Ω v τ (h1zMkTime Ω (u s)) = v τ (u s) := by
    have hbase : ∀ᵐ τ ∂volume, τ ∈ Set.Ioo 0 T → ∀ p : ↥(H1Submodule Ω),
        (h1zVStarRep Ω (v τ)) (h1zMk Ω p) = v τ p.1 :=
      (ae_restrict_iff' measurableSet_Ioo).mp (h1zVStarRep_ae_apply hv)
    have hae_not : ∀ᵐ τ ∂volume, τ ∉ (Set.Ioc σ t \ Set.Ioo 0 T) := by
      have hc : (Set.Ioc σ t \ Set.Ioo 0 T)ᶜ ∈ ae volume := by
        rw [mem_ae_iff]
        simpa using hnullI
      exact hc
    filter_upwards [hbase, hae_not] with τ hτ hnot hmem
    have hin : τ ∈ Set.Ioo 0 T := by
      by_contra hout
      exact hnot ⟨hmem, hout⟩
    have hW : h1zMkTime Ω (u s) = h1zMk Ω ⟨u s, hs.2.1⟩ := h1zMkTime_eq hs.2.1
    rw [hW, ospVStarDerivCurve_apply]
    exact hτ hin ⟨u s, hs.2.1⟩
  have h3 : (∫ τ in σ..t, ospVStarDerivCurve Ω v τ (h1zMkTime Ω (u s)))
      = ∫ τ in σ..t, v τ (u s) := by
    rw [intervalIntegral.integral_of_le hσt, intervalIntegral.integral_of_le hσt]
    exact setIntegral_congr_ae measurableSet_Ioc (by
      filter_upwards [hae'] with τ hτ hmem
      exact hτ hmem)
  rw [h1, h2, h3]

/-- **第 2b-3 步：差商恒等式（消去交叉项）**。

对 `s, t ∈ S`、`s ≤ t`，
`‖F t - F s‖² = G t - G s - 2 ∫_{s}^{t} v τ (u s)`。

证明：`mcGood_norm_sub_sq` 给 `G t + G s - 2 (Vt t)(W s)`；第 2b-2 步把
`(Vt t)(W s)` 换成 `(Vt s)(W s) + ∫`，而 `t = s` 处 `(Vt s)(W s) = ‖F s‖² = G s`
（`s ∈ S` 给 `Vt s = ι(W s)`，`osp_gelfandEmbed_apply` + `real_inner_self_eq_norm_sq`）。 -/
theorem mcGood_norm_sub_sq_ftc {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    {G : ℝ → ℝ} {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hv : MemL2Hneg1Time Ω T v)
    (hVtFTC : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      Vt t = Vt s + ∫ τ in s..t, ospVStarDerivCurve Ω v τ)
    {s t : ℝ} (hs : s ∈ mcGood Ω T u G Vt) (ht : t ∈ mcGood Ω T u G Vt) (hst : s ≤ t) :
    ‖h1zToL2 Ω (h1zMkTime Ω (u t)) - h1zToL2 Ω (h1zMkTime Ω (u s))‖ ^ 2
      = G t - G s - 2 * (∫ τ in s..t, v τ (u s)) := by
  have h1 := mcGood_norm_sub_sq (T := T) hs ht
  have hpair := mcGood_pair_ftc (T := T) hv hVtFTC hs s t (le_of_lt hs.1.1) hst (le_of_lt ht.1.2)
  have h2 : Vt s (h1zMkTime Ω (u s)) = G s := by
    rw [hs.2.2.2, osp_gelfandEmbed_apply, real_inner_self_eq_norm_sq]
    simpa only [h1zL2Sq] using hs.2.2.1.symm
  rw [h1, hpair, h2]
  ring

/-- **配对的 FTC（任意次序）**：`σ, t ∈ [0,T]` 不要求 `σ ≤ t`，区间积分带方向
（`t < σ` 时用 `intervalIntegral.integral_symm` 从反向情形推出）。 -/
theorem mcGood_pair_ftc' {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    {G : ℝ → ℝ} {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hv : MemL2Hneg1Time Ω T v)
    (hVtFTC : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      Vt t = Vt s + ∫ τ in s..t, ospVStarDerivCurve Ω v τ)
    {s : ℝ} (hs : s ∈ mcGood Ω T u G Vt) :
    ∀ σ t : ℝ, σ ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T →
      Vt t (h1zMkTime Ω (u s)) = Vt σ (h1zMkTime Ω (u s)) + ∫ τ in σ..t, v τ (u s) := by
  intro σ t hσ ht
  rcases le_total σ t with h | h
  · exact mcGood_pair_ftc (T := T) hv hVtFTC hs σ t hσ.1 h ht.2
  · have hrev := mcGood_pair_ftc (T := T) hv hVtFTC hs t σ ht.1 h hσ.2
    rw [intervalIntegral.integral_symm]
    linarith

/-- **差商恒等式（任意次序）**：对任意 `s, t ∈ S`，
`‖F t - F s‖² = G t - G s - 2 ∫_{s}^{t} v τ (u s)`（区间积分带方向）。
这是 2b-4 的 Cauchy 估计要用的形式——它让我们总以**较小指标** `s n` 为参照，
从而范数界 `‖W (s n)‖² ≤ 4M n/d n + 1` 随 `n → ∞` 受控。 -/
theorem mcGood_norm_sub_sq_ftc' {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    {G : ℝ → ℝ} {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hv : MemL2Hneg1Time Ω T v)
    (hVtFTC : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      Vt t = Vt s + ∫ τ in s..t, ospVStarDerivCurve Ω v τ)
    {s t : ℝ} (hs : s ∈ mcGood Ω T u G Vt) (ht : t ∈ mcGood Ω T u G Vt) :
    ‖h1zToL2 Ω (h1zMkTime Ω (u t)) - h1zToL2 Ω (h1zMkTime Ω (u s))‖ ^ 2
      = G t - G s - 2 * (∫ τ in s..t, v τ (u s)) := by
  have h1 := mcGood_norm_sub_sq (T := T) hs ht
  have hpair := mcGood_pair_ftc' (T := T) hv hVtFTC hs s t
    ⟨le_of_lt hs.1.1, le_of_lt hs.1.2⟩ ⟨le_of_lt ht.1.1, le_of_lt ht.1.2⟩
  have h2 : Vt s (h1zMkTime Ω (u s)) = G s := by
    rw [hs.2.2.2, osp_gelfandEmbed_apply, real_inner_self_eq_norm_sq]
    simpa only [h1zL2Sq] using hs.2.2.1.symm
  rw [h1, hpair, h2]
  ring

/-- **`‖F' τ‖` 的 `hneg1ENorm` 界（a.e.）**：这是 2b-4 的区间估计唯一需要的逐点界。

注：**不能**对 `V*` 值曲线取 `MemLp.norm` / `AEStronglyMeasurable.norm` 把
`‖F' τ‖` 本身当成实值函数处理——`V*` 上 `Norm` 的两条实例路径分叉
（`ContinuousLinearMap.hasOpNorm` vs `SeminormedAddGroup.toNorm`，
即 README 第一条纪律的同一障碍，实测 `simpa`/`convert` 均失败）。
正确做法是始终用 `(hneg1ENorm Ω (v τ)).toReal` 作主控（它是 `MemL2Hneg1Time`
第二个条件里的实值函数），并把 `‖F' τ‖ ≤ (n+1)·h τ` 作为**逐点数值**不等式使用。 -/
theorem mcGood_ae_norm_vstarDeriv_le {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hv : MemL2Hneg1Time Ω T v) :
    ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)),
      ‖h1zVStarRep Ω (v τ)‖ ≤ ((n : ℝ) + 1) * (hneg1ENorm Ω (v τ)).toReal := by
  filter_upwards [hv.1] with τ hτ
  exact h1zVStarRep_norm_le_hneg1ENorm hτ

set_option maxHeartbeats 1000000 in
/-- **区间 Cauchy–Schwarz（实值主控 `h τ = (hneg1ENorm Ω (v τ)).toReal`）**。

对 `0 ≤ A ≤ B ≤ T`，
`∫_A^B h ≤ sqrt(B-A) · sqrt C₂`，`C₂ := ∫_{(0,T)} h²`（指数写成 `(2:ℝ)`
以与 Hölder 引理的实指数 `f ^ p` 对齐）。

证明：`h ∈ L²`（`hv.2.1`），故 `h² ∈ L¹`（`MemLp.integrable_sq` + `Integrable.congr`
把 `(h τ)^2` 换成实指数 `(h τ)^(2:ℝ)`）；在有限测度 `volume.restrict (Ioc A B)` 上用
`integral_mul_le_Lp_mul_Lq_of_nonneg`（`p = q = 2`，`f ≡ 1`、`g := h`）得
`∫_{Ioc A B} h ≤ (B-A)^{1/2}·(∫_{Ioc A B} h^{2})^{1/2}`；`Real.sqrt_eq_rpow` 换 `sqrt`；
`setIntegral_mono_set`（`Ioc A B ⊆ᵐ Ioo 0 T`，只差端点 `{T}`）把 `∫_{Ioc A B} h²` 抬到
`C₂`，`Real.sqrt_le_sqrt` 收尾。

**编码注记**：区间端点用 `A, B`（避免与 Hölder 内部绑定变量 `a` 同名遮蔽——同名会让
`rw` 失配）；不用 `set h`（`rw` 不做 delta 展开）；指数一律写 `(2:ℝ)`（`simp` 不会把
字面量 `(2:ℝ)` 与 `Nat.cast 2` 视为同一模式）。 -/
theorem mcGood_intervalIntegral_h_le {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hv : MemL2Hneg1Time Ω T v) {A B : ℝ} (hA0 : 0 ≤ A) (hAB : A ≤ B) (hBT : B ≤ T) :
    (∫ τ in A..B, (hneg1ENorm Ω (v τ)).toReal) ≤
      Real.sqrt (B - A) *
        Real.sqrt (∫ τ in Set.Ioo 0 T, ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) := by
  classical
  have hhLp : MemLp (fun τ => (hneg1ENorm Ω (v τ)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)) := hv.2.1
  have hhint0 : Integrable (fun τ => ((hneg1ENorm Ω (v τ)).toReal) ^ 2)
      (volume.restrict (Set.Ioo 0 T)) := hhLp.integrable_sq
  have hhint : Integrable (fun τ => ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ))
      (volume.restrict (Set.Ioo 0 T)) := by
    refine hhint0.congr ?_
    filter_upwards with τ
    exact (Real.rpow_natCast _ 2).symm
  -- `Ioc A B` 与 `Ioo 0 T` 只差端点 `{T}`
  have hnullI : volume (Set.Ioc A B \ Set.Ioo 0 T) = 0 := by
    apply measure_mono_null _ (Real.volume_singleton (a := T))
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff] at hx ⊢
    have hxle : x ≤ T := le_trans hx.1.2 hBT
    by_contra hne
    have hxlt : x < T := lt_of_le_of_ne hxle hne
    have hxpos : 0 < x := lt_of_le_of_lt hA0 hx.1.1
    exact hx.2 ⟨hxpos, hxlt⟩
  have hIoc_sub : (Set.Ioc A B : Set ℝ) ≤ᵐ[volume] Set.Ioo 0 T := by
    rw [MeasureTheory.ae_subset]
    exact hnullI
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc A B)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hhLpI : MemLp (fun τ => (hneg1ENorm Ω (v τ)).toReal) 2
      (volume.restrict (Set.Ioc A B)) :=
    hhLp.mono_measure (Measure.restrict_mono' hIoc_sub le_rfl)
  have h1Lp : MemLp (fun _ : ℝ => (1:ℝ)) 2 (volume.restrict (Set.Ioc A B)) :=
    @memLp_const ℝ ℝ _ 2 (volume.restrict (Set.Ioc A B)) _ 1 hfin
  -- Hölder
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict (Set.Ioc A B)) (p := 2) (q := 2)
    (show Real.HolderConjugate 2 2 from ⟨by norm_num, by norm_num, by norm_num⟩)
    (Eventually.of_forall (fun _ => zero_le_one))
    (Eventually.of_forall (fun τ => ENNReal.toReal_nonneg))
    h1Lp (by simpa using hhLpI)
  -- 第一因子 = B - A
  have hA : (∫ (a : ℝ) in Set.Ioc A B, 1 ^ (2 : ℝ)) = B - A := by
    have h1 : (1:ℝ) ^ (2 : ℝ) = 1 := by norm_num
    rw [h1]
    rw [show (∫ (a : ℝ) in Set.Ioc A B, (1:ℝ)) = ∫ a in A..B, (1:ℝ) from by
      rw [intervalIntegral.integral_of_le hAB]]
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_one]
  -- 转换到目标形式
  have hHolder' : (∫ τ in Set.Ioc A B, (hneg1ENorm Ω (v τ)).toReal)
      ≤ (B - A) ^ ((1 : ℝ) / 2) *
        (∫ τ in Set.Ioc A B, ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    convert hHolder using 1
    · simp only [one_mul]
    · rw [← hA]
  have h1 : (∫ τ in Set.Ioc A B, (hneg1ENorm Ω (v τ)).toReal)
      ≤ Real.sqrt (B - A) *
        Real.sqrt (∫ τ in Set.Ioc A B, ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) := by
    simpa only [← Real.sqrt_eq_rpow] using hHolder'
  -- `∫_{Ioc A B} h² ≤ C₂`
  have hC₂le : (∫ τ in Set.Ioc A B, ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ))
      ≤ ∫ τ in Set.Ioo 0 T, ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ) :=
    setIntegral_mono_set hhint
      (by filter_upwards with τ; exact Real.rpow_nonneg ENNReal.toReal_nonneg 2) hIoc_sub
  have hsqrt : Real.sqrt (∫ τ in Set.Ioc A B, ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ))
      ≤ Real.sqrt (∫ τ in Set.Ioo 0 T, ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) :=
    Real.sqrt_le_sqrt hC₂le
  calc (∫ τ in A..B, (hneg1ENorm Ω (v τ)).toReal)
      = ∫ τ in Set.Ioc A B, (hneg1ENorm Ω (v τ)).toReal := by
        rw [intervalIntegral.integral_of_le hAB]
    _ ≤ Real.sqrt (B - A) *
        Real.sqrt (∫ τ in Set.Ioc A B, ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) := h1
    _ ≤ Real.sqrt (B - A) *
        Real.sqrt (∫ τ in Set.Ioo 0 T, ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)

set_option maxHeartbeats 1000000 in
/-- **交叉项的绝对配对界（Cauchy 估计的核心输入）**。

设 `s ∈ S`、`[a,b] ⊆ [A,B] ⊆ [0,T]`（区间包含写成 `A ≤ min a b`、`max a b ≤ B`，
这样 `a, b` 的先后次序不受限制）。则

`|∫_{a}^{b} v τ (u s)| ≤ (n+1)·‖W s‖·sqrt(B−A)·sqrt C₂`，
`C₂ := ∫_{(0,T)} |h|²`、`h τ := (hneg1ENorm Ω (v τ)).toReal`。

**证明**（全部绕开 `‖F' τ‖` 的实值化，见 `mcGood_ae_norm_vstarDeriv_le` 的注）：

1. 逐点界：对 a.e. `τ ∈ (0,T)`，`v τ` 是 `H^{-1}` 元素，故
   `v τ (u s) = F' τ (W s)`（`h1zVStarRep_apply_h1zMk` + `h1zMkTime_eq`），于是
   `|v τ (u s)| = ‖F' τ (W s)‖ ≤ ‖F' τ‖·‖W s‖ ≤ ((n+1) h τ)·‖W s‖`
   （`ContinuousLinearMap.le_opNorm` + `h1zVStarRep_norm_le_hneg1ENorm`）。
   这是**纯逐点实数不等式**，不对 `V*` 值函数取范数。
2. 主控 `g τ := ((n+1)‖W s‖)·h τ` 在 `Ioc A B` 上可积：`h ∈ L²`（`hv.2.1`）故 `h ∈ L¹`，
   再用 `Ioc A B \ Ioo 0 T ⊆ {T}` 的零测性把测度搬过去（`Measure.restrict_mono'`）。
3. `τ ↦ v τ (u s)` 的强可测性由 `hv.2.2.1`（对每个 `w` 弱可测）给出，
   同样沿 `Measure.restrict_mono'` 搬运；`Integrable.mono'` 给 `Integrable (v · (u s))`，
   `.abs` 给 `Integrable |v · (u s)|`。
4. 链式不等式：`|∫_{a}^{b}| ≤ ∫_{a}^{b}|·| ≤ ∫_{A}^{B}|·| ≤ ∫_{A}^{B} g`
   （`abs_integral_le_integral_abs`、`integral_mono_interval`、`integral_mono_ae_restrict`），
   再用 `integral_const_mul` 提出常数、`mcGood_intervalIntegral_h_le` 收尾。

**编码注记**：`a > b` 的情形用 `intervalIntegral.integral_symm` + `abs_neg` 归约到
`b ≤ a`，故区间包含条件写成 `min`/`max` 形式；`intervalIntegral.integral_mono_interval`
自带 `c ≤ a ≤ b ≤ d` 三个假设，正好是 `Ioc_subset_Ioc` 的内容。 -/
theorem mcGood_integral_abs_pairing_le {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    {G : ℝ → ℝ} {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hv : MemL2Hneg1Time Ω T v)
    {s : ℝ} (hs : s ∈ mcGood Ω T u G Vt)
    {A B a b : ℝ} (hA0 : 0 ≤ A) (hAB : A ≤ B) (hBT : B ≤ T)
    (hlo : A ≤ min a b) (hhi : max a b ≤ B) :
    |∫ τ in a..b, v τ (u s)| ≤
      ((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖ * Real.sqrt (B - A) *
        Real.sqrt (∫ τ in Set.Ioo 0 T, ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) := by
  classical
  -- `h := (hneg1ENorm Ω (v ·)).toReal` 属于 `L¹`
  have hhLp : MemLp (fun τ => (hneg1ENorm Ω (v τ)).toReal) 2
      (volume.restrict (Set.Ioo 0 T)) := hv.2.1
  have hhint : Integrable (fun τ => (hneg1ENorm Ω (v τ)).toReal)
      (volume.restrict (Set.Ioo 0 T)) := hhLp.integrable (by norm_num)
  -- `Ioc A B` / `Icc A B` 与 `Ioo 0 T` 只差端点 `{0, T}`
  have hnullI : volume (Set.Ioc A B \ Set.Ioo 0 T) = 0 := by
    apply measure_mono_null _ (Real.volume_singleton (a := T))
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff] at hx ⊢
    have hxle : x ≤ T := le_trans hx.1.2 hBT
    by_contra hne
    exact hx.2 ⟨lt_of_le_of_lt hA0 hx.1.1, lt_of_le_of_ne hxle hne⟩
  have hnullIcc : volume (Set.Icc A B \ Set.Ioo 0 T) = 0 := by
    apply measure_mono_null _ (show volume (({0, T} : Set ℝ)) = 0 from
      measure_union_null Real.volume_singleton Real.volume_singleton)
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢
    by_cases hx0 : 0 < x
    · right
      by_contra hT'
      exact hx.2 ⟨hx0, lt_of_le_of_ne (le_trans hx.1.2 hBT) hT'⟩
    · left
      linarith [hx.1.1]
  have hIoc_sub : (Set.Ioc A B : Set ℝ) ≤ᵐ[volume] Set.Ioo 0 T := by
    rw [MeasureTheory.ae_subset]
    exact hnullI
  have hIcc_sub : (Set.Icc A B : Set ℝ) ≤ᵐ[volume] Set.Ioo 0 T := by
    rw [MeasureTheory.ae_subset]
    exact hnullIcc
  have hle_Ioc : volume.restrict (Set.Ioc A B) ≤ volume.restrict (Set.Ioo 0 T) :=
    Measure.restrict_mono' hIoc_sub le_rfl
  have hle_Icc : volume.restrict (Set.Icc A B) ≤ volume.restrict (Set.Ioo 0 T) :=
    Measure.restrict_mono' hIcc_sub le_rfl
  -- (1) 逐点绝对界（a.e.，`Ioo 0 T` 上）
  have hpt : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)),
      |v τ (u s)| ≤ ((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖ *
        (hneg1ENorm Ω (v τ)).toReal := by
    filter_upwards [hv.1] with τ hτ
    have hW : h1zMkTime Ω (u s) = h1zMk Ω ⟨u s, hs.2.1⟩ := h1zMkTime_eq hs.2.1
    have h1 : v τ (u s) = h1zVStarRep Ω (v τ) (h1zMkTime Ω (u s)) := by
      rw [hW]
      exact (h1zVStarRep_apply_h1zMk hτ ⟨u s, hs.2.1⟩).symm
    rw [h1]
    calc |(h1zVStarRep Ω (v τ)) (h1zMkTime Ω (u s))|
        = ‖(h1zVStarRep Ω (v τ)) (h1zMkTime Ω (u s))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖h1zVStarRep Ω (v τ)‖ * ‖h1zMkTime Ω (u s)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (((n : ℝ) + 1) * (hneg1ENorm Ω (v τ)).toReal) * ‖h1zMkTime Ω (u s)‖ :=
          mul_le_mul_of_nonneg_right (h1zVStarRep_norm_le_hneg1ENorm hτ) (norm_nonneg _)
      _ = ((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖ * (hneg1ENorm Ω (v τ)).toReal := by ring
  -- (2) 主控在 `Ioc A B` 上可积
  have hg_int : Integrable (fun τ => ((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖ *
      (hneg1ENorm Ω (v τ)).toReal) (volume.restrict (Set.Ioc A B)) :=
    (hhint.mono_measure hle_Ioc).const_mul (((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖)
  -- (3) `v · (u s)` 可测、被主控逐点控制，故可积
  have hmeas : AEStronglyMeasurable (fun τ => v τ (u s)) (volume.restrict (Set.Ioc A B)) :=
    (hv.2.2.1 (u s)).mono_measure hle_Ioc |>.aestronglyMeasurable
  have hf_int : Integrable (fun τ => v τ (u s)) (volume.restrict (Set.Ioc A B)) := by
    refine Integrable.mono' hg_int hmeas ?_
    filter_upwards [hpt.filter_mono (MeasureTheory.ae_mono hle_Ioc)] with τ hτ
    simpa only [Real.norm_eq_abs] using hτ
  have habs_int : Integrable (fun τ => |v τ (u s)|) (volume.restrict (Set.Ioc A B)) :=
    hf_int.abs
  -- (4) 区间可积性
  have hII_abs : IntervalIntegrable (fun τ => |v τ (u s)|) volume A B := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hAB]
    exact habs_int
  have hII_g : IntervalIntegrable (fun τ => ((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖ *
      (hneg1ENorm Ω (v τ)).toReal) volume A B := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hAB]
    exact hg_int
  -- (5) `∫_{A}^{B} |v| ≤ ∫_{A}^{B} g`
  have hAB_mono : (∫ τ in A..B, |v τ (u s)|)
      ≤ ∫ τ in A..B, ((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖ *
          (hneg1ENorm Ω (v τ)).toReal := by
    refine intervalIntegral.integral_mono_ae_restrict hAB hII_abs hII_g ?_
    filter_upwards [hpt.filter_mono (MeasureTheory.ae_mono hle_Icc)] with τ hτ using hτ
  have hconst : (∫ τ in A..B, ((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖ *
      (hneg1ENorm Ω (v τ)).toReal)
      = (((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖) *
          ∫ τ in A..B, (hneg1ENorm Ω (v τ)).toReal :=
    intervalIntegral.integral_const_mul _ _
  have hsqrt : (∫ τ in A..B, (hneg1ENorm Ω (v τ)).toReal)
      ≤ Real.sqrt (B - A) *
          Real.sqrt (∫ τ in Set.Ioo 0 T, ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) :=
    mcGood_intervalIntegral_h_le hv hA0 hAB hBT
  -- (6) 内层：`x ≤ y` 且 `[x,y] ⊆ [A,B]`
  have key : ∀ x y : ℝ, x ≤ y → A ≤ x → y ≤ B →
      |∫ τ in x..y, v τ (u s)| ≤
        ((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖ * Real.sqrt (B - A) *
          Real.sqrt (∫ τ in Set.Ioo 0 T, ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) := by
    intro x y hxy hAx hyB
    have hsub : (Set.Ioc x y : Set ℝ) ⊆ Set.Ioc A B := Set.Ioc_subset_Ioc hAx hyB
    have hII_abs_xy : IntervalIntegrable (fun τ => |v τ (u s)|) volume x y := by
      rw [intervalIntegrable_iff, Set.uIoc_of_le hxy]
      exact habs_int.mono_measure (Measure.restrict_mono hsub le_rfl)
    have h1 : |∫ τ in x..y, v τ (u s)| ≤ ∫ τ in x..y, |v τ (u s)| :=
      intervalIntegral.abs_integral_le_integral_abs hxy
    have h2 : (∫ τ in x..y, |v τ (u s)|) ≤ ∫ τ in A..B, |v τ (u s)| :=
      intervalIntegral.integral_mono_interval hAx hxy hyB
        (Eventually.of_forall fun _ => abs_nonneg _) hII_abs
    calc |∫ τ in x..y, v τ (u s)|
        ≤ ∫ τ in x..y, |v τ (u s)| := h1
      _ ≤ ∫ τ in A..B, |v τ (u s)| := h2
      _ ≤ ∫ τ in A..B, ((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖ *
            (hneg1ENorm Ω (v τ)).toReal := hAB_mono
      _ = (((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖) *
            ∫ τ in A..B, (hneg1ENorm Ω (v τ)).toReal := hconst
      _ ≤ (((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖) *
            (Real.sqrt (B - A) * Real.sqrt (∫ τ in Set.Ioo 0 T,
              ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = ((n : ℝ) + 1) * ‖h1zMkTime Ω (u s)‖ * Real.sqrt (B - A) *
            Real.sqrt (∫ τ in Set.Ioo 0 T, ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) := by
          ring
  -- (7) 去掉 `a ≤ b` 的方向限制
  rcases le_total a b with hab | hba
  · exact key a b hab (le_min_iff.mp hlo).1 (max_le_iff.mp hhi).2
  · have hsym : (∫ τ in a..b, v τ (u s)) = -∫ τ in b..a, v τ (u s) :=
      intervalIntegral.integral_symm b a
    rw [hsym, abs_neg]
    exact key b a hba (le_min_iff.mp hlo).2 (max_le_iff.mp hhi).1
set_option maxHeartbeats 1000000 in
/-- **第 2b-4 步（第一半）：交叉项的定量估计**。

设 `s k` 是 2a 步选出的好点序列（`|s k - t₀| < d k`、`‖W (s k)‖² ≤ 4 M k / d k + 1`），
`d` 关于指标反单调（`k ≤ m → d m ≤ d k`）。则对 `k ≤ m`，

`2·|∫_{s k}^{s m} v τ (u (s k))| ≤ 2(n+1)·sqrt C₂·sqrt(8 M k + 2 d k)`，
`C₂ := ∫_{(0,T)} h²`、`h τ := (hneg1ENorm Ω (v τ)).toReal`。

**证明**：`s k`、`s m` 都在 `J k := (max 0 (t₀ - d k), min T (t₀ + d k))` 内
（用 `|s k - t₀| < d k`、`|s m - t₀| < d m ≤ d k` 与 `s k, s m ∈ (0,T)`），
故 `mcGood_integral_abs_pairing_le` 可用，给
`|∫| ≤ (n+1)·‖W (s k)‖·sqrt(|J k|)·sqrt C₂`，其中 `|J k| ≤ 2 d k`。
再由 `‖W (s k)‖ ≤ sqrt(4 M k/d k + 1)`、`sqrt(|J k|) ≤ sqrt(2 d k)` 与
`sqrt(4M/d+1)·sqrt(2d) = sqrt((4M/d+1)·2d) = sqrt(8M + 2d)`
（`Real.sqrt_mul` 反向用 + `field_simp`；`1/d k` 被 `sqrt(d k)` 抵消），得
`‖W (s k)‖·sqrt(|J k|) ≤ sqrt(8 M k + 2 d k)`，最后用 `ring` 整理常数。

**为什么用 `8 M k + 2 d k` 而不是 `4 M k + d k`**：选点定理 `mcGood_exists_control`
只保证 `|s k - t₀| < d k`（不是 `< d k/2`），故两个好点的跨度最坏是 `2 d k`，
局部积分区间必须取加倍长度（`max 0 (t₀ - d k)`、`min T (t₀ + d k)`）。
两者都随 `k → ∞` 趋于 `0`，对 Cauchy 估计等价。 -/
theorem mcGood_cross_term_le {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    {G : ℝ → ℝ} {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hv : MemL2Hneg1Time Ω T v)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T)
    {d M : ℕ → ℝ} (hd : ∀ k, 0 < d k) (hdT : ∀ k, d k ≤ T)
    (hMnn : ∀ k, 0 ≤ M k) (hdanti : ∀ k m, k ≤ m → d m ≤ d k)
    {s : ℕ → ℝ} (hsS : ∀ k, s k ∈ mcGood Ω T u G Vt)
    (hsd : ∀ k, |s k - t₀| < d k)
    (hsnorm : ∀ k, ‖h1zMkTime Ω (u (s k))‖ ^ 2 ≤ 4 * M k / d k + 1)
    {k m : ℕ} (hkm : k ≤ m) :
    2 * |∫ τ in s k..s m, v τ (u (s k))| ≤
      2 * ((n : ℝ) + 1) * Real.sqrt (∫ τ in Set.Ioo 0 T,
          ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) *
        Real.sqrt (8 * M k + 2 * d k) := by
  classical
  have hdk : 0 < d k := hd k
  have hdTk : d k ≤ T := hdT k
  have hdmk : d m ≤ d k := hdanti k m hkm
  -- 两个好点到 `t₀` 的距离
  have hsk1 : t₀ - d k < s k := by
    have := (abs_lt.mp (hsd k)).1; linarith
  have hsk2 : s k < t₀ + d k := by
    have := (abs_lt.mp (hsd k)).2; linarith
  have hsm1 : t₀ - d k < s m := by
    have := (abs_lt.mp (hsd m)).1; linarith
  have hsm2 : s m < t₀ + d k := by
    have := (abs_lt.mp (hsd m)).2; linarith
  -- 两者都在加倍区间内
  have hskI : s k ∈ Set.Ioo (max 0 (t₀ - d k)) (min T (t₀ + d k)) :=
    ⟨max_lt (hsS k).1.1 hsk1, lt_min (hsS k).1.2 hsk2⟩
  have hsmI : s m ∈ Set.Ioo (max 0 (t₀ - d k)) (min T (t₀ + d k)) :=
    ⟨max_lt (hsS m).1.1 hsm1, lt_min (hsS m).1.2 hsm2⟩
  -- 区间端点条件
  have hA0 : (0 : ℝ) ≤ max 0 (t₀ - d k) := le_max_left _ _
  have hBT : min T (t₀ + d k) ≤ T := min_le_left _ _
  have hAB : max 0 (t₀ - d k) ≤ min T (t₀ + d k) := by
    refine le_min ?_ ?_
    · refine max_le (le_of_lt (lt_of_lt_of_le hdk hdTk)) ?_
      linarith [ht₀.2]
    · exact max_le (by linarith [ht₀.1]) (by linarith)
  -- 第一块：配对界
  have hpair := mcGood_integral_abs_pairing_le (T := T) (n := n) hv (hsS k) hA0 hAB hBT
    (le_min_iff.mpr ⟨le_of_lt hskI.1, le_of_lt hsmI.1⟩)
    (max_le_iff.mpr ⟨le_of_lt hskI.2, le_of_lt hsmI.2⟩)
  -- 区间长度 ≤ 2 d k
  have hL2 : min T (t₀ + d k) - max 0 (t₀ - d k) ≤ 2 * d k := by
    have h1 : min T (t₀ + d k) ≤ t₀ + d k := min_le_right _ _
    have h2 : t₀ - d k ≤ max 0 (t₀ - d k) := le_max_right _ _
    linarith
  -- 范数界
  have hN : ‖h1zMkTime Ω (u (s k))‖ ≤ Real.sqrt (4 * M k / d k + 1) := by
    calc ‖h1zMkTime Ω (u (s k))‖ = Real.sqrt (‖h1zMkTime Ω (u (s k))‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (4 * M k / d k + 1) := Real.sqrt_le_sqrt (hsnorm k)
  have hx : (0 : ℝ) ≤ 4 * M k / d k + 1 := by
    have h1 : 0 ≤ 4 * M k / d k := div_nonneg (by linarith [hMnn k]) (le_of_lt hdk)
    linarith
  -- `‖W‖ · sqrt(|J k|) ≤ sqrt(8 M k + 2 d k)`
  have hNL : ‖h1zMkTime Ω (u (s k))‖ *
      Real.sqrt (min T (t₀ + d k) - max 0 (t₀ - d k)) ≤
        Real.sqrt (8 * M k + 2 * d k) := by
    have hstep : ‖h1zMkTime Ω (u (s k))‖ *
        Real.sqrt (min T (t₀ + d k) - max 0 (t₀ - d k)) ≤
          Real.sqrt (4 * M k / d k + 1) * Real.sqrt (2 * d k) :=
      mul_le_mul hN (Real.sqrt_le_sqrt hL2) (Real.sqrt_nonneg _) (le_trans (norm_nonneg _) hN)
    have hsq : Real.sqrt (4 * M k / d k + 1) * Real.sqrt (2 * d k) =
        Real.sqrt (8 * M k + 2 * d k) := by
      rw [← Real.sqrt_mul hx]
      congr 1
      field_simp
      ring
    rwa [hsq] at hstep
  -- 组装
  have hC₂nn : (0 : ℝ) ≤ Real.sqrt (∫ τ in Set.Ioo 0 T,
      ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) := Real.sqrt_nonneg _
  calc 2 * |∫ τ in s k..s m, v τ (u (s k))|
      ≤ 2 * (((n : ℝ) + 1) * ‖h1zMkTime Ω (u (s k))‖ *
          Real.sqrt (min T (t₀ + d k) - max 0 (t₀ - d k)) *
            Real.sqrt (∫ τ in Set.Ioo 0 T,
              ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpair (by norm_num)
    _ = 2 * ((n : ℝ) + 1) * Real.sqrt (∫ τ in Set.Ioo 0 T,
            ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) *
          (‖h1zMkTime Ω (u (s k))‖ *
            Real.sqrt (min T (t₀ + d k) - max 0 (t₀ - d k))) := by ring
    _ ≤ 2 * ((n : ℝ) + 1) * Real.sqrt (∫ τ in Set.Ioo 0 T,
            ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) *
          Real.sqrt (8 * M k + 2 * d k) := by
        refine mul_le_mul_of_nonneg_left hNL ?_
        have h2 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        nlinarith [hC₂nn, h2]
set_option maxHeartbeats 2000000 in
/-- **第 2b-4 步：`F ∘ s` 是 Cauchy 序列**（`F k := ⟦u (s k)⟧`）。

输入：2a 步选出的好点序列 `s k`（`|s k - t₀| < d k`、`‖W (s k)‖² ≤ 4 M k / d k + 1`）、
`d` 的步长条件与反单调性、以及 `M k → 0`。

**证明**：对 `k ≤ j`，2b-3 的任意次序差商恒等式给

`‖F j - F k‖² = G (s j) - G (s k) - 2 ∫_{s k}^{s j} v τ (u (s k))`

（参照点是**较小指标** `s k`，故范数界 `‖W (s k)‖² ≤ 4 M k/d k + 1` 随 `k` 受控）。
左端非负，故

`‖F j - F k‖² ≤ |G (s j) - G (s k)| + 2|∫_{s k}^{s j} v τ (u (s k))|`

（`le_abs_self` + `abs_sub`）。两项分别处理：

* `|G (s j) - G (s k)| < ε²/2`：`G` 在 `[0,T]` 上绝对连续，故一致连续
  （`AbsolutelyContinuousOnInterval.uniformContinuousOn` + `Metric.uniformContinuousOn_iff`）；
  而 `|s j - s k| ≤ |s j - t₀| + |s k - t₀| < d j + d k ≤ 2 d k`，取 `2 d k < δ` 即可。
* `2|∫| < ε²/2`：`mcGood_cross_term_le` 给 `≤ 2(n+1)√C₂·sqrt(8 M k + 2 d k)`，
  而 `sqrt(8 M k + 2 d k) → 0`（`M k → 0`、`d k → 0`，`Tendsto.sqrt`）。

于是 `‖F j - F k‖² < ε²`，配合 `‖F j - F k‖ ≥ 0`、`ε > 0` 得 `‖F j - F k‖ < ε`。
最后 `Metric.cauchySeq_iff`：对 `m, n ≥ N` 按 `m ≤ n` / `n ≤ m` 分情形，
用 `dist_comm` 把次序统一为「较小指标在左」。 -/
theorem mcGood_cauchySeq {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    {G : ℝ → ℝ} {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hv : MemL2Hneg1Time Ω T v)
    (hVtFTC : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      Vt t = Vt s + ∫ τ in s..t, ospVStarDerivCurve Ω v τ)
    (hGac : AbsolutelyContinuousOnInterval G 0 T)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T)
    {d M : ℕ → ℝ} (hd : ∀ k, 0 < d k) (hdT : ∀ k, d k ≤ T)
    (hd0 : Tendsto d atTop (𝓝 0)) (hM0 : Tendsto M atTop (𝓝 0))
    (hMnn : ∀ k, 0 ≤ M k) (hdanti : ∀ k m, k ≤ m → d m ≤ d k)
    {s : ℕ → ℝ} (hsS : ∀ k, s k ∈ mcGood Ω T u G Vt)
    (hsd : ∀ k, |s k - t₀| < d k)
    (hsnorm : ∀ k, ‖h1zMkTime Ω (u (s k))‖ ^ 2 ≤ 4 * M k / d k + 1) :
    CauchySeq (fun k => h1zToL2 Ω (h1zMkTime Ω (u (s k)))) := by
  classical
  have hT : 0 < T := lt_of_lt_of_le (hd 0) (hdT 0)
  -- (1) `sqrt(8 M k + 2 d k) → 0`
  have hinner : Tendsto (fun k => 8 * M k + 2 * d k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => 8 * M k) atTop (𝓝 (8 * 0)) := hM0.const_mul 8
    have h2 : Tendsto (fun k => 2 * d k) atTop (𝓝 (2 * 0)) := hd0.const_mul 2
    simpa using h1.add h2
  have hsqrt0 : Tendsto (fun k => Real.sqrt (8 * M k + 2 * d k)) atTop (𝓝 0) := by
    simpa using hinner.sqrt
  -- (2) `G` 在 `[0,T]` 上一致连续
  have huc : UniformContinuousOn G (Set.Icc 0 T) := by
    have h := hGac.uniformContinuousOn
    rwa [Set.uIcc_of_le (le_of_lt hT)] at h
  have hGmod : ∀ ε > 0, ∃ δ > 0, ∀ a ∈ Set.Icc 0 T, ∀ b ∈ Set.Icc 0 T,
      |a - b| < δ → |G a - G b| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    exact ⟨δ, hδ, fun a ha b hb hab => by
      have h' := h a ha b hb (by rwa [Real.dist_eq])
      rwa [Real.dist_eq] at h'⟩
  -- (3) 两项的最终小性
  have hcross_nn : ∀ k, (0 : ℝ) ≤ 2 * ((n : ℝ) + 1) * Real.sqrt (∫ τ in Set.Ioo 0 T,
      ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) * Real.sqrt (8 * M k + 2 * d k) := by
    intro k
    have h2 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have h3 : (0 : ℝ) ≤ Real.sqrt (∫ τ in Set.Ioo 0 T,
        ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) := Real.sqrt_nonneg _
    have h4 : (0 : ℝ) ≤ Real.sqrt (8 * M k + 2 * d k) := Real.sqrt_nonneg _
    exact mul_nonneg (mul_nonneg (by linarith) h3) h4
  have hcross0 : Tendsto (fun k => 2 * ((n : ℝ) + 1) * Real.sqrt (∫ τ in Set.Ioo 0 T,
      ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) * Real.sqrt (8 * M k + 2 * d k))
      atTop (𝓝 0) := by
    have h := hsqrt0.const_mul (2 * ((n : ℝ) + 1) * Real.sqrt (∫ τ in Set.Ioo 0 T,
      ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)))
    simpa using h
  have h2d0 : Tendsto (fun k => 2 * d k) atTop (𝓝 0) := by
    simpa using hd0.const_mul 2
  refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
  have hε2 : (0 : ℝ) < ε ^ 2 / 2 := by positivity
  obtain ⟨δ₁, hδ₁, hGδ⟩ := hGmod (ε ^ 2 / 2) hε2
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hcross0 (ε ^ 2 / 2) hε2
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp h2d0 δ₁ hδ₁
  have hK₁' : ∀ k ≥ K₁, 2 * ((n : ℝ) + 1) * Real.sqrt (∫ τ in Set.Ioo 0 T,
      ((hneg1ENorm Ω (v τ)).toReal) ^ (2 : ℝ)) * Real.sqrt (8 * M k + 2 * d k)
        < ε ^ 2 / 2 := by
    intro k hk
    have h := hK₁ k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hcross_nn k)] at h
  have hK₂' : ∀ k ≥ K₂, 2 * d k < δ₁ := by
    intro k hk
    have h := hK₂ k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [hd k])] at h
    exact h
  -- (4) 核心估计：`k ≤ j` 时 `‖F j - F k‖ < ε`
  have key : ∀ k j : ℕ, k ≤ j → K₁ ≤ k → K₂ ≤ k →
      ‖h1zToL2 Ω (h1zMkTime Ω (u (s j))) - h1zToL2 Ω (h1zMkTime Ω (u (s k)))‖ < ε := by
    intro k j hkj hk1 hk2
    -- 差值恒等式
    have hftc := mcGood_norm_sub_sq_ftc' (T := T) (u := u) (v := v) (G := G) (Vt := Vt)
      hv hVtFTC (hsS k) (hsS j)
    -- 三角不等式
    have hbd : ‖h1zToL2 Ω (h1zMkTime Ω (u (s j))) -
        h1zToL2 Ω (h1zMkTime Ω (u (s k)))‖ ^ 2
        ≤ |G (s j) - G (s k)| + 2 * |∫ τ in s k..s j, v τ (u (s k))| := by
      have h1 : |2 * (∫ τ in s k..s j, v τ (u (s k)))| =
          2 * |∫ τ in s k..s j, v τ (u (s k))| := by
        rw [abs_mul]
        norm_num
      have h2 : G (s j) - G (s k) - 2 * (∫ τ in s k..s j, v τ (u (s k)))
          ≤ |G (s j) - G (s k) - 2 * (∫ τ in s k..s j, v τ (u (s k)))| :=
        le_abs_self _
      have h3 : |G (s j) - G (s k) - 2 * (∫ τ in s k..s j, v τ (u (s k)))|
          ≤ |G (s j) - G (s k)| + |2 * (∫ τ in s k..s j, v τ (u (s k)))| :=
        abs_sub _ _
      rw [hftc]
      linarith
    -- `G` 项
    have hGle : |G (s j) - G (s k)| < ε ^ 2 / 2 := by
      refine hGδ (s j) ⟨le_of_lt (hsS j).1.1, le_of_lt (hsS j).1.2⟩
        (s k) ⟨le_of_lt (hsS k).1.1, le_of_lt (hsS k).1.2⟩ ?_
      have hj : |s j - t₀| < d k := lt_of_lt_of_le (hsd j) (hdanti k j hkj)
      have hsk : |s k - t₀| < d k := hsd k
      have h1 : |s j - s k| ≤ |s j - t₀| + |s k - t₀| := by
        have h := abs_sub (s j - t₀) (s k - t₀)
        have he : (s j - t₀) - (s k - t₀) = s j - s k := by ring
        rwa [he] at h
      linarith [hK₂' k hk2]
    -- 交叉项
    have hcross : 2 * |∫ τ in s k..s j, v τ (u (s k))| < ε ^ 2 / 2 := by
      have h := mcGood_cross_term_le (T := T) (n := n) hv ht₀ hd hdT hMnn hdanti hsS hsd hsnorm
        hkj
      linarith [hK₁' k hk1]
    have hsq : ‖h1zToL2 Ω (h1zMkTime Ω (u (s j))) -
        h1zToL2 Ω (h1zMkTime Ω (u (s k)))‖ ^ 2 < ε ^ 2 := by linarith
    nlinarith [norm_nonneg (h1zToL2 Ω (h1zMkTime Ω (u (s j))) -
      h1zToL2 Ω (h1zMkTime Ω (u (s k))))]
  -- (5) `Metric.cauchySeq_iff` 组装
  refine ⟨max K₁ K₂, fun m hm n hn => ?_⟩
  have hm1 : K₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : K₂ ≤ m := le_trans (le_max_right _ _) hm
  have hn1 : K₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : K₂ ≤ n := le_trans (le_max_right _ _) hn
  rcases le_total m n with hmn | hnm
  · rw [dist_comm, dist_eq_norm]
    exact key m n hmn hm1 hm2
  · rw [dist_eq_norm]
    exact key n m hnm hn1 hn2
set_option maxHeartbeats 2000000 in
/-- **第 2b-5 步（存在性部分）：极限代表元 `Ut t₀` 与它的两条性质**。

设 `s k` 是 2a 步为 `t₀ ∈ [0,T]` 选出的好点序列（步长 `d k`、局部积分主控 `M k → 0`、
`|s k - t₀| < d k`、`‖W (s k)‖² ≤ 4 M k/d k + 1`）。则存在 `L ∈ L²(Ω)`，使

1. `⟦u (s k)⟧ → L`（强收敛，`Lp` 范数）；
2. `‖L‖² = G t₀`（能量在极限处取到）；
3. 对一切好点 `r ∈ S`，`⟪L, ⟦u r⟧⟫ = Vt t₀ (W r)`（**弱配对的极限形式**）。

**证明**：

1. 2b-4（`mcGood_cauchySeq`）给 `⟦u (s k)⟧` 是 Cauchy 列，`L²(Ω)` 完备故收敛到某 `L`。
2. `‖⟦u (s k)⟧‖² = G (s k)`（`r ∈ S` 的第三条 + `h1zL2Sq`），
   `‖·‖` 对强极限连续，`G` 沿 `s k → t₀` 连续（`ContinuousOn` + `𝓝[Icc 0 T]`），
   故 `‖L‖² = lim ‖⟦u (s k)⟧‖² = lim G (s k) = G t₀`。
3. `mcGood_norm_sub_sq` 写开 `‖⟦u (s k)⟧ - ⟦u r⟧‖²` 并用两条 `‖·‖² = G` 消去，
   得 `⟪⟦u (s k)⟧, ⟦u r⟧⟫ = Vt (s k) (W r)`；左端沿强收敛 `→ ⟪L, ⟦u r⟧⟫`
   （内积连续性），右端沿 `Vt` 的连续性 `→ Vt t₀ (W r)`（`MemCTime T Vt` 在 `[0,T]` 上连续，
   `s k → t₀` 且 `s k ∈ [0,T]`），故两边极限相等。

**注**：这一步**只用到「给定一条满足 2a 条件的序列」**，不涉及「与序列选取无关」。
后者的需要来自最后的 `Ut : ℝ → L²` 必须由某一个确定规则定义；`Classical.choose`
即可（下面的 `Ut` 组装步），因为 2b-5 的三条性质对任意满足条件的序列都成立。 -/
theorem mcGood_exists_limit {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    {G : ℝ → ℝ} {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hv : MemL2Hneg1Time Ω T v)
    (hVtFTC : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      Vt t = Vt s + ∫ τ in s..t, ospVStarDerivCurve Ω v τ)
    (hVtC : MemCTime T Vt)
    (hGac : AbsolutelyContinuousOnInterval G 0 T)
    (hGcont : ContinuousOn G (Set.Icc 0 T))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T)
    {d M : ℕ → ℝ} (hd : ∀ k, 0 < d k) (hdT : ∀ k, d k ≤ T)
    (hd0 : Tendsto d atTop (𝓝 0)) (hM0 : Tendsto M atTop (𝓝 0))
    (hMnn : ∀ k, 0 ≤ M k) (hdanti : ∀ k m, k ≤ m → d m ≤ d k)
    {s : ℕ → ℝ} (hsS : ∀ k, s k ∈ mcGood Ω T u G Vt)
    (hsd : ∀ k, |s k - t₀| < d k)
    (hsnorm : ∀ k, ‖h1zMkTime Ω (u (s k))‖ ^ 2 ≤ 4 * M k / d k + 1) :
    ∃ L : L2 Ω,
      Tendsto (fun k => h1zToL2 Ω (h1zMkTime Ω (u (s k)))) atTop (𝓝 L) ∧
      ‖L‖ ^ 2 = G t₀ ∧
      ∀ r ∈ mcGood Ω T u G Vt,
        ⟪L, h1zToL2 Ω (h1zMkTime Ω (u r))⟫ = Vt t₀ (h1zMkTime Ω (u r)) := by
  classical
  -- `s k → t₀`
  have htend : Tendsto s atTop (𝓝 t₀) := by
    have hstep : ∀ k, |s k - t₀| ≤ d k := fun k => (hsd k).le
    have h0 : Tendsto (fun k => |s k - t₀|) atTop (𝓝 0) :=
      squeeze_zero (fun k => abs_nonneg _) hstep hd0
    have h1 : Tendsto (fun k => s k - t₀) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Real.norm_eq_abs, sub_zero] using h0
    have h2 := h1.add (tendsto_const_nhds (x := t₀))
    simpa only [sub_add_cancel, zero_add] using h2
  have htow : Tendsto s atTop (𝓝[Set.Icc 0 T] t₀) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨htend, Eventually.of_forall fun k =>
      ⟨le_of_lt (hsS k).1.1, le_of_lt (hsS k).1.2⟩⟩
  -- Cauchy 性与极限
  have hcauchy := mcGood_cauchySeq (T := T) (n := n) (u := u) (v := v) (G := G) (Vt := Vt)
    hv hVtFTC hGac ht₀ hd hdT hd0 hM0 hMnn hdanti hsS hsd hsnorm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, ?_, ?_⟩
  · -- (2) `‖L‖² = G t₀`
    have hsq : ∀ k, ‖h1zToL2 Ω (h1zMkTime Ω (u (s k)))‖ ^ 2 = G (s k) := by
      intro k
      have h := (hsS k).2.2.1
      simpa only [h1zL2Sq] using h.symm
    have hGtend : Tendsto (fun k => G (s k)) atTop (𝓝 (G t₀)) :=
      (hGcont.continuousWithinAt ht₀).tendsto.comp htow
    have h1 : Tendsto (fun k => ‖h1zToL2 Ω (h1zMkTime Ω (u (s k)))‖) atTop (𝓝 ‖L‖) :=
      hL.norm
    have h2 : Tendsto (fun k => ‖h1zToL2 Ω (h1zMkTime Ω (u (s k)))‖ ^ 2)
        atTop (𝓝 (‖L‖ ^ 2)) := h1.pow 2
    have h3 : Tendsto (fun k => ‖h1zToL2 Ω (h1zMkTime Ω (u (s k)))‖ ^ 2)
        atTop (𝓝 (G t₀)) := by
      simpa only [hsq] using hGtend
    exact tendsto_nhds_unique h2 h3
  · -- (3) 配对恒等式的极限
    intro r hr
    have hsq : ∀ k, ‖h1zToL2 Ω (h1zMkTime Ω (u (s k)))‖ ^ 2 = G (s k) := by
      intro k
      have h := (hsS k).2.2.1
      simpa only [h1zL2Sq] using h.symm
    have hsqr : ‖h1zToL2 Ω (h1zMkTime Ω (u r))‖ ^ 2 = G r := by
      have h := hr.2.2.1
      simpa only [h1zL2Sq] using h.symm
    have hinner : ∀ k, ⟪h1zToL2 Ω (h1zMkTime Ω (u (s k))),
        h1zToL2 Ω (h1zMkTime Ω (u r))⟫ = Vt (s k) (h1zMkTime Ω (u r)) := by
      intro k
      have h := mcGood_norm_sub_sq (T := T) hr (hsS k)
      rw [norm_sub_sq_real, hsq k, hsqr] at h
      linarith
    -- 左端：内积对强极限连续
    have hleft : Tendsto (fun k => ⟪h1zToL2 Ω (h1zMkTime Ω (u (s k))),
        h1zToL2 Ω (h1zMkTime Ω (u r))⟫) atTop
        (𝓝 ⟪L, h1zToL2 Ω (h1zMkTime Ω (u r))⟫) :=
      hL.inner tendsto_const_nhds
    -- 右端：`Vt` 连续
    have hright : Tendsto (fun k => ⟪h1zToL2 Ω (h1zMkTime Ω (u (s k))),
        h1zToL2 Ω (h1zMkTime Ω (u r))⟫) atTop
        (𝓝 (Vt t₀ (h1zMkTime Ω (u r)))) := by
      have hVtend : Tendsto (fun k => Vt (s k) (h1zMkTime Ω (u r))) atTop
          (𝓝 (Vt t₀ (h1zMkTime Ω (u r)))) :=
        ((ContinuousLinearMap.apply ℝ ℝ (h1zMkTime Ω (u r))).continuous.tendsto
          (Vt t₀)).comp ((hVtC.continuousWithinAt ht₀).tendsto.comp htow)
      have hfun : (fun k => Vt (s k) (h1zMkTime Ω (u r)))
          = fun k => ⟪h1zToL2 Ω (h1zMkTime Ω (u (s k))),
              h1zToL2 Ω (h1zMkTime Ω (u r))⟫ :=
        funext fun k => (hinner k).symm
      rw [hfun] at hVtend
      exact hVtend
    exact tendsto_nhds_unique hleft hright


set_option maxHeartbeats 2000000 in
/-- **第 2c 步（前半）：`L²` 值强连续代表元 `Ut` 的构造、(★) 与连续性**。

对每个 `t ∈ [0,T]`，用 2a 的**规范步长序列** `d k := min (1/(k+1)) (T/2)`
（与 `t` 无关）配 `mcGood_exists_seq` 选出好点序列 `s k → t`，再由 2b-4 + 2b-5 取极限，
得 `Ut t ∈ L²(Ω)`。于是存在 `Ut : ℝ → L²(Ω)` 使

1. `‖Ut t‖² = G t`（`t ∈ [0,T]`）；
2. 对一切 `r ∈ S`、`t ∈ [0,T]`，`‖Ut t - F r‖² = G t - G r - 2 ∫_r^t v τ (u r)`（(★)）；
3. `Ut` 在 `[0,T]` 上连续；
4. `t ∈ S` 时 `Ut t = F t`。

**(★) 的推导（纯代数，不取极限）**：由 2b-5 的配对式 `⟪Ut t, F r⟫ = Vt t (W r)`，
配合 `‖Ut t‖² = G t`、`‖F r‖² = G r` 与 `norm_sub_sq_real` 展开 `‖Ut t - F r‖²`；
再用 2b-2′（**任意次序**的配对 FTC）`Vt t (W r) = Vt r (W r) + ∫_r^t v τ (u r)`
与 `r ∈ S` 给的 `Vt r (W r) = G r` 换掉交叉项。

**连续性的证明（关键：不取 `k` 的极限）**：`t' ↦ ‖Ut t' - F r‖` 在 `[0,T]` 上连续，
因为 (★) 把它写成 `sqrt(G t' - G r - 2∫_r^{t'} v τ (u r))`，而 `G` 连续、
`t' ↦ ∫_r^{t'} v τ (u r)` 连续（`intervalIntegral.continuousOn_primitive_interval` +
端点搬运 `∫_0^t - ∫_0^r = ∫_r^t`，即 `intervalIntegral.integral_interval_sub_left`）。

然后给定 `ε`，对 `t₀` 的生成序列**固定一个** `k` 使 `‖F (s k) - Ut t₀‖ < ε/3`，
再对**固定参照点** `F (s k)` 用上面的连续性取 `δ`：
`‖Ut t' - Ut t₀‖ ≤ ‖Ut t' - F (s k)‖ + ‖F (s k) - Ut t₀‖ < ε`。
**这一步不需要 `‖W (s k)‖` 有界**——这正是它绕开 `M k / d k` 不受控的原因。 -/
theorem mcGood_exists_strongRep (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    {G : ℝ → ℝ} {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hVtFTC : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      Vt t = Vt s + ∫ τ in s..t, ospVStarDerivCurve Ω v τ)
    (hVtC : MemCTime T Vt)
    (hGac : AbsolutelyContinuousOnInterval G 0 T)
    (hGcont : ContinuousOn G (Set.Icc 0 T))
    (hS : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), t ∈ mcGood Ω T u G Vt) :
    ∃ Ut : ℝ → L2 Ω,
      (∀ t ∈ Set.Icc 0 T, ‖Ut t‖ ^ 2 = G t) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ r ∈ mcGood Ω T u G Vt,
        ‖Ut t - h1zToL2 Ω (h1zMkTime Ω (u r))‖ ^ 2
          = G t - G r - 2 * (∫ τ in r..t, v τ (u r))) ∧
      ContinuousOn Ut (Set.Icc 0 T) ∧
      (∀ t ∈ mcGood Ω T u G Vt, Ut t = h1zToL2 Ω (h1zMkTime Ω (u t))) := by
  classical
  -- (0) 与 `t` 无关的规范步长序列
  set d : ℕ → ℝ := fun k => min (1 / ((k : ℝ) + 1)) (T / 2) with hddef
  have hdpos : ∀ k, 0 < d k := by
    intro k
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      positivity
    have h2 : (0 : ℝ) < T / 2 := by linarith
    rw [hddef]
    exact lt_min h1 h2
  have hdle : ∀ k, d k ≤ T := by
    intro k
    rw [hddef]
    exact le_trans (min_le_right _ _) (by linarith)
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have htend : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [hddef]
    exact squeeze_zero (fun k => (hdpos k).le) (fun k => min_le_left _ _) htend
  have hdanti : ∀ k m : ℕ, k ≤ m → d m ≤ d k := by
    intro k m hkm
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h2 : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      linarith
    rw [hddef]
    exact min_le_min h1 le_rfl
  -- (1) 对每个 `t` 取一条生成序列与极限
  have hex : ∀ t : ℝ, ∃ (s : ℕ → ℝ) (L : L2 Ω), t ∈ Set.Icc 0 T →
      (∀ k, s k ∈ mcGood Ω T u G Vt) ∧ Tendsto s atTop (𝓝 t) ∧
      Tendsto (fun k => h1zToL2 Ω (h1zMkTime Ω (u (s k)))) atTop (𝓝 L) ∧
      ‖L‖ ^ 2 = G t ∧
      (∀ r ∈ mcGood Ω T u G Vt,
        ⟪L, h1zToL2 Ω (h1zMkTime Ω (u r))⟫ = Vt t (h1zMkTime Ω (u r))) := by
    intro t
    by_cases ht : t ∈ Set.Icc 0 T
    · obtain ⟨s, hsS, hstend, hsd, hsn⟩ :=
        mcGood_exists_seq (T := T) (u := u) (G := G) (Vt := Vt) hS hu ht hdpos hdle hd0
      have hMnn : ∀ k, 0 ≤ ∫ τ in Set.Ioo (max 0 (t - d k / 2)) (min T (t + d k / 2)),
          ‖h1zMkTime Ω (u τ)‖ ^ 2 := fun k => integral_nonneg (fun _ => by positivity)
      have hM0 : Tendsto (fun k => ∫ τ in Set.Ioo (max 0 (t - d k / 2)) (min T (t + d k / 2)),
          ‖h1zMkTime Ω (u τ)‖ ^ 2) atTop (𝓝 0) :=
        mcGood_localIntegral_tendsto_zero_seq (T := T) (u := u) hT hu ht hdpos hd0
      obtain ⟨L, hLtend, hL2, hpair⟩ :=
        mcGood_exists_limit (T := T) (u := u) (v := v) (G := G) (Vt := Vt) hv hVtFTC hVtC
          hGac hGcont ht hdpos hdle hd0 hM0 hMnn hdanti hsS hsd hsn
      exact ⟨s, L, fun _ => ⟨hsS, hstend, hLtend, hL2, hpair⟩⟩
    · exact ⟨fun _ => 0, 0, fun h => absurd h ht⟩
  choose sgen Lgen hgen using hex
  have hLsq : ∀ t ∈ Set.Icc 0 T, ‖Lgen t‖ ^ 2 = G t := fun t ht => (hgen t ht).2.2.2.1
  have hLpair : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ mcGood Ω T u G Vt,
      ⟪Lgen t, h1zToL2 Ω (h1zMkTime Ω (u r))⟫ = Vt t (h1zMkTime Ω (u r)) :=
    fun t ht => (hgen t ht).2.2.2.2
  have hLtend : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun k => h1zToL2 Ω (h1zMkTime Ω (u (sgen t k)))) atTop (𝓝 (Lgen t)) :=
    fun t ht => (hgen t ht).2.2.1
  have hsgen_mem : ∀ t ∈ Set.Icc 0 T, ∀ k, sgen t k ∈ mcGood Ω T u G Vt :=
    fun t ht => (hgen t ht).1
  have hsgen_tend : ∀ t ∈ Set.Icc 0 T, Tendsto (sgen t) atTop (𝓝 t) :=
    fun t ht => (hgen t ht).2.1
  -- (2) (★)：纯代数
  have hstar : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ mcGood Ω T u G Vt,
      ‖Lgen t - h1zToL2 Ω (h1zMkTime Ω (u r))‖ ^ 2
        = G t - G r - 2 * (∫ τ in r..t, v τ (u r)) := by
    intro t ht r hr
    have h1 : ‖Lgen t‖ ^ 2 = G t := hLsq t ht
    have h2 : ⟪Lgen t, h1zToL2 Ω (h1zMkTime Ω (u r))⟫ = Vt t (h1zMkTime Ω (u r)) :=
      hLpair t ht r hr
    have h3 : ‖h1zToL2 Ω (h1zMkTime Ω (u r))‖ ^ 2 = G r := by
      have h := hr.2.2.1
      simpa only [h1zL2Sq] using h.symm
    have hVr : Vt r (h1zMkTime Ω (u r)) = G r := by
      rw [hr.2.2.2, osp_gelfandEmbed_apply, real_inner_self_eq_norm_sq]
      simpa only [h1zL2Sq] using hr.2.2.1.symm
    have h4 : Vt t (h1zMkTime Ω (u r)) = G r + ∫ τ in r..t, v τ (u r) := by
      have hp := mcGood_pair_ftc' (T := T) (u := u) (v := v) (G := G) (Vt := Vt)
        hv hVtFTC hr r t ⟨le_of_lt hr.1.1, le_of_lt hr.1.2⟩ ⟨ht.1, ht.2⟩
      rw [hp, hVr]
    rw [norm_sub_sq_real, h1, h3, h2, h4]
    ring
  -- (3) 配对函数的可积性与 `t' ↦ ∫_r^{t'}` 的连续性
  have hpair_int : ∀ r ∈ mcGood Ω T u G Vt,
      Integrable (fun τ => v τ (u r)) (volume.restrict (Set.Ioo 0 T)) := by
    intro r hr
    have hpt : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)),
        ‖v τ (u r)‖ ≤ ((n : ℝ) + 1) * ‖h1zMkTime Ω (u r)‖ *
          (hneg1ENorm Ω (v τ)).toReal := by
      filter_upwards [hv.1] with τ hτ
      have hW : h1zMkTime Ω (u r) = h1zMk Ω ⟨u r, hr.2.1⟩ := h1zMkTime_eq hr.2.1
      have h1 : v τ (u r) = h1zVStarRep Ω (v τ) (h1zMkTime Ω (u r)) := by
        rw [hW]
        exact (h1zVStarRep_apply_h1zMk hτ ⟨u r, hr.2.1⟩).symm
      rw [h1]
      calc ‖(h1zVStarRep Ω (v τ)) (h1zMkTime Ω (u r))‖
          ≤ ‖h1zVStarRep Ω (v τ)‖ * ‖h1zMkTime Ω (u r)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (((n : ℝ) + 1) * (hneg1ENorm Ω (v τ)).toReal) * ‖h1zMkTime Ω (u r)‖ :=
            mul_le_mul_of_nonneg_right (h1zVStarRep_norm_le_hneg1ENorm hτ) (norm_nonneg _)
        _ = ((n : ℝ) + 1) * ‖h1zMkTime Ω (u r)‖ * (hneg1ENorm Ω (v τ)).toReal := by ring
    have hg : Integrable (fun τ => ((n : ℝ) + 1) * ‖h1zMkTime Ω (u r)‖ *
        (hneg1ENorm Ω (v τ)).toReal) (volume.restrict (Set.Ioo 0 T)) :=
      ((hv.2.1).integrable (by norm_num)).const_mul (((n : ℝ) + 1) * ‖h1zMkTime Ω (u r)‖)
    exact hg.mono' (hv.2.2.1 (u r)).aestronglyMeasurable hpt
  have hcont_prim : ∀ r ∈ mcGood Ω T u G Vt,
      ContinuousOn (fun t' => ∫ τ in r..t', v τ (u r)) (Set.Icc 0 T) := by
    intro r hr
    have hint := hpair_int r hr
    have hnull : volume ((Set.Icc (0 : ℝ) T) \ Set.Ioo 0 T) = 0 := by
      apply measure_mono_null _ (show volume (({0, T} : Set ℝ)) = 0 from
        measure_union_null Real.volume_singleton Real.volume_singleton)
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢
      by_cases hx0 : 0 < x
      · right
        by_contra hT'
        exact hx.2 ⟨hx0, lt_of_le_of_ne hx.1.2 hT'⟩
      · left
        linarith [hx.1.1]
    have hae : (Set.Icc (0 : ℝ) T : Set ℝ) ≤ᵐ[volume] Set.Ioo 0 T := by
      rw [MeasureTheory.ae_subset]
      exact hnull
    have hintIcc : Integrable (fun τ => v τ (u r)) (volume.restrict (Set.Icc 0 T)) :=
      hint.mono_measure (Measure.restrict_mono' hae le_rfl)
    have hprim : ContinuousOn (fun t' => ∫ τ in (0)..t', v τ (u r)) (Set.Icc 0 T) := by
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ))
        (b := T) (f := fun τ => v τ (u r)) (by rwa [Set.uIcc_of_le (le_of_lt hT)])
      rwa [Set.uIcc_of_le (le_of_lt hT)] at h
    have hEq : ∀ t' ∈ Set.Icc 0 T, (∫ τ in r..t', v τ (u r))
        = (∫ τ in (0)..t', v τ (u r)) - (∫ τ in (0)..r, v τ (u r)) := by
      intro t' ht'
      have h1 : IntervalIntegrable (fun τ => v τ (u r)) volume 0 t' := by
        rw [intervalIntegrable_iff, Set.uIoc_of_le ht'.1]
        have hsub : (Set.Ioc (0 : ℝ) t') ⊆ Set.Icc 0 T :=
          fun x hx => ⟨le_of_lt hx.1, le_trans hx.2 ht'.2⟩
        exact hintIcc.mono_measure (Measure.restrict_mono hsub le_rfl)
      have h2 : IntervalIntegrable (fun τ => v τ (u r)) volume 0 r := by
        rw [intervalIntegrable_iff, Set.uIoc_of_le (le_of_lt hr.1.1)]
        have hsub : (Set.Ioc (0 : ℝ) r) ⊆ Set.Icc 0 T :=
          fun x hx => ⟨le_of_lt hx.1, le_trans hx.2 (le_of_lt hr.1.2)⟩
        exact hintIcc.mono_measure (Measure.restrict_mono hsub le_rfl)
      have h3 := intervalIntegral.integral_interval_sub_left (a := (0 : ℝ)) (b := t')
        (c := r) (f := fun τ => v τ (u r)) h1 h2
      linarith
    exact (hprim.sub continuousOn_const).congr (fun t' ht' => hEq t' ht')
  -- (4) 固定参照点时的连续性
  have hcont_r : ∀ r ∈ mcGood Ω T u G Vt,
      ContinuousOn (fun t' => ‖Lgen t' - h1zToL2 Ω (h1zMkTime Ω (u r))‖) (Set.Icc 0 T) := by
    intro r hr
    have h1 : ContinuousOn (fun t' => ‖Lgen t' - h1zToL2 Ω (h1zMkTime Ω (u r))‖ ^ 2)
        (Set.Icc 0 T) := by
      have hG : ContinuousOn (fun t' => G t' - G r - 2 * (∫ τ in r..t', v τ (u r)))
          (Set.Icc 0 T) :=
        (hGcont.sub continuousOn_const).sub ((hcont_prim r hr).const_mul 2)
      exact hG.congr (fun t' ht' => hstar t' ht' r hr)
    refine h1.sqrt.congr (fun t' _ => ?_)
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  -- (5) `t ∈ S` 时 `Ut t = F t`
  have hLeqF : ∀ t ∈ mcGood Ω T u G Vt,
      Lgen t = h1zToL2 Ω (h1zMkTime Ω (u t)) := by
    intro t htm
    have ht : t ∈ Set.Icc 0 T := ⟨le_of_lt htm.1.1, le_of_lt htm.1.2⟩
    have h1 := hLtend t ht
    have h2 : Tendsto (fun k => h1zToL2 Ω (h1zMkTime Ω (u (sgen t k)))) atTop
        (nhds (h1zToL2 Ω (h1zMkTime Ω (u t)))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hδle⟩ := mcGood_continuous (T := T) hGcont hVtC htm ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hsgen_tend t ht)) δ hδ
      exact ⟨N, fun k hk => by
        simpa only [dist_eq_norm] using
          hδle (sgen t k) (hsgen_mem t ht k) (by simpa only [Real.dist_eq] using hN k hk)⟩
    exact tendsto_nhds_unique h1 h2
  -- (6) `Ut` 连续：`ε/3` 三段组装，**不取 `k` 的极限**
  have hLgenC : ContinuousOn Lgen (Set.Icc 0 T) := by
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hε3 : (0 : ℝ) < ε / 3 := by linarith
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hLtend t₀ ht₀) (ε / 3) hε3
    have hK' : ‖h1zToL2 Ω (h1zMkTime Ω (u (sgen t₀ K))) - Lgen t₀‖ < ε / 3 := by
      have h := hK K le_rfl
      rwa [dist_eq_norm] at h
    have hcW : ContinuousWithinAt
        (fun t' => ‖Lgen t' - h1zToL2 Ω (h1zMkTime Ω (u (sgen t₀ K)))‖)
        (Set.Icc 0 T) t₀ :=
      (hcont_r (sgen t₀ K) (hsgen_mem t₀ ht₀ K)).continuousWithinAt ht₀
    obtain ⟨δ, hδpos, hδ⟩ := (Metric.continuousWithinAt_iff.mp hcW) (ε / 3) hε3
    refine ⟨δ, hδpos, fun t' ht' hdist' => ?_⟩
    have h1 : ‖Lgen t' - h1zToL2 Ω (h1zMkTime Ω (u (sgen t₀ K)))‖
        < ‖Lgen t₀ - h1zToL2 Ω (h1zMkTime Ω (u (sgen t₀ K)))‖ + ε / 3 := by
      have h := hδ ht' (by simpa only [Real.dist_eq] using hdist')
      rw [Real.dist_eq, abs_lt] at h
      linarith [h.2]
    have h2 : ‖Lgen t' - Lgen t₀‖ < ε := by
      have h5 : ‖h1zToL2 Ω (h1zMkTime Ω (u (sgen t₀ K))) - Lgen t₀‖
          = ‖Lgen t₀ - h1zToL2 Ω (h1zMkTime Ω (u (sgen t₀ K)))‖ := norm_sub_rev _ _
      have h6 : Lgen t' - Lgen t₀
          = (Lgen t' - h1zToL2 Ω (h1zMkTime Ω (u (sgen t₀ K))))
            + (h1zToL2 Ω (h1zMkTime Ω (u (sgen t₀ K))) - Lgen t₀) := by abel
      have h7 : ‖Lgen t' - Lgen t₀‖
          ≤ ‖Lgen t' - h1zToL2 Ω (h1zMkTime Ω (u (sgen t₀ K)))‖
            + ‖h1zToL2 Ω (h1zMkTime Ω (u (sgen t₀ K))) - Lgen t₀‖ := by
        rw [h6]
        exact norm_add_le _ _
      linarith
    simpa only [dist_eq_norm] using h2
  exact ⟨Lgen, hLsq, hstar, hLgenC, hLeqF⟩
set_option maxHeartbeats 2000000 in
/-- **第 2c 步（后半）：搬运成 `MemCTimeL2` 代表元**。

由 `mcGood_exists_strongRep` 取 `Ut : ℝ → L²(Ω)`（`‖Ut t‖² = G t`、`Ut` 连续、
`S` 上 `Ut t = ⟦u t⟧`）。定义

`ut t := if u t ∈ H¹₀ ∧ ⟦u t⟧ = Ut t then u t else (Ut t : Ω → ℝ)`，

即「类相同时直接取 `u t`，否则取 `Ut t` 的代表元」——这是把 `u` 在零测集上的取值
逐点保留下来，从而 `u =ᵐ ut` 是**函数层面的逐点相等**（不是 a.e. 相等），
正是 `moreCalculus` 结论里 `u =ᵐ[volume.restrict (Ioo 0 T)] ut` 所需的强度。

三条搬运：
* `hclass : ⟦ut t⟧ = Ut t`（两个分支都验，`h1ZeroLp_coeFn`）；
* `hnorm : (l2ENorm Ω (ut t)).toReal = ‖Ut t‖`（`norm_h1ZeroLp` + `hclass`），
  故 `((l2ENorm Ω (ut t)).toReal)² = ‖Ut t‖² = G t`；
* `hsub : (l2ENorm Ω (ut t - ut t₀)).toReal = ‖Ut t - Ut t₀‖`：
  `ut t - ut t₀ =ᵐ (Ut t - Ut t₀)` 的代表元（`Lp.coeFn_sub` + `h1ZeroLp_coeFn_ae_eq`
  + `eLpNorm_congr_ae`），再 `Lp.norm_def`。这是 `MemCTimeL2` 的模连续性条件，
  直接由 `Ut` 的连续性搬来。

`u =ᵐ ut`：在满测的好点集 `S` 上 `⟦u t⟧ = Ut t`（`hUeqF` + `h1zMkTime_eq` +
`h1zToL2_h1zMk`），故 `ut t = u t`（`dite_eq_left` 分支）。 -/
theorem mcGood_exists_ctimeRep (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    {G : ℝ → ℝ} {Vt : ℝ → (H1ZeroSpace Ω →L[ℝ] ℝ)}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hVtFTC : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      Vt t = Vt s + ∫ τ in s..t, ospVStarDerivCurve Ω v τ)
    (hVtC : MemCTime T Vt)
    (hGac : AbsolutelyContinuousOnInterval G 0 T)
    (hGcont : ContinuousOn G (Set.Icc 0 T))
    (hS : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), t ∈ mcGood Ω T u G Vt) :
    ∃ ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      MemCTimeL2 Ω T ut ∧
        u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
        (∀ t ∈ Set.Icc 0 T, ((l2ENorm Ω (ut t)).toReal) ^ 2 = G t) := by
  classical
  obtain ⟨Ut, hUsq, hUstar, hUcont, hUeqF⟩ :=
    mcGood_exists_strongRep (T := T) (n := n) (u := u) (v := v) (G := G) (Vt := Vt)
      hT hu hv hVtFTC hVtC hGac hGcont hS
  set ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun t => if h : MemWkp0On 2 1 Ω (u t) ∧ h1ZeroLp Ω (u t) = Ut t then u t
      else (Ut t : EuclideanSpace ℝ (Fin n) → ℝ) with hutdef
  have hclass : ∀ t, h1ZeroLp Ω (ut t) = Ut t := by
    intro t
    by_cases h : MemWkp0On 2 1 Ω (u t) ∧ h1ZeroLp Ω (u t) = Ut t
    · have h1 : ut t = u t := by rw [hutdef]; exact dite_eq_left h
      rw [h1]
      exact h.2
    · have h1 : ut t = (Ut t : EuclideanSpace ℝ (Fin n) → ℝ) := by
        rw [hutdef]; exact dite_eq_right h
      rw [h1]
      exact h1ZeroLp_coeFn (Ut t)
  have hmem : ∀ t, MemLp (ut t) 2 (volume.restrict Ω) := by
    intro t
    by_cases h : MemWkp0On 2 1 Ω (u t) ∧ h1ZeroLp Ω (u t) = Ut t
    · have h1 : ut t = u t := by rw [hutdef]; exact dite_eq_left h
      rw [h1]
      exact memLp_of_memWkp0On h.1
    · have h1 : ut t = (Ut t : EuclideanSpace ℝ (Fin n) → ℝ) := by
        rw [hutdef]; exact dite_eq_right h
      rw [h1]
      exact Lp.memLp (Ut t)
  have hnorm : ∀ t, (l2ENorm Ω (ut t)).toReal = ‖Ut t‖ := by
    intro t
    calc (l2ENorm Ω (ut t)).toReal = ‖h1ZeroLp Ω (ut t)‖ := (norm_h1ZeroLp (hmem t)).symm
      _ = ‖Ut t‖ := by rw [hclass t]
  have hsq : ∀ t ∈ Set.Icc 0 T, ((l2ENorm Ω (ut t)).toReal) ^ 2 = G t := by
    intro t ht
    rw [hnorm t, hUsq t ht]
  have hae : ∀ t, (Ut t : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω] ut t := by
    intro t
    rw [← hclass t]
    exact h1ZeroLp_coeFn_ae_eq (hmem t)
  have hsub : ∀ t t₀, (l2ENorm Ω (fun x => ut t x - ut t₀ x)).toReal = ‖Ut t - Ut t₀‖ := by
    intro t t₀
    have hfun' : (fun x => ut t x - ut t₀ x) =ᵐ[volume.restrict Ω]
        ((Ut t - Ut t₀ : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) := by
      filter_upwards [Lp.coeFn_sub (Ut t) (Ut t₀), hae t, hae t₀] with x hx h1 h2
      rw [hx]
      simp only [Pi.sub_apply]
      rw [h1, h2]
    have hEq : l2ENorm Ω (fun x => ut t x - ut t₀ x) =
        l2ENorm Ω ((Ut t - Ut t₀ : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) :=
      eLpNorm_congr_ae hfun'
    rw [hEq, Lp.norm_def, l2ENorm]
  have hCT : MemCTimeL2 Ω T ut := by
    refine ⟨fun t _ => hmem t, ?_⟩
    intro t₀ ht₀ ε hε
    have hcont := (Metric.continuousWithinAt_iff.mp (hUcont.continuousWithinAt ht₀)) ε hε
    obtain ⟨δ, hδpos, hδ⟩ := hcont
    refine ⟨δ, hδpos, ?_⟩
    intro t ht hdist
    have hdist' : ‖Ut t - Ut t₀‖ < ε := by
      have h := hδ ht (by simpa only [Real.dist_eq] using hdist)
      simpa only [dist_eq_norm] using h
    rwa [hsub t t₀]
  have hueq : u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut := by
    filter_upwards [hS, ae_restrict_mem measurableSet_Ioo] with t htm hmemIoo
    have he : h1ZeroLp Ω (u t) = Ut t := by
      have h' : Ut t = h1ZeroLp Ω (u t) := by
        rw [hUeqF t htm, h1zMkTime_eq htm.2.1, h1zToL2_h1zMk]
      exact h'.symm
    have h1 : ut t = u t := by rw [hutdef]; exact dite_eq_left ⟨htm.2.1, he⟩
    exact h1.symm
  exact ⟨ut, hCT, hueq, hsq⟩

set_option maxHeartbeats 2000000 in
/-- **`moreCalculus` 的 (i) + (ii) 部分**：`C([0,T];L²)` 代表元、`AC` 能量与 a.e. 导数。

由 `moreCalculus_data` 取 `Vt`、`G`，`mcGood_ae` 给满测好点集 `S`，
`mcGood_exists_ctimeRep`（2c）给 `ut`。三条搬运：

* `AC`：`fun t => ((l2ENorm Ω (ut t)).toReal)² = G` 在 `uIcc 0 T = Icc 0 T` 上逐点相等，
  用 `AbsolutelyContinuousOnInterval.congr`（`Set.EqOn` 版本）搬运；
* a.e. 导数：对 `t ∈ (0,T)`，`Icc 0 T` 是 `t` 的邻域，故两函数在 `𝓝 t` 上最终相等
  （`Filter.eventually_of_mem` + `Icc_mem_nhds`），用
  `Filter.EventuallyEq.hasDerivAt_iff` 搬运；导数里的 `v t (u t)` 用 `hueq` 换成
  `v t (ut t)`（`t` 是逐点的函数相等，故可直接 `rw`）。 -/
theorem mcGood_moreCalculus_energy (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v) :
    ∃ ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      MemCTimeL2 Ω T ut ∧
        u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
        AbsolutelyContinuousOnInterval (fun t => ((l2ENorm Ω (ut t)).toReal) ^ 2) 0 T ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
          HasDerivAt (fun τ => ((l2ENorm Ω (ut τ)).toReal) ^ 2) (2 * v t (ut t)) t) := by
  classical
  obtain ⟨Vt, hVtC, hVtae, hVtFTC, -, -, G, hGcont, hGac, hGae, hGder⟩ :=
    moreCalculus_data (T := T) (n := n) hT hu hv hderiv
  have hS : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), t ∈ mcGood Ω T u G Vt :=
    mcGood_ae (T := T) (u := u) (G := G) (Vt := Vt) hu hGae hVtae
  obtain ⟨ut, hCT, hueq, hsq⟩ :=
    mcGood_exists_ctimeRep (T := T) (n := n) (u := u) (v := v) (G := G) (Vt := Vt)
      hT hu hv hVtFTC hVtC hGac hGcont hS
  refine ⟨ut, hCT, hueq, ?_, ?_⟩
  · -- 绝对连续性
    refine hGac.congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (le_of_lt hT)] at ht
    exact (hsq t ht).symm
  · -- a.e. 导数
    have hGder' : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        t ∈ Set.Icc 0 T → HasDerivAt G (2 * v t (u t)) t :=
      hGder.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)
    filter_upwards [hGder', hueq, ae_restrict_mem measurableSet_Ioo] with t hd he hmem
    have htIcc : t ∈ Set.Icc 0 T := ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
    have hEqOn : ∀ τ ∈ Set.Icc 0 T, ((l2ENorm Ω (ut τ)).toReal) ^ 2 = G τ := fun τ hτ => hsq τ hτ
    have hev : (fun τ => ((l2ENorm Ω (ut τ)).toReal) ^ 2) =ᶠ[𝓝 t] G :=
      Filter.eventually_of_mem (Icc_mem_nhds hmem.1 hmem.2) hEqOn
    have h1 : HasDerivAt (fun τ => ((l2ENorm Ω (ut τ)).toReal) ^ 2) (2 * v t (u t)) t :=
      hev.hasDerivAt_iff.mpr (hd htIcc)
    rw [he] at h1
    exact h1

set_option maxHeartbeats 1000000 in
/-- **`eLpNorm` 的平方等式**（`p = 2`）：`((eLpNorm f 2 μ).toReal)² = ∫ x, ‖f x‖^(2:ℝ) ∂μ`。

由 `MemLp.eLpNorm_eq_integral_rpow_norm`
（`eLpNorm f p μ = ofReal ((∫ a, ‖f a‖^p.toReal)^p.toReal⁻¹)`）取 `p = 2`、
`ENNReal.toReal_ofReal`、`Real.sqrt_eq_rpow` 与 `Real.sq_sqrt`。

这是把 `moreCalculus` (iii) 的 `eLpNorm` 形式与 `∫ h²` 形式（Hölder 可直接用）
接通的桥；本文件不引入 `DifferenceQuotient` 的 import，故就地给出。 -/
theorem mc_eLpNorm_two_toReal_sq {f : ℝ → ℝ} {μ : Measure ℝ} (hmem : MemLp f 2 μ) :
    ((eLpNorm f 2 μ).toReal) ^ 2 = ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ := by
  have hX : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) 2)
  have h2 : (eLpNorm f 2 μ).toReal = (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ ((2 : ℝ)⁻¹) := by
    have h1 := MemLp.eLpNorm_eq_integral_rpow_norm (μ := μ) (p := 2) (f := f)
      (by norm_num) (by norm_num) hmem
    have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h1, htoReal, ENNReal.toReal_ofReal (Real.rpow_nonneg hX _)]
  rw [h2, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt hX]

set_option maxHeartbeats 1000000 in
/-- **`H¹` 半范数的 `L²` 平方**：`A² = ∫_{(0,T)} (h1ZeroENorm Ω (u t)).toReal²`，
`A := (eLpNorm (fun t => (h1ZeroENorm Ω (u t)).toReal) 2 μ).toReal`。 -/
theorem mcGood_h1ZeroENorm_sq_eq {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) :
    ((eLpNorm (fun τ => (h1ZeroENorm Ω (u τ)).toReal) 2
        (volume.restrict (Set.Ioo 0 T))).toReal) ^ 2
      = ∫ τ in Set.Ioo 0 T, ((h1ZeroENorm Ω (u τ)).toReal) ^ 2 := by
  have h := mc_eLpNorm_two_toReal_sq (μ := volume.restrict (Set.Ioo 0 T)) hu.2.1
  rw [h]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, Real.rpow_two]

set_option maxHeartbeats 1000000 in
/-- **逐点配对界**：`|v t (u t)| ≤ (n+1)²·‖v t‖_{H^{-1}}·‖u t‖_{H¹}`（a.e.）。

证明走 `V*` 对偶而**不用** `hneg1ENorm` 的 `sSup` 上界工具（后者缺失，见
`BetterSpaceMapHneg1.lean` 第 43 行的记录）：`v t (u t) = F t (W t)`（`V*` 对偶配对），
故 `|v t (u t)| ≤ ‖F t‖_{V*} ‖W t‖_V`，再用
`h1zVStarRep_norm_le_hneg1ENorm`（`‖F t‖ ≤ (n+1)‖v t‖_{H^{-1}}`）与
`h1z_norm_h1zMk_le`（`‖W t‖ ≤ (n+1)‖u t‖_{H¹}`）。
两个 `(n+1)` 合起来是 `(n+1)²`。 -/
theorem mcGood_pairing_pointwise_le {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ‖v t (u t)‖ ≤ ((n : ℝ) + 1) ^ 2 * (hneg1ENorm Ω (v t)).toReal *
        (h1ZeroENorm Ω (u t)).toReal := by
  filter_upwards [hu.1, hv.1] with t hwkp hneg
  have hW : h1zMkTime Ω (u t) = h1zMk Ω ⟨u t, hwkp⟩ := h1zMkTime_eq hwkp
  have h1 : v t (u t) = h1zVStarRep Ω (v t) (h1zMkTime Ω (u t)) := by
    rw [hW]
    exact (h1zVStarRep_apply_h1zMk hneg ⟨u t, hwkp⟩).symm
  rw [h1]
  have h2 : ‖(h1zVStarRep Ω (v t)) (h1zMkTime Ω (u t))‖
      ≤ ‖h1zVStarRep Ω (v t)‖ * ‖h1zMkTime Ω (u t)‖ := ContinuousLinearMap.le_opNorm _ _
  have h3 : ‖h1zVStarRep Ω (v t)‖ ≤ ((n : ℝ) + 1) * (hneg1ENorm Ω (v t)).toReal :=
    h1zVStarRep_norm_le_hneg1ENorm hneg
  have h4 : ‖h1zMkTime Ω (u t)‖ ≤ ((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal := by
    rw [hW]
    exact h1z_norm_h1zMk_le hwkp
  have h5 : (0 : ℝ) ≤ ((n : ℝ) + 1) * (hneg1ENorm Ω (v t)).toReal :=
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  calc ‖(h1zVStarRep Ω (v t)) (h1zMkTime Ω (u t))‖
      ≤ ‖h1zVStarRep Ω (v t)‖ * ‖h1zMkTime Ω (u t)‖ := h2
    _ ≤ (((n : ℝ) + 1) * (hneg1ENorm Ω (v t)).toReal) *
          (((n : ℝ) + 1) * (h1ZeroENorm Ω (u t)).toReal) :=
        mul_le_mul h3 h4 (norm_nonneg _) h5
    _ = ((n : ℝ) + 1) ^ 2 * (hneg1ENorm Ω (v t)).toReal *
          (h1ZeroENorm Ω (u t)).toReal := by ring

set_option maxHeartbeats 2000000 in
/-- **(iii) 极大值估计**：`∃ C > 0, ∀ t ∈ Icc 0 T, (l2ENorm Ω (ut t)).toReal ≤ C·(A + B)`。

**两处对 docstring 八步的简化**：

1. **用 AM–GM 代替 Hölder**：`∫ HV·HU ≤ (1/2)(∫HV² + ∫HU²) = (B²+A²)/2`。
   常数只差 2 倍，够用，且避免 `integral_mul_le_Lp_mul_Lq_of_nonneg` 的 `rpow`→`sqrt` 换算。
2. **用 `deriv G` 代替 `t ↦ v t (u t)`**：`AC` 给
   `∫_0^t deriv G = G t - G 0` 与 `IntervalIntegrable (deriv G)`，而
   `deriv G τ = 2 v τ (u τ)` a.e.（`hGder`）。于是 `|G t - G 0| ≤ ∫_0^T |deriv G| ≤ 2K∫ HV·HU`。
   **这完全绕开 `t ↦ v t (u t)` 的联合强可测性**——`MemL2Hneg1Time` 第 3 条只给固定 `w`
   的 `AEMeasurable`，本来会卡死这一步。

**平均化（唯一容易写错的地方）**：`|G t - G 0| ≤ c`（`c := ∫_0^T |deriv G|`）给
`G 0 ≤ G t + c` 对**一切** `t` 成立；对 `t` 积分得 `T·G 0 ≤ ∫G + T·c`，即
`G 0 ≤ (1/T)∫G + c`。**不能**从 `∫G ≤ A²` 直接减出 `G 0`（`G ≥ 0` 只给
`∫G ≥ T·min G`，方向相反）。 -/
theorem mcGood_moreCalculus_bound (hT : 0 < T) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    {ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {G : ℝ → ℝ}
    (hGcont : ContinuousOn G (Set.Icc 0 T))
    (hGac : AbsolutelyContinuousOnInterval G 0 T)
    (hGder : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → HasDerivAt G (2 * v t (u t)) t)
    (hueq : u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut)
    (hsq : ∀ t ∈ Set.Icc 0 T, ((l2ENorm Ω (ut t)).toReal) ^ 2 = G t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
      (l2ENorm Ω (ut t)).toReal ≤
        C * ((eLpNorm (fun τ => (h1ZeroENorm Ω (u τ)).toReal) 2
              (volume.restrict (Set.Ioo 0 T))).toReal +
             (eLpNorm (fun τ => (hneg1ENorm Ω (v τ)).toReal) 2
              (volume.restrict (Set.Ioo 0 T))).toReal) := by
  classical
  set A : ℝ := (eLpNorm (fun τ => (h1ZeroENorm Ω (u τ)).toReal) 2
    (volume.restrict (Set.Ioo 0 T))).toReal with hA
  set B : ℝ := (eLpNorm (fun τ => (hneg1ENorm Ω (v τ)).toReal) 2
    (volume.restrict (Set.Ioo 0 T))).toReal with hB
  set K : ℝ := ((n : ℝ) + 1) ^ 2 with hK
  set Cst : ℝ := 1 + Real.sqrt (1 / T) + Real.sqrt (3 * K) with hCst
  have hAnn : 0 ≤ A := ENNReal.toReal_nonneg
  have hBnn : 0 ≤ B := ENNReal.toReal_nonneg
  have hKnn : 0 ≤ K := by rw [hK]; positivity
  have hCstpos : 0 < Cst := by
    have h1 := Real.sqrt_nonneg (1 / T)
    have h2 := Real.sqrt_nonneg (3 * K)
    rw [hCst]
    linarith
  refine ⟨Cst, hCstpos, fun t ht => ?_⟩
  -- 可积性
  have hHVsq : Integrable (fun τ => ((hneg1ENorm Ω (v τ)).toReal) ^ 2)
      (volume.restrict (Set.Ioo 0 T)) := hv.2.1.integrable_sq
  have hHUsq : Integrable (fun τ => ((h1ZeroENorm Ω (u τ)).toReal) ^ 2)
      (volume.restrict (Set.Ioo 0 T)) := hu.2.1.integrable_sq
  have hSumSq : Integrable (fun τ => ((hneg1ENorm Ω (v τ)).toReal) ^ 2 +
      ((h1ZeroENorm Ω (u τ)).toReal) ^ 2) (volume.restrict (Set.Ioo 0 T)) :=
    hHVsq.add hHUsq
  have hDom : Integrable (fun τ => (1 / 2) * (((hneg1ENorm Ω (v τ)).toReal) ^ 2 +
      ((h1ZeroENorm Ω (u τ)).toReal) ^ 2)) (volume.restrict (Set.Ioo 0 T)) :=
    hSumSq.const_mul (1 / 2)
  -- (1) 平方恒等式
  have hA2 : A ^ 2 = ∫ τ in Set.Ioo 0 T, ((h1ZeroENorm Ω (u τ)).toReal) ^ 2 := by
    rw [hA]
    exact mcGood_h1ZeroENorm_sq_eq (T := T) hu
  have hB2 : B ^ 2 = ∫ τ in Set.Ioo 0 T, ((hneg1ENorm Ω (v τ)).toReal) ^ 2 := by
    have h := mc_eLpNorm_two_toReal_sq (μ := volume.restrict (Set.Ioo 0 T)) hv.2.1
    rw [hB, h]
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, Real.rpow_two]
  -- (2) `∫ HV·HU ≤ (B²+A²)/2`
  have hAM : ∀ τ : ℝ, (hneg1ENorm Ω (v τ)).toReal * (h1ZeroENorm Ω (u τ)).toReal
      ≤ (1 / 2) * (((hneg1ENorm Ω (v τ)).toReal) ^ 2 + ((h1ZeroENorm Ω (u τ)).toReal) ^ 2) := by
    intro τ
    nlinarith [sq_nonneg ((hneg1ENorm Ω (v τ)).toReal - (h1ZeroENorm Ω (u τ)).toReal)]
  have hProdInt : Integrable (fun τ => (hneg1ENorm Ω (v τ)).toReal *
      (h1ZeroENorm Ω (u τ)).toReal) (volume.restrict (Set.Ioo 0 T)) := by
    refine Integrable.mono' hDom (hv.2.1.aestronglyMeasurable.mul hu.2.1.aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    exact hAM τ
  have hProd_le : (∫ τ in Set.Ioo 0 T, (hneg1ENorm Ω (v τ)).toReal *
      (h1ZeroENorm Ω (u τ)).toReal) ≤ (B ^ 2 + A ^ 2) / 2 := by
    have h := integral_mono_ae hProdInt hDom (Eventually.of_forall hAM)
    have h2 : (∫ τ in Set.Ioo 0 T, (1 / 2) * (((hneg1ENorm Ω (v τ)).toReal) ^ 2 +
          ((h1ZeroENorm Ω (u τ)).toReal) ^ 2)) = (B ^ 2 + A ^ 2) / 2 := by
      rw [integral_const_mul, integral_add hHVsq hHUsq, ← hB2, ← hA2]
      ring
    linarith [h, h2]
  -- (3) `|G t - G 0| ≤ c`
  have hderiv : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)), deriv G τ = 2 * v τ (u τ) := by
    have h1 : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)),
        τ ∈ Set.Icc 0 T → HasDerivAt G (2 * v τ (u τ)) τ :=
      hGder.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with τ hτ hmem
    exact (hτ ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩).deriv
  have hpt : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)),
      ‖deriv G τ‖ ≤ 2 * K * ((hneg1ENorm Ω (v τ)).toReal * (h1ZeroENorm Ω (u τ)).toReal) := by
    filter_upwards [hderiv, mcGood_pairing_pointwise_le (T := T) hu hv] with τ hd hp
    have hp' : |v τ (u τ)| ≤ K * (hneg1ENorm Ω (v τ)).toReal *
        (h1ZeroENorm Ω (u τ)).toReal := by
      rw [hK]
      rwa [Real.norm_eq_abs] at hp
    rw [hd, Real.norm_eq_abs, abs_mul]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h2]
    calc 2 * |v τ (u τ)| ≤ 2 * (K * (hneg1ENorm Ω (v τ)).toReal *
          (h1ZeroENorm Ω (u τ)).toReal) := by linarith [hp']
      _ = 2 * K * ((hneg1ENorm Ω (v τ)).toReal * (h1ZeroENorm Ω (u τ)).toReal) := by ring
  have hnullIoc : volume (Set.Ioc (0 : ℝ) T \ Set.Ioo 0 T) = 0 := by
    apply measure_mono_null _ (Real.volume_singleton (a := T))
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff] at hx ⊢
    by_contra hne
    exact hx.2 ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hne⟩
  have hderivOn : Integrable (deriv G) (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    have h := hGac.intervalIntegrable_deriv (a := (0 : ℝ)) (b := T)
    rwa [intervalIntegrable_iff, Set.uIoc_of_le (le_of_lt hT)] at h
  have hderivInt : Integrable (deriv G) (volume.restrict (Set.Ioo 0 T)) :=
    hderivOn.mono_measure (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl)
  have hderivAbsInt : Integrable (fun τ => |deriv G τ|) (volume.restrict (Set.Ioo 0 T)) :=
    hderivInt.abs
  have hdomInt : Integrable (fun τ => 2 * K * ((hneg1ENorm Ω (v τ)).toReal *
      (h1ZeroENorm Ω (u τ)).toReal)) (volume.restrict (Set.Ioo 0 T)) :=
    hProdInt.const_mul (2 * K)
  have hmonoAbs : (∫ τ in Set.Ioo 0 T, |deriv G τ|)
      ≤ 2 * K * (∫ τ in Set.Ioo 0 T, (hneg1ENorm Ω (v τ)).toReal *
          (h1ZeroENorm Ω (u τ)).toReal) := by
    have h := integral_mono_ae hderivAbsInt hdomInt hpt
    rwa [integral_const_mul] at h
  have hc_le : (∫ τ in Set.Ioo 0 T, |deriv G τ|) ≤ K * (A ^ 2 + B ^ 2) := by
    have h2 : 2 * K * (∫ τ in Set.Ioo 0 T, (hneg1ENorm Ω (v τ)).toReal *
        (h1ZeroENorm Ω (u τ)).toReal) ≤ 2 * K * ((B ^ 2 + A ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hProd_le (by positivity)
    nlinarith [hmonoAbs, h2]
  -- (4) `|G s - G 0| ≤ c`
  have hcT : 0 ≤ ∫ τ in Set.Ioo 0 T, |deriv G τ| := integral_nonneg (fun _ => abs_nonneg _)
  have hII : IntervalIntegrable (fun τ => |deriv G τ|) volume 0 T := by
    have h : Integrable (fun τ => |deriv G τ|) (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
      hderivOn.abs
    rwa [intervalIntegrable_iff, Set.uIoc_of_le (le_of_lt hT)]
  have hstep : ∀ s ∈ Set.Icc 0 T, |G s - G 0| ≤ ∫ τ in Set.Ioo 0 T, |deriv G τ| := by
    intro s hs
    have hmono : AbsolutelyContinuousOnInterval G 0 s := by
      refine hGac.mono ?_
      rw [Set.uIcc_of_le (le_of_lt hT), Set.uIcc_of_le hs.1]
      exact Set.Icc_subset_Icc le_rfl hs.2
    have hftc : G s - G 0 = ∫ τ in (0)..s, deriv G τ := by
      have h := hmono.integral_deriv_eq_sub (a := (0 : ℝ)) (b := s)
      linarith [h]
    rw [hftc]
    calc |∫ τ in (0)..s, deriv G τ|
        ≤ ∫ τ in (0)..s, |deriv G τ| := intervalIntegral.abs_integral_le_integral_abs hs.1
      _ ≤ ∫ τ in (0)..T, |deriv G τ| :=
          intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
            (Eventually.of_forall fun _ => abs_nonneg _) hII
      _ = ∫ τ in Set.Ioo 0 T, |deriv G τ| := by
          rw [intervalIntegral.integral_of_le (le_of_lt hT)]
          exact integral_Ioc_eq_integral_Ioo
  -- (5) `∫ G ≤ A²`
  have hGInt : Integrable G (volume.restrict (Set.Ioo 0 T)) := by
    have hGcont' : ContinuousOn G (Set.uIcc 0 T) := by
      rwa [Set.uIcc_of_le (le_of_lt hT)]
    have h : Integrable G (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
      have h2 := hGcont'.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := T)
      rwa [intervalIntegrable_iff, Set.uIoc_of_le (le_of_lt hT)] at h2
    exact h.mono_measure (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl)
  have hG_le : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)),
      G τ ≤ ((h1ZeroENorm Ω (u τ)).toReal) ^ 2 := by
    filter_upwards [hueq, hu.1, ae_restrict_mem measurableSet_Ioo] with τ he hwkp hmem
    have htIcc : τ ∈ Set.Icc 0 T := ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
    have h1 : G τ = ((l2ENorm Ω (ut τ)).toReal) ^ 2 := (hsq τ htIcc).symm
    have h2 : (l2ENorm Ω (ut τ)).toReal = (l2ENorm Ω (u τ)).toReal := by rw [he]
    have h3 : (l2ENorm Ω (u τ)).toReal ≤ (h1ZeroENorm Ω (u τ)).toReal := by
      rw [h1ZeroENorm_eq hwkp]
      exact ENNReal.toReal_mono (ne_of_lt (wkpENorm_lt_top hwkp.toMemWkpOn))
        (eLpNorm_le_wkpENorm hwkp.toMemWkpOn)
    rw [h1, h2]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h3 2
  have hGint_le : (∫ τ in Set.Ioo 0 T, G τ) ≤ A ^ 2 := by
    have h := integral_mono_ae hGInt hHUsq hG_le
    rwa [hA2]
  -- (6) 平均化
  have hvol : (volume.restrict (Set.Ioo 0 T)).real Set.univ = T := by
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hconstInt : Integrable (fun _ : ℝ => G 0) (volume.restrict (Set.Ioo 0 T)) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    exact integrable_const _
  have hpt2 : ∀ s ∈ Set.Icc 0 T, G 0 ≤ G s + ∫ τ in Set.Ioo 0 T, |deriv G τ| := by
    intro s hs
    have h1 := hstep s hs
    have h2 : -(G s - G 0) ≤ |G s - G 0| := neg_le_abs _
    linarith [h1, h2]
  have hG0le : G 0 ≤ (1 / T) * (∫ s in Set.Ioo 0 T, G s)
      + (∫ τ in Set.Ioo 0 T, |deriv G τ|) := by
    have hL : (∫ _s in Set.Ioo 0 T, G 0) = T * G 0 := by
      rw [integral_const, hvol, smul_eq_mul]
    have hR : (∫ s in Set.Ioo 0 T, (G s + ∫ τ in Set.Ioo 0 T, |deriv G τ|))
        = (∫ s in Set.Ioo 0 T, G s) + T * (∫ τ in Set.Ioo 0 T, |deriv G τ|) := by
      rw [integral_add hGInt (integrable_const _), integral_const, hvol, smul_eq_mul]
    have hmono := integral_mono_ae hconstInt
      (hGInt.add (integrable_const (∫ τ in Set.Ioo 0 T, |deriv G τ|)))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hpt2 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
    have h2 : T * G 0 ≤ (∫ s in Set.Ioo 0 T, G s)
        + T * (∫ τ in Set.Ioo 0 T, |deriv G τ|) := by
      calc T * G 0 = (∫ _s in Set.Ioo 0 T, G 0) := hL.symm
        _ ≤ (∫ s in Set.Ioo 0 T, (G s + ∫ τ in Set.Ioo 0 T, |deriv G τ|)) := hmono
        _ = (∫ s in Set.Ioo 0 T, G s) + T * (∫ τ in Set.Ioo 0 T, |deriv G τ|) := hR
    have h3 : ((∫ s in Set.Ioo 0 T, G s) + T * (∫ τ in Set.Ioo 0 T, |deriv G τ|)) / T
        = (1 / T) * (∫ s in Set.Ioo 0 T, G s) + (∫ τ in Set.Ioo 0 T, |deriv G τ|) := by
      field_simp
    calc G 0 = T * G 0 / T := by field_simp
      _ ≤ ((∫ s in Set.Ioo 0 T, G s)
          + T * (∫ τ in Set.Ioo 0 T, |deriv G τ|)) / T :=
          div_le_div_of_nonneg_right h2 hT.le
      _ = (1 / T) * (∫ s in Set.Ioo 0 T, G s)
          + (∫ τ in Set.Ioo 0 T, |deriv G τ|) := h3
  -- (7) 汇总
  have hGt : G t ≤ A ^ 2 / T + 3 * (K * (A ^ 2 + B ^ 2)) := by
    have h1 : G 0 ≤ A ^ 2 / T + 2 * (K * (A ^ 2 + B ^ 2)) := by
      have h3 : (1 / T) * (∫ s in Set.Ioo 0 T, G s) ≤ (1 / T) * A ^ 2 :=
        mul_le_mul_of_nonneg_left hGint_le (by positivity)
      have h5 : (1 / T) * A ^ 2 = A ^ 2 / T := by ring
      linarith [hG0le, h3, hc_le, h5]
    have h2 : G t - G 0 ≤ ∫ τ in Set.Ioo 0 T, |deriv G τ| := by
      have h6 := le_abs_self (G t - G 0)
      have h7 := hstep t ht
      linarith
    nlinarith [h1, h2, hc_le]
  -- (8) `sqrt` 拆项
  have hnn : (0 : ℝ) ≤ (l2ENorm Ω (ut t)).toReal := ENNReal.toReal_nonneg
  have hsqrt : (l2ENorm Ω (ut t)).toReal = Real.sqrt (G t) := by
    rw [← hsq t ht, Real.sqrt_sq hnn]
  rw [hsqrt]
  have hx : 0 ≤ A ^ 2 / T := by positivity
  have hy : 0 ≤ 3 * (K * (A ^ 2 + B ^ 2)) := by
    have h8 : 0 ≤ A ^ 2 + B ^ 2 := by positivity
    nlinarith [hKnn, h8]
  have hsq_add : A ^ 2 / T + 3 * (K * (A ^ 2 + B ^ 2))
      ≤ (Real.sqrt (A ^ 2 / T) + Real.sqrt (3 * (K * (A ^ 2 + B ^ 2)))) ^ 2 := by
    have h1' : (Real.sqrt (A ^ 2 / T)) ^ 2 = A ^ 2 / T := Real.sq_sqrt hx
    have h2' : (Real.sqrt (3 * (K * (A ^ 2 + B ^ 2)))) ^ 2 = 3 * (K * (A ^ 2 + B ^ 2)) :=
      Real.sq_sqrt hy
    have h3' : (0 : ℝ) ≤ Real.sqrt (A ^ 2 / T) * Real.sqrt (3 * (K * (A ^ 2 + B ^ 2))) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h4' : (Real.sqrt (A ^ 2 / T) + Real.sqrt (3 * (K * (A ^ 2 + B ^ 2)))) ^ 2
        = A ^ 2 / T + 3 * (K * (A ^ 2 + B ^ 2))
          + 2 * (Real.sqrt (A ^ 2 / T) * Real.sqrt (3 * (K * (A ^ 2 + B ^ 2)))) := by
      rw [add_sq, h1', h2']
      ring
    rw [h4']
    linarith
  have h1 : Real.sqrt (G t) ≤ Real.sqrt (A ^ 2 / T)
      + Real.sqrt (3 * (K * (A ^ 2 + B ^ 2))) := by
    calc Real.sqrt (G t) ≤ Real.sqrt (A ^ 2 / T + 3 * (K * (A ^ 2 + B ^ 2))) :=
          Real.sqrt_le_sqrt hGt
      _ ≤ Real.sqrt ((Real.sqrt (A ^ 2 / T)
            + Real.sqrt (3 * (K * (A ^ 2 + B ^ 2)))) ^ 2) := Real.sqrt_le_sqrt hsq_add
      _ = Real.sqrt (A ^ 2 / T) + Real.sqrt (3 * (K * (A ^ 2 + B ^ 2))) :=
          Real.sqrt_sq (by positivity)
  have h2 : Real.sqrt (A ^ 2 / T) ≤ A * Real.sqrt (1 / T) := by
    have hrhs : Real.sqrt (1 / T) = Real.sqrt (T⁻¹) := by rw [one_div]
    rw [hrhs, div_eq_mul_inv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ A ^ 2),
      Real.sqrt_sq hAnn]
  have h3 : Real.sqrt (3 * (K * (A ^ 2 + B ^ 2))) ≤ Real.sqrt (3 * K) * (A + B) := by
    have h4 : 3 * (K * (A ^ 2 + B ^ 2)) = 3 * K * (A ^ 2 + B ^ 2) := by ring
    rw [h4, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3 * K)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h5 : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by nlinarith [mul_nonneg hAnn hBnn]
    calc Real.sqrt (A ^ 2 + B ^ 2) ≤ Real.sqrt ((A + B) ^ 2) := Real.sqrt_le_sqrt h5
      _ = A + B := Real.sqrt_sq (by linarith)
  have h6 : A * Real.sqrt (1 / T) ≤ (A + B) * Real.sqrt (1 / T) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    linarith
  have h7 : (A + B) * Real.sqrt (1 / T) + Real.sqrt (3 * K) * (A + B)
      = (Real.sqrt (1 / T) + Real.sqrt (3 * K)) * (A + B) := by ring
  have h8 : (Real.sqrt (1 / T) + Real.sqrt (3 * K)) * (A + B) ≤ Cst * (A + B) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [hCst]
    linarith [Real.sqrt_nonneg (1 / T), Real.sqrt_nonneg (3 * K)]
  linarith [h1, h2, h3, h6, h7, h8]

set_option maxHeartbeats 2000000 in
/-- **更多微积分**（`theorem:ch05-更多微积分`，Evans §5.9 定理 3）。

陈述与 `OtherSpaces.lean` 中原声明**逐字相同**（第十一轮迁入本文件）。设
`u ∈ L²(0,T;H¹₀(U))` 且 `u' ∈ L²(0,T;H⁻¹(U))`（`v = u'`）。则

(i) 在一个零测集上重新定义后 `u ∈ C([0,T];L²(U))`；
(ii) `t ↦ ‖u(t)‖²_{L²(U)}` 在 `[0,T]` 上绝对连续，且对 a.e. `t`
   `d/dt ‖u(t)‖²_{L²(U)} = 2⟨u'(t), u(t)⟩`；
(iii) `max_{0≤t≤T} ‖u(t)‖_{L²(U)} ≤ C (‖u‖_{L²(0,T;H¹₀(U))} + ‖u'‖_{L²(0,T;H⁻¹(U))})`。

**证明组装**（路线 B，不走时间磨光）：
1. `moreCalculus_data` 给 `V*` 值连续代表元 `Vt` 与 `AC` 能量 `G`（含 `G' = 2v(u)` a.e.）；
2. `mcGood_ae` 给满测好点集 `S`；
3. `mcGood_exists_ctimeRep`（2c）给 `ut`：`MemCTimeL2`、`u =ᵐ ut`、
   `((l2ENorm Ω (ut t)).toReal)² = G t`（`t ∈ [0,T]`）；
4. `AC` 与 a.e. 导数由 `G` 搬运（`AbsolutelyContinuousOnInterval.congr` +
   `Filter.EventuallyEq.hasDerivAt_iff`，`t ∈ (0,T)` 时 `Icc 0 T` 是 `t` 的邻域）；
5. (iii) 由 `mcGood_moreCalculus_bound`。
-/
theorem moreCalculus {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : MemL2H1ZeroTime Ω T u) (hv : MemL2Hneg1Time Ω T v)
    (hderiv : HasWeakDerivTimeHneg1 Ω T u v) :
    ∃ ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      MemCTimeL2 Ω T ut ∧ u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
        AbsolutelyContinuousOnInterval (fun t => ((l2ENorm Ω (ut t)).toReal) ^ 2) 0 T ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
          HasDerivAt (fun τ => ((l2ENorm Ω (ut τ)).toReal) ^ 2) (2 * v t (ut t)) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
          (l2ENorm Ω (ut t)).toReal ≤
            C * ((eLpNorm (fun τ => (h1ZeroENorm Ω (u τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal +
                 (eLpNorm (fun τ => (hneg1ENorm Ω (v τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal) := by
  classical
  obtain ⟨Vt, hVtC, hVtae, hVtFTC, -, -, G, hGcont, hGac, hGae, hGder⟩ :=
    moreCalculus_data (T := T) (n := n) hT hu hv hderiv
  have hS : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), t ∈ mcGood Ω T u G Vt :=
    mcGood_ae (T := T) (u := u) (G := G) (Vt := Vt) hu hGae hVtae
  obtain ⟨ut, hCT, hueq, hsq⟩ :=
    mcGood_exists_ctimeRep (T := T) (n := n) (u := u) (v := v) (G := G) (Vt := Vt)
      hT hu hv hVtFTC hVtC hGac hGcont hS
  -- (ii) 绝对连续性
  have hAC : AbsolutelyContinuousOnInterval
      (fun t => ((l2ENorm Ω (ut t)).toReal) ^ 2) 0 T := by
    refine hGac.congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (le_of_lt hT)] at ht
    exact (hsq t ht).symm
  -- (ii) a.e. 导数
  have hDer : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      HasDerivAt (fun τ => ((l2ENorm Ω (ut τ)).toReal) ^ 2) (2 * v t (ut t)) t := by
    have hGder' : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        t ∈ Set.Icc 0 T → HasDerivAt G (2 * v t (u t)) t :=
      hGder.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)
    filter_upwards [hGder', hueq, ae_restrict_mem measurableSet_Ioo] with t hd he hmem
    have htIcc : t ∈ Set.Icc 0 T := ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
    have hev : (fun τ => ((l2ENorm Ω (ut τ)).toReal) ^ 2) =ᶠ[nhds t] G :=
      Filter.eventually_of_mem (Icc_mem_nhds hmem.1 hmem.2) (fun τ hτ => hsq τ hτ)
    have h1 : HasDerivAt (fun τ => ((l2ENorm Ω (ut τ)).toReal) ^ 2)
        (2 * v t (u t)) t :=
      hev.hasDerivAt_iff.mpr (hd htIcc)
    rw [he] at h1
    exact h1
  -- (iii) 极大值估计
  obtain ⟨C, hCpos, hC⟩ :=
    mcGood_moreCalculus_bound (T := T) (n := n) (u := u) (v := v) hT hu hv
      (ut := ut) (G := G) hGcont hGac hGder hueq hsq
  exact ⟨ut, hCT, hueq, hAC, hDer, C, hCpos, hC⟩

/-! ## 进度与剩余缺口

**已完成**（全部 `lake env lean` 0 error / 0 warning，零 sorry）。

数据层与好点集（828 行之前已有）：
* `moreCalculus_data`：`V*` 值连续代表元 `Vt`（含 `V*` 值 FTC、a.e. 导数）与 `AC` 能量函数 `G`；
* `mcGood` / `mcGood_ae` / `mcGood_dense`；`mcGood_norm_sub_sq`；`mcGood_continuous`；
* 2a：`mcGood_exists_control` / `mcGood_exists_seq`；
* 2b-1：`mcGood_localIntegral_tendsto_zero` / `_seq`；
* 2b-2 / 2b-3：`mcGood_pair_ftc` / `_ftc'`、`mcGood_norm_sub_sq_ftc` / `_ftc'`。

2b-4、2b-5（Cauchy 估计与极限代表元）：
* `mcGood_ae_norm_vstarDeriv_le` / `mcGood_intervalIntegral_h_le`；
* `mcGood_integral_abs_pairing_le`（**:776**）；
* `mcGood_cross_term_le`（**:933**）；
* `mcGood_cauchySeq`（**:1051**）：`CauchySeq (fun k => ⟦u (s k)⟧)`；
* `mcGood_exists_limit`（**:1197**）：`∃ L, ⟦u (s k)⟧ → L ∧ ‖L‖² = G t₀ ∧ ∀ r ∈ S, ⟪L, ⟦u r⟧⟫ = Vt t₀ (W r)`。

2c（强连续代表元 `Ut`）：
* `mcGood_exists_strongRep`（**:1316**）：`∃ Ut : ℝ → L²(Ω)` 使
  ① `‖Ut t‖² = G t`；② **(★)** `∀ t ∈ [0,T], ∀ r ∈ S`：
  `‖Ut t - ⟦u r⟧‖² = G t - G r - 2∫_r^t v τ (u r)`；③ `Ut` 在 `[0,T]` 上连续；
  ④ `t ∈ S → Ut t = ⟦u t⟧`。
  (★) 是**纯代数**（`norm_sub_sq_real` + 2b-5 配对 + 2b-2′ 任意次序 FTC + `r ∈ S` 处的
  `Vt r (W r) = G r`），**不取极限**。
  连续性靠「固定参照点 + `ε/3`」：`t' ↦ ‖Ut t' - ⟦u r⟧‖` 由 (★) 化成
  `sqrt(G t' - G r - 2∫_r^{t'} v τ (u r))`，连续（`hGcont` +
  `intervalIntegral.continuousOn_primitive_interval` + `integral_interval_sub_left`
  给 `∫_0^t - ∫_0^r = ∫_r^t`）；给定 `ε` **固定一个** `k` 使 `‖⟦u (s k)⟧ - Ut t₀‖ < ε/3`，
  再对 `F (s k)` 取 `δ`。**对 `k` 不取极限 ⟹ 不需要 `‖W (s k)‖` 有界**
  （它只有 `‖W‖² ≤ 4M_k/d_k + 1`，`M_k/d_k` 不受控——这是原路线图第 4 步为假的原因）。
* `mcGood_exists_ctimeRep`（**:1565**）：`∃ ut, MemCTimeL2 Ω T ut ∧ u =ᵐ ut ∧
  ∀ t ∈ [0,T], ((l2ENorm Ω (ut t)).toReal)² = G t`。
  `ut t := if u t ∈ H¹₀ ∧ ⟦u t⟧ = Ut t then u t else (Ut t : Ω → ℝ)`
  （`dif` 技巧，使 `u =ᵐ ut` 是**函数层面**逐点相等，而非 a.e. 于 `Ω`）；
  `l2ENorm (ut t - ut t₀) = ‖Ut t - Ut t₀‖` 用 `Lp.coeFn_sub` + `eLpNorm_congr_ae`
  + `Lp.norm_def`。注意 `dif_pos`/`dif_neg` 已弃用，用 `dite_eq_left`/`dite_eq_right`。

4c（搬迁，**部分完成**）：
* `mcGood_moreCalculus_energy`（**:1662**）：`moreCalculus` 的 (i) + (ii) 已证——
  `∃ ut, MemCTimeL2 Ω T ut ∧ u =ᵐ ut ∧ AC (fun t => ((l2ENorm Ω (ut t)).toReal)²) 0 T ∧
  ∀ᵐ t, HasDerivAt (fun τ => ((l2ENorm Ω (ut τ)).toReal)²) (2 v t (ut t)) t`。
  `AC` 用 `AbsolutelyContinuousOnInterval.congr`（`Set.EqOn` 版本）；
  a.e. 导数用 `Filter.eventually_of_mem (Icc_mem_nhds …)` +
  `Filter.EventuallyEq.hasDerivAt_iff`；`hGder` 原本是 `∀ᵐ t ∂volume`，需先
  `filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)` 搬到限制测度。

(iii) 极大值估计的**预备工具**（本轮新增，已证）：
* `mc_eLpNorm_two_toReal_sq`（**:1708**）：`((eLpNorm f 2 μ).toReal)² = ∫ x, ‖f x‖^(2:ℝ) ∂μ`。
  证明：`MemLp.eLpNorm_eq_integral_rpow_norm` 取 `p = 2` → `ENNReal.toReal_ofReal` →
  `Real.sqrt_eq_rpow` → `Real.sq_sqrt`。**这是 `eLpNorm` 形式与 `∫ h²` 形式（Hölder
  可直接用）之间的桥**；不引入 `DifferenceQuotient` 的 import，故就地给出。
  坑：`rw` 前必须先把 `(2 : ℝ≥0∞).toReal` 化成 `2`（否则 `ENNReal.toReal_ofReal`
  的模式匹配不上）。
* `mcGood_h1ZeroENorm_sq_eq`（**:1722**）：`A² = ∫_{(0,T)} (h1ZeroENorm Ω (u t)).toReal²`。
* `mcGood_pairing_pointwise_le`（**:1742**）：a.e.
  `‖v t (u t)‖ ≤ (n+1)² ‖v t‖_{H^{-1}} ‖u t‖_{H¹}`。
  **关键：绕开 `hneg1ENorm` 缺失的 `sSup` 上界工具**（`BetterSpaceMapHneg1.lean:43`
  记录的缺口）——不改走 `hneg1ENorm` 的定义，而走 `V*` 对偶：
  `v t (u t) = F t (W t)`，故 `≤ ‖F t‖_{V*} ‖W t‖_V`，再用
  `h1zVStarRep_norm_le_hneg1ENorm` 与 `h1z_norm_h1zMk_le`（两个 `(n+1)` 相乘）。

**记号**：`F t := h1zToL2 Ω (h1zMkTime Ω (u t))`、`W t := h1zMkTime Ω (u t)`、
`μ := volume.restrict (Ioo 0 T)`、`F' t := ospVStarDerivCurve Ω v t`、
`HU t := (h1ZeroENorm Ω (u t)).toReal`、`HV t := (hneg1ENorm Ω (v t)).toReal`、
`A := (eLpNorm HU 2 μ).toReal`、`B := (eLpNorm HV 2 μ).toReal`、`K := (n+1)²`。

## 剩余：只有 (iii) 极大值估计 + 4c 搬迁

要证：`∃ C > 0, ∀ t ∈ Icc 0 T, (l2ENorm Ω (ut t)).toReal ≤ C * (A + B)`。**路线已完全打通**
（所有 API 均已核实存在），剩余是约 120–150 行装配：

1. `A² = ∫_{Ioo 0 T} HU²`、`B² = ∫_{Ioo 0 T} HV²`（`mcGood_h1ZeroENorm_sq_eq` +
   `mc_eLpNorm_two_toReal_sq` + `hv.2.1`）。
2. **Hölder**：`∫_{Ioo 0 T} HV·HU ≤ B·A`
   （`integral_mul_le_Lp_mul_Lq_of_nonneg`，`p = q = 2`，`⟨2,2⟩` 的 `HolderConjugate`；
   再 `(∫HV²)^{1/2} = B`、`(∫HU²)^{1/2} = A`，`Real.sqrt_sq`）。**不需要**乘积的可积性
   （该引理只要求两个 `MemLp`）。
3. `∫_{Ioo 0 T} |v t (u t)| ≤ K·(B·A)`：逐点用 `mcGood_pairing_pointwise_le`，
   可积性用 `Integrable.mono'` 配主控 `K/2·(HV² + HU²)`（AM–GM
   `2·HV·HU ≤ HV²+HU²`；`HV²`、`HU²` 由 `MemLp.integrable_sq` 可积）。
   **可测性坑**：`MemL2Hneg1Time` 第 3 条只给固定 `w` 的 `AEMeasurable`，
   `t ↦ v t (u t)` 的强可测性要另走
   `AEStronglyMeasurable.clm_apply hv.2.2.2 hu.2.2.1`（`F` 与 `W` 均强可测）
   + `h1zVStarRep_ae_apply hv` 的 a.e. 相等。
4. `G t = G 0 + ∫_0^t 2 v τ (u τ)`（`t ∈ Icc 0 T`）：`hGac.mono` 给
   `AC G 0 t`（`uIcc 0 t ⊆ uIcc 0 T`）+ `lineIntegral_sub_eq_integral_of_hasDerivAt_ae`
   （`Tools/LineIntegral.lean`，本文件的 import 锥内）。
5. `∫_{Ioo 0 T} G ≤ A²`：`G t = ((l2ENorm Ω (ut t)).toReal)²`，`ut =ᵐ u` 故
   `(l2ENorm Ω (ut t)).toReal = (l2ENorm Ω (u t)).toReal ≤ HU t`
   （`eLpNorm_le_wkpENorm` + `h1ZeroENorm_eq`，照 `osp_memLpTime_h1ZeroLp` 的写法），再逐点平方比较。
6. `G 0 ≤ A²/T + 2K·B·A`：对 `t` 积分第 4 条 ——
   `T·G 0 = ∫_{Ioo 0 T} G 0 ≤ ∫ G + 2T·∫|v(u)| ≤ A² + 2TK·B·A`，除以 `T`。
7. `G t ≤ A²/T + 4K·B·A`（第 4 条 + 第 3 条 + 第 6 条）。
8. 取 `C := 1 + sqrt (1/T) + 2*sqrt K`（`hT : 0 < T` 保证正）：
   `(l2ENorm Ω (ut t)).toReal = sqrt(G t) ≤ sqrt(A²/T) + sqrt(4K·B·A)
   = A/sqrt T + 2√K·sqrt(A·B) ≤ A/√T + √K·(A+B) ≤ C(A+B)`
   （`Real.sqrt_add_le` / `Real.sqrt_mul` / AM–GM `2√(AB) ≤ A+B`）。

**4c 搬迁**（`sorry` 降到 1）：**必须等 (iii) 证完**，否则 `moreCalculus` 仍不可证。
步骤：`cp OtherSpaces.lean /tmp/` → `send_message` 给 `bsp-3` 暂停 → 把
`OtherSpaces.lean:4400` 的 `theorem moreCalculus … := by sorry` **整块删除并留注释**
（陈述逐字搬入本文件）→ 本文件加 `theorem moreCalculus`（陈述与
`OtherSpaces.lean:4384-4399` 逐字相同，名字仍是 `LeanProject.PDE.otherSpaces.moreCalculus`，
只是换了模块）→ `MathNote/PDE/Chapter5.lean` 加 `import MathNote.PDE.TimeCalculus.MoreCalculusDone`
→ 补 `#print axioms` 三条标准公理。**本轮未动 `OtherSpaces.lean`，`sorry` 仍为 2。**

**编码陷阱汇总**（本轮踩到并已记录）：`⟪x, y⟫_ℝ`（带 `ℝ` 下标）在本工程不可解析，
一律写 `⟪x, y⟫`；`Measure.ae_mono` 的完整名是 `MeasureTheory.ae_mono`；
`Metric.continuousWithinAt_iff` 的 `x` 是严格隐式 `⦃x⦄`（可由后续 `x ∈ s` 推出）；
`dif_pos`/`dif_neg` 已弃用 → `dite_eq_left`/`dite_eq_right`；
`Tendsto.clm_apply` 不存在，求值连续性用
`(ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto`；
`IntervalIntegrable` 的 `intervalIntegrable_iff` 在根命名空间（非 `intervalIntegral.`）。 -/
