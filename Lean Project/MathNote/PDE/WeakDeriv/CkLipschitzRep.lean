import MathNote.PDE.WeakDeriv.PartialDerivFromWeak
import MathNote.PDE.WeakDeriv.WkpNormLoc
import MathNote.PDE.WeakDeriv.LocalDerivAppend

/-!
# `corollary:ch05-Wkinfty代表元` 的 `(⟹)` 方向：`W^{k,∞}_{loc}` 的 `C^{k-1,1}` 代表元

对应笔记 `Chapter-05/section-04.tex` 的
`\label{corollary:ch05-Wkinfty代表元}` 的 `(⟹)` 方向（局部层）。

## 结论

设 `Ω` 开、`k ≥ 1`、`u ∈ extMemWkpOnLoc ⊤ k Ω`（即笔记的 `u ∈ W^{k,∞}_{loc}(Ω)`）。
则存在 `ṽ =ᵐ[volume.restrict Ω] u`，使对每个 `|α| ≤ k-1`，
`iterDeriv ṽ α` 在 `Ω` 上**局部 Lipschitz**（`LocallyLipschitzOn Ω`）。

即 `ṽ` 是 `u` 的局部 `C^{k-1,1}` 代表元。

## 证明路线

1. **相干弱导数族**：取 `G [] = u`，并对每个 `is`（`|is| ≤ k`）用 `Classical.choose`
   取定一个弱导数见证。用 `extHasWeakDerivMultiOn.integral_eq`（分布唯一性，
   **无可积性假设**，见 `WeakDeriv/LocalUniqueness.lean`）把相邻两层
   `G is` 与 `G (i :: is)` 接上：`extHasWeakDerivOn (G is) (G (i :: is)) Ω i`。
   再用 `extHasWeakDerivMultiOn.of_step_chain` 得到整条链
   `extHasWeakDerivMultiOn (G α) β (G (β ++ α)) Ω`。

   （这一步不能改用 a.e. 唯一性 `extHasWeakDerivMultiOn.ae_eq_restrict`：
   局部层的 `extHasWeakDerivOn` **不含局部可积性**，中间函数可能病态不可积。）

2. **各阶导数的局部 Lipschitz 代表元**：由链得 `G α ∈ W^{k-|α|,∞}_{loc}(Ω)`，
   用一阶主定理 `extMemWkpOnLoc_locallyLipschitzOn_rep` 得
   `V α =ᵐ G α` 且 `V α` 在 `Ω` 上局部 Lipschitz（`|α| ≤ k-1`）。

3. **把各阶代表元拼成同一个函数的迭代导数**：取 `ṽ := V []`。对多指标归纳证明
   `iterDeriv ṽ α = V α` 于 `Ω` 处处成立：
   * `α = []` 时是 `ṽ = V []`；
   * `α = i :: β` 时，`iterDeriv ṽ (i::β) x = (fderiv (iterDeriv ṽ β) x) eᵢ`；
     由归纳假设 `iterDeriv ṽ β` 与 `V β` 在 `x` 的邻域（`Ω` 是开集）内相同，
     故 `fderiv` 相同；再用
     * `WeakDeriv/SliceFormula.lean` 的线段公式（`V β` 沿 `eᵢ` 的弱导数是 `V (i::β)`），
     * `WeakDeriv/PartialDerivFromWeak.lean` 的 `ext_fderiv_single_eq_of_slice_formula`
     （有限维 telescoping），
     得 `(fderiv (V β) x) eᵢ = V (i::β) x`。

4. **收尾**：`iterDeriv ṽ α` 在 `Ω` 上等于局部 Lipschitz 的 `V α`，故局部 Lipschitz。

## 与全局 `LocallyLip` 表述的差别（如实记录）

本文件的结论是 `LocallyLipschitzOn Ω (iterDeriv ṽ α)`（在开集 `Ω` **上**局部 Lipschitz），
这是笔记 `C^{k-1,1}_{loc}(U)` 的准确对应物。若要升级为
`LocallyLip (iterDeriv ṽ α)`（**全空间**局部 Lipschitz，`Extension.lean` 的
`Wkinfty_iff_ck_lipschitz` 所用的形式），需要对 `ṽ` 在 `Ω` 外作保持 `C^{k-1,1}` 类的
延拓（Whitney 型延拓），本文件未做。`iterDeriv ṽ α` 在 `Ω` 外只是 `fderiv` 的
任意补值，本身不保证局部 Lipschitz。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 局部 Lipschitz 性的搬运 -/

/-- **局部 Lipschitz 性沿开集上的逐点相等搬运**：若 `g` 在 `U` 上局部 Lipschitz，
且 `f = g` 在 `U` 上逐点成立，则 `f` 在 `U` 上局部 Lipschitz。 -/
theorem locallyLipschitzOn_congr {U : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hl : LocallyLipschitzOn U g)
    (h : ∀ x ∈ U, f x = g x) : LocallyLipschitzOn U f := by
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := hl hx
  refine ⟨K, t ∩ U, ?_, ?_⟩
  · exact Filter.inter_mem ht self_mem_nhdsWithin
  · intro y hy z hz
    rw [h y hy.2, h z hz.2]
    exact hK hy.1 hz.1

/-! ## 2. 线段公式的平移形式 -/

set_option maxHeartbeats 1000000 in
/-- **线段公式（以任意点为起点的形式）**：设 `Ω` 开、`Φ` 与 `w` 在 `Ω` 上连续、
`w` 是 `Φ` 沿 `eᵢ` 的局部弱导数。若线段 `{y + s eᵢ | s ∈ [0,t]}` 落在 `Ω` 内，
则 `Φ (y + t eᵢ) - Φ y = ∫_0^t w (y + s eᵢ) ds`。

由 `ext_slice_formula_of_continuous`（以 `sliceAt` 参数化）经区间积分平移得到。 -/
theorem ext_slice_formula_add {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContinuousOn Φ Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContinuousOn w Ω)
    {i : Fin n} (h : extHasWeakDerivOn Φ w Ω i)
    {y : EuclideanSpace ℝ (Fin n)} {t : ℝ} (_hy : y ∈ Ω)
    (hseg : ∀ s ∈ Set.uIcc 0 t, y + s • EuclideanSpace.single i 1 ∈ Ω) :
    Φ (y + t • EuclideanSpace.single i 1) - Φ y
      = ∫ s in (0 : ℝ)..t, w (y + s • EuclideanSpace.single i 1) := by
  rcases le_total 0 t with ht | ht
  · -- `t ≥ 0`：取 `a = y i`、`b = y i + t`
    have hseg' : ∀ s ∈ Set.Icc (y i) (y i + t), sliceAt i y s ∈ Ω := by
      intro s hs
      have h1 : s - y i ∈ Set.uIcc 0 t := by
        rw [Set.mem_uIcc]
        exact Or.inl ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h2 := hseg (s - y i) h1
      rw [show y + (s - y i) • EuclideanSpace.single i 1 = sliceAt i y s from by
        rw [sliceAt_apply]] at h2
      exact h2
    have hmain := ext_slice_formula_of_continuous hΩ hΦ hw h (by linarith : y i ≤ y i + t) hseg'
    rw [sliceAt_self] at hmain
    have hb : sliceAt i y (y i + t) = y + t • EuclideanSpace.single i 1 := by
      rw [sliceAt_apply]
      congr 1
      ring_nf
    rw [hb] at hmain
    rw [hmain]
    have hcongr : ∀ s ∈ Set.uIcc (y i) (y i + t),
        w (sliceAt i y s) = w (y + (s - y i) • EuclideanSpace.single i 1) := by
      intro s _
      rw [sliceAt_apply]
    rw [intervalIntegral.integral_congr hcongr]
    rw [intervalIntegral.integral_comp_sub_right
      (fun u => w (y + u • EuclideanSpace.single i 1)) (y i)]
    simp
  · -- `t ≤ 0`：取 `a = y i + t`、`b = y i`
    have hseg' : ∀ s ∈ Set.Icc (y i + t) (y i), sliceAt i y s ∈ Ω := by
      intro s hs
      have h1 : s - y i ∈ Set.uIcc 0 t := by
        rw [Set.mem_uIcc]
        exact Or.inr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h2 := hseg (s - y i) h1
      rw [show y + (s - y i) • EuclideanSpace.single i 1 = sliceAt i y s from by
        rw [sliceAt_apply]] at h2
      exact h2
    have hmain := ext_slice_formula_of_continuous hΩ hΦ hw h (by linarith : y i + t ≤ y i) hseg'
    rw [sliceAt_self] at hmain
    have hb : sliceAt i y (y i + t) = y + t • EuclideanSpace.single i 1 := by
      rw [sliceAt_apply]
      congr 1
      ring_nf
    rw [hb] at hmain
    -- `hmain : Φ y - Φ (y + t eᵢ) = ∫ s in (y i+t)..(y i), w (sliceAt i y s)`
    have hgoal : Φ (y + t • EuclideanSpace.single i 1) - Φ y
        = -∫ s in (y i + t)..(y i), w (sliceAt i y s) := by
      rw [← hmain]; ring
    rw [hgoal, ← intervalIntegral.integral_symm]
    have hcongr : ∀ s ∈ Set.uIcc (y i) (y i + t),
        w (sliceAt i y s) = w (y + (s - y i) • EuclideanSpace.single i 1) := by
      intro s _
      rw [sliceAt_apply]
    rw [intervalIntegral.integral_congr hcongr]
    rw [intervalIntegral.integral_comp_sub_right
      (fun u => w (y + u • EuclideanSpace.single i 1)) (y i)]
    simp

/-! ## 3. 主定理：`W^{k,∞}_{loc}` 的 `C^{k-1,1}` 代表元 -/

set_option maxHeartbeats 4000000 in
/-- **`\label{corollary:ch05-Wkinfty代表元}` 的 `(⟹)` 方向（局部层）**：

设 `Ω` 开、`k ≥ 1`、`u ∈ W^{k,∞}_{loc}(Ω)`（局部层 `extMemWkpOnLoc ⊤ k Ω`）。
则存在 `ṽ =ᵐ[volume.restrict Ω] u`，使对每个多指标 `α`（`|α| ≤ k-1`），
`iterDeriv ṽ α` 在 `Ω` 上局部 Lipschitz。即 `ṽ` 是 `u` 的 `C^{k-1,1}` 代表元
（逐阶表述：`∀ α, |α| ≤ k-1 → LocallyLipschitzOn Ω (iterDeriv ṽ α)`）。

证明路线见文件头：相干弱导数族（`extHasWeakDerivMultiOn.integral_eq` 接链）
⟹ 各阶局部 Lipschitz 代表元（一阶主定理）
⟹ 多指标归纳把代表元拼成 `iterDeriv ṽ`（线段公式 + 有限维 telescoping）。 -/
theorem extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : extMemWkpOnLoc ⊤ k Ω u) :
    ∃ vtilde : EuclideanSpace ℝ (Fin n) → ℝ,
      vtilde =ᵐ[volume.restrict Ω] u ∧
      (∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn Ω (iterDeriv vtilde α)) ∧
      (∀ α : MultiIndex n, α.length ≤ k - 1 →
        iterDeriv vtilde α =ᵐ[volume.restrict Ω] (extWkpJetOf h).jet α) := by
  classical
  -- ## (1) 相干弱导数族
  let G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun is =>
    if his : is.length ≤ k then Classical.choose (h is his) else 0
  have hGval : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      G is = Classical.choose (h is his) := by
    intro is his
    simp only [G]
    exact dite_eq_left his
  have hG : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      extHasWeakDerivMultiOn u is (G is) Ω ∧ MemLp (G is) ⊤ (volume.restrict Ω) := by
    intro is his
    rw [hGval is his]
    exact Classical.choose_spec (h is his)
  have hstep : ∀ (i : Fin n) (is : MultiIndex n), (i :: is).length ≤ k →
      extHasWeakDerivOn (G is) (G (i :: is)) Ω i := by
    intro i is his φ hφ hc hsub
    obtain ⟨hmid, hhmid, hhG⟩ := (hG (i :: is) his).1
    have hlen : is.length ≤ k := by
      have h2 : is.length + 1 ≤ k := by simpa [List.length_cons] using his
      omega
    have hdist := extHasWeakDerivMultiOn.integral_eq (Ω := Ω) (u := u)
      (is := is) (g₁ := G is) (g₂ := hmid) (hG is hlen).1 hhmid
      (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      (ext_contDiff_fderiv_apply hφ _) (hasCompactSupport_fderiv_apply hc _)
      ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hsub)
    have hgoal := hhG φ hφ hc hsub
    rw [hdist]
    exact hgoal
  -- ## (2) 各阶导数的局部 Lipschitz 代表元
  have hex : ∀ (α : MultiIndex n), α.length ≤ k - 1 →
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        v =ᵐ[volume.restrict Ω] G α ∧ LocallyLipschitzOn Ω v := by
    intro α hα
    have hαk : α.length ≤ k := by omega
    have hmem : extMemWkpOnLoc ⊤ (k - α.length) Ω (G α) := by
      intro β hβ
      have hlen : (β ++ α).length ≤ k := by
        rw [List.length_append]
        have h1 : β.length + α.length ≤ (k - α.length) + α.length :=
          Nat.add_le_add_right hβ _
        rwa [Nat.sub_add_cancel hαk] at h1
      exact ⟨G (β ++ α),
        extHasWeakDerivMultiOn.of_step_chain (k := k) (Ω := Ω) G hstep α β hlen,
        (hG (β ++ α) hlen).2⟩
    have h1 : extMemWkpOnLoc ⊤ 1 Ω (G α) := hmem.mono (by omega) (le_refl Ω)
    obtain ⟨v, hloc, hvae, -⟩ := extMemWkpOnLoc_locallyLipschitzOn_rep hΩ h1
    exact ⟨v, hvae, hloc⟩
  let V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun α =>
    if hα : α.length ≤ k - 1 then Classical.choose (hex α hα) else 0
  have hVval : ∀ (α : MultiIndex n) (hα : α.length ≤ k - 1),
      V α = Classical.choose (hex α hα) := by
    intro α hα
    simp only [V]
    exact dite_eq_left hα
  have hV : ∀ (α : MultiIndex n) (hα : α.length ≤ k - 1),
      V α =ᵐ[volume.restrict Ω] G α ∧ LocallyLipschitzOn Ω (V α) := by
    intro α hα
    rw [hVval α hα]
    exact Classical.choose_spec (hex α hα)
  -- ## (3) 多指标归纳：`iterDeriv (V []) α = V α` 于 `Ω` 处处成立
  have hind : ∀ (α : MultiIndex n), α.length ≤ k - 1 →
      Set.EqOn (iterDeriv (V []) α) (V α) Ω := by
    intro α
    induction α with
    | nil =>
        intro _
        exact fun x _ => rfl
    | cons i β ih =>
        intro hα
        have hβ : β.length ≤ k - 1 := by
          simp only [List.length_cons] at hα
          omega
        have hwdj : ∀ j : Fin n, extHasWeakDerivOn (V β) (V (j :: β)) Ω j := by
          intro j
          exact extHasWeakDerivOn.congr_restrict (hV β hβ).1.symm (hV (j :: β) hα).1.symm
            (hstep j β (by simp only [List.length_cons]; omega))
        refine fun x hx => ?_
        have hEqβ : Set.EqOn (iterDeriv (V []) β) (V β) Ω := ih hβ
        have hfd : fderiv ℝ (iterDeriv (V []) β) x = fderiv ℝ (V β) x := by
          refine Filter.EventuallyEq.fderiv_eq ?_
          filter_upwards [hΩ.mem_nhds hx] with y hy using hEqβ hy
        simp only [iterDeriv_cons]
        rw [hfd]
        exact ext_fderiv_single_eq_of_slice_formula (Ω := Ω) (Φ := V β)
          (w := fun j => V (j :: β)) hΩ
          (fun j => (hV (j :: β) hα).2.continuousOn)
          (fun j y t hy hseg => ext_slice_formula_add hΩ (hV β hβ).2.continuousOn
            (hV (j :: β) hα).2.continuousOn (hwdj j) hy hseg)
          hx i
  -- ## (4) 收尾
  refine ⟨V [], ?_, ?_, ?_⟩
  · have h0 := (hV ([] : MultiIndex n) (by simp)).1
    have hG0 : G ([] : MultiIndex n) = u := (hG ([] : MultiIndex n) (by simp)).1
    rw [hG0] at h0
    exact h0
  · intro α hα
    exact locallyLipschitzOn_congr (hV α hα).2 (fun x hx => hind α hα hx)
  · intro α hα
    have h1 : iterDeriv (V []) α =ᵐ[volume.restrict Ω] V α :=
      (ae_restrict_iff' hΩ.measurableSet).mpr
        (Filter.Eventually.of_forall fun x hx => hind α hα hx)
    exact h1.trans (hV α hα).1

end LeanProject.PDE
