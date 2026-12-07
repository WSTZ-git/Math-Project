import MathNote.PDE.Ch05.S04ad_ACL
import MathNote.PDE.Ch05.S01_Holder

/-!
# 5.4 节 `corollary:ch05-Wkinfty刻画`：非凸 `U` 的 `C^{k-1,1}` 代表元刻画

对应 LaTeX：`Chapter-05/section-04.tex` 第 3396–3428 行（陈述）、3429–3690 行（证明）。

笔记的假设只有「`U` 有界开、`∂U` 为 `C^1`、`k ≥ 1`」（**不要求凸**）。
`S04ac_WkinfIff.lean` 的 `Wkinfty_iff_cLipNorm_rep` 要求 `U` 凸（那里的范数估计走
凸域的延拓算子）。本文件按笔记的证明给出非凸版本：

* Step 1（第 3433-3518 行）：把各阶 `D^α u` 的 `C^{0,1}(U̅)` 代表元 `u_α` **逐点**
  拼成同一函数 `vtilde`，使 `D^α vtilde = u_α`（不是 `=ᵐ`，因为 `cLipNorm` 用真上确界
  `supNormOn`）。对应 `ext_exists_iterDeriv_eqOn_of_family`。
* Step 2（第 3522-3692 行）：必要性对每个 `|α| ≤ k-1` 用 `k = 1` 的
  `theorem:ch05-W1infty刻画`（假设恰为「`U` 有界开、`∂U` 为 `C^1`」）取
  `u_α ∈ C^{0,1}(U̅)`；充分性用 `S04ad_ACL.lean` 的
  `extMemWkpOnLoc_of_cLipNorm_lt_top`。全程不用 `p = ∞` 的 `k` 阶扩张定理。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

set_option linter.style.haveILetI false

variable {n : ℕ}


/-- 全局 Lipschitz（在 `U` 上）给出 `U` 上的局部 Lipschitz 性。 -/
theorem locallyLipschitzOn_of_lipschitzOnWith {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} (h : LipschitzOnWith K f U) :
    LocallyLipschitzOn U f :=
  fun _ _ => ⟨K, U, self_mem_nhdsWithin, h⟩

/-! ## 1. Step 1：逐点代表元拼装（`corollary:ch05-Wkinfty刻画`，`section-04.tex` 第 3431–3517 行） -/

/-- **Step 1：代表元相容性**（`section-04.tex` 第 3431–3517 行）。

设 `U` 开、`k ≥ 1`，并给出一族函数 `u_α`（`|α| ≤ k-1`），满足
* 相邻两层互为弱导数：`extHasWeakDerivOn (u_β) (u_{i::β}) U i`（`|i::β| ≤ k-1`），
* 每个 `u_α` 在 `U` 上连续。

则存在**同一个**函数 `vtilde`，使 `D^α vtilde = u_α` 在 `U` 上**逐点**成立（`|α| ≤ k-1`）。

证明按笔记：`vtilde := u_[]`；对 `|α|` 归纳，`α = i :: β` 时由
`proposition:ch05-连续弱导数`（连续弱导数就是经典导数）得 `∂_i u_β = u_{i::β}`，
故 `iterDeriv vtilde (i::β) = ∂_i u_β = u_{i::β}`。Lean 端把这步写成线段公式
（`ext_slice_formula_add`）+ `fderiv` 的坐标分量（`ext_fderiv_single_eq_of_slice_formula`）。 -/
theorem ext_exists_iterDeriv_eqOn_of_family [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) {k : ℕ} (hk : 1 ≤ k)
    (u_ : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hstep : ∀ (i : Fin n) (β : MultiIndex n), (i :: β).length ≤ k - 1 →
      extHasWeakDerivOn (u_ β) (u_ (i :: β)) U i)
    (hcont : ∀ α : MultiIndex n, α.length ≤ k - 1 → ContinuousOn (u_ α) U) :
    ∃ vtilde : EuclideanSpace ℝ (Fin n) → ℝ,
      ∀ α : MultiIndex n, α.length ≤ k - 1 → Set.EqOn (iterDeriv vtilde α) (u_ α) U := by
  classical
  refine ⟨u_ [], ?_⟩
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
      have hEqβ : Set.EqOn (iterDeriv (u_ []) β) (u_ β) U := ih hβ
      intro x hx
      have hstepj : ∀ j : Fin n, extHasWeakDerivOn (u_ β) (u_ (j :: β)) U j :=
        fun j => hstep j β (by simp only [List.length_cons]; omega)
      -- `iterDeriv (u_ []) β` 与 `u_ β` 在 `x` 的邻域内相等
      have hfd : fderiv ℝ (iterDeriv (u_ []) β) x = fderiv ℝ (u_ β) x := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [hUo.mem_nhds hx] with y hy using hEqβ hy
      simp only [iterDeriv_cons]
      rw [hfd]
      exact ext_fderiv_single_eq_of_slice_formula (Ω := U) (Φ := u_ β)
        (w := fun j => u_ (j :: β)) hUo
        (fun j => (hcont (j :: β) (by simp only [List.length_cons]; omega)))
        (fun j y t hy hseg => ext_slice_formula_add hUo (hcont β hβ)
          (hcont (j :: β) (by simp only [List.length_cons]; omega)) (hstepj j) hy hseg)
        hx i

/-! ## 2. 必要性：`W^{k,∞}` 的 `C^{k-1,1}` 代表元与范数上界（`corollary:ch05-Wkinfty刻画`，`section-04.tex` 第 3520–3605 行） -/

set_option maxHeartbeats 4000000 in
/-- **必要性的定量形式**（`section-04.tex` 第 3520–3605 行）：

设 `U` 有界开、`∂U` 为 `C^1`、`k ≥ 1`，`u ∈ W^{k,∞}(U)`。则存在 `vtilde =ᵐ u`，
使 `cLipNorm k U vtilde < ⊤`、各阶 `iterDeriv vtilde α`（`|α| ≤ k-1`）在 `U` 上局部 Lipschitz，
并且存在常数 `C`（只依赖 `U, n, k`，由 `k = 1` 的定理给出）使
`‖vtilde‖_{C^{k-1,1}(U̅)} ≤ C‖u‖_{W^{k,∞}(U)}`。

证明按笔记 Step 2 的「必要性」：对每个 `|α| ≤ k-1`，`D^α u ∈ W^{1,∞}(U)`，
用 `k = 1` 的 `theorem:ch05-W1infty刻画` 得代表元 `u_α ∈ C^{0,1}(U̅)` 及
`‖u_α‖_{C^{0,1}} ≤ C₁‖D^α u‖_{W^{1,∞}}`；再由 Step 1 拼成 `vtilde`，逐项相加即得。 -/
theorem exists_cLipNorm_rep_le_of_w1infty [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) {k : ℕ} (hk : 1 ≤ k)
    {C₁ : ℝ} (hC₁pos : 0 < C₁)
    (hC₁ : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : extMemWkpOnLoc ⊤ 1 U w),
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        v =ᵐ[volume.restrict U] w ∧ cLipNorm 1 U v < ⊤ ∧
          cLipNorm 1 U v ≤ ENNReal.ofReal C₁ * wkpENormLoc ⊤ 1 U w hw)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : extMemWkpOnLoc ⊤ k U u) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      v =ᵐ[volume.restrict U] u ∧ cLipNorm k U v < ⊤ ∧
      (∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv v α)) ∧
      cLipNorm k U v ≤ ENNReal.ofReal (C₁ * 2 * ((listsUpTo (n := n) (k - 1)).card : ℝ) *
        ((listsUpTo (n := n) 1).card : ℝ)) * wkpENormLoc ⊤ k U u h := by

  classical
  -- ## (1) 相干弱导数族 `G`（与 `CkLipschitzRep.lean` 相同的构造）
  let G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun is =>
    if his : is.length ≤ k then Classical.choose (h is his) else 0
  have hGval : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      G is = Classical.choose (h is his) := by
    intro is his
    simp only [G]
    exact dite_eq_left his
  have hG : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      extHasWeakDerivMultiOn u is (G is) U ∧ MemLp (G is) ⊤ (volume.restrict U) := by
    intro is his
    rw [hGval is his]
    exact Classical.choose_spec (h is his)
  have hstepG : ∀ (i : Fin n) (is : MultiIndex n), (i :: is).length ≤ k →
      extHasWeakDerivOn (G is) (G (i :: is)) U i := by
    intro i is his φ hφ hc hsub
    obtain ⟨hmid, hhmid, hhG⟩ := (hG (i :: is) his).1
    have hlen : is.length ≤ k := by
      have h2 : is.length + 1 ≤ k := by simpa [List.length_cons] using his
      omega
    have hdist := extHasWeakDerivMultiOn.integral_eq (Ω := U) (u := u)
      (is := is) (g₁ := G is) (g₂ := hmid) (hG is hlen).1 hhmid
      (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      (ext_contDiff_fderiv_apply hφ _) (hasCompactSupport_fderiv_apply hc _)
      ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hsub)
    have hgoal := hhG φ hφ hc hsub
    rw [hdist]
    exact hgoal
  -- 射流 `K`，其各阶代表恰为 `G`
  let K : ExtWkpJet ⊤ k U u :=
    { jet := G
      nil := (hG [] (by simp)).1
      memLp := fun is his => (hG is his).2
      step := fun is i his => hstepG i is his }
  -- ## (2) 每个 `|α| ≤ k-1`：`G α ∈ W^{1,∞}(U)`
  have hmemα : ∀ (α : MultiIndex n), α.length ≤ k - 1 → extMemWkpOnLoc ⊤ 1 U (G α) := by
    intro α hα β hβ
    have hlen : (β ++ α).length ≤ k := by
      rw [List.length_append]
      omega
    exact ⟨G (β ++ α),
      extHasWeakDerivMultiOn.of_step_chain (k := k) (Ω := U) G hstepG α β hlen,
      (hG (β ++ α) hlen).2⟩
  -- ## (3) 用 `k = 1` 的定理取 `C^{0,1}(U̅)` 代表元 `u_α`
  have hex : ∀ (α : MultiIndex n) (hα : α.length ≤ k - 1),
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        v =ᵐ[volume.restrict U] (G α) ∧ cLipNorm 1 U v < ⊤ ∧
          cLipNorm 1 U v ≤ ENNReal.ofReal C₁ * wkpENormLoc ⊤ 1 U (G α) (hmemα α hα) :=
    fun α hα => hC₁ (G α) (hmemα α hα)
  let u_ : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun α =>
    if hα : α.length ≤ k - 1 then Classical.choose (hex α hα) else 0
  have hu_val : ∀ (α : MultiIndex n) (hα : α.length ≤ k - 1),
      u_ α = Classical.choose (hex α hα) := by
    intro α hα
    simp only [u_]
    exact dite_eq_left hα
  have hu_props : ∀ (α : MultiIndex n) (hα : α.length ≤ k - 1),
      u_ α =ᵐ[volume.restrict U] (G α) ∧ cLipNorm 1 U (u_ α) < ⊤ ∧
        cLipNorm 1 U (u_ α) ≤ ENNReal.ofReal C₁ * wkpENormLoc ⊤ 1 U (G α) (hmemα α hα) := by
    intro α hα
    rw [hu_val α hα]
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hex α hα)
    exact ⟨h1, h2, h3⟩
  have hu_cont : ∀ (α : MultiIndex n) (hα : α.length ≤ k - 1), ContinuousOn (u_ α) U := by
    intro α hα
    have hsh : holderSeminorm U 1 (u_ α) < ⊤ :=
      lt_of_le_of_lt (holderSeminorm_le_cLipNorm_one (u_ α)) (hu_props α hα).2.1
    exact (lipschitzOnWith_of_holderSeminorm_lt_top hsh).continuousOn
  have hu_step : ∀ (i : Fin n) (β : MultiIndex n), (i :: β).length ≤ k - 1 →
      extHasWeakDerivOn (u_ β) (u_ (i :: β)) U i := by
    intro i β hβ
    have hβ' : β.length ≤ k - 1 := by
      simp only [List.length_cons] at hβ
      omega
    exact extHasWeakDerivOn.congr_restrict (hu_props β hβ').1.symm
      (hu_props (i :: β) hβ).1.symm
      (hstepG i β (by simp only [List.length_cons]; omega))
  -- ## (4) 拼装
  obtain ⟨vtilde, hvtilde⟩ := ext_exists_iterDeriv_eqOn_of_family hUo hk u_ hu_step hu_cont
  -- 记 `W α`（超出 `|α| ≤ k-1` 时取 `0`），使得逐项估计可以写成普通求和
  let W : MultiIndex n → ℝ≥0∞ := fun α =>
    if hα : α.length ≤ k - 1 then wkpENormLoc ⊤ 1 U (G α) (hmemα α hα) else 0
  have hWval : ∀ (α : MultiIndex n) (hα : α.length ≤ k - 1),
      W α = wkpENormLoc ⊤ 1 U (G α) (hmemα α hα) := by
    intro α hα
    simp only [W]
    exact dite_eq_left hα
  -- ## (5) 逐项控制：`supNormOn ≤ C₁ * W`
  have hApt : ∀ α ∈ listsUpTo (n := n) (k - 1),
      supNormOn U (iterDeriv vtilde α) ≤ ENNReal.ofReal C₁ * W α := by
    intro α hα
    have hα' : α.length ≤ k - 1 := mem_listsUpTo.mp hα
    calc supNormOn U (iterDeriv vtilde α) = supNormOn U (u_ α) :=
          supNormOn_congr (fun x hx => hvtilde α hα' hx)
      _ ≤ cLipNorm 1 U (u_ α) := by
          rw [cLipNorm_one_eq]
          exact le_self_add
      _ ≤ ENNReal.ofReal C₁ * W α := by
          rw [hWval α hα']
          exact (hu_props α hα').2.2
  -- ## (6) 逐项控制：`holderSeminorm ≤ C₁ * W`
  have hBpt : ∀ α ∈ (listsUpTo (n := n) (k - 1)).filter (fun α => α.length = k - 1),
      holderSeminorm U 1 (iterDeriv vtilde α) ≤ ENNReal.ofReal C₁ * W α := by
    intro α hα
    have hα' : α.length ≤ k - 1 := mem_listsUpTo.mp (Finset.mem_filter.mp hα).1
    calc holderSeminorm U 1 (iterDeriv vtilde α) = holderSeminorm U 1 (u_ α) :=
          holderSeminorm_congr (γ := 1) (fun x hx => hvtilde α hα' hx)
      _ ≤ cLipNorm 1 U (u_ α) := by
          rw [cLipNorm_one_eq]
          exact le_add_left le_rfl
      _ ≤ ENNReal.ofReal C₁ * W α := by
          rw [hWval α hα']
          exact (hu_props α hα').2.2
  -- ## (7) `W α` 被 `‖u‖_{W^{k,∞}}` 控制（不同阶的射流项都在 `k` 阶和里）
  -- ## (7) W α 被 ‖u‖_{W^{k,∞}} 控制
  -- 把 ‖u‖_{W^{k,∞}} 写成 G 的显式和（射流与 G 逐阶 a.e. 相等）
  have hKsum : wkpENormLoc ⊤ k U u h
      = ∑ γ ∈ listsUpTo (n := n) k, eLpNorm (G γ) ⊤ (volume.restrict U) := by
    unfold wkpENormLoc
    simp only [wkpENormLocJet]
    refine Finset.sum_congr rfl (fun γ hγ => ?_)
    have hγ' : γ.length ≤ k := mem_listsUpTo.mp hγ
    have h1 : extHasWeakDerivMultiOn u γ ((extWkpJetOf h).jet γ) U :=
      (extWkpJetOf h).toMultiOn γ hγ'
    have h2 : extHasWeakDerivMultiOn u γ (G γ) U := (hG γ hγ').1
    have hli1 : LocallyIntegrableOn ((extWkpJetOf h).jet γ) U :=
      ext_locallyIntegrableOn_of_memLp ((extWkpJetOf h).memLp γ hγ') le_top
    have hli2 : LocallyIntegrableOn (G γ) U :=
      ext_locallyIntegrableOn_of_memLp (hG γ hγ').2 le_top
    exact eLpNorm_congr_ae (extHasWeakDerivMultiOn.ae_eq_restrict hUo h1 h2 hli1 hli2)
  have hWle : ∀ α ∈ listsUpTo (n := n) (k - 1),
      W α ≤ ((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENormLoc ⊤ k U u h := by
    intro α hα
    have hα' : α.length ≤ k - 1 := mem_listsUpTo.mp hα
    -- 每项 eLpNorm (G (β++α)) 都是右端和式的一项
    have hterm : ∀ β ∈ listsUpTo (n := n) 1,
        eLpNorm (G (β ++ α)) ⊤ (volume.restrict U) ≤ wkpENormLoc ⊤ k U u h := by
      intro β hβ
      have hβ' : β.length ≤ 1 := mem_listsUpTo.mp hβ
      have hmemγ : β ++ α ∈ listsUpTo (n := n) k := by
        rw [mem_listsUpTo, List.length_append]
        omega
      rw [hKsum]
      exact Finset.single_le_sum (f := fun γ => eLpNorm (G γ) ⊤ (volume.restrict U))
        (fun _ _ => zero_le) hmemγ
    -- wkpENormLoc ⊤ 1 U (G α) 也化为 G 的显式和
    have hjetα : wkpENormLoc ⊤ 1 U (G α) (hmemα α hα')
        = ∑ β ∈ listsUpTo (n := n) 1, eLpNorm (G (β ++ α)) ⊤ (volume.restrict U) := by
      unfold wkpENormLoc
      simp only [wkpENormLocJet]
      refine Finset.sum_congr rfl (fun β hβ => ?_)
      have hβ' : β.length ≤ 1 := mem_listsUpTo.mp hβ
      have h1 : extHasWeakDerivMultiOn (G α) β ((extWkpJetOf (hmemα α hα')).jet β) U :=
        (extWkpJetOf (hmemα α hα')).toMultiOn β hβ'
      have hlen : (β ++ α).length ≤ k := by
        rw [List.length_append]
        omega
      have h2 : extHasWeakDerivMultiOn (G α) β (G (β ++ α)) U :=
        extHasWeakDerivMultiOn.of_step_chain (k := k) (Ω := U) G hstepG α β hlen
      have hli1 : LocallyIntegrableOn ((extWkpJetOf (hmemα α hα')).jet β) U :=
        ext_locallyIntegrableOn_of_memLp ((extWkpJetOf (hmemα α hα')).memLp β hβ') le_top
      have hli2 : LocallyIntegrableOn (G (β ++ α)) U :=
        ext_locallyIntegrableOn_of_memLp (hG (β ++ α) hlen).2 le_top
      exact eLpNorm_congr_ae (extHasWeakDerivMultiOn.ae_eq_restrict hUo h1 h2 hli1 hli2)
    rw [hWval α hα', hjetα]
    calc ∑ β ∈ listsUpTo (n := n) 1, eLpNorm (G (β ++ α)) ⊤ (volume.restrict U)
        ≤ ∑ _β ∈ listsUpTo (n := n) 1, wkpENormLoc ⊤ k U u h := Finset.sum_le_sum hterm
      _ = ((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENormLoc ⊤ k U u h := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- ## (8) 组装范数界
  have hA : (∑ α ∈ listsUpTo (n := n) (k - 1), supNormOn U (iterDeriv vtilde α))
      ≤ ∑ α ∈ listsUpTo (n := n) (k - 1), ENNReal.ofReal C₁ * W α :=
    Finset.sum_le_sum hApt
  have hB : (∑ α ∈ (listsUpTo (n := n) (k - 1)).filter (fun α => α.length = k - 1),
        holderSeminorm U 1 (iterDeriv vtilde α))
      ≤ ∑ α ∈ listsUpTo (n := n) (k - 1), ENNReal.ofReal C₁ * W α := by
    refine le_trans (Finset.sum_le_sum hBpt) ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro α _ _
    exact zero_le
  have hsumW : (∑ α ∈ listsUpTo (n := n) (k - 1), W α)
      ≤ ((listsUpTo (n := n) (k - 1)).card : ℝ≥0∞) *
          (((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENormLoc ⊤ k U u h) := by
    calc ∑ α ∈ listsUpTo (n := n) (k - 1), W α
        ≤ ∑ _α ∈ listsUpTo (n := n) (k - 1),
            ((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENormLoc ⊤ k U u h :=
          Finset.sum_le_sum hWle
      _ = ((listsUpTo (n := n) (k - 1)).card : ℝ≥0∞) *
            (((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENormLoc ⊤ k U u h) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hSmul : (∑ α ∈ listsUpTo (n := n) (k - 1), ENNReal.ofReal C₁ * W α)
      = ENNReal.ofReal C₁ * ∑ α ∈ listsUpTo (n := n) (k - 1), W α := by
    rw [Finset.mul_sum]
  refine ⟨vtilde, ?_, ?_, ?_, ?_⟩
  · -- tilde =ᵐ u
    have h0 : Set.EqOn vtilde (u_ []) U := fun x hx => hvtilde [] (by simp) hx
    have h1 : vtilde =ᵐ[volume.restrict U] u_ [] :=
      (ae_restrict_iff' hUo.measurableSet).mpr (Filter.Eventually.of_forall (fun x hx => h0 hx))
    have hG0 : G ([] : MultiIndex n) = u := (hG [] (by simp)).1
    have hG0ae : G ([] : MultiIndex n) =ᵐ[volume.restrict U] u := by rw [hG0]
    exact h1.trans ((hu_props [] (by simp)).1.trans hG0ae)
  · -- cLipNorm k U vtilde < ⊤
    rw [cLipNorm_def]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · rw [ENNReal.sum_lt_top]
      intro α hα
      have hα' : α.length ≤ k - 1 := mem_listsUpTo.mp hα
      rw [supNormOn_congr (fun x hx => hvtilde α hα' hx)]
      have hlt := (hu_props α hα').2.1
      rw [cLipNorm_one_eq] at hlt
      exact lt_of_le_of_lt le_self_add hlt
    · rw [ENNReal.sum_lt_top]
      intro α hα
      have hα' : α.length ≤ k - 1 := mem_listsUpTo.mp (Finset.mem_filter.mp hα).1
      rw [holderSeminorm_congr (γ := 1) (fun x hx => hvtilde α hα' hx)]
      have hlt := (hu_props α hα').2.1
      rw [cLipNorm_one_eq] at hlt
      exact lt_of_le_of_lt (le_add_left le_rfl) hlt
  · -- 各阶导数局部 Lipschitz
    intro α hα
    have hsh : holderSeminorm U 1 (u_ α) < ⊤ :=
      lt_of_le_of_lt (holderSeminorm_le_cLipNorm_one (u_ α)) (hu_props α hα).2.1
    exact locallyLipschitzOn_congr
      (locallyLipschitzOn_of_lipschitzOnWith (lipschitzOnWith_of_holderSeminorm_lt_top hsh))
      (fun x hx => hvtilde α hα hx)
  · -- 范数上界
    rw [cLipNorm_def]
    have hstep1 : (∑ α ∈ listsUpTo (n := n) (k - 1), supNormOn U (iterDeriv vtilde α))
        + (∑ α ∈ (listsUpTo (n := n) (k - 1)).filter (fun α => α.length = k - 1),
            holderSeminorm U 1 (iterDeriv vtilde α))
        ≤ (∑ α ∈ listsUpTo (n := n) (k - 1), ENNReal.ofReal C₁ * W α)
          + ∑ α ∈ listsUpTo (n := n) (k - 1), ENNReal.ofReal C₁ * W α :=
      add_le_add hA hB
    refine hstep1.trans ?_
    rw [hSmul]
    have h2 : ENNReal.ofReal C₁ * (∑ α ∈ listsUpTo (n := n) (k - 1), W α)
        + ENNReal.ofReal C₁ * (∑ α ∈ listsUpTo (n := n) (k - 1), W α)
        = (ENNReal.ofReal C₁ + ENNReal.ofReal C₁) * ∑ α ∈ listsUpTo (n := n) (k - 1), W α := by
      rw [add_mul]
    rw [h2]
    have h3 : (ENNReal.ofReal C₁ + ENNReal.ofReal C₁) = ENNReal.ofReal (C₁ * 2) := by
      rw [← ENNReal.ofReal_add hC₁pos.le hC₁pos.le]
      ring_nf
    rw [h3]
    have hsumW' : (∑ α ∈ listsUpTo (n := n) (k - 1), W α)
        ≤ ((listsUpTo (n := n) (k - 1)).card : ℝ≥0∞) *
            (((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENormLoc ⊤ k U u h) := hsumW
    calc ENNReal.ofReal (C₁ * 2) * (∑ α ∈ listsUpTo (n := n) (k - 1), W α)
        ≤ ENNReal.ofReal (C₁ * 2) *
            (((listsUpTo (n := n) (k - 1)).card : ℝ≥0∞) *
              (((listsUpTo (n := n) 1).card : ℝ≥0∞) * wkpENormLoc ⊤ k U u h)) :=
          mul_le_mul_right hsumW' _
      _ = ENNReal.ofReal (C₁ * 2 * ((listsUpTo (n := n) (k - 1)).card : ℝ) *
            ((listsUpTo (n := n) 1).card : ℝ)) * wkpENormLoc ⊤ k U u h := by
          rw [← ENNReal.ofReal_natCast (n := (listsUpTo (n := n) (k - 1)).card),
            ← ENNReal.ofReal_natCast (n := (listsUpTo (n := n) 1).card)]
          rw [← mul_assoc]
          rw [← ENNReal.ofReal_mul (by positivity)]
          rw [← mul_assoc]
          rw [← ENNReal.ofReal_mul (by positivity)]

/-! ## 3. 充分性所需：C^{k-1,1} 代表元给出的射流 -/

/-- 若  的各阶（|α| ≤ k-1）迭代导数在 U 上局部 Lipschitz、且 cLipNorm k U v < ⊤，
则以 iterDeriv v α 为射流可构造 ExtWkpJet ⊤ k U v。

L^∞ 归属：|α| ≤ k-1 用 supNormOn 有限；|α| = k 用 holderSeminorm 有限
（|α| = k 时写 α = eᵢ + β，|β| = k-1，iterDeriv v α = ∂ᵢ(iterDeriv v β)）。 -/
theorem exists_wkpJet_of_cLipNorm_lt_top [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) {k : ℕ} (hk : 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlip : ∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv v α))
    (hfin : cLipNorm k U v < ⊤) :
    ∃ J : ExtWkpJet ⊤ k U v,
      ∀ (α : MultiIndex n) (_hα : α.length ≤ k), J.jet α = iterDeriv v α := by
  classical
  obtain ⟨hsup, hholder⟩ := cLipNorm_components hfin
  refine
    ⟨{ jet := fun α => iterDeriv v α
       nil := rfl
       memLp := fun α hα => ?_
       step := fun β i hβ => ?_ }, ?_⟩
  · rcases lt_or_eq_of_le hα with hlt | heq
    · exact w1iff_memLp_of_supNormOn_lt_top hUo
        ((hlip α (by omega)).continuousOn.aestronglyMeasurable hUo.measurableSet) (hsup α (by omega))
    · obtain ⟨i, β, rfl⟩ : ∃ (i : Fin n) (β : MultiIndex n), α = i :: β := by
        cases α with
        | nil => simp only [List.length_nil] at heq; omega
        | cons i β => exact ⟨i, β, rfl⟩
      have hβ : β.length = k - 1 := by
        simp only [List.length_cons] at heq
        omega
      exact w1iff_memLp_fderiv_of_holderSeminorm_lt_top hUo i (hholder β hβ)
  · exact extHasWeakDerivOn_fderiv_of_locallyLipschitzOn hUo
      (hlip β (by simp only [List.length_cons] at hβ; omega)) i
  · intro α _
    rfl

/-! ## 4. 主定理：corollary:ch05-Wkinfty刻画（非凸 U） -/

set_option maxHeartbeats 4000000 in
/-- **corollary:ch05-Wkinfty刻画**（section-04.tex 第 3398-3430 行，证明 3431-3692 行）：
**非凸** U 版本。

笔记原文：
> 设 U ⊆ ℝⁿ 是有界开集，∂U 为 C^1 类，k ≥ 1。则 u ∈ W^{k,∞}(U) 当且仅当 u
> 有代表元 ũ ∈ C^{k-1,1}(U̅)。并且存在常数 C = C(U,k,n) > 0，使得
> C^{-1}‖ũ‖_{C^{k-1,1}(U̅)} ≤ ‖u‖_{W^{k,∞}(U)} ≤ C‖ũ‖_{C^{k-1,1}(U̅)}。

假设对应：
  - 笔记「U 有界开」 ↔ hUo : IsOpen U、hUb : Bornology.IsBounded U
  - 笔记「∂U 为 C^1」 ↔ hC1 : IsCkBoundary U 1（**不要求凸**）
  - 笔记「k ≥ 1」 ↔ hk : 1 ≤ k
结论对应：
  - 笔记「u ∈ W^{k,∞}(U)」 ↔ extMemWkpOnLoc ⊤ k U u
  - 笔记「代表元 ũ ∈ C^{k-1,1}(U̅)」 ↔ cLipNorm k U v < ⊤ 且各阶 iterDeriv v α
    （|α| ≤ k-1）在 U 上局部 Lipschitz（与 S04ad_ACL.lean 对 C^{k-1,1} 的编码一致）
  - 笔记「ũ = u a.e.」 ↔  =ᵐ[volume.restrict U] u
  - 笔记「C = C(U,k,n)」 ↔ 返回的 C 只依赖 U, n, k（由 k = 1 的定理与
    cLipConst 组合而成）

定理同时给出「当且仅当」与双侧范数估计（对应 S04ac_WkinfIff.lean 的
W1infty_iff_cLipNorm_rep_norm 在 k 阶的版本）。 -/
theorem Wkinfty_iff_cLipNorm_rep_norm_nonconvex [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : IsCkBoundary U 1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      (∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        extMemWkpOnLoc ⊤ k U u ↔
          ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
            v =ᵐ[volume.restrict U] u ∧ cLipNorm k U v < ⊤ ∧
              (∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv v α))) ∧
      (∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc ⊤ k U u),
        ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
          v =ᵐ[volume.restrict U] u ∧ cLipNorm k U v < ⊤ ∧
            (∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv v α)) ∧
            wkpENormLoc ⊤ k U u hu ≤ ENNReal.ofReal C * cLipNorm k U v ∧
            cLipNorm k U v ≤ ENNReal.ofReal C * wkpENormLoc ⊤ k U u hu) := by
  classical
  -- k = 1 的定理（笔记 Step 2 引用的 	heorem:ch05-W1infty刻画）
  obtain ⟨C₁, hC₁pos, -, hC₁bound⟩ :=
    W1infty_iff_cLipNorm_rep_norm (n := n) hUo hUb hC1
  have hC₁ : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : extMemWkpOnLoc ⊤ 1 U w),
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
        v =ᵐ[volume.restrict U] w ∧ cLipNorm 1 U v < ⊤ ∧
          cLipNorm 1 U v ≤ ENNReal.ofReal C₁ * wkpENormLoc ⊤ 1 U w hw := by
    intro w hw
    obtain ⟨v, hvae, hvfin, -, hvle⟩ := hC₁bound w hw
    exact ⟨v, hvae, hvfin, hvle⟩
  -- 两个方向的常数
  set A : ℝ := C₁ * 2 * ((listsUpTo (n := n) (k - 1)).card : ℝ) *
    ((listsUpTo (n := n) 1).card : ℝ) with hA
  set B : ℝ := (cLipConst (n := n) k).toReal with hB
  refine ⟨max A B + 1, ?_, ?_, ?_⟩
  · -- 常数正
    have h1 : (0 : ℝ) ≤ A := by
      rw [hA]
      have h2 : (0 : ℝ) ≤ ((listsUpTo (n := n) (k - 1)).card : ℝ) := by positivity
      have h3 : (0 : ℝ) ≤ ((listsUpTo (n := n) 1).card : ℝ) := by positivity
      positivity
    have h2 : (0 : ℝ) ≤ B := ENNReal.toReal_nonneg
    linarith [le_max_left A B, le_max_right A B]
  · -- 双向刻画
    intro u
    constructor
    · intro hu
      obtain ⟨v, hvae, hfin, hlip, -⟩ :=
        exists_cLipNorm_rep_le_of_w1infty (n := n) hUo hk hC₁pos hC₁ hu
      exact ⟨v, hvae, hfin, hlip⟩
    · rintro ⟨v, hvae, hfin, hlip⟩
      exact extMemWkpOnLoc_of_cLipNorm_lt_top hUo hk hvae hlip hfin
  · -- 双侧范数估计
    intro u hu
    obtain ⟨v, hvae, hfin, hlip, hle⟩ :=
      exists_cLipNorm_rep_le_of_w1infty (n := n) hUo hk hC₁pos hC₁ hu
    -- 充分性方向：‖u‖ ≤ C‖ṽ‖，用 wkpENormLoc_le_cLipNorm
    have hjet : ∀ α : MultiIndex n, α.length ≤ k - 1 →
        iterDeriv v α =ᵐ[volume.restrict U] (extWkpJetOf hu).jet α := by
      intro α hα
      obtain ⟨J, hJ⟩ := exists_wkpJet_of_cLipNorm_lt_top (n := n) hUo hk hlip hfin
      have h1 : J.jet α =ᵐ[volume.restrict U] (extWkpJetOf hu).jet α :=
        ExtWkpJet.eq_jet_of_ae_eq hUo le_top le_top hvae J (extWkpJetOf hu) α (by omega)
      rw [hJ α (by omega)] at h1
      exact h1
    have hwkp : wkpENormLoc ⊤ k U u hu ≤ cLipConst (n := n) k * cLipNorm k U v :=
      wkpENormLoc_le_cLipNorm hUo hk hu hlip hjet
    -- 常数比较
    have hAle : A ≤ max A B + 1 := by
      have := le_max_left A B
      linarith
    have hBle : B ≤ max A B + 1 := by
      have := le_max_right A B
      linarith
    have hC₁le : ENNReal.ofReal A ≤ ENNReal.ofReal (max A B + 1) :=
      ENNReal.ofReal_le_ofReal hAle
    have hCliple : cLipConst (n := n) k ≤ ENNReal.ofReal (max A B + 1) := by
      have hctop : cLipConst (n := n) k ≠ ⊤ := ne_of_lt (cLipConst_lt_top (n := n) k)
      have hcB : cLipConst (n := n) k = ENNReal.ofReal B :=
        (ENNReal.ofReal_toReal hctop).symm
      rw [hcB]
      exact ENNReal.ofReal_le_ofReal hBle
    refine ⟨v, hvae, hfin, hlip, ?_, ?_⟩
    · calc wkpENormLoc ⊤ k U u hu
          ≤ cLipConst (n := n) k * cLipNorm k U v := hwkp
        _ ≤ ENNReal.ofReal (max A B + 1) * cLipNorm k U v := by
            simpa [mul_comm] using mul_le_mul_right hCliple (cLipNorm k U v)
    · calc cLipNorm k U v
          ≤ ENNReal.ofReal A * wkpENormLoc ⊤ k U u hu := by
            rw [hA]
            exact hle
        _ ≤ ENNReal.ofReal (max A B + 1) * wkpENormLoc ⊤ k U u hu := by
            simpa [mul_comm] using mul_le_mul_right hC₁le (wkpENormLoc ⊤ k U u hu)

end LeanProject.PDE
