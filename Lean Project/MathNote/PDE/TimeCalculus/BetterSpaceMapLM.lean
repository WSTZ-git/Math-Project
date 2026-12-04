import MathNote.PDE.TimeCalculus.BetterSpaceMapAssembly
import MathNote.PDE.TimeCalculus.BetterSpaceMapCompat
import MathNote.PDE.TimeCalculus.BetterSpaceMapZeroTrace
import MathNote.PDE.TimeCalculus.BetterSpaceMapCommute
import MathNote.PDE.TimeCalculus.BetterSpaceMapMeasurable
import MathNote.PDE.TimeCalculus.BetterSpaceMapHneg1Meas
import MathNote.PDE.TimeCalculus.MoreCalculusDone

/-!
# `betterSpaceMap_LMInput`：逐 `α` 的 Lions–Magenes 输入

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

本文件把 `BetterSpaceMapFinal.betterSpaceMap_LMInput`（全工程唯一的 `sorry`）拆成
可逐条验证的砖，最终在 `BetterSpaceMapFinal.lean` 里装配。

## 一、砖 1：`H^1_0` 半范数被 `H^{m+2}` 半范数控制

`h1ZeroENorm Ω (D^α u(t)) ≤ hmENorm Ω (m+2) (u(t))`（`|α| ≤ m+1`）。
两侧都展开成 `wkpENorm` 的求和：左侧的每一项（`|is| ≤ 1`）代表 `D^{is}(D^αu)`，
与右侧的 `D^{is++α}u` 项是同一个弱导数的两个代表，故 `eLpNorm` 相等；
再用「单项 ≤ 和」（多项指标 `is ↦ is ++ α` 在 `|is| ≤ 1` 上单射）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

set_option maxHeartbeats 1000000

/-! ## 一、砖 1：`h1ZeroENorm (D^αu) ≤ hmENorm (m+2) u` -/

/-- **砖 1**：`|α| ≤ m+1`、`u t ∈ H^{m+2}_0(Ω)` 时

`h1ZeroENorm Ω (D^αu(t)) ≤ hmENorm Ω (m+2) (u t)`。

`D^αu(t)` 取代表 `hmzDerivRep Ω (m+2) u α t`。证明把两侧都展开成
`wkpENorm` 的和（`h1ZeroENorm_eq` + `wkpENorm_eq_sum`、`hmz_hmENorm_eq` +
`wkpENorm_eq_sum`），再逐项比较：左侧第 `is` 项（`|is| ≤ 1`）代表 `D^{is}(D^αu)`，
与右侧第 `is ++ α` 项（`|is ++ α| ≤ m+2`）代表的是同一个弱导数，故 `eLpNorm` 相等
（弱导数唯一性）；右侧其余项非负，故「单项 ≤ 和」。 -/
theorem h1ZeroENorm_hmzDerivRep_le_hmENorm {mm : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (α : ↥(listsUpTo (n := n) (mm + 2))) (hα : α.1.length ≤ mm + 1) {t : ℝ}
    (ht : MemWkp0On 2 (mm + 2) Ω (u t)) :
    h1ZeroENorm Ω (hmzDerivRep Ω (mm + 2) u α t) ≤ hmENorm Ω (mm + 2) (u t) := by
  classical
  set g : EuclideanSpace ℝ (Fin n) → ℝ := hmzDerivRep Ω (mm + 2) u α t with hgdef
  have hmemHk : MemHkOn (mm + 2) Ω (u t) := ht.toMemWkpOn
  have hg : HasWeakDerivMulti (u t) α.1 g := by
    rw [hgdef, hmzDerivRep_of_mem α hmemHk]
    exact (Classical.choose_spec (hmemHk.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1
  have h1 : MemWkp0On 2 1 Ω g := memWkp0On_one_hmzDerivRep α hα ht
  have hL : h1ZeroENorm Ω g
      = ∑ is ∈ listsUpTo (n := n) 1, wkpTerm 2 1 Ω g h1.toMemWkpOn is := by
    rw [h1ZeroENorm_eq h1, wkpENorm_eq_sum h1.toMemWkpOn]
  have hR : hmENorm Ω (mm + 2) (u t)
      = ∑ γ ∈ listsUpTo (n := n) (mm + 2),
          wkpTerm 2 (mm + 2) Ω (u t) hmemHk.toMemWkpOn γ := by
    rw [hmz_hmENorm_eq hmemHk, wkpENorm_eq_sum hmemHk.toMemWkpOn]
  rw [hL, hR]
  -- 逐项把左侧写成右侧在 `is ++ α` 处的项
  have hterm : ∀ is ∈ listsUpTo (n := n) 1,
      wkpTerm 2 1 Ω g h1.toMemWkpOn is
        = wkpTerm 2 (mm + 2) Ω (u t) hmemHk.toMemWkpOn (is ++ α.1) := by
    intro is his
    have his1 : is.length ≤ 1 := mem_listsUpTo.mp his
    have hlen : (is ++ α.1).length ≤ mm + 2 := by
      rw [List.length_append]
      omega
    have htermL : wkpTerm 2 1 Ω g h1.toMemWkpOn is
        = eLpNorm (Classical.choose (h1.toMemWkpOn is his1)) 2 (volume.restrict Ω) := by
      rw [wkpTerm, dif_pos his1]
    have htermR : wkpTerm 2 (mm + 2) Ω (u t) hmemHk.toMemWkpOn (is ++ α.1)
        = eLpNorm (Classical.choose (hmemHk.toMemWkpOn (is ++ α.1) hlen)) 2
            (volume.restrict Ω) := by
      rw [wkpTerm, dif_pos hlen]
    rw [htermL, htermR]
    have hchooseL : HasWeakDerivMulti g is (Classical.choose (h1.toMemWkpOn is his1)) :=
      (Classical.choose_spec (h1.toMemWkpOn is his1)).1
    have hchooseR : HasWeakDerivMulti (u t) (is ++ α.1)
        (Classical.choose (hmemHk.toMemWkpOn (is ++ α.1) hlen)) :=
      (Classical.choose_spec (hmemHk.toMemWkpOn (is ++ α.1) hlen)).1
    obtain ⟨h', hh'⟩ := exists_hasWeakDerivMulti_append hg hchooseR
    have hae : Classical.choose (h1.toMemWkpOn is his1) =ᵐ[volume] h' :=
      HasWeakDerivMulti.ae_eq hchooseL hh'.1
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hae),
      eLpNorm_congr_ae (ae_restrict_of_ae hh'.2)]
  rw [Finset.sum_congr rfl hterm]
  -- 多项指标映射 `is ↦ is ++ α` 是单射，像落在 `listsUpTo (m+2)` 内
  rw [← Finset.sum_image
    (f := fun γ => wkpTerm 2 (mm + 2) Ω (u t) hmemHk.toMemWkpOn γ)
    (g := fun is => is ++ α.1) (s := listsUpTo (n := n) 1)]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => bot_le)
    rw [Finset.image_subset_iff]
    intro is his
    rw [mem_listsUpTo, List.length_append]
    have : is.length ≤ 1 := mem_listsUpTo.mp his
    omega
  · intro x _ y _ hxy
    exact List.append_cancel_right hxy


/-! ## 二、`h1ZeroLp` 的 a.e. 同余与一阶弱导数代表 -/

/-- **`h1ZeroLp` 在 a.e. 相等下不变**。 -/
theorem h1ZeroLp_congr_ae {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (h : f =ᵐ[volume.restrict Ω] g) : h1ZeroLp Ω f = h1ZeroLp Ω g := by
  rw [h1ZeroLp_eq_toLp hf, h1ZeroLp_eq_toLp hg]
  exact MemLp.toLp_congr hf hg h

/-- `i :: α` 作为 `↥(listsUpTo (m+2))` 的元素（`|α| ≤ m+1` 时合法）。

次序约定：`HasWeakDerivMulti` 把 `i :: α` 读作「先取 `α` 阶弱导数、再沿 `i` 求导」，
即 `D^{i::α}u = ∂_i(D^αu)`（`iterDeriv` 的同一约定）。 -/
def hmzAppendIdx {m : ℕ} (α : ↥(listsUpTo (n := n) (m + 2)))
    (hα : α.1.length ≤ m + 1) (i : Fin n) : ↥(listsUpTo (n := n) (m + 2)) :=
  ⟨i :: α.1, mem_listsUpTo.mpr (by
    rw [List.length_cons]; omega)⟩

/-- **砖 2（`MemL2H1ZeroTime` 第 5 项）**：`|α| ≤ m+1` 时，
`D^αu(t)` 的一阶弱导数代表 `weakDerivRep (D^αu(t)) i` 与 `D^{i::α}u(t)` 的代表
给出**同一个** `L²(Ω)` 类，故两边的 `h1ZeroLp` 相等。

两者都是 `D^αu(t)` 沿 `i` 的弱导数（`exists_hasWeakDerivMulti_append` 把
`g = D^αu(t)` 的 `[i]` 阶弱导数与 `D^{i::α}u(t)` 的代表接起来），
由弱导数唯一性（`HasWeakDerivMulti.ae_eq`）a.e. 相等。 -/
theorem h1ZeroLp_weakDerivRep_eq {mm : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (α : ↥(listsUpTo (n := n) (mm + 2))) (hα : α.1.length ≤ mm + 1) {t : ℝ}
    (ht : MemWkp0On 2 (mm + 2) Ω (u t)) (i : Fin n) :
    h1ZeroLp Ω (weakDerivRep (hmzDerivRep Ω (mm + 2) u α t) i)
      = h1ZeroLp Ω (hmzDerivRep Ω (mm + 2) u (hmzAppendIdx α hα i) t) := by
  classical
  set g : EuclideanSpace ℝ (Fin n) → ℝ := hmzDerivRep Ω (mm + 2) u α t with hgdef
  have hmemHk : MemHkOn (mm + 2) Ω (u t) := ht.toMemWkpOn
  have hg : HasWeakDerivMulti (u t) α.1 g := by
    rw [hgdef, hmzDerivRep_of_mem α hmemHk]
    exact (Classical.choose_spec (hmemHk.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1
  have h1 : MemWkp0On 2 1 Ω g := memWkp0On_one_hmzDerivRep α hα ht
  have hchoose : HasWeakDerivMulti (u t) (i :: α.1)
      (hmzDerivRep Ω (mm + 2) u (hmzAppendIdx α hα i) t) := by
    rw [hmzDerivRep_of_mem (hmzAppendIdx α hα i) hmemHk]
    exact (Classical.choose_spec (hmemHk.toMemWkpOn (hmzAppendIdx α hα i).1
      (mem_listsUpTo.mp (hmzAppendIdx α hα i).2))).1
  obtain ⟨h', hh'⟩ := exists_hasWeakDerivMulti_append (is := [i]) hg hchoose
  obtain ⟨g', hg'deriv, hg'Lp⟩ := exists_hasWeakDeriv_of_memWkpOn h1.toMemWkpOn i
  have hweak : HasWeakDerivMulti g [i] (weakDerivRep g i) :=
    hasWeakDerivMulti_singleton (hasWeakDeriv_weakDerivRep ⟨g', hg'deriv⟩)
  have hae : weakDerivRep g i =ᵐ[volume] h' := HasWeakDerivMulti.ae_eq hweak hh'.1
  refine h1ZeroLp_congr_ae (memLp_weakDerivRep ⟨g', hg'deriv, hg'Lp⟩)
    (memLp_hmzDerivRep_all (hmzAppendIdx α hα i) t) ?_
  exact ae_restrict_of_ae (hae.trans hh'.2)

/-! ## 三、`h1ZeroENorm` 的分解与可测性 -/

/-- `listsUpTo 1` 的显式形式：`[]` 与各单元素列表 `[i]`。 -/
theorem listsUpTo_one_eq :
    listsUpTo (n := n) 1 = insert [] (Finset.univ.image (fun i : Fin n => [i])) := by
  ext l
  rw [Finset.mem_insert, Finset.mem_image, mem_listsUpTo]
  constructor
  · intro h
    rcases l with _ | ⟨i, l'⟩
    · exact Or.inl rfl
    · rcases l' with _ | ⟨j, l''⟩
      · exact Or.inr ⟨i, Finset.mem_univ _, rfl⟩
      · simp at h
  · rintro (rfl | ⟨i, -, rfl⟩)
    · simp
    · simp

/-- **`W^{1,2}` 半范数的显式展开**：`wkpENorm 2 1 = ‖w‖_{L²} + Σ_i ‖∂_i w‖_{L²}`。

`|α| ≤ 1` 的多重指标只有 `[]` 与 `[i]`。`[]` 项的代表 `= w`（
`HasWeakDerivMulti w [] g` 就是 `g = w`），`[i]` 项的代表与 `weakDerivRep w i`
a.e. 相等（弱导数唯一性），故 `eLpNorm` 相等。 -/
theorem wkpENorm_one_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn 2 1 Ω w) :
    wkpENorm 2 1 Ω w h
      = eLpNorm w 2 (volume.restrict Ω) +
        ∑ i : Fin n, eLpNorm (weakDerivRep w i) 2 (volume.restrict Ω) := by
  classical
  have h0 : wkpTerm 2 1 Ω w h ([] : List (Fin n)) = eLpNorm w 2 (volume.restrict Ω) := by
    rw [wkpTerm, dite_eq_left (by simp : ([] : List (Fin n)).length ≤ 1)]
    exact congrArg (fun g => eLpNorm g 2 (volume.restrict Ω))
      (Classical.choose_spec (h [] (by simp))).1
  have hi : ∀ i : Fin n,
      wkpTerm 2 1 Ω w h [i] = eLpNorm (weakDerivRep w i) 2 (volume.restrict Ω) := by
    intro i
    rw [wkpTerm, dite_eq_left (by simp : [i].length ≤ 1)]
    obtain ⟨h', hh', hg'⟩ := (Classical.choose_spec (h [i] (by simp))).1
    have hgd : HasWeakDeriv w (Classical.choose (h [i] (by simp))) i := by
      rw [show h' = w from hh'] at hg'
      exact hg'
    exact (eLpNorm_congr_ae (ae_restrict_of_ae (weakDerivRep_ae_eq hgd))).symm
  rw [wkpENorm_eq_sum h, listsUpTo_one_eq,
    Finset.sum_insert (by simp [Finset.mem_image]), h0,
    Finset.sum_image
      (f := fun is : List (Fin n) => wkpTerm 2 1 Ω w h is)
      (g := fun i : Fin n => [i])
      (fun i _ j _ hij => by simpa using hij),
    Finset.sum_congr rfl (fun i _ => hi i)]

/-- **`h1ZeroENorm` 的显式展开（实数值形式）**：
`(h1ZeroENorm Ω w).toReal = ‖[w]‖ + Σ_i ‖[∂_i w]‖`。 -/
theorem h1ZeroENorm_toReal_eq_norm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkp0On 2 1 Ω w) :
    (h1ZeroENorm Ω w).toReal
      = ‖h1ZeroLp Ω w‖ + ∑ i : Fin n, ‖h1ZeroLp Ω (weakDerivRep w i)‖ := by
  have h0 : eLpNorm w 2 (volume.restrict Ω) ≠ ⊤ :=
    (memLp_of_memWkp0On h).eLpNorm_lt_top.ne
  have hi : ∀ i : Fin n, eLpNorm (weakDerivRep w i) 2 (volume.restrict Ω) ≠ ⊤ :=
    fun i => (memLp_weakDerivRep_of_memWkp0On h i).eLpNorm_lt_top.ne
  have hsum : (∑ i : Fin n, eLpNorm (weakDerivRep w i) 2 (volume.restrict Ω)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 (fun i _ => hi i)
  rw [h1ZeroENorm_eq h, wkpENorm_one_eq h.toMemWkpOn, ENNReal.toReal_add h0 hsum,
    ENNReal.toReal_sum (fun i _ => hi i)]
  congr 1
  · exact (norm_h1ZeroLp (memLp_of_memWkp0On h)).symm
  · exact Finset.sum_congr rfl
      (fun i _ => (norm_h1ZeroLp (memLp_weakDerivRep_of_memWkp0On h i)).symm)

/-- **`MemL2H1ZeroTime` 第 2 项（可测性部分）**：`t ↦ (h1ZeroENorm Ω (D^αu(t))).toReal`
强可测。

由 `h1ZeroENorm_toReal_eq_norm` 化成 `‖[D^αu(t)]‖ + Σ_i ‖[∂_i D^αu(t)]‖`，
每项由 `MemL2HmZeroTimeMeas` 的类强可测性（A 项）给出，
`Σ_i` 的项再用砖 2 换成 `hmzDerivRep Ω (m+2) u (i :: α)` 的类。 -/
theorem aestronglyMeasurable_h1ZeroENorm_hmzDerivRep {mm : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTimeMeas Ω T (mm + 2) u)
    (α : ↥(listsUpTo (n := n) (mm + 2))) (hα : α.1.length ≤ mm + 1) :
    AEStronglyMeasurable
      (fun t => (h1ZeroENorm Ω (hmzDerivRep Ω (mm + 2) u α t)).toReal)
      (volume.restrict (Set.Ioo 0 T)) := by
  classical
  have hbase : AEStronglyMeasurable
      (fun t => ‖h1ZeroLp Ω (hmzDerivRep Ω (mm + 2) u α t)‖)
      (volume.restrict (Set.Ioo 0 T)) := (hu.2.1 α).norm
  have hterm : ∀ i : Fin n, AEStronglyMeasurable
      (fun t => ‖h1ZeroLp Ω (hmzDerivRep Ω (mm + 2) u (hmzAppendIdx α hα i) t)‖)
      (volume.restrict (Set.Ioo 0 T)) :=
    fun i => (hu.2.1 (hmzAppendIdx α hα i)).norm
  have hsumFun : AEStronglyMeasurable
      (∑ i : Fin n, fun t =>
        ‖h1ZeroLp Ω (hmzDerivRep Ω (mm + 2) u (hmzAppendIdx α hα i) t)‖)
      (volume.restrict (Set.Ioo 0 T)) :=
    Finset.aestronglyMeasurable_sum
      (f := fun i : Fin n => fun t =>
        ‖h1ZeroLp Ω (hmzDerivRep Ω (mm + 2) u (hmzAppendIdx α hα i) t)‖)
      Finset.univ (fun i _ => hterm i)
  have hsumEq : (∑ i : Fin n, fun t =>
      ‖h1ZeroLp Ω (hmzDerivRep Ω (mm + 2) u (hmzAppendIdx α hα i) t)‖)
      = fun t => ∑ i : Fin n,
        ‖h1ZeroLp Ω (hmzDerivRep Ω (mm + 2) u (hmzAppendIdx α hα i) t)‖ := by
    funext t
    rw [Finset.sum_apply]
  have hsum : AEStronglyMeasurable
      (fun t => ∑ i : Fin n,
        ‖h1ZeroLp Ω (hmzDerivRep Ω (mm + 2) u (hmzAppendIdx α hα i) t)‖)
      (volume.restrict (Set.Ioo 0 T)) := by
    rw [← hsumEq]
    exact hsumFun
  refine (hbase.add hsum).congr ?_
  filter_upwards [hu.1.1] with t ht
  rw [h1ZeroENorm_toReal_eq_norm (memWkp0On_one_hmzDerivRep α hα ht)]
  exact congrArg
    (fun z => ‖h1ZeroLp Ω (hmzDerivRep Ω (mm + 2) u α t)‖ + z)
    (Finset.sum_congr rfl (fun i _ => by
      rw [h1ZeroLp_weakDerivRep_eq α hα ht i]))

/-! ## 四、逐 `α` 的 `L²(0,T;H^1_0)` 成员性 -/

/-- **砖 3：`MemL2H1ZeroTime (D^αu)`**（`u ∈ L²(0,T;H^{m+2}_0)`、`|α| ≤ m+1`）。

五个合取项：

1. a.e. `t`，`D^αu(t) ∈ H^1_0(Ω)`（`ae_memWkp0On_one_hmzDerivRep`）；
2. `t ↦ (h1ZeroENorm Ω (D^αu(t))).toReal ∈ L²(0,T)`：
   逐点界 `≤ (hmENorm Ω (m+2) (u t)).toReal`（砖 1）加 `eLpNorm_mono_ae_real`，
   可测性由第三节给出；
3. `t ↦ [D^αu(t)]` 类强可测（`MemL2HmZeroTimeMeas` 的 A 项）；
4. `(t,x) ↦ D^αu(t,x)` 联合强可测（B 项）；
5. 每个一阶分量 `t ↦ [∂_i D^αu(t)]` 的类强可测性：由砖 2 换成
   `t ↦ [D^{i::α}u(t)]`，再用 A 项。 -/
theorem memL2H1ZeroTime_hmzDerivRep {mm : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTimeMeas Ω T (mm + 2) u)
    (α : ↥(listsUpTo (n := n) (mm + 2))) (hα : α.1.length ≤ mm + 1) :
    MemL2H1ZeroTime Ω T (hmzDerivRep Ω (mm + 2) u α) := by
  refine ⟨ae_memWkp0On_one_hmzDerivRep hu.toMemL2HmZeroTime α hα, ?_, hu.2.1 α,
    hu.2.2 α, ?_⟩
  · refine lt_of_le_of_lt
      (eLpNorm_mono_ae_real (aestronglyMeasurable_h1ZeroENorm_hmzDerivRep hu α hα) ?_)
      hu.1.2.1
    filter_upwards [hu.1.1] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (ne_of_lt (hmENorm_lt_top ht.toMemWkpOn))
      (h1ZeroENorm_hmzDerivRep_le_hmENorm α hα ht)
  · intro i
    refine (hu.2.1 (hmzAppendIdx α hα i)).congr ?_
    filter_upwards [hu.1.1] with t ht
    exact (h1ZeroLp_weakDerivRep_eq α hα ht i).symm

/-! ## 五、v-槽的 `MemL2Hneg1Time` 与连续性搬运 -/

/-- **`MemL2Hneg1Time (hmzHneg1Rep Ω m v α)`**：第 1 项（a.e. `MemHneg1`）与第 3 项
（弱可测性）无条件成立；第 2 项（`hneg1ENorm` 的 `L²` 可积性）与第 4 项
（`V*` 值强可测性）作为**显式可测性假设**传入（见模块 docstring 的
`TODO(statement fixed)`：本库无 Pettis 定理、`Lp` 无 `SeparableSpace`，
且 `hneg1ENorm` 是不可数 `sSup`，两者都不能从 `MemL2HmZeroTimeMeas` 推出）。 -/
theorem memL2Hneg1Time_hmzHneg1Rep {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemL2HmZeroTimeMeas Ω T m v)
    (hN : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      MemLp (fun t => (hneg1ENorm Ω (hmzHneg1Rep Ω m v α t)).toReal) 2
        (volume.restrict (Set.Ioo 0 T)))
    (hV : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      AEStronglyMeasurable (fun t => ospVStarRep Ω (hmzHneg1Rep Ω m v α t))
        (volume.restrict (Set.Ioo 0 T)))
    (α : ↥(listsUpTo (n := n) (m + 1))) :
    MemL2Hneg1Time Ω T (hmzHneg1Rep Ω m v α) :=
  ⟨Filter.Eventually.of_forall (fun t => memHneg1_hmzHneg1Rep α t), hN α,
    fun w => aemeasurable_hmzHneg1Rep hv.toMemL2HmTimeMeas α w, hV α⟩

/-- **`h1ZeroLp` 把差送到差**：`[f] - [g] = [f - g]`。 -/
theorem h1ZeroLp_sub {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    h1ZeroLp Ω f - h1ZeroLp Ω g = h1ZeroLp Ω (f - g) := by
  rw [h1ZeroLp_eq_toLp hf, h1ZeroLp_eq_toLp hg, h1ZeroLp_eq_toLp (hf.sub hg)]
  exact (MemLp.toLp_sub hf hg).symm

/-- `t ↦ max 0 (min t T)` 是 `1`-Lipschitz 的。 -/
theorem abs_clamp_sub_le (T t t₀ : ℝ) :
    |max 0 (min t T) - max 0 (min t₀ T)| ≤ |t - t₀| := by
  have h1 : |min t T - min t₀ T| ≤ |t - t₀| := by
    have := abs_min_sub_min_le_max t T t₀ T
    simpa using this
  have h2 : |max 0 (min t T) - max 0 (min t₀ T)| ≤ |min t T - min t₀ T| := by
    have := abs_max_sub_max_le_max 0 (min t T) 0 (min t₀ T)
    simpa using this
  linarith

/-- **`MemCTimeL2` 给出 `L²` 值曲线的连续性**（`t ↦ [U t]`，在 `[0,T]` 外的点用
`max 0 (min t T)` 截断，使连续性成为**整体**连续性，`BetterSpaceMapLMInput` 要求如此）。 -/
theorem continuous_h1ZeroLp_clamp {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {U : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hCT : MemCTimeL2 Ω T U) :
    Continuous (fun t => h1ZeroLp Ω (U (max 0 (min t T)))) := by
  obtain ⟨hLp, hcont⟩ := hCT
  refine Metric.continuous_iff.mpr fun t₀ ε hε => ?_
  set c : ℝ := max 0 (min t₀ T) with hc
  have hcmem : c ∈ Set.Icc 0 T := by
    refine ⟨?_, ?_⟩
    · rw [hc]; exact le_max_left _ _
    · rw [hc]; exact max_le (le_of_lt hT) (min_le_right _ _)
  obtain ⟨δ, hδpos, hδ⟩ := hcont c hcmem ε hε
  refine ⟨δ, hδpos, fun t ht => ?_⟩
  have htmem : max 0 (min t T) ∈ Set.Icc 0 T :=
    ⟨le_max_left _ _, max_le (le_of_lt hT) (min_le_right _ _)⟩
  have hdt : |max 0 (min t T) - c| < δ := by
    rw [hc]
    exact lt_of_le_of_lt (abs_clamp_sub_le T t t₀) ht
  have h1 := hδ (max 0 (min t T)) htmem hdt
  have hmem : MemLp (fun x => U (max 0 (min t T)) x - U c x) 2 (volume.restrict Ω) :=
    (hLp _ htmem).sub (hLp c hcmem)
  have hsub : h1ZeroLp Ω (U (max 0 (min t T))) - h1ZeroLp Ω (U c) =
      h1ZeroLp Ω (fun x => U (max 0 (min t T)) x - U c x) :=
    h1ZeroLp_sub (hLp _ htmem) (hLp c hcmem)
  rw [dist_eq_norm, hsub, norm_h1ZeroLp hmem]
  exact h1

/-! ## 六、逐 `α` 的指标提升 -/

/-- `α : ↥(listsUpTo (m+1))` 作为 `↥(listsUpTo (m+2))` 的元素（同一个多指标）。 -/
def lmSucc {m : ℕ} (α : ↥(listsUpTo (n := n) (m + 1))) :
    ↥(listsUpTo (n := n) (m + 2)) :=
  ⟨α.1, mem_listsUpTo.mpr (by have := mem_listsUpTo.mp α.2; omega)⟩
end otherSpaces

end LeanProject.PDE
