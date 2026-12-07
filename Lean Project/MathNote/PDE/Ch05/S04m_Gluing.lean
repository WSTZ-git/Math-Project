import MathNote.PDE.Ch05.S04l_ExtFinal
import MathNote.PDE.Ch05.S03b_LocallyFinitePoU
import MathNote.PDE.Ch05.S02b_WkpByParts

/-!
# 第 5 章 §4 局部载体的黏合（`S04m`）

对应 LaTeX：`contents/Chapter-05/section-04.tex`，`theorem:ch05-扩张定理`（L2508–2918）
的逐片组装所缺的砖（`S04l_ExtFinal.lean` §3.1 的缺口清单）。

## 缺口

`S04l` §3.1：边界片的截断支撑必含 `∂U` 上的点，故 `u` 在截断支撑上不是全空间弱可微；
而 `S00_Carrier` 的载体桥（要求紧支撑且支撑含于 `U`）与 `S04l` §2 的推前（要求
`tsupport u ⊆ Φ.source`）都拿不到。可行路线是：把 `u` 用一族**紧支撑于 `U`** 的截断逼近，
把各复合结果的弱导数族沿**可数局部有限**的单位分解粘成整体。

## 本文件的结果

* **§4 细化**（`ext_exists_pou_refining`）：给定开集 `U` 与 `U` 的局部有限开覆盖
  `{V_j}`，造出一列 `θ_m ∈ C_c^∞(U)`、`0 ≤ θ_m ≤ 1`、`∑_m θ_m ≡ 1` 于 `U`（局部有限和），
  且每个紧集只与有限多个 `tsupport (θ_m)` 相交，并附**细化指标** `jf : ℕ → ℕ` 使
  `tsupport (θ_m) ⊆ V (jf m)`。做法：先用「闭球内逼近」穷竭 `U`，把 `U` 切成局部有限的
  **层** `extLayer U k`（相对紧、开、局部有限），再与给定的 `V_j` 交成
  `extRefine U V (pair k j)`，最后对细化后的覆盖用
  `exists_smoothPartitionOfUnity_locallyFinite`（`S03b`）。

* **§5 逐项积分恒等式沿局部有限和搬运**（`ext_byParts_tsum_of_pou`）：若每片
  `V_m` 上有 `w` 的 `is` 阶弱导数 `J_m`（笔记的积分恒等式形式），则
  `g := ∑'_m θ_m · J_m` 也是 `w` 的 `is` 阶弱导数。证明只用
  「每个试验函数只与有限多个 `θ_m` 相交」+ 有限线性，**不需要**多重指标 Leibniz。

* **§6 桥**（`ext_memWkpOnLoc_of_gluing`、`ext_exists_gluing_data_of_memWkpByParts`）：
  黏合数据 ⇒ `extMemWkpOnLoc p k U w`（充分性），反方向把全局见证限制到每片
  （必要性）。**充分性还需一个额外条件**：各片的弱导数支撑落在一个
  固定的紧集 `K₀ ⊆ U` 内。这不是技术便利：**仅有局部有限性时** `∑'_m θ_m J_m`
  的 `Lᵖ` 范数可能发散（各片的 `Lᵖ` 范数不可求和），必须靠
  「只有有限多片落在 `K₀` 上」才能把它写成有限和。
  这正是 `S04l` §3.1 所需的形状（各片都是 `C_c^∞(U)` 截断的复合，故紧支撑）。

## 为什么 §5 的结论是整体弱导数

对 `φ ∈ C_c^∞(U)`，设 `s = {m : tsupport φ ∩ tsupport (θ_m) ≠ ∅}`（有限）。
`m ∉ s` 时 `θ_m φ ≡ 0`，故 `φ = ∑_{m ∈ s} θ_m φ`、`D^{is}φ = ∑_{m ∈ s} D^{is}(θ_m φ)`
（`ms_iterDeriv_finset_sum`），于是

`∫ w D^{is}φ = ∑_{m ∈ s} ∫ w D^{is}(θ_m φ) = (-1)^{|is|} ∑_{m ∈ s} ∫ J_m · (θ_m φ) = (-1)^{|is|} ∫ g φ`。

最后一步用「在 `tsupport φ` 上只有 `m ∈ s` 贡献」（`tsum_eq_sum`）。整条链只有**有限**和，
这正是 `S04l` §3.1 说的「可数局部有限」不能换成「有限个」的地方：`s` 依赖 `φ`，但对每个
固定的 `φ` 它是有限集。
-/

open MeasureTheory

open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 0. 尺度的单调性（层构造用） -/

theorem ext_inv_succ_antitone {k l : ℕ} (h : k ≤ l) :
    ((l : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by
  rw [inv_eq_one_div, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hkl : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast h
  linarith

theorem ext_inv_succ_lt (k : ℕ) : ((k : ℝ) + 2)⁻¹ < ((k : ℝ) + 1)⁻¹ := by
  rw [inv_eq_one_div, inv_eq_one_div]
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  linarith

theorem ext_inv_succ_pos (k : ℕ) : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ :=
  inv_pos.mpr (by positivity)

/-- `NeZero n` 时欧氏空间有任意大范数的点。 -/
theorem ext_exists_norm_gt [NeZero n] (r : ℝ) : ∃ y : EuclideanSpace ℝ (Fin n), r < ‖y‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨((r + 1) / ‖v‖) • v, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hvpos]
  have hcancel : |r + 1| / ‖v‖ * ‖v‖ = |r + 1| := div_mul_cancel₀ _ hvpos.ne'
  rw [hcancel]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-! ## 1. 开集的相对紧穷竭

`extExh U k = {x : closedBall x (k+1)⁻¹ ⊆ U} ∩ closedBall 0 k`：`x` 到 `U` 的「内距离」
至少 `(k+1)⁻¹`、且 `‖x‖ ≤ k`。它是 `U` 的内逼近：`⋃_k extExh U k = U`，且
`extExh U k ⊆ interior (extExh U (k+1))`。用「闭球含于 `U`」而不是「`dist x Uᶜ > 0`」，
是为了在 `U = univ` 时也成立（此时 `Uᶜ = ∅`、`infDist · ∅ ≡ 0`）。 -/

/-- 开集 `U` 的第 `k` 层内逼近。 -/
noncomputable def extExh (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Metric.closedBall x ((k : ℝ) + 1)⁻¹ ⊆ U} ∩ Metric.closedBall 0 (k : ℝ)

theorem extExh_subset {U : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ) : extExh U k ⊆ U := by
  intro x hx
  exact hx.1 (Metric.mem_closedBall_self (le_of_lt (ext_inv_succ_pos k)))

theorem extExh_mono {U : Set (EuclideanSpace ℝ (Fin n))} {k l : ℕ} (h : k ≤ l) :
    extExh U k ⊆ extExh U l := by
  intro x hx
  refine ⟨(Metric.closedBall_subset_closedBall (ext_inv_succ_antitone h)).trans hx.1, ?_⟩
  exact Metric.closedBall_subset_closedBall (by exact_mod_cast h) hx.2

theorem extExh_norm_le {U : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ extExh U k) : ‖x‖ ≤ (k : ℝ) := by
  have h := Metric.mem_closedBall.mp hx.2
  simpa [dist_eq_norm] using h

/-- `extExh U k ⊆ interior (extExh U (k+1))`。 -/
theorem extExh_subset_interior {U : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ) :
    extExh U k ⊆ interior (extExh U (k + 1)) := by
  intro x hx
  have hx1 : Metric.closedBall x ((k : ℝ) + 1)⁻¹ ⊆ U := hx.1
  have hxk : ‖x‖ ≤ (k : ℝ) := extExh_norm_le hx
  have hscale : (((k + 1 : ℕ) : ℝ) + 1)⁻¹ = ((k : ℝ) + 2)⁻¹ := by
    congr 1
    push_cast
    ring
  have hδpos : 0 < min (((k : ℝ) + 1 - ‖x‖) / 2) (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) := by
    refine lt_min ?_ ?_
    · linarith
    · linarith [ext_inv_succ_lt k]
  have hδ1 : min (((k : ℝ) + 1 - ‖x‖) / 2) (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹)
      ≤ ((k : ℝ) + 1 - ‖x‖) / 2 := min_le_left _ _
  have hδ2 : min (((k : ℝ) + 1 - ‖x‖) / 2) (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹)
      ≤ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := min_le_right _ _
  refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hδpos)
  intro y hy
  have hyδ : dist y x < min (((k : ℝ) + 1 - ‖x‖) / 2) (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) := hy
  have hyx : dist y x < ((k : ℝ) + 1 - ‖x‖) / 2 := lt_of_lt_of_le hyδ hδ1
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [hscale] at hz
    have hzy : dist z y ≤ ((k : ℝ) + 2)⁻¹ := Metric.mem_closedBall.mp hz
    have hzx : dist z x ≤ ((k : ℝ) + 1)⁻¹ := by
      calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
        _ ≤ ((k : ℝ) + 2)⁻¹ + dist y x := by linarith
        _ ≤ ((k : ℝ) + 2)⁻¹ + (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) := by linarith
        _ = ((k : ℝ) + 1)⁻¹ := by ring
    exact hx1 (Metric.mem_closedBall.mpr hzx)
  · rw [Metric.mem_closedBall]
    push_cast
    have htri : dist y 0 ≤ dist y x + ‖x‖ := by
      have h := dist_triangle y x 0
      have hx0 : dist x 0 = ‖x‖ := by simp [dist_eq_norm]
      rw [hx0] at h
      exact h
    calc dist y 0 ≤ dist y x + ‖x‖ := htri
      _ ≤ ((k : ℝ) + 1 + ‖x‖) / 2 := by linarith
      _ ≤ ((k : ℝ) + 1 + k) / 2 := by linarith
      _ = (k : ℝ) + 1 / 2 := by ring
      _ ≤ (k : ℝ) + 1 := by linarith

theorem extExh_closure_subset {U : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ) :
    closure (extExh U k) ⊆ U := by
  intro x hx
  by_contra hxU
  have hnb : (Metric.ball x ((k : ℝ) + 1)⁻¹ ∩ extExh U k).Nonempty :=
    mem_closure_iff.mp hx _ Metric.isOpen_ball (Metric.mem_ball_self (ext_inv_succ_pos k))
  obtain ⟨y, hyb, hye⟩ := hnb
  have hxy : x ∈ Metric.closedBall y ((k : ℝ) + 1)⁻¹ := by
    rw [Metric.mem_closedBall, dist_comm]
    exact le_of_lt (Metric.mem_ball.mp hyb)
  exact hxU (hye.1 hxy)

theorem isCompact_closure_extExh {U : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ) :
    IsCompact (closure (extExh U k)) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, ?_⟩
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
    (r := (k : ℝ))).subset ?_
  refine closure_minimal (fun x hx => hx.2) Metric.isClosed_closedBall

theorem extExh_iUnion {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) :
    U ⊆ ⋃ k, extExh U k := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x hx
  have hsub : Metric.closedBall x (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨k, hk⟩ := exists_nat_gt (max ‖x‖ (2 / r))
  have hkx : ‖x‖ ≤ (k : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hk)
  have hk1 : ((k : ℝ) + 1)⁻¹ ≤ r / 2 := by
    have h2 : 2 / r < (k : ℝ) + 1 := by linarith [lt_of_le_of_lt (le_max_right _ _) hk]
    have hpos : (0 : ℝ) < 2 / r := div_pos (by norm_num) (by linarith)
    have hinv : ((k : ℝ) + 1)⁻¹ ≤ (2 / r)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le hpos (le_of_lt h2)
    rwa [inv_div] at hinv
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  exact ⟨(Metric.closedBall_subset_closedBall hk1).trans hsub, by
    rw [Metric.mem_closedBall]; simpa [dist_eq_norm] using hkx⟩

/-! ## 2. 局部有限的层分解

`extLayer U k = interior (extExh U (k+1)) \ ⋃_{j<k} closure (interior (extExh U j))`。
它是**开**的（开集减闭集）、相对紧（含于 `extExh U (k+1)`）、覆盖 `U`、且**局部有限**：
在 `interior (extExh U (N+1))` 里只有前 `N+1` 层。关键引理是
`closure (extExh U k) ⊆ interior (extExh U (k+1))`：对闭包点 `y` 取与之足够近的
`z ∈ extExh U k`，则一切 `ρ < (k+1)⁻¹` 有 `closedBall y ρ ⊆ closedBall z (k+1)⁻¹ ⊆ U`，
故 `y` 是 `extExh U (k+1)` 的内点。 -/

/-- **穷竭的闭包落在下一层的内点集里**。 -/
theorem closure_extExh_subset_interior {U : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ) :
    closure (extExh U k) ⊆ interior (extExh U (k + 1)) := by
  intro y hy
  have hscale : (((k + 1 : ℕ) : ℝ) + 1)⁻¹ = ((k : ℝ) + 2)⁻¹ := by
    congr 1
    push_cast
    ring
  have hnorm : ‖y‖ ≤ (k : ℝ) := by
    have h : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) :=
      closure_minimal (fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact extExh_norm_le hz) Metric.isClosed_closedBall hy
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp h
  have hpos : 0 < min ((((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) / 2) (1 / 2) := by
    refine lt_min ?_ ?_
    · linarith [ext_inv_succ_lt k]
    · norm_num
  have hle1 : min ((((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) / 2) (1 / 2)
      ≤ (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) / 2 := min_le_left _ _
  have hlt1 : min ((((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) / 2) (1 / 2) < 1 := by
    have h := min_le_right ((((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) / 2) (1 / 2)
    linarith
  obtain ⟨z, hzball, hzS⟩ :=
    mem_closure_iff.mp hy _ Metric.isOpen_ball (Metric.mem_ball_self hpos)
  have hzU : Metric.closedBall z ((k : ℝ) + 1)⁻¹ ⊆ U := hzS.1
  have hzy : dist z y < min ((((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) / 2) (1 / 2) :=
    Metric.mem_ball.mp hzball
  refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hpos)
  intro w hw
  have hw' : dist w y < min ((((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) / 2) (1 / 2) := by
    rw [Metric.mem_ball] at hw
    exact hw
  have hwy : dist w y < (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) / 2 :=
    lt_of_lt_of_le hw' hle1
  have hzy' : dist z y < (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹) / 2 :=
    lt_of_lt_of_le hzy hle1
  refine ⟨?_, ?_⟩
  · rw [hscale]
    intro u hu
    have huw : dist u w ≤ ((k : ℝ) + 2)⁻¹ := Metric.mem_closedBall.mp hu
    have h1 : dist u z ≤ dist u w + dist w z := dist_triangle _ _ _
    have h2 : dist w z ≤ dist w y + dist z y := by
      have h := dist_triangle w y z
      rwa [dist_comm y z] at h
    have huz : dist u z ≤ ((k : ℝ) + 1)⁻¹ := by linarith
    exact hzU (Metric.mem_closedBall.mpr huz)
  · rw [Metric.mem_closedBall]
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast, dist_eq_norm, sub_zero]
    have h1 : ‖w‖ ≤ ‖w - y‖ + ‖y‖ := by
      have h := norm_add_le (w - y) y
      simpa using h
    have h2 : ‖w - y‖ = dist w y := by rw [dist_eq_norm]
    linarith

/-- 层的内闭包仍落在下一层的内点集里。 -/
theorem closure_interior_extExh_subset {U : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ) :
    closure (interior (extExh U k)) ⊆ interior (extExh U (k + 1)) :=
  (closure_mono interior_subset).trans (closure_extExh_subset_interior k)

/-- 第 `k` 层：`U` 的局部有限开覆盖的一片。 -/
noncomputable def extLayer (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  interior (extExh U (k + 1)) \ ⋃ j ∈ Finset.range k, closure (interior (extExh U j))

theorem isOpen_extLayer {U : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ) :
    IsOpen (extLayer U k) :=
  isOpen_interior.sdiff
    (Set.Finite.isClosed_biUnion (Finset.finite_toSet _) (fun _ _ => isClosed_closure))

theorem extLayer_subset_extExh {U : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ) :
    extLayer U k ⊆ extExh U (k + 1) :=
  Set.sdiff_subset.trans interior_subset

theorem extLayer_subset_U {U : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ) :
    extLayer U k ⊆ U :=
  (extLayer_subset_extExh k).trans (extExh_subset (k + 1))

theorem closure_extLayer_subset_U {U : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ) :
    closure (extLayer U k) ⊆ U :=
  (closure_mono (extLayer_subset_extExh k)).trans (extExh_closure_subset (k + 1))

theorem isCompact_closure_extLayer {U : Set (EuclideanSpace ℝ (Fin n))} (k : ℕ) :
    IsCompact (closure (extLayer U k)) :=
  (isCompact_closure_extExh (U := U) (k + 1)).of_isClosed_subset isClosed_closure
    (closure_mono (extLayer_subset_extExh k))

theorem extExh_exists_mem_interior {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) : ∃ m, x ∈ interior (extExh U m) := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (extExh_iUnion hUo hx)
  exact ⟨m + 1, extExh_subset_interior m hm⟩

theorem extLayer_iUnion {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) :
    U ⊆ ⋃ k, extLayer U k := by
  classical
  intro x hx
  obtain ⟨m, hm⟩ := extExh_exists_mem_interior hUo hx
  have hex : ∃ n, x ∈ closure (interior (extExh U n)) := ⟨m, subset_closure hm⟩
  refine Set.mem_iUnion.mpr ⟨Nat.find hex, closure_interior_extExh_subset _ (Nat.find_spec hex), ?_⟩
  intro hmem
  obtain ⟨j, hj, hjx⟩ := Set.mem_iUnion₂.mp hmem
  exact Nat.find_min hex (Finset.mem_range.mp hj) hjx

/-- 层的**局部有限性**：每个 `x ∈ U` 有开邻域只与「足够高」的层不相交。 -/
theorem extLayer_locallyFinite {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) :
    ∀ x ∈ U, ∃ N : ℕ, x ∈ interior (extExh U (N + 1)) ∧
      ∀ k : ℕ, N + 2 ≤ k →
        Disjoint (interior (extExh U (N + 1))) (extLayer U k) := by
  classical
  intro x hx
  obtain ⟨m, hm⟩ := extExh_exists_mem_interior hUo hx
  have hex : ∃ n, x ∈ closure (interior (extExh U n)) := ⟨m, subset_closure hm⟩
  refine ⟨Nat.find hex, closure_interior_extExh_subset _ (Nat.find_spec hex), ?_⟩
  intro k hk
  rw [Set.disjoint_left]
  intro y hyW hyL
  exact hyL.2 (Set.mem_iUnion₂.mpr
    ⟨Nat.find hex + 1, Finset.mem_range.mpr (by omega),
      subset_closure (show y ∈ interior (extExh U (Nat.find hex + 1)) from hyW)⟩)

/-- 局部有限的 `ℕ`-族与紧集只相交有限多项。 -/
theorem ext_finite_setOf_inter_nonempty
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ (I : Finset ℕ) (W : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen W ∧ x ∈ W ∧ ∀ j ∉ I, Disjoint W (V j)) :
    {j : ℕ | (K ∩ V j).Nonempty}.Finite := by
  classical
  have hpt : ∀ x : ↥K, ∃ (I : Finset ℕ) (W : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen W ∧ (x : EuclideanSpace ℝ (Fin n)) ∈ W ∧ ∀ j ∉ I, Disjoint W (V j) :=
    fun x => hloc x x.2
  choose I W hWo hxW hdisj using hpt
  have hcov : K ⊆ ⋃ x : ↥K, W x := fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W (fun x => hWo x) hcov
  refine Set.Finite.subset (t.finite_toSet.biUnion (fun x _ => (I x).finite_toSet)) ?_
  intro j hj
  obtain ⟨y, hyK, hyV⟩ := hj
  obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.mp (ht hyK)
  refine Set.mem_iUnion₂.mpr ⟨x, hxt, ?_⟩
  by_contra hjI
  exact Set.disjoint_left.mp (hdisj x j hjI) hxy hyV

/-! ## 3. 细化为相对紧的 `ℕ`-覆盖

`extRefine U V (pair k j) = extLayer U k ∩ V j`：保留给定的覆盖指标（细化），
同时继承了层的相对紧性与局部有限性。 -/

/-- 细化后的覆盖：第 `pair k j` 片是层 `k` 与给定覆盖片 `V j` 的交。 -/
noncomputable def extRefine (U : Set (EuclideanSpace ℝ (Fin n)))
    (V : ℕ → Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  extLayer U (Nat.unpair m).1 ∩ V (Nat.unpair m).2

theorem isOpen_extRefine {U : Set (EuclideanSpace ℝ (Fin n))}
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hVo : ∀ m, IsOpen (V m)) (m : ℕ) :
    IsOpen (extRefine U V m) :=
  (isOpen_extLayer _).inter (hVo _)

theorem isCompact_closure_extRefine {U : Set (EuclideanSpace ℝ (Fin n))}
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} (m : ℕ) :
    IsCompact (closure (extRefine U V m)) :=
  (isCompact_closure_extLayer (U := U) (Nat.unpair m).1).of_isClosed_subset isClosed_closure
    (closure_mono Set.inter_subset_left)

theorem closure_extRefine_subset_U {U : Set (EuclideanSpace ℝ (Fin n))}
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} (m : ℕ) :
    closure (extRefine U V m) ⊆ U :=
  (closure_mono Set.inter_subset_left).trans (closure_extLayer_subset_U _)

theorem extRefine_subset_V {U : Set (EuclideanSpace ℝ (Fin n))}
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} (m : ℕ) :
    extRefine U V m ⊆ V (Nat.unpair m).2 :=
  Set.inter_subset_right

theorem extRefine_iUnion {U : Set (EuclideanSpace ℝ (Fin n))}
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hcov : U ⊆ ⋃ m, V m) :
    U ⊆ ⋃ m, extRefine U V m := by
  intro x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (extLayer_iUnion hUo hx)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hx)
  refine Set.mem_iUnion.mpr ⟨Nat.pair k j, ?_⟩
  rw [extRefine, Nat.unpair_pair]
  exact ⟨hk, hj⟩

theorem extRefine_locallyFinite {U : Set (EuclideanSpace ℝ (Fin n))}
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hVloc : ∀ x ∈ U, ∃ (I : Finset ℕ) (W : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ j ∉ I, Disjoint W (V j)) :
    ∀ x ∈ U, ∃ (I : Finset ℕ) (W : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ m ∉ I, Disjoint W (extRefine U V m) := by
  classical
  intro x hx
  obtain ⟨N, hxN, hdisj⟩ := extLayer_locallyFinite (U := U) hUo x hx
  have hlocK : ∀ y ∈ closure (extExh U (N + 1)),
      ∃ (I : Finset ℕ) (W : Set (EuclideanSpace ℝ (Fin n))),
        IsOpen W ∧ y ∈ W ∧ ∀ j ∉ I, Disjoint W (V j) := by
    intro y hy
    obtain ⟨I, W, hWo, hyW, -, hdis⟩ := hVloc y (extExh_closure_subset (N + 1) hy)
    exact ⟨I, W, hWo, hyW, hdis⟩
  have hfin0 : {j : ℕ | (closure (extExh U (N + 1)) ∩ V j).Nonempty}.Finite :=
    ext_finite_setOf_inter_nonempty (isCompact_closure_extExh (N + 1)) hlocK
  have hfin : {j : ℕ | (extExh U (N + 1) ∩ V j).Nonempty}.Finite :=
    hfin0.subset (fun j hj => ⟨hj.choose, subset_closure hj.choose_spec.1, hj.choose_spec.2⟩)
  refine ⟨((Finset.range (N + 2)).product hfin.toFinset).image
      (fun p : ℕ × ℕ => Nat.pair p.1 p.2),
    interior (extExh U (N + 1)), isOpen_interior, hxN, ?_, ?_⟩
  · exact interior_subset.trans (extExh_subset (N + 1))
  · intro m hm
    rw [Set.disjoint_left]
    intro y hyW hyR
    have hyL : y ∈ extLayer U (Nat.unpair m).1 := hyR.1
    have hyV : y ∈ V (Nat.unpair m).2 := hyR.2
    have hnotin : ¬ ((Nat.unpair m).1 < N + 2 ∧ (Nat.unpair m).2 ∈ hfin.toFinset) := by
      rintro ⟨h1, h2⟩
      exact hm (Finset.mem_image.mpr
        ⟨((Nat.unpair m).1, (Nat.unpair m).2),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, h2⟩, Nat.pair_unpair m⟩)
    rcases Nat.lt_or_ge (Nat.unpair m).1 (N + 2) with hlt | hge
    · have hmem : (Nat.unpair m).2 ∉ hfin.toFinset := fun hmem => hnotin ⟨hlt, hmem⟩
      have hne : ¬ (extExh U (N + 1) ∩ V (Nat.unpair m).2).Nonempty :=
        fun h => hmem ((Set.Finite.mem_toFinset hfin).mpr h)
      exact hne ⟨y, interior_subset hyW, hyV⟩
    · exact Set.disjoint_left.mp (hdisj (Nat.unpair m).1 (by omega)) hyW hyL

/-! ## 4. 细化的单位分解（任务 1） -/

/-- **任务 1：任意局部有限开覆盖的细化单位分解**。 -/
theorem ext_exists_pou_refining [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hVo : ∀ m, IsOpen (V m))
    (hcov : U ⊆ ⋃ m, V m)
    (hVloc : ∀ x ∈ U, ∃ (I : Finset ℕ) (W : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ j ∉ I, Disjoint W (V j)) :
    ∃ (θ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (jf : ℕ → ℕ),
      (∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (θ m)) ∧
      (∀ m, HasCompactSupport (θ m)) ∧
      (∀ m, tsupport (θ m) ⊆ U) ∧
      (∀ m, tsupport (θ m) ⊆ V (jf m)) ∧
      (∀ m x, 0 ≤ θ m x) ∧
      (∀ m x, θ m x ≤ 1) ∧
      (∀ x ∈ U, ∑' m, θ m x = 1) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U →
        {m : ℕ | (K ∩ tsupport (θ m)).Nonempty}.Finite) := by
  classical
  have hV'ne : ∀ m, (extRefine U V m)ᶜ.Nonempty := by
    intro m
    obtain ⟨y, hy⟩ := ext_exists_norm_gt (n := n) (((Nat.unpair m).1 : ℝ) + 1)
    refine ⟨y, fun hyR => ?_⟩
    have h2 := extExh_norm_le (extLayer_subset_extExh _ hyR.1)
    push_cast at h2
    linarith
  obtain ⟨ζ, hζcd, hζc, hζs, hζ0, hζ1, hζsum, hζfin⟩ :=
    exists_smoothPartitionOfUnity_locallyFinite hUo
      (fun m => isOpen_extRefine hVo m) (fun m => isCompact_closure_extRefine m)
      (fun m => closure_extRefine_subset_U m) (extRefine_iUnion hUo hcov) hV'ne
      (extRefine_locallyFinite hUo hVloc)
  exact ⟨ζ, fun m => (Nat.unpair m).2, hζcd, hζc,
    fun m x hx => closure_extRefine_subset_U m (subset_closure (hζs m hx)),
    fun m => (hζs m).trans (extRefine_subset_V m), hζ0, hζ1, hζsum, hζfin⟩

/-! ## 5. 逐项积分恒等式沿局部有限和搬运（任务 2） -/

/-- 弱导数对定义域单调（试验函数变少）。 -/
theorem ext_hasWeakDerivByParts_mono
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n}
    {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))} (h : Ω' ⊆ Ω)
    (hh : HasWeakDerivByParts u g is Ω) : HasWeakDerivByParts u g is Ω' :=
  fun φ hφ hc hsub => hh φ hφ hc (hsub.trans h)

/-- **任务 2：局部有限和下的积分恒等式**。

设 `{θ_m}` 是 `U` 上的局部有限单位分解（`tsupport (θ_m) ⊆ V_m`、`∑_m θ_m ≡ 1` 于 `U`、
每个紧集只与有限多个 `tsupport (θ_m)` 相交），`w` 在 `U` 上局部可积，且每片 `V_m` 上
`J_m` 是 `w` 的 `is` 阶弱导数。则 `g = ∑'_m θ_m · J_m` 是 `w` 在 `U` 上的 `is` 阶弱导数：

`∫ w D^{is}φ = (-1)^{|is|} ∫ g φ`，对一切 `φ ∈ C_c^∞(U)`。 -/
theorem ext_byParts_tsum_of_pou
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : LocallyIntegrableOn w U)
    {is : MultiIndex n}
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hVU : ∀ m, V m ⊆ U)
    {θ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {J : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hθcd : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (θ m))
    (hθc : ∀ m, HasCompactSupport (θ m))
    (hθs : ∀ m, tsupport (θ m) ⊆ V m)
    (hθsum : ∀ x ∈ U, ∑' m, θ m x = 1)
    (hθfin : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ U →
      {m : ℕ | (K ∩ tsupport (θ m)).Nonempty}.Finite)
    (hJ : ∀ m, HasWeakDerivByParts w (J m) is (V m))
    (hJLI : ∀ m, LocallyIntegrableOn (J m) (V m)) :
    HasWeakDerivByParts w (fun x => ∑' m, θ m x * J m x) is U := by
  classical
  intro φ hφ hc hsub
  -- ── 与 `tsupport φ` 相交的片：有限
  set s : Finset ℕ := (hθfin (tsupport φ) hc.isCompact hsub).toFinset with hs
  have hθzero : ∀ m ∉ s, ∀ x ∈ tsupport φ, θ m x = 0 := by
    intro m hm x hx
    have hne : ¬ (tsupport φ ∩ tsupport (θ m)).Nonempty :=
      fun h => hm ((Set.Finite.mem_toFinset _).mpr h)
    by_contra hzx
    exact hne ⟨x, hx, subset_tsupport (θ m) (Function.mem_support.mpr hzx)⟩
  -- ── `φ = ∑_{m ∈ s} θ_m φ` 逐点
  have hphi : ∀ x, ∑ m ∈ s, θ m x * φ x = φ x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hxU : x ∈ U := hsub hx
      have h1 : ∑ m ∈ s, θ m x = ∑' m, θ m x :=
        (tsum_eq_sum (fun m hm => hθzero m hm x hx)).symm
      calc ∑ m ∈ s, θ m x * φ x = (∑ m ∈ s, θ m x) * φ x := (Finset.sum_mul _ _ _).symm
        _ = (∑' m, θ m x) * φ x := by rw [h1]
        _ = 1 * φ x := by rw [hθsum x hxU]
        _ = φ x := one_mul _
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact Finset.sum_eq_zero (fun m _ => by rw [mul_zero])
  have hφeq : φ = fun x => ∑ m ∈ s, θ m x * φ x := funext (fun x => (hphi x).symm)
  -- ── 迭代导数也分解（有限线性，无需 Leibniz）
  have hderiv : iterDeriv φ is.reverse
      = fun x => ∑ m ∈ s, iterDeriv (fun y => θ m y * φ y) is.reverse x := by
    conv_lhs => rw [hφeq]
    exact ms_iterDeriv_finset_sum s (fun m _ => (hθcd m).mul hφ) is.reverse
  -- ── 每一项的积分恒等式
  have hpiece : ∀ m ∈ s, ∫ x, w x * iterDeriv (fun y => θ m y * φ y) is.reverse x
      = (-1 : ℝ) ^ is.length * ∫ x, J m x * (θ m x * φ x) := by
    intro m _
    refine hJ m (fun y => θ m y * φ y) ((hθcd m).mul hφ) ((hθc m).mul_right) ?_
    exact (ext_tsupport_mul_subset_left).trans (hθs m)
  -- ── 可积性（有限和的两个方向）
  have hIntL : ∀ m ∈ s, Integrable
      (fun x => w x * iterDeriv (fun y => θ m y * φ y) is.reverse x) := by
    intro m _
    refine ext_integrable_mul_of_locallyIntegrableOn hw
      (contDiff_iterDeriv ((hθcd m).mul hφ) _)
      (hasCompactSupport_iterDeriv ((hθc m).mul_right) _) ?_
    exact (tsupport_iterDeriv_subset' _).trans
      ((ext_tsupport_mul_subset_left).trans ((hθs m).trans (hVU m)))
  have hIntR : ∀ m ∈ s, Integrable (fun x => J m x * (θ m x * φ x)) := by
    intro m _
    refine ext_integrable_mul_of_locallyIntegrableOn (hJLI m) ((hθcd m).mul hφ)
      ((hθc m).mul_right) ?_
    exact (ext_tsupport_mul_subset_left).trans (hθs m)
  -- ── 右端：在 `tsupport φ` 上 `∑_{m ∈ s} θ_m J_m = ∑'_m θ_m J_m`
  have hglue : ∀ x, ∑ m ∈ s, J m x * (θ m x * φ x) = (∑' m, θ m x * J m x) * φ x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have h1 : ∑' m, θ m x * J m x = ∑ m ∈ s, θ m x * J m x :=
        tsum_eq_sum (fun m hm => by rw [hθzero m hm x hx, zero_mul])
      rw [h1, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun m _ => by ring)
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
      exact Finset.sum_eq_zero (fun m _ => by simp)
  calc ∫ x, w x * iterDeriv φ is.reverse x
      = ∫ x, w x * (∑ m ∈ s, iterDeriv (fun y => θ m y * φ y) is.reverse x) := by
        rw [hderiv]
    _ = ∫ x, ∑ m ∈ s, w x * iterDeriv (fun y => θ m y * φ y) is.reverse x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [Finset.mul_sum]
    _ = ∑ m ∈ s, ∫ x, w x * iterDeriv (fun y => θ m y * φ y) is.reverse x :=
        integral_finsetSum s hIntL
    _ = ∑ m ∈ s, (-1 : ℝ) ^ is.length * ∫ x, J m x * (θ m x * φ x) :=
        Finset.sum_congr rfl hpiece
    _ = (-1 : ℝ) ^ is.length * ∑ m ∈ s, ∫ x, J m x * (θ m x * φ x) :=
        (Finset.mul_sum _ _ _).symm
    _ = (-1 : ℝ) ^ is.length * ∫ x, ∑ m ∈ s, J m x * (θ m x * φ x) := by
        rw [integral_finsetSum s hIntR]
    _ = (-1 : ℝ) ^ is.length * ∫ x, (∑' m, θ m x * J m x) * φ x := by
        rw [show (fun x => ∑ m ∈ s, J m x * (θ m x * φ x))
            = (fun x => (∑' m, θ m x * J m x) * φ x) from funext hglue]

/-! ## 6. 桥：黏合数据与局部载体（任务 3）

`S04l` §3.1 的形状是：`U` 的局部有限开覆盖 `{V_m}`，每片 `V_m` 上知道 `w` 的弱导数族，
且**所有片都紧支撑在一个固定的紧集 `K₀ ⊆ U` 内**（各片是 `C_c^∞(U)` 截断的复合）。
本节证明这个数据等价于「`w ∈ W^{k,p}(U)`（笔记载体）」：

* **充分性** `ext_memWkpOnLoc_of_gluing`：黏合数据 ⟹ `extMemWkpOnLoc p k U w`；
* **必要性** `ext_exists_gluing_data_of_memWkpByParts`：局部载体 ⟹ 每个覆盖片上有弱导数族
  （把全局见证限制到该片即可），说明黏合数据不是空条件。

充分性的证明把 §4、§5 串起来：§4 给细化单位分解 `θ_m`（`tsupport (θ_m) ⊆ V (jf m)`），
§5 把逐片积分恒等式搬成 `g is = ∑'_m θ_m · J (jf m) is` 的恒等式；`K₀` 紧 + 局部有限
给出**有限**指标集 `s = {m : K₀ ∩ tsupport (θ_m) ≠ ∅}`，于是
`g is = ∑_{m ∈ s} θ_m · J (jf m) is` **处处**成立（`K₀` 外两边都是 `0`），
`Lᵖ` 归属由逐项 `ext_memLp_mul_of_memLp_restrict_of_tsupport_subset` + 有限和得到。
最后用 `memWkp_iff_memWkpByParts` 把积分恒等式形式换成迭代形式。 -/

/-- 弱导数族的**逐片搬运**：把第 `m` 片的数据按细化指标 `jf m` 搬到细化后的覆盖上。 -/
theorem ext_hasWeakDerivByParts_comp
    {w g : EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n}
    {V V' : Set (EuclideanSpace ℝ (Fin n))} (hsub : V ⊆ V')
    (hh : HasWeakDerivByParts w g is V') : HasWeakDerivByParts w g is V :=
  fun φ hφ hc hφsub => hh φ hφ hc (hφsub.trans hsub)

/-- **任务 3（充分性）：黏合数据 ⟹ 局部载体**。

设 `U` 开、`{V_m}` 是 `U` 的局部有限开覆盖且 `V_m ⊆ U`，`K₀ ⊆ U` 紧，
`J m is` 在 `V_m` 上是 `w` 的 `is` 阶弱导数（`|is| ≤ k`）、在 `Lᵖ(V_m)` 中、
且 `tsupport (J m is) ⊆ K₀`。则 `w ∈ W^{k,p}(U)`（笔记载体 `extMemWkpOnLoc`）。 -/
theorem ext_memWkpOnLoc_of_gluing [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : LocallyIntegrableOn w U)
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hVo : ∀ m, IsOpen (V m))
    (hVU : ∀ m, V m ⊆ U) (hcov : U ⊆ ⋃ m, V m)
    (hVloc : ∀ x ∈ U, ∃ (I : Finset ℕ) (W : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ j ∉ I, Disjoint W (V j))
    {K₀ : Set (EuclideanSpace ℝ (Fin n))} (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    {J : ℕ → MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hJ : ∀ (m : ℕ) (is : MultiIndex n), is.length ≤ k →
      HasWeakDerivByParts w (J m is) is (V m))
    (hJs : ∀ (m : ℕ) (is : MultiIndex n), tsupport (J m is) ⊆ K₀)
    (hJp : ∀ (m : ℕ) (is : MultiIndex n), is.length ≤ k →
      MemLp (J m is) p (volume.restrict (V m))) :
    extMemWkpOnLoc p k U w := by
  classical
  obtain ⟨θ, jf, hθcd, hθc, -, hθV, hθ0, hθ1, hθsum, hθfin⟩ :=
    ext_exists_pou_refining hUo hVo hcov hVloc
  have hbp : MemWkpByParts p k U w := by
    refine ⟨hw, fun is his => ?_⟩
    -- ── 与 `K₀` 相交的片：有限
    set s : Finset ℕ := (hθfin K₀ hK₀ hK₀U).toFinset with hs
    have hθzero : ∀ m ∉ s, ∀ x ∈ K₀, θ m x = 0 := by
      intro m hm x hx
      have hne : ¬ (K₀ ∩ tsupport (θ m)).Nonempty :=
        fun h => hm ((Set.Finite.mem_toFinset _).mpr h)
      by_contra hzx
      exact hne ⟨x, hx, subset_tsupport (θ m) (Function.mem_support.mpr hzx)⟩
    -- ── `K₀` 外每一项都消失，故 `tsum` 是有限和
    have hfun : (fun x => ∑' m, θ m x * J (jf m) is x)
        = fun x => ∑ m ∈ s, θ m x * J (jf m) is x := by
      funext x
      by_cases hx : x ∈ K₀
      · exact tsum_eq_sum (fun m hm => by rw [hθzero m hm x hx, zero_mul])
      · have hzero : ∀ m, θ m x * J (jf m) is x = 0 := by
          intro m
          have hJx : J (jf m) is x = 0 :=
            image_eq_zero_of_notMem_tsupport (fun h => hx (hJs (jf m) is h))
          rw [hJx, mul_zero]
        rw [tsum_congr hzero, tsum_zero]
        exact (Finset.sum_eq_zero (fun m _ => hzero m)).symm
    refine ⟨fun x => ∑' m, θ m x * J (jf m) is x, ?_, ?_⟩
    · -- ── 积分恒等式：§5 的直接实例
      exact ext_byParts_tsum_of_pou (is := is) (V := fun m => V (jf m)) (θ := θ)
        (J := fun m => J (jf m) is) hw (fun m => hVU (jf m))
        hθcd hθc hθV hθsum hθfin (fun m => hJ (jf m) is his)
        (fun m => ext_locallyIntegrableOn_of_memLp (hJp (jf m) is his) hp)
    · -- ── `Lᵖ` 归属：有限和
      rw [hfun]
      exact memLp_finset_sum s (fun m _ =>
        (ext_memLp_mul_of_memLp_restrict_of_tsupport_subset (hJp (jf m) is his)
          (hθcd m) (hθV m) (hθ0 m) (hθ1 m)).mono_measure Measure.restrict_le_self)
  exact ((memWkp_iff_memWkpByParts hUo hp).mpr hbp).2

/-- **任务 3（必要性）：局部载体 ⟹ 每个覆盖片上有弱导数族**。

把 `MemWkpByParts` 给出的全局见证限制到 `V m ⊆ U`：积分恒等式对更少的试验函数成立，
`Lᵖ` 归属用限制测度的单调性。这说明 §6 的黏合数据不是空条件。 -/
theorem ext_exists_gluing_data_of_memWkpByParts
    {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpByParts p k U w)
    {V : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hVU : ∀ m, V m ⊆ U) :
    ∃ J : ℕ → MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ (m : ℕ) (is : MultiIndex n), is.length ≤ k →
        HasWeakDerivByParts w (J m is) is (V m)) ∧
      (∀ (m : ℕ) (is : MultiIndex n), is.length ≤ k →
        MemLp (J m is) p (volume.restrict (V m))) := by
  classical
  obtain ⟨hLI, hspec⟩ := h
  let J : ℕ → MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun m is => if his : is.length ≤ k then Classical.choose (hspec is his) else 0
  refine ⟨J, ?_, ?_⟩
  · intro m is his
    have hval : J m is = Classical.choose (hspec is his) := by
      simp only [J]
      exact dite_eq_left his
    rw [hval]
    exact ext_hasWeakDerivByParts_comp (hVU m) (Classical.choose_spec (hspec is his)).1
  · intro m is his
    have hval : J m is = Classical.choose (hspec is his) := by
      simp only [J]
      exact dite_eq_left his
    rw [hval]
    exact MemLp.mono_measure (Measure.restrict_mono (hVU m) le_rfl)
      (Classical.choose_spec (hspec is his)).2

end LeanProject.PDE
