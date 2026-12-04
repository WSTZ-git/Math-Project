import MathNote.PDE.Extension.Extension
import MathNote.PDE.WeakDeriv.WeakDerivOn

/-!
# Evans §5.4 扩张定理的基砖（补强轮）

对应 LaTeX：`Chapter-05/section-04.tex`

* `lemma:ch05-高阶反射`（L1941）
* `lemma:ch05-边界拉直覆盖`（L2144）
* `theorem:ch05-扩张定理`（L2508）

上一轮审计（`Archive/audit-ch05-sec03-04.md` §4.19–4.21）列出的缺口，本文件补上其中
可证的部分：

1. **反射系数的唯一性**（`lemma:ch05-高阶反射` 的「存在唯一的一组常数」）：
   `ext_existsUnique_reflectCoeff`；
2. **内部片的存在性**（`lemma:ch05-边界拉直覆盖` 条 (1) 的 `W_0 ⊂⊂ U`）：
   `ext_exists_open_between_of_isCompact_subset_open`；
3. **定量求和的射流版**（`theorem:ch05-扩张定理` (iii) 的求和步，审计 §4.21 第 3 条）：
   射流半范数 `extJetENorm` 的有限次可加性 `extJetENorm_sum_le`，以及它与
   `wkpENorm` 的一致性 `extJetENorm_eq_wkpENorm`。

## 记号

`t := lastCoord`（法向坐标），`H := {x | 0 ≤ x t}`（闭半空间）。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 反射系数的唯一性（`lemma:ch05-高阶反射` 的「存在唯一」） -/

/-- **高阶反射的系数方程组有唯一解**（`eq:ch05-反射矩条件`）。

存在唯一的 `c : Fin (m+1) → ℝ` 使
`∑_j c_j · (-1/(j+1))^l = 1` 对一切 `l ≤ m` 成立。

存在性即 `ext_exists_reflectCoeff_neg`；唯一性来自系数矩阵是以
`-1/(j+1)`（`j = 0,…,m`）为节点的 Vandermonde 矩阵的转置，其行列式非零
（`Matrix.det_vandermonde_ne_zero_iff`）。

这补上了 `lemma:ch05-高阶反射` 陈述中「存在唯一的一组常数」的**唯一性**一半：
`exists_reflectCoeff` / `ext_exists_reflectCoeff_neg` 只给了存在性。 -/
theorem ext_existsUnique_reflectCoeff (m : ℕ) :
    ∃! c : Fin (m + 1) → ℝ, ∀ l : Fin (m + 1),
      ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ (l : ℕ) = 1 := by
  classical
  obtain ⟨c, hc⟩ := ext_exists_reflectCoeff_neg m
  refine ⟨c, fun l => hc (l : ℕ) (Nat.lt_succ_iff.mp l.isLt), ?_⟩
  intro c' hc'
  -- 节点 `v j = 1/(j+1)` 互异
  set v : Fin (m + 1) → ℝ := fun j => ((j : ℝ) + 1)⁻¹ with hv
  have hvinj : Function.Injective v := by
    intro i j hij
    simp only [hv] at hij
    have h1 : (i : ℝ) + 1 = (j : ℝ) + 1 := inv_inj.mp hij
    have h2 : (i : ℝ) = (j : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h2)
  -- 系数矩阵 `A_{lj} = v_j^l` 是 Vandermonde 矩阵的转置
  set A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.transpose (Matrix.vandermonde v)
    with hA
  have hAdet : A.det ≠ 0 := by
    rw [hA, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hvinj
  -- 差满足齐次方程
  have hdiff : ∀ l : Fin (m + 1),
      ∑ j : Fin (m + 1), (c' j - c j) * (-(v j)) ^ (l : ℕ) = 0 := by
    intro l
    have h1 := hc' l
    have h2 := hc (l : ℕ) (Nat.lt_succ_iff.mp l.isLt)
    have h3 : ∑ j : Fin (m + 1), (c' j - c j) * (-(v j)) ^ (l : ℕ)
        = (∑ j : Fin (m + 1), c' j * (-(v j)) ^ (l : ℕ))
          - ∑ j : Fin (m + 1), c j * (-(v j)) ^ (l : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h3, h1, h2, sub_self]
  -- 把 `(-v)^l` 换回 `v^l`
  have hhom : ∀ l : Fin (m + 1),
      ∑ j : Fin (m + 1), (c' j - c j) * (v j) ^ (l : ℕ) = 0 := by
    intro l
    have h := hdiff l
    have key : ∑ j : Fin (m + 1), (c' j - c j) * (v j) ^ (l : ℕ)
        = ((-1) ^ (l : ℕ)) * ∑ j : Fin (m + 1), (c' j - c j) * (-(v j)) ^ (l : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h2 : (-(v j)) ^ (l : ℕ) = (-1) ^ (l : ℕ) * (v j) ^ (l : ℕ) := by
        rw [show -(v j) = (-1) * v j from by ring, mul_pow]
      have h3 : (-1 : ℝ) ^ (l : ℕ) * (-1 : ℝ) ^ (l : ℕ) = 1 := by
        rw [← mul_pow]; norm_num
      calc (c' j - c j) * (v j) ^ (l : ℕ)
          = (c' j - c j) * (v j) ^ (l : ℕ) * ((-1) ^ (l : ℕ) * (-1) ^ (l : ℕ)) := by
            rw [h3, mul_one]
        _ = (-1) ^ (l : ℕ) * ((c' j - c j) * ((-1) ^ (l : ℕ) * (v j) ^ (l : ℕ))) := by ring
        _ = (-1) ^ (l : ℕ) * ((c' j - c j) * (-(v j)) ^ (l : ℕ)) := by rw [h2]
    rw [key, h, mul_zero]
  -- 组装 `A *ᵥ (c' - c) = 0`
  have hz : A.mulVec (c' - c) = 0 := by
    funext l
    have h1 : A.mulVec (c' - c) l = ∑ j : Fin (m + 1), (c' j - c j) * (v j) ^ (l : ℕ) := by
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, hA, Matrix.transpose_apply,
        Matrix.vandermonde_apply, hv]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h1, hhom l, Pi.zero_apply]
  have hsub : c' - c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hAdet hz
  funext j
  have := congrFun hsub j
  simp only [Pi.sub_apply, Pi.zero_apply] at this
  linarith

/-! ## 2. 内部片 `W_0` 的存在性（`lemma:ch05-边界拉直覆盖` 条 (1)）

LaTeX 的条 (1) 含三件事：`W_0 ⊂⊂ U`、`W_1,…,W_N ⊂⊂ V`、`U̅ ⊆ ⋃_i W_i`。
其中 `W_0` 的构造只用「紧集含于开集」这一事实（与边界正则性无关）：

`K := U̅ \ ⋃_{i≥1} W_i` 紧、且与 `∂U` 不交（`{W_i}` 覆盖 `∂U`），故 `K ⊆ U`；
再由紧性取 `δ > 0` 使 `cthickening δ K ⊆ U`，令 `W_0 := thickening (δ/2) K` 即可。 -/

/-- **紧集与开集之间的开集**：`K` 紧、`K ⊆ U`、`U` 开 ⟹ 存在开集 `W`
使 `K ⊆ W`、`closure W ⊆ U`、`closure W` 紧。

取 `W = thickening (δ/2) K`，其中 `δ` 由 `cthickening δ K ⊆ U` 给出；
`closure W ⊆ cthickening (δ/2) K ⊆ cthickening δ K ⊆ U`，而 `cthickening (δ/2) K`
紧（`IsCompact.cthickening`），故 `closure W` 作为紧集的闭子集仍紧。 -/
theorem ext_exists_open_between_of_isCompact_subset_open [NeZero n]
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hUo : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen W ∧ K ⊆ W ∧ closure W ⊆ U ∧ IsCompact (closure W) := by
  obtain ⟨δ, hδ0, hδU⟩ := hK.exists_cthickening_subset_open hUo hKU
  refine ⟨Metric.thickening (δ / 2) K, Metric.isOpen_thickening, ?_, ?_, ?_⟩
  · exact Metric.self_subset_thickening (by linarith : (0 : ℝ) < δ / 2) K
  · refine (Metric.closure_thickening_subset_cthickening (δ / 2) K).trans ?_
    exact (Metric.cthickening_mono (by linarith) K).trans hδU
  · refine IsCompact.of_isClosed_subset (hK.cthickening (r := δ / 2)) isClosed_closure ?_
    exact Metric.closure_thickening_subset_cthickening (δ / 2) K

/-! ## 3. 定量求和的射流版（`theorem:ch05-扩张定理` (iii) 的求和步）

`extension_exists` 把扩张写成有限和 `ũ = ∑_{k<N} P_k`。要把各片的范数估计
`‖P_k‖_{W^{1,p}} ≤ C_k ‖u‖_{W^{1,p}(U)}` 汇成 `‖ũ‖ ≤ (∑_k C_k)‖u‖`，需要半范数对
**有限和**的次可加性。

`wkpENorm` 的定义用 `Classical.choose` 取出弱导数代表，故对它做和式的重写会卡在
「`motive is not type correct`」（证明项依赖被重写的函数，见 README 陷阱 79）。
本节改用**显式射流** `extJetENorm p k Ω G := ∑_{|is|≤k} ‖G is‖_{L^p(Ω)}`：
它不以证明项为参数，求和与重写都是自由的；`extJetENorm_eq_wkpENorm` 再把
`wkpENorm` 与**相干的**弱导数族 `G` 的射流半范数对齐（用弱导数的 a.e. 唯一性）。 -/

/-- 射流半范数：一族候选导数 `G` 在 `|is| ≤ k` 上的 `L^p(Ω)` 半范数之和。 -/
noncomputable def extJetENorm (p : ℝ≥0∞) (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ∑ is ∈ (listsUpTo k).attach, eLpNorm (G is.1) p (volume.restrict Ω)

/-- **射流半范数的有限次可加性**：若 `Gsum is = ∑_{i∈s} G i is`，则
`‖Gsum‖_射流 ≤ ∑_i ‖G i‖_射流`。

这是 `theorem:ch05-扩张定理` (iii) 中「有限个单位分解片求和」的定量形式
（审计 §4.21 的第 3 条依赖）：逐重指标用 `eLpNorm_sum_le`，再交换两个有限和。 -/
theorem extJetENorm_sum_le {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ι : Type*} (s : Finset ι)
    {G : ι → MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    {Gsum : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ∀ is : MultiIndex n, Gsum is = ∑ i ∈ s, G i is) :
    extJetENorm p k Ω Gsum ≤ ∑ i ∈ s, extJetENorm p k Ω (G i) := by
  classical
  have h1 : extJetENorm p k Ω Gsum
      = ∑ is ∈ (listsUpTo k).attach, eLpNorm (Gsum is.1) p (volume.restrict Ω) := rfl
  rw [h1]
  calc ∑ is ∈ (listsUpTo k).attach, eLpNorm (Gsum is.1) p (volume.restrict Ω)
      ≤ ∑ is ∈ (listsUpTo k).attach,
          ∑ i ∈ s, eLpNorm (G i is.1) p (volume.restrict Ω) := by
        refine Finset.sum_le_sum (fun is _ => ?_)
        rw [hG is.1]
        exact eLpNorm_sum_le hp
    _ = ∑ i ∈ s, ∑ is ∈ (listsUpTo k).attach,
          eLpNorm (G i is.1) p (volume.restrict Ω) := Finset.sum_comm
    _ = ∑ i ∈ s, extJetENorm p k Ω (G i) := rfl

/-- **射流半范数与 `wkpENorm` 一致**：若 `G` 是 `u` 的相干弱导数族
（每个 `|is| ≤ k` 都有 `HasWeakDerivMulti u is (G is)`），则 `G` 的射流半范数等于
`wkpENorm p k Ω u hu`。

由多指标弱导数的 a.e. 唯一性（`HasWeakDerivMulti.ae_eq`）与
`eLpNorm_congr_ae` 逐项得到。这一步把 `extJetENorm_sum_le` 搬回 `wkpENorm`。 -/
theorem extJetENorm_eq_wkpENorm {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ∀ is : MultiIndex n, is.length ≤ k → HasWeakDerivMulti u is (G is))
    (hu : MemWkpOn p k Ω u) :
    wkpENorm p k Ω u hu = extJetENorm p k Ω G := by
  classical
  rw [wkpENorm, extJetENorm]
  refine Finset.sum_congr rfl (fun is _ => ?_)
  have h1 : HasWeakDerivMulti u is.1
      (Classical.choose (hu is.1 (mem_listsUpTo.mp is.2))) :=
    (Classical.choose_spec (hu is.1 (mem_listsUpTo.mp is.2))).1
  have h2 : HasWeakDerivMulti u is.1 (G is.1) := hG is.1 (mem_listsUpTo.mp is.2)
  have heq : Classical.choose (hu is.1 (mem_listsUpTo.mp is.2)) =ᵐ[volume.restrict Ω]
      G is.1 := ae_restrict_of_ae (h1.ae_eq h2)
  exact eLpNorm_congr_ae heq

end LeanProject.PDE
