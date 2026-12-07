import MathNote.PDE.Ch05.S06b2_OneDimSup
import MathNote.PDE.Ch05.S08j_BallHardy
import MathNote.PDE.Ch05.S06e_Final
import MathNote.PDE.Ch05.S06b_Remaining
import MathNote.PDE.Ch05.S04f_W1infty
import MathNote.PDE.Inequalities.HardyGeneralP

/-!
# 第 5 章 §8 Hardy 不等式与 §6 的两处收尾

对应 LaTeX：contents/Chapter-05/section-08.tex 与 contents/Chapter-05/section-06.tex。

## 环境清单

| 环境 | Lean | 备注 |
|---|---|---|
| `theorem:ch05-Hardy` | `theorem_ch05_Hardy`（`S08p_HardyGen.lean`） | 散度定理路线的准备在本文件；完整证明见 `S08l`–`S08p` |
| `theorem:ch05-W1p有界估计` 的 `p = ∞` 分支 | `s08k_w1infty_global_lipschitz` | 整体 Lipschitz 代表元（`NOTES_ISSUES` 第 12 条）；扩张定理 `p = ∞` 版在 `S04aa_PInfExt.lean` |
| `corollary:Sobolev嵌入Lqq大于n` 的 `n = 1` 分支 | `s08k_one_dim_sup_le`（`S06b2_OneDimSup.lean`） | 一维 `L^∞` 端点 `‖u‖_∞ ≤ ‖u'‖_{L¹}`，最终组装在 `S06b2` |

逐环境对照见 `Ch05/ENV_AUDIT.md` §6 #5、#12 与 §8 #7。
-/

open MeasureTheory Filter Metric
open scoped ENNReal Topology NNReal

namespace LeanProject.PDE

noncomputable section

variable {n : ℕ}

/-! ## 一、W^{1,∞} 的整体 Lipschitz 代表元（NOTES_ISSUES 第 12 条） -/

/-- **局部 Lipschitz 常数在 W 增大时的单调性**（W₁ ⊆ W₂，右端各 L^∞ 范数有限）。 -/
theorem s08k_sum_eLpNorm_mono {ι : Type*} [Fintype ι]
    {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {W₁ W₂ : Set (EuclideanSpace ℝ (Fin n))} (hsub : W₁ ⊆ W₂)
    (hfin : ∀ i, eLpNorm (g i) ⊤ (volume.restrict W₂) ≠ ⊤) :
    (∑ i, (eLpNorm (g i) ⊤ (volume.restrict W₁)).toReal)
      ≤ (∑ i, (eLpNorm (g i) ⊤ (volume.restrict W₂)).toReal) := by
  classical
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact ENNReal.toReal_mono (hfin i)
    (eLpNorm_mono_measure (f := g i) (Measure.restrict_mono hsub le_rfl))

/-- **∑ᵢ‖gᵢ‖_{L^∞} 形式的局部常数在 W 增大时的单调性**（ℝ≥0 层）。 -/
theorem s08k_sum_le_of_subset {ι : Type*} [Fintype ι]
    {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {W₁ W₂ : Set (EuclideanSpace ℝ (Fin n))} (hsub : W₁ ⊆ W₂)
    (hfin : ∀ i, eLpNorm (g i) ⊤ (volume.restrict W₂) ≠ ⊤) :
    (∑ i, ⟨(eLpNorm (g i) ⊤ (volume.restrict W₁)).toReal, ENNReal.toReal_nonneg⟩ : ℝ≥0)
      ≤ (∑ i, ⟨(eLpNorm (g i) ⊤ (volume.restrict W₂)).toReal, ENNReal.toReal_nonneg⟩ : ℝ≥0) := by
  classical
  refine Finset.sum_le_sum (fun i _ => ?_)
  show (eLpNorm (g i) ⊤ (volume.restrict W₁)).toReal
    ≤ (eLpNorm (g i) ⊤ (volume.restrict W₂)).toReal
  exact ENNReal.toReal_mono (hfin i)
    (eLpNorm_mono_measure (f := g i) (Measure.restrict_mono hsub le_rfl))

/-- **W^{1,∞}(ℝⁿ) 的整体 Lipschitz 代表元**（NOTES_ISSUES 第 12 条的修正）。

设 u ∈ W^{1,∞}(ℝⁿ)（局部层载体 extMemWkpOnLoc ⊤ 1 univ）。则存在 u 的代表元 
与一阶弱导数族 g = (D_ᵢu)，使

*  =ᵐ u 于 ℝⁿ，gᵢ ∈ L^∞(ℝⁿ)；
*  在**整个** ℝⁿ 上 Lipschitz，Lipschitz 常数 = ∑ᵢ‖D_ᵢu‖_{L^∞(ℝⁿ)}。

于是笔记 C^{0,1}(ℝⁿ) 中的半范数
[v]_{C^{0,1}} = sup_{x≠y}|v(x)-v(y)|/|x-y| ≤ ∑ᵢ‖D_ᵢu‖_{L^∞}。 -/
theorem s08k_w1infty_global_lipschitz [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ 1 Set.univ u) :
    ∃ (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      v =ᵐ[volume] u ∧
      (∀ i, extHasWeakDerivOn u (g i) Set.univ i) ∧
      (∀ i, MemLp (g i) ⊤ volume) ∧
      LipschitzWith (∑ i, ⟨(eLpNorm (g i) ⊤ volume).toReal, ENNReal.toReal_nonneg⟩) v := by
  classical
  obtain ⟨g, v, hw, hmem, -, hvae, hLip⟩ :=
    W1infty_local_part_two (n := n) isOpen_univ hu
  have hvae' : v =ᵐ[volume] u := by rwa [Measure.restrict_univ] at hvae
  have hmem' : ∀ i, MemLp (g i) ⊤ volume := by
    intro i
    have h := hmem i
    rwa [Measure.restrict_univ] at h
  have hfin : ∀ i, eLpNorm (g i) ⊤ volume ≠ ⊤ := fun i => (hmem' i).eLpNorm_lt_top.ne
  refine ⟨g, v, hvae', hw, hmem', ?_⟩
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  set s : ℝ := ‖x‖ + ‖y‖ + 2 with hs
  have hxle : ‖x‖ ≤ s - 1 := by
    have h : (0 : ℝ) ≤ ‖y‖ := norm_nonneg y
    simp only [hs]; linarith
  have hyle : ‖y‖ ≤ s - 1 := by
    have h : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
    simp only [hs]; linarith
  have hs1 : (0 : ℝ) < s - 1 := by
    have h1 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
    have h2 : (0 : ℝ) ≤ ‖y‖ := norm_nonneg y
    simp only [hs]; linarith
  have hspos : (0 : ℝ) < s := by linarith
  set W : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s with hW
  have hWopen : IsOpen W := Metric.isOpen_ball
  have hWconv : Convex ℝ W := convex_ball 0 s
  have hWcomp : IsCompact (closure W) := by
    rw [closure_ball _ hspos.ne']
    exact isCompact_closedBall _ _
  have hballsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (s - 1) ⊆ W := by
    rw [hW]
    exact Metric.closedBall_subset_ball (by linarith)
  have hL := hLip 0 (s - 1) W hs1 hWopen hWconv hWcomp (Set.subset_univ _) hballsub
  have hxmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (s - 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hxle
  have hymem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (s - 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hyle
  have hdist := hL.dist_le_mul x hxmem y hymem
  have hfin' : ∀ i, eLpNorm (g i) ⊤ (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) ≠ ⊤ := by
    intro i
    rw [Measure.restrict_univ]
    exact hfin i
  have hKWle := s08k_sum_le_of_subset (g := g) (W₁ := W) (W₂ := Set.univ)
    (Set.subset_univ W) hfin' 
  have hcoe := NNReal.coe_le_coe.mpr hKWle
  rw [Measure.restrict_univ] at hcoe
  calc dist (v x) (v y)
      ≤ ((∑ i, ⟨(eLpNorm (g i) ⊤ (volume.restrict W)).toReal,
          ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ) * dist x y := hdist
    _ ≤ ((∑ i, ⟨(eLpNorm (g i) ⊤ volume).toReal,
          ENNReal.toReal_nonneg⟩ : ℝ≥0) : ℝ) * dist x y :=
        mul_le_mul_of_nonneg_right hcoe (dist_nonneg)


end

/-! ## Hardy 的路线选择（与 `S08j_BallHardy.lean` 末尾旧结论的差异）

**Hardy 不需要「一般 C¹ 映射的 Hausdorff 面积公式」这个白名单输入。**
`S08j` 末尾曾认为 Hardy 必须补「球上的散度定理 + 可计算的边界项」，后者要面积公式。
实际做法是把笔记第 141–182 行的两次 Green 恒等式合成一次：对
`Z(x) = (1/r² − 1/|x|²)·u(x)²·x` 用一次散度定理，直接计算得
`div Z = n u²/r² − (n−2)u²/|x|² + 2(1/r² − 1/|x|²) u (x·Du)`，
而 `Z` 在 `|x| = r` 上恒为零，故笔记第 185–187 行那个不含边界项的恒等式正是 `∫_B div Z = 0`。

Lean 侧不需要球面测度：取光滑径向截断 `ψ_δ(x) = φ(|x|²/δ²)`，对 `ψ_δ Z` 用库内的全空间
散度定理（`hardyP_integral_fderiv_single_eq_zero_one`），再令 `δ → 0`：
`∫ ψ_δ div Z → ∫ div Z` 由控制收敛，`|∫ ∇ψ_δ·Z| = O(δ^{n−2}) → 0` 只用球的体积公式
`volume_ball_eq_mul_volume_unit`。内边界项 `~ ε^{n−2} u(0)²` 被换成同阶的径向截断项，
与 `NOTES_ISSUES` 第 29 条的环域论证等价。

这条路线由 `S08l_HardyDone`–`S08p_HardyGen` 实现完毕，主声明为 `theorem_ch05_Hardy`；
状态见 `Ch05/ENV_AUDIT.md` §8 #7。 -/

end LeanProject.PDE
