import MathNote.PDE.Ch05.S04e_ExtTheorem
import MathNote.PDE.DifferenceQuotient.TangentialEstimate

/-!
# 第 5 章 §4 差商与弱导数（笔记 L399–748, L749–916）

对应 LaTeX：`contents/Chapter-05/section-04.tex`

* `theorem:ch05-差商弱导数`（L399–748）
* `proposition:ch05-平直边界附近的切向差商估计`（L749–916）

本文件补上：

1. **(i) 的定量估计**：`u ∈ W^{1,p}(U)`、`g` 是 `u` 沿 `eᵢ` 的弱导数、
   线段 `{x + t h eᵢ}` 落在 `U` 内 ⟹
   `‖D_i^h u‖_{L^p(V)} ≤ ‖g‖_{L^p(U)}`。
   笔记的 `‖D^h u‖_{L^p(V)} ≤ n‖Du‖_{L^p(U)}` 是它对 `i` 求和 + 离散 Hölder 的形式。
2. **`proposition:ch05-平直边界附近的切向差商估计` 的笔记原陈述**：把已有定理
   `TangentialDQ.tangential_diffQuot_estimate` 的弱导数 `g` 换成由
   `u ∈ W^{1,p}(U)` 直接给出的那一个。

## 参考

定量估计的证明与 `DifferenceQuotient/TangentialEstimate.lean` 的
`tangential_diffQuot_estimate` 完全同构（光滑逼近 + 光滑情形的微积分基本定理 +
`L^p` 极限），只是把「平直边界附近的球」换成满足线段条件的任意 `V ⊆ U`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

open TangentialDQ

variable {n : ℕ}

/-! ## 1. 差商的 `L^p` 定量估计（`theorem:ch05-差商弱导数` (i)） -/

/-- **差商的 `L^p` 估计**（笔记 L403–406 的证明，对单个方向）：

设 `U` 开、`u ∈ W^{1,p}(U)`、`g` 是 `u` 沿 `eᵢ` 的弱导数，`V` 开、`V ⊆ U`，
且线段 `{x + t h eᵢ | t ∈ [0,1]}` 对每个 `x ∈ V` 落在 `U` 内。
则 `‖D_i^h u‖_{L^p(V)} ≤ ‖g‖_{L^p(U)}`。

证明按笔记 Step 1–2：
Step 1（光滑情形）用微积分基本定理 `u(x+heᵢ) - u(x) = ∫_0^1 h u_{xᵢ}(x+theᵢ) dt`，
对 `t` 用 Hölder（或 `p = 1` 时的积分绝对值不等式）并 Fubini；
Step 2 用 `exists_contDiffOn_approx_memWkp` 取光滑逼近，令 `m → ∞`。 -/
theorem diffQuot_eLpNorm_le_of_memWkpOn
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hVo : IsOpen V) (hVU : V ⊆ U)
    {i : Fin n} {h : ℝ} (hh : h ≠ 0)
    (hseg : ∀ x ∈ V, ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • shiftVec i h ∈ U)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 U u)
    (hg : HasWeakDeriv u g i) (hgm : MemLp g p (volume.restrict U)) :
    eLpNorm (diffQuot i h u) p (volume.restrict V) ≤ eLpNorm g p (volume.restrict U) := by
  classical
  have hVm : MeasurableSet V := hVo.measurableSet
  have hUm : MeasurableSet U := hUo.measurableSet
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hsubh : ∀ x ∈ V, x + shiftVec i h ∈ U := fun x hx => by
    simpa using hseg x hx 1 ⟨zero_le_one, le_refl 1⟩
  -- `u ∈ L^p(U)`
  have hu_mem : MemLp u p (volume.restrict U) := by
    obtain ⟨g₀, hg₀, hg₀m⟩ := hu [] (by simp)
    rwa [show g₀ = u from hg₀] at hg₀m
  -- 光滑逼近
  obtain ⟨uₘ, huₘ_smooth, huₘ_mem, huₘ_conv⟩ :=
    exists_contDiffOn_approx_memWkp hp1 hptop hUo hu
  obtain ⟨g₀, hg₀, hconv₀⟩ := huₘ_conv [] (by simp)
  obtain ⟨g₁, hg₁, hconv₁⟩ := huₘ_conv [i] (by simp)
  have hg₀u : g₀ = u := hg₀
  have hg₁w : HasWeakDeriv u g₁ i := by
    obtain ⟨w, hw, hwg⟩ := hg₁
    rwa [show w = u from hw] at hwg
  have hg₁eq : g₁ =ᵐ[volume] g := HasWeakDeriv.ae_eq hg₁w hg
  have hconv₀' : Tendsto
      (fun m => eLpNorm (fun x => uₘ m x - u x) p (volume.restrict U)) atTop (𝓝 0) := by
    simpa only [iterDeriv_nil, hg₀u] using hconv₀
  have hconv₁' : Tendsto
      (fun m => eLpNorm (fun x => iterDeriv (uₘ m) [i] x - g x) p
        (volume.restrict U)) atTop (𝓝 0) := by
    refine hconv₁.congr' (Filter.Eventually.of_forall fun m => ?_)
    exact eLpNorm_congr_ae (by
      filter_upwards [ae_restrict_of_ae hg₁eq] with x hx
      rw [hx])
  -- 每个 `m` 的光滑估计
  have hineq : ∀ m, eLpNorm (diffQuot i h (uₘ m)) p (volume.restrict V)
      ≤ eLpNorm (iterDeriv (uₘ m) [i]) p (volume.restrict U) := by
    intro m
    have hsm := smooth_tangential_diffQuot_le hUo hVo (huₘ_smooth m) hh hp1 hptop hseg
    have hA : AEStronglyMeasurable (diffQuot i h (uₘ m)) (volume.restrict V) :=
      aestronglyMeasurable_diffQuot hVm hVU hsubh
        (by simpa using (huₘ_mem m [] (by simp)).aestronglyMeasurable)
    have hB : AEStronglyMeasurable (iterDeriv (uₘ m) [i]) (volume.restrict U) :=
      (huₘ_mem m [i] (by simp)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hA,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hB]
    exact ENNReal.rpow_le_rpow hsm (by positivity)
  -- 右端收敛
  have hR_tendsto : Tendsto
      (fun m => eLpNorm (iterDeriv (uₘ m) [i]) p (volume.restrict U))
      atTop (𝓝 (eLpNorm g p (volume.restrict U))) :=
    tendsto_eLpNorm_of_tendsto_eLpNorm_sub hp1 hptop
      (fun m => (huₘ_mem m [i] (by simp)).eLpNorm_ne_top)
      hgm.eLpNorm_ne_top
      (fun m => ((huₘ_mem m [i] (by simp)).sub hgm).eLpNorm_ne_top)
      hconv₁'
  -- 左端收敛
  have hC : (2 * ‖(1 / h : ℝ)‖ₑ) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (by simp)
  have hDmem : ∀ m, MemLp (fun x => uₘ m x - u x) p (volume.restrict U) :=
    fun m => ((by simpa using (huₘ_mem m [] (by simp))) : MemLp (uₘ m) p
      (volume.restrict U)).sub hu_mem
  have hL_tendsto : Tendsto
      (fun m => eLpNorm (diffQuot i h (uₘ m)) p (volume.restrict V))
      atTop (𝓝 (eLpNorm (diffQuot i h u) p (volume.restrict V))) := by
    have heqsub : ∀ m, (fun x => diffQuot i h (uₘ m) x - diffQuot i h u x)
        = diffQuot i h (fun x => uₘ m x - u x) := by
      intro m
      funext x
      rw [diffQuot_sub]
    refine tendsto_eLpNorm_of_tendsto_eLpNorm_sub hp1 hptop ?_ ?_ ?_ ?_
    · intro m
      have hb := eLpNorm_diffQuot_le hVm hUm hVU hsubh hp1 hp0 hptop
        (by simpa using (huₘ_mem m [] (by simp)).aestronglyMeasurable)
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (huₘ_mem m [] (by simp)).eLpNorm_ne_top) hb
    · have hb := eLpNorm_diffQuot_le hVm hUm hVU hsubh hp1 hp0 hptop
        hu_mem.aestronglyMeasurable
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hu_mem.eLpNorm_ne_top) hb
    · intro m
      rw [heqsub m]
      have hb := eLpNorm_diffQuot_le hVm hUm hVU hsubh hp1 hp0 hptop
        (hDmem m).aestronglyMeasurable
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (hDmem m).eLpNorm_ne_top) hb
    · have hsmall : Tendsto
          (fun m => (2 * ‖(1 / h : ℝ)‖ₑ) * eLpNorm (fun x => uₘ m x - u x) p
            (volume.restrict U)) atTop (𝓝 0) := by
        have h0 := ENNReal.Tendsto.mul_const hconv₀' (Or.inr hC)
        rw [zero_mul] at h0
        exact h0.congr' (Filter.Eventually.of_forall fun m => mul_comm _ _)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
        (fun m => zero_le) (fun m => ?_)
      rw [show (fun x => diffQuot i h (uₘ m) x - diffQuot i h u x)
          = diffQuot i h (fun x => uₘ m x - u x) from heqsub m]
      exact eLpNorm_diffQuot_le hVm hUm hVU hsubh hp1 hp0 hptop
        (hDmem m).aestronglyMeasurable
  exact le_of_tendsto_of_tendsto hL_tendsto hR_tendsto (Filter.Eventually.of_forall hineq)

/-! ## 2. `proposition:ch05-平直边界附近的切向差商估计`（笔记 L749–916）

笔记的陈述：`U = B^0(0,R) ∩ {x_n>0}`、`V = B^0(0,r) ∩ {x_n>0}`，
`u ∈ W^{1,p}(U)`，`i` 为切向，`0 < |h| < R - r`，则
`∫_V |D_i^h u|^p ≤ ∫_U |u_{x_i}|^p`。

`TangentialDQ.tangential_diffQuot_estimate` 已按笔记真证（见
`DifferenceQuotient/TangentialEstimate.lean`）；本定理把它的弱导数 `g`
换成由 `u ∈ W^{1,p}(U)` 直接取出的那一个，使陈述与笔记一致。 -/

/-- **平直边界附近的切向差商估计**（笔记原陈述的 `L^p` 积分形式）。 -/
theorem tangential_diffQuot_estimate_note {tn : Fin n} {R r : ℝ}
    (hr : 0 < r) (hrR : r < R)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} (hi : i ≠ tn)
    (hu : MemWkpOn p 1 (TangentialDQ.upperBall tn R) u)
    {h : ℝ} (hh : h ≠ 0) (hR : |h| < R - r) :
    ∃ g, HasWeakDeriv u g i ∧ MemLp g p (volume.restrict (TangentialDQ.upperBall tn R)) ∧
      ∫⁻ x in TangentialDQ.upperBall tn r, ‖diffQuot i h u x‖ₑ ^ p.toReal
        ≤ ∫⁻ x in TangentialDQ.upperBall tn R, ‖g x‖ₑ ^ p.toReal := by
  obtain ⟨g, hg, hgm⟩ := hu [i] (by simp)
  obtain ⟨h', hh', hwg⟩ := hg
  subst hh'
  exact ⟨g, hwg, hgm,
    TangentialDQ.tangential_diffQuot_estimate hr hrR hp1 hptop hi hu hwg hgm hh hR⟩

end LeanProject.PDE
