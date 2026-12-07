import MathNote.PDE.Ch05.S06b_SobolevEmbedding
import MathNote.PDE.WeakDeriv.OneDimHolder
import MathNote.PDE.Tools.NormalACL

/-!
# 第 5 章 §6 收尾：`corollary:Sobolev嵌入Lqq大于n` 的 `n = 1` 分支

对应 LaTeX：`contents/Chapter-05/section-06.tex` 第 166–183 行
（`corollary:Sobolev嵌入Lqq大于n`）与第 209–337 行的证明。

`n ≥ 2` 的主嵌入已在 `S06b_SobolevEmbedding.lean` 中完成
（`s06_sobolev_embedding_ln`，含 `n ≤ q < ∞` 的截断 + Fatou 论证，
即 `NOTES_ISSUES` 第 11 条的修正）。本文件只补 `n = 1` 的分支：

* `W^{1,1}(ℝ) ⊆ L^∞(ℝ)`，且 `‖u‖_{L^∞} ≤ ‖u‖_{W^{1,1}}`；
* 由此对 `1 ≤ q < ∞` 插值得 `W^{1,1}(ℝ) ⊆ L^q(ℝ)`。

`n = 1` 的证明路线（笔记第 210–247 行）：沿直线的微积分基本定理给出
`|ũ(x)| ≤ ‖ũ'‖_{L¹}`；在 Lean 中先用磨光把该估计化到紧支撑情形
（`s06_one_dim_linfty_norm_of_compactSupport`），再用截断 `ζ_R·u` 与
`R → ∞` 过渡到一般 `u`。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、紧支撑情形：`|f x| ≤ ‖f'‖_{L¹}` 的 `eLpNorm` 形式 -/

/-- **一维端点（量化版）**：设 `f ∈ W^{1,1}(ℝ)` 有紧支撑、`g` 是其沿唯一方向的弱导数。
则 `‖f‖_{L^∞} ≤ ‖g‖_{L¹}`，即 `eLpNorm f ⊤ volume ≤ eLpNorm g 1 volume`。

证明（笔记第 224–237 行）：取磨光列 `f_k = f^{ε_k}`（`ε_k = 1/(k+1) → 0`）。
`f_k` 光滑紧支撑，由沿整条直线的微积分基本定理
（`si_one_dim_abs_le_lintegral`）与 `D f_k = (Df)^{ε_k}`（`approx_iterDeriv_mollify`）得
`|f_k x| ≤ ‖(Df)^{ε_k}‖_{L¹} ≤ ‖Df‖_{L¹}`（`lpTools_eLpNorm_mollify_le`，对 `x`、`k` 一致）；
再由 `f_k → f` a.e.（`mollify_ae_tendsto`）与 `le_of_tendsto` 把逐点界搬到 `f` 上，
最后取本质上确界。 -/
theorem s06_one_dim_linfty_norm_of_compactSupport {f g : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : HasWeakDeriv f g (0 : Fin 1)) (hgm : MemLp g (ENNReal.ofReal 1) volume)
    (hc : HasCompactSupport f) :
    eLpNorm f ⊤ volume ≤ eLpNorm g (ENNReal.ofReal 1) volume := by
  classical
  have hLI : LocallyIntegrable f volume := hg.1
  have hgspec : HasWeakDerivMulti f [(0 : Fin 1)] g := hasWeakDerivMulti_singleton hg
  set eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with heps
  have hepspos : ∀ k, 0 < eps k := by
    intro k; simp only [heps]; positivity
  have heps0 : Filter.Tendsto eps Filter.atTop (𝓝 0) := by
    simp only [heps]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  set A : ℝ≥0∞ := eLpNorm g (ENNReal.ofReal 1) volume with hA
  have hAtop : A ≠ ⊤ := hgm.eLpNorm_lt_top.ne
  have hpoint : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)),
      |mollify (n := 1) (eps k) (hepspos k) f x| ≤ A.toReal := by
    intro k x
    have hvcd : ContDiff ℝ 1 (mollify (n := 1) (eps k) (hepspos k) f) :=
      (mollify_contDiff hLI (eps k) (hepspos k)).of_le (by simp)
    have hcs : HasCompactSupport (mollify (n := 1) (eps k) (hepspos k) f) :=
      mollify_hasCompactSupport (n := 1) hc (eps k) (hepspos k)
    have h1 := si_one_dim_abs_le_lintegral hvcd hcs x
    have hder : iterDeriv (mollify (n := 1) (eps k) (hepspos k) f) [(0 : Fin 1)]
        = mollify (n := 1) (eps k) (hepspos k) g :=
      approx_iterDeriv_mollify [(0 : Fin 1)] hgspec (eps k) (hepspos k)
    have hpt : ∀ z, (fderiv ℝ (mollify (n := 1) (eps k) (hepspos k) f) z)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = mollify (n := 1) (eps k) (hepspos k) g z := by
      intro z
      have hzz := congrFun hder z
      simpa [iterDeriv_cons, iterDeriv_nil] using hzz
    have hideq : (∫⁻ z, ENNReal.ofReal ‖(fderiv ℝ (mollify (n := 1) (eps k) (hepspos k) f) z)
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖)
        = ∫⁻ z, ENNReal.ofReal ‖mollify (n := 1) (eps k) (hepspos k) g z‖ :=
      lintegral_congr (fun z => by rw [hpt z])
    have h2 : ENNReal.ofReal |mollify (n := 1) (eps k) (hepspos k) f x|
        ≤ ∫⁻ z, ENNReal.ofReal ‖mollify (n := 1) (eps k) (hepspos k) g z‖ := by
      rw [← hideq]
      exact h1
    have hmollmeas : AEStronglyMeasurable (mollify (n := 1) (eps k) (hepspos k) g) volume :=
      (mollify_contDiff hg.2.1 (eps k) (hepspos k)).continuous.aestronglyMeasurable
    have heq : (∫⁻ z, ENNReal.ofReal ‖mollify (n := 1) (eps k) (hepspos k) g z‖)
        = eLpNorm (mollify (n := 1) (eps k) (hepspos k) g) (ENNReal.ofReal 1) volume := by
      rw [show (ENNReal.ofReal (1 : ℝ)) = 1 by simp,
        eLpNorm_one_eq_lintegral_eNorm hmollmeas]
      refine lintegral_congr (fun z => ?_)
      simp [Real.eNorm_eq_ofReal_abs]
    have hle : eLpNorm (mollify (n := 1) (eps k) (hepspos k) g) (ENNReal.ofReal 1) volume ≤ A :=
      lpTools_eLpNorm_mollify_le (eps k) (hepspos k) (by simp) (by simp) hgm
    have h3 : ENNReal.ofReal |mollify (n := 1) (eps k) (hepspos k) f x| ≤ A := by
      rw [heq] at h2
      exact le_trans h2 hle
    exact (ENNReal.ofReal_le_iff_le_toReal hAtop).mp h3
  have haebdd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ‖f x‖ₑ ≤ A := by
    filter_upwards [mollify_ae_tendsto (n := 1) hLI hepspos heps0] with x hx
    have hxn : Filter.Tendsto (fun k => ‖mollify (n := 1) (eps k) (hepspos k) f x‖)
        Filter.atTop (𝓝 ‖f x‖) := hx.norm
    have hle : ‖f x‖ ≤ A.toReal :=
      le_of_tendsto hxn (Filter.Eventually.of_forall (fun k => hpoint k x))
    rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_iff_le_toReal hAtop).mpr hle
  calc eLpNorm f ⊤ volume = eLpNormEssSup f volume :=
        eLpNorm_exponent_top hg.1.aestronglyMeasurable
    _ ≤ A := eLpNormEssSup_le_of_ae_eNorm_bound haebdd

end LeanProject.PDE
