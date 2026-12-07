import MathNote.PDE.Ch05.S06b2_OneDimSup
import MathNote.PDE.Ch05.S04y_PatchK
import MathNote.PDE.Ch05.S05h_KderTrace
import MathNote.PDE.Ch05.S06b_Remaining
import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# 第 5 章 §5.4–§5.6 收尾补块

对应 LaTeX：`contents/Chapter-05/section-04.tex`（`lemma:ch05-边界拉直覆盖` 的
`|det DΦ_i| = 1`，L2159）与 `section-06.tex`（`corollary:Sobolev嵌入Lqq大于n` 的
`n = 1` 分支，L209–247；`theorem:ch05-W1p有界估计` 的 `p = ∞` 分支，L646–680）。

本文件集中补四小块：

1. **§5.4 的 `|det DΦ_i| = 1`**：剪切 `Φ₀ = extGraphFlatten f` 的 `det DΦ₀ = 1` 已在
   `Extension/GraphFlatten.lean`（`ext_det_fderiv_extGraphFlatten`）；缺的是等距因子
   `Q : E ≃ₗᵢ[ℝ] E` 的 `|det Q| = 1`（`LinearIsometry.normDet_eq_one` +
   `LinearMap.normDet_eq_abs_det`），以及复合 `Φ = Φ₀ ∘ Q − c` 与逆 `Ψ = Q⁻¹ ∘ Ψ₀(·+c)`
   的行列式（L2378–2409）。
2. **§5.6 的 `n = 1` 的 `L^q` 插值**（L242–247）：由 `‖u‖_{L^∞} ≤ ‖u'‖_{L¹}`
   （`s08k_one_dim_sup_le`）与 `L^q` 插值
   `‖u‖_{L^q} ≤ ‖u‖_{L¹}^{1/q}‖u‖_{L^∞}^{1-1/q}`
   得到 `corollary:Sobolev嵌入Lqq大于n` 的 `n = 1` 分支。
3. **§5.6 的 `p = ∞` 扩张**（`theorem:ch05-W1p有界估计` 的 L646–680 分支）。
4. **§5.5 (iii)⊇ 的拼接**（`ker T_k ⊆ W^{k,p}_0(U)`，`section-05.tex` Step 5 与 Step 8）。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、§5.4 `|det DΦ_i| = 1` 的等距因子 -/

/-- **线性等距的行列式绝对值为 `1`**（笔记 `lemma:ch05-边界拉直覆盖` L2159 与
`eq:ch05-统一-detPsi`，L2402–2409 中 `|det Q| = |det Qᵀ| = 1` 的 Lean 形式）。

`LinearMap.normDet` 是行列式的绝对值（`LinearMap.normDet_eq_abs_det`），而线性等距的
`normDet` 为 `1`（`LinearIsometry.normDet_eq_one`）。 -/
theorem ext_abs_det_linearIsometryEquiv [NeZero n]
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    |LinearMap.det (Q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| = 1 := by
  rw [← LinearMap.normDet_eq_abs_det]
  exact LinearIsometry.normDet_eq_one Q.toLinearIsometry

/-- **剪切映射 `extGraphFlatten f` 可微**（`f` 可微时）。 -/
theorem ext_differentiable_extGraphFlatten [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (extGraphFlatten (n := n) f) := by
  have h : extGraphFlatten (n := n) f
      = fun y => y - f y • extNormalVec (n := n) := rfl
  rw [h]
  exact differentiable_id.sub (hf.smul_const (extNormalVec (n := n)))

/-- **`Φ = Φ₀ ∘ Q − c` 的 Jacobi 行列式绝对值为 `1`**（L2159 的
`|det DΦ_i(x)| = 1`，其中 `Φ₀ = extGraphFlatten f` 是剪切、`Q` 是等距、`c` 是平移）。

证明（L2378–2406）：`DΦ = DΦ₀(Qx) ∘ Q`，故
`|det DΦ| = |det DΦ₀| · |det Q| = 1 · 1 = 1`；剪切因子由
`ext_det_fderiv_extGraphFlatten`（幺幂下三角）给出，等距因子由
`ext_abs_det_linearIsometryEquiv` 给出，平移不影响导数。 -/
theorem ext_abs_det_fderiv_flattenChart [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfinv : ExtTangentialInvariant f)
    (hf : Differentiable ℝ f)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (c x : EuclideanSpace ℝ (Fin n)) :
    |LinearMap.det (fderiv ℝ (fun y => extGraphFlatten (n := n) f (Q y) - c) x).toLinearMap|
      = 1 := by
  -- 导数 = `DΦ₀(Qx) ∘ Q`，平移消失
  have hderiv : fderiv ℝ (fun y => extGraphFlatten (n := n) f (Q y) - c) x
      = (fderiv ℝ (extGraphFlatten (n := n) f) (Q x)).comp
          (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    have hQ : HasFDerivAt (⇑Q)
        (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x :=
      ContinuousLinearMap.hasFDerivAt
        (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    have hF : HasFDerivAt (extGraphFlatten (n := n) f)
        (fderiv ℝ (extGraphFlatten (n := n) f) (Q x)) (Q x) :=
      ((ext_differentiable_extGraphFlatten hf) (Q x)).hasFDerivAt
    have hcomp : HasFDerivAt ((extGraphFlatten (n := n) f) ∘ ⇑Q)
        ((fderiv ℝ (extGraphFlatten (n := n) f) (Q x)).comp
          (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) x :=
      hF.comp x hQ
    have hsub := hcomp.sub_const c
    simpa [Function.comp] using hsub.fderiv
  rw [hderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, abs_mul,
    ext_det_fderiv_extGraphFlatten hfinv hf (Q x), abs_one, one_mul]
  exact ext_abs_det_linearIsometryEquiv Q

/-- **逆拉直卡 `Ψ = Q⁻¹ ∘ Ψ₀(· + c)` 的 Jacobi 行列式绝对值为 `1`**（L2159 的
`|det DΦ_i^{-1}(y)| = 1`，即 `eq:ch05-统一-detPsi`）。

`DΨ = Q⁻¹ ∘ DΨ₀(y+c)`，故 `|det DΨ| = |det Q⁻¹| · |det DΨ₀| = 1 · 1`；
逆剪切因子由 `ext_det_fderiv_extGraphUnflatten` 给出。 -/
theorem ext_abs_det_fderiv_flattenChart_symm [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfinv : ExtTangentialInvariant f)
    (hf : Differentiable ℝ f)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (c y : EuclideanSpace ℝ (Fin n)) :
    |LinearMap.det (fderiv ℝ (fun z => Q.symm (extGraphUnflatten (n := n) f (z + c))) y).toLinearMap|
      = 1 := by
  have hunf : Differentiable ℝ (extGraphUnflatten (n := n) f) := by
    have h1 : extGraphUnflatten (n := n) f
        = fun z => z + f z • extNormalVec (n := n) := rfl
    rw [h1]
    exact differentiable_id.add (hf.smul_const (extNormalVec (n := n)))
  -- 导数 = `Q⁻¹ ∘ DΨ₀(y+c)`
  have hderiv : fderiv ℝ (fun z => Q.symm (extGraphUnflatten (n := n) f (z + c))) y
      = (Q.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
          ((fderiv ℝ (extGraphUnflatten (n := n) f) (y + c)).comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) := by
    have hshift : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z + c)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y := by
      simpa using (hasFDerivAt_id (x := y)).add_const c
    have hF : HasFDerivAt (extGraphUnflatten (n := n) f)
        (fderiv ℝ (extGraphUnflatten (n := n) f) (y + c)) (y + c) :=
      (hunf (y + c)).hasFDerivAt
    have hcomp1 : HasFDerivAt
        ((extGraphUnflatten (n := n) f) ∘ fun z => z + c)
        ((fderiv ℝ (extGraphUnflatten (n := n) f) (y + c)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
      hF.comp y hshift
    have hQ : HasFDerivAt (⇑Q.symm)
        (Q.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (extGraphUnflatten (n := n) f (y + c)) :=
      ContinuousLinearMap.hasFDerivAt
        (Q.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    have hcomp2 : HasFDerivAt
        ((⇑Q.symm) ∘ ((extGraphUnflatten (n := n) f) ∘ fun z => z + c))
        ((Q.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
          ((fderiv ℝ (extGraphUnflatten (n := n) f) (y + c)).comp
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) y :=
      hQ.comp y hcomp1
    have h := hcomp2.fderiv
    rw [show ((⇑Q.symm) ∘ ((extGraphUnflatten (n := n) f) ∘ fun z => z + c))
        = (fun z => Q.symm (extGraphUnflatten (n := n) f (z + c))) from by
      funext z; rfl] at h
    exact h
  rw [hderiv]
  rw [show ((Q.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
        ((fderiv ℝ (extGraphUnflatten (n := n) f) (y + c)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))).toLinearMap
      = (Q.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap.comp
          (fderiv ℝ (extGraphUnflatten (n := n) f) (y + c)).toLinearMap by
    rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.toLinearMap_comp]]
  have h1 : |LinearMap.det ((Q.symm : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)).toLinearMap)| = 1 := by
    simpa using ext_abs_det_linearIsometryEquiv Q.symm
  rw [LinearMap.det_comp, abs_mul, h1,
    ext_det_fderiv_extGraphUnflatten hfinv hf (y + c), abs_one, one_mul]

/-! ## 二、§5.6 `n = 1` 的 `L^q` 插值 -/

/-- **`x^{1/q} · x^{1-1/q} = x`**（`x : ℝ≥0∞`、`q ≥ 1`）。

用于把插值估计 `‖u‖_{L^q} ≤ ‖u‖_{L¹}^{1/q}‖u‖_{L^∞}^{1-1/q}` 中两个同底因子合并。
`x = 0` 与 `x = ⊤` 是端点情形：前者两侧都为 `0`（`q = 1` 时用 `0^0 = 1`），
后者两侧都为 `⊤`。 -/
theorem s05i_rpow_interp_self (x : ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    x ^ (1 / q) * x ^ (1 - 1 / q) = x := by
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hq1' : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
    have hz : 0 < 1 - 1 / q := by
      rw [sub_pos, div_lt_one hq0]
      exact hq1'
    have hsum : 1 / q + (1 - 1 / q) = 1 := by ring
    by_cases hx : x = ⊤
    · subst hx
      rw [ENNReal.top_rpow_of_pos (by positivity : (0 : ℝ) < 1 / q),
        ENNReal.top_rpow_of_pos hz, ENNReal.top_mul_top]
    · rw [← ENNReal.rpow_add_of_add_pos hx (1 / q) (1 - 1 / q) (by rw [hsum]; norm_num),
        hsum, ENNReal.rpow_one]

/-- **`L^q` 范数的插值**（`theorem:appB-插值` 在 `(1, ∞, q)` 上的特例，
`corollary:Sobolev嵌入Lqq大于n` 证明的第 242–247 行）：
`‖u‖_{L^q} ≤ ‖u‖_{L¹}^{1/q} ‖u‖_{L^∞}^{1-1/q}`（`1 ≤ q < ∞`）。

证明：由 `‖u‖_{L^∞}` 的定义（本质确界）有 `|u| ≤ ‖u‖_∞` a.e.，故
`|u|^q ≤ ‖u‖_∞^{q-1}|u|`；两边积分并用 `eLpNorm = (∫ |u|^p)^{1/p}` 即得。 -/
theorem s05i_eLpNorm_interp {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u (ENNReal.ofReal (1 : ℝ)) volume) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm u (ENNReal.ofReal q) volume
      ≤ eLpNorm u (ENNReal.ofReal (1 : ℝ)) volume ^ (1 / q)
        * eLpNorm u ⊤ volume ^ (1 - 1 / q) := by
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq
  have hqne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqto : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  -- 零阶与 `L^∞` 范数的 `lintegral` 表示
  have hA : eLpNorm u (ENNReal.ofReal (1 : ℝ)) volume = ∫⁻ x, ‖u x‖ₑ := by
    rw [show (ENNReal.ofReal (1 : ℝ)) = 1 by simp,
      eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable]
  have hae : ∀ᵐ x ∂volume, ‖u x‖ₑ ≤ eLpNorm u ⊤ volume := by
    rw [eLpNorm_exponent_top hu.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  -- 逐点：`|u|^q ≤ ‖u‖_∞^{q-1} |u|`
  have hpt : ∀ᵐ x ∂volume,
      ‖u x‖ₑ ^ q ≤ eLpNorm u ⊤ volume ^ (q - 1) * ‖u x‖ₑ := by
    filter_upwards [hae] with x hx
    have h1 : ‖u x‖ₑ ^ q = ‖u x‖ₑ ^ (q - 1) * ‖u x‖ₑ := by
      have h := ENNReal.rpow_add_of_nonneg (x := ‖u x‖ₑ) (q - 1) 1 (by linarith) zero_le_one
      rw [show q - 1 + 1 = q by ring, ENNReal.rpow_one] at h
      exact h
    rw [h1]
    gcongr
  -- 积分：`∫ |u|^q ≤ ‖u‖_∞^{q-1} ∫ |u|`
  have hE : AEMeasurable (fun x => ‖u x‖ₑ) volume :=
    hu.aestronglyMeasurable.aemeasurable.eNorm
  have hint : ∫⁻ x, ‖u x‖ₑ ^ q
      ≤ eLpNorm u ⊤ volume ^ (q - 1) * ∫⁻ x, ‖u x‖ₑ := by
    calc ∫⁻ x, ‖u x‖ₑ ^ q
        ≤ ∫⁻ x, eLpNorm u ⊤ volume ^ (q - 1) * ‖u x‖ₑ := lintegral_mono_ae hpt
      _ = eLpNorm u ⊤ volume ^ (q - 1) * ∫⁻ x, ‖u x‖ₑ :=
          lintegral_const_mul'' _ hE
  -- 组装
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := ENNReal.ofReal q) hqne hqtop
    hu.aestronglyMeasurable, hqto]
  have hexp : (q - 1) * (1 / q) = 1 - 1 / q := by
    rw [mul_one_div, sub_div, div_self hq0.ne']
  calc (∫⁻ x, ‖u x‖ₑ ^ q) ^ (1 / q)
      ≤ (eLpNorm u ⊤ volume ^ (q - 1) * ∫⁻ x, ‖u x‖ₑ) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = (eLpNorm u ⊤ volume ^ (q - 1)) ^ (1 / q) * (∫⁻ x, ‖u x‖ₑ) ^ (1 / q) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = eLpNorm u ⊤ volume ^ ((q - 1) * (1 / q)) * (∫⁻ x, ‖u x‖ₑ) ^ (1 / q) := by
        rw [ENNReal.rpow_mul]
    _ = eLpNorm u ⊤ volume ^ (1 - 1 / q)
          * eLpNorm u (ENNReal.ofReal (1 : ℝ)) volume ^ (1 / q) := by
        rw [← hA, hexp]
    _ = eLpNorm u (ENNReal.ofReal (1 : ℝ)) volume ^ (1 / q)
          * eLpNorm u ⊤ volume ^ (1 - 1 / q) := by
        rw [mul_comm]

/-- **`corollary:Sobolev嵌入Lqq大于n` 的 `n = 1` 分支**（L166–183 的 `n = 1` 部分，
证明见 L209–247）。

`n = 1`、`1 ≤ q < ∞`：`W^{1,1}(ℝ) ⊆ L^q(ℝ)`，且常数可取 `C = 1`：
`‖u‖_{L^q} ≤ ‖u‖_{W^{1,1}}`。

证明按笔记顺序：先由 `s08k_one_dim_sup_le` 得 `‖u‖_{L^∞} ≤ ‖u'‖_{L¹}`，
再由 `s05i_eLpNorm_interp` 插值，最后把 `‖u‖_{L¹}` 与 `‖u'‖_{L¹}` 都放大为
`wkpENormLoc`（各项均非负）。 -/
theorem s06_one_dim_sobolev_embedding {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin 1) → ℝ)
      (hu : extMemWkpOnLoc (ENNReal.ofReal (1 : ℝ)) 1 Set.univ u),
      MemLp u (ENNReal.ofReal q) volume ∧
      eLpNorm u (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal (1 : ℝ)) 1 Set.univ u hu := by
  refine ⟨1, zero_le_one, fun u hu => ?_⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 : ℝ) := by simp
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hqsub : (0 : ℝ) ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one hq0]
    exact hq
  -- 零阶：`u ∈ L¹`
  obtain ⟨u₀, hu₀, h0m⟩ := hu [] (by simp)
  have hu₀' : u₀ = u := hu₀
  rw [hu₀', Measure.restrict_univ] at h0m
  -- 一阶：沿唯一方向的弱导数 `g`
  obtain ⟨g, hg, hgm⟩ := hu [(0 : Fin 1)] (by simp)
  obtain ⟨g₀, hg₀, hgw⟩ := hg
  have hg₀' : g₀ = u := hg₀
  rw [hg₀'] at hgw
  rw [Measure.restrict_univ] at hgm
  -- Step 1（L228–240）：`‖u‖_∞ ≤ ‖g‖_1`
  have hsup : eLpNorm u ⊤ volume ≤ eLpNorm g (ENNReal.ofReal (1 : ℝ)) volume :=
    s08k_one_dim_sup_le hgw hgm h0m
  -- Step 1 末（L242–247）：`L^q` 插值
  have hinterp := s05i_eLpNorm_interp h0m hq
  -- 两个 `L¹` 范数都不超过 `wkpENormLoc`
  have hWu : eLpNorm u (ENNReal.ofReal (1 : ℝ)) volume
      ≤ wkpENormLoc (ENNReal.ofReal (1 : ℝ)) 1 Set.univ u hu := by
    rw [wkpENormLoc, wkpENormLocJet]
    have hmem : ([] : MultiIndex 1) ∈ listsUpTo (n := 1) 1 :=
      mem_listsUpTo.mpr (by simp)
    have hle : eLpNorm ((extWkpJetOf hu).jet ([] : MultiIndex 1))
          (ENNReal.ofReal (1 : ℝ)) (volume.restrict Set.univ)
        ≤ ∑ is ∈ listsUpTo (n := 1) 1,
            eLpNorm ((extWkpJetOf hu).jet is) (ENNReal.ofReal (1 : ℝ))
              (volume.restrict Set.univ) :=
      Finset.single_le_sum (f := fun is => eLpNorm ((extWkpJetOf hu).jet is)
        (ENNReal.ofReal (1 : ℝ)) (volume.restrict Set.univ)) (fun _ _ => zero_le) hmem
    simpa only [(extWkpJetOf hu).nil, Measure.restrict_univ] using hle
  have hWg : eLpNorm g (ENNReal.ofReal (1 : ℝ)) volume
      ≤ wkpENormLoc (ENNReal.ofReal (1 : ℝ)) 1 Set.univ u hu := by
    have hmem : ([(0 : Fin 1)] : MultiIndex 1) ∈ listsUpTo (n := 1) 1 :=
      mem_listsUpTo.mpr (by simp)
    have hle : eLpNorm ((extWkpJetOf hu).jet [(0 : Fin 1)])
          (ENNReal.ofReal (1 : ℝ)) (volume.restrict Set.univ)
        ≤ wkpENormLoc (ENNReal.ofReal (1 : ℝ)) 1 Set.univ u hu := by
      rw [wkpENormLoc, wkpENormLocJet]
      exact Finset.single_le_sum (f := fun is => eLpNorm ((extWkpJetOf hu).jet is)
        (ENNReal.ofReal (1 : ℝ)) (volume.restrict Set.univ)) (fun _ _ => zero_le) hmem
    have hae : g =ᵐ[volume] ((extWkpJetOf hu).jet [(0 : Fin 1)]) := by
      have hLI₁ : LocallyIntegrableOn g Set.univ :=
        ext_locallyIntegrableOn_of_memLp (Ω := Set.univ)
          (by rwa [Measure.restrict_univ]) hp1
      have hLI₂ : LocallyIntegrableOn ((extWkpJetOf hu).jet [(0 : Fin 1)]) Set.univ :=
        (extWkpJetOf hu).locallyIntegrableOn hp1 (by simp)
      have hgw' : extHasWeakDerivMultiOn u [(0 : Fin 1)] g Set.univ :=
        ⟨u, rfl, hgw⟩
      have h := extHasWeakDerivMultiOn.ae_eq_restrict isOpen_univ hgw'
        ((extWkpJetOf hu).toMultiOn [(0 : Fin 1)] (by simp)) hLI₁ hLI₂
      simpa [Measure.restrict_univ] using h
    calc eLpNorm g (ENNReal.ofReal (1 : ℝ)) volume
        = eLpNorm ((extWkpJetOf hu).jet [(0 : Fin 1)])
            (ENNReal.ofReal (1 : ℝ)) volume := eLpNorm_congr_ae hae
      _ = eLpNorm ((extWkpJetOf hu).jet [(0 : Fin 1)])
            (ENNReal.ofReal (1 : ℝ)) (volume.restrict Set.univ) := by
          rw [Measure.restrict_univ]
      _ ≤ wkpENormLoc (ENNReal.ofReal (1 : ℝ)) 1 Set.univ u hu := hle
  -- 合并
  have hbound : eLpNorm u (ENNReal.ofReal q) volume
      ≤ wkpENormLoc (ENNReal.ofReal (1 : ℝ)) 1 Set.univ u hu := by
    calc eLpNorm u (ENNReal.ofReal q) volume
        ≤ eLpNorm u (ENNReal.ofReal (1 : ℝ)) volume ^ (1 / q)
            * eLpNorm u ⊤ volume ^ (1 - 1 / q) := hinterp
      _ ≤ wkpENormLoc (ENNReal.ofReal (1 : ℝ)) 1 Set.univ u hu ^ (1 / q)
            * wkpENormLoc (ENNReal.ofReal (1 : ℝ)) 1 Set.univ u hu ^ (1 - 1 / q) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hWu (le_of_lt (one_div_pos.mpr hq0)))
            (ENNReal.rpow_le_rpow (le_trans hsup hWg) hqsub)
      _ = wkpENormLoc (ENNReal.ofReal (1 : ℝ)) 1 Set.univ u hu :=
          s05i_rpow_interp_self _ hq
  refine ⟨lt_of_le_of_lt hbound (s06_wkpENormLoc_univ_lt_top hu), ?_⟩
  simpa using hbound

end LeanProject.PDE
