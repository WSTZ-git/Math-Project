import MathNote.PDE.WeakDeriv.AclLineInvariant

/-!
# 弱导数链上的线段公式（ACL 重建的第二步）

对应笔记 `Chapter-05/section-04.tex` 的
`\label{corollary:ch05-Wkinfty代表元}` 的 `(⟹)` 方向。

## 这个文件补的是什么

`WeakDeriv/AclLineInvariant.lean` 已给出 `ext_slice_const_of_weakDeriv_zero_on`：
`Φ` 连续、`∂ᵢΦ = 0`（弱意义）⟹ `Φ` 沿 `eᵢ` 的线段为常数。本文件把它升级为
**带右端的线段公式**：

> 若 `Ω` 开、`Φ` 在 `Ω` 上连续、`w` 在 `Ω` 上连续、`extHasWeakDerivOn Φ w Ω i`，
> 且线段 `{sliceAt i p t | t ∈ [a,b]} ⊆ Ω`（`a ≤ b`），则
> `Φ (sliceAt i p b) - Φ (sliceAt i p a) = ∫_a^b w (sliceAt i p t) dt`。

## 证明

与 `ext_slice_const_of_weakDeriv_zero_on` 逐字同构，只是把「弱导数为 `0`」
换成「弱导数为 `w`」：

1. 线段 `S` 紧、`S ⊆ Ω`；取光滑截断 `ζ`（`≡ 1` 于 `S` 的开邻域 `V`，
   `tsupport ζ ⊆ Ω`）。
2. `Ψ := ζ·Φ` 有**全空间**弱导数 `G := ζ·w + (∂ᵢζ)·Φ`
   （`extHasWeakDerivOn.hasWeakDeriv_mul`）。
3. 对 `HasWeakDeriv Ψ G i` 用 `nacl_ae_slice_acl` 得几乎每个基点上的线段公式，
   再用「两边对基点连续」（参数积分连续性）升级为每个基点。
4. 在基点 `p` 上，线段落在 `V` 内，故 `ζ ≡ 1`、`∂ᵢζ ≡ 0`，于是
   `G = w` 在线段上成立，得到所要的公式。

## 用途

由本公式与微积分基本定理即得「`Φ` 沿 `eᵢ` 的切片函数在每点可导且导数等于
`w`」，这是 `corollary:ch05-Wkinfty代表元` 中「弱导数 ⟹ 经典导数」的
关键一跳（见 `WeakDeriv/PartialDerivFromWeak.lean`）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 2000000 in
/-- **带右端的线段公式（局部层）**：设 `Ω` 开、`Φ` 与 `w` 在 `Ω` 上连续、
`w` 是 `Φ` 沿 `eᵢ` 的局部弱导数。若 `a ≤ b` 且线段
`{sliceAt i p t | t ∈ [a,b]}` 落在 `Ω` 内，则
`Φ (sliceAt i p b) - Φ (sliceAt i p a) = ∫_a^b w (sliceAt i p t) dt`。

这是 `corollary:ch05-Wkinfty代表元` 的 `(⟹)` 方向所需的
「弱导数 ⟹ 沿直线的积分公式」，是 `ext_slice_const_of_weakDeriv_zero_on`
（右端为 `0` 的特例）的推广。 -/
theorem ext_slice_formula_of_continuous {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContinuousOn Φ Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContinuousOn w Ω)
    {i : Fin n} (h : extHasWeakDerivOn Φ w Ω i)
    {p : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hseg : ∀ t ∈ Set.Icc a b, sliceAt i p t ∈ Ω) :
    Φ (sliceAt i p b) - Φ (sliceAt i p a) = ∫ t in a..b, w (sliceAt i p t) := by
  classical
  -- ## (1) 线段 `S` 紧且落在 `Ω` 内
  set S : Set (EuclideanSpace ℝ (Fin n)) := sliceAt i p '' Set.Icc a b with hSdef
  have hS : IsCompact S := isCompact_Icc.image (continuous_sliceAt i p)
  have hSΩ : S ⊆ Ω := by
    rintro _ ⟨t, ht, rfl⟩
    exact hseg t ht
  -- ## (2) 光滑截断：`ζ ≡ 1` 于 `S` 的开邻域，`tsupport ζ ⊆ Ω`
  obtain ⟨V, hVo, hSV, -, ζ, hζcd, -, hζts, -, -, hζV⟩ :=
    exists_smoothPartitionOfUnity_compact hΩ hS hSΩ
  -- ## (3) `Ψ = ζ·Φ` 的全空间弱导数 `G = ζ·w + (∂ᵢζ)·Φ`
  set Ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ζ x * Φ x with hΨdef
  set G : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => ζ x * w x + (fderiv ℝ ζ x) (EuclideanSpace.single i 1) * Φ x with hGdef
  have hΦLI : LocallyIntegrableOn Φ Ω := hΦ.locallyIntegrableOn hΩ.measurableSet
  have hwLI : LocallyIntegrableOn w Ω := hw.locallyIntegrableOn hΩ.measurableSet
  have hΨ : HasWeakDeriv Ψ G i := by
    have h' := extHasWeakDerivOn.hasWeakDeriv_mul (n := n) hΩ hΦLI hwLI h hζcd hζts
    simpa only [hΨdef, hGdef] using h'
  -- ## (4) `Ψ`、`G` 在全空间连续
  have hζcont : Continuous ζ := hζcd.continuous
  have hdζcont : Continuous
      (fun x => (fderiv ℝ ζ x) (EuclideanSpace.single i 1)) :=
    continuous_fderiv_apply hζcd _
  have hsuppG : tsupport (fun x => (fderiv ℝ ζ x) (EuclideanSpace.single i 1)) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hζts
  have hΨcont : Continuous Ψ := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport ζ
    · have hxΩ : x ∈ Ω := hζts hx
      have hΦx : ContinuousAt Φ x := hΦ.continuousAt (hΩ.mem_nhds hxΩ)
      exact hζcont.continuousAt.mul hΦx
    · have hopen : IsOpen ((tsupport ζ)ᶜ) := (isClosed_tsupport ζ).isOpen_compl
      have hzero : ∀ y ∈ (tsupport ζ)ᶜ, Ψ y = 0 := by
        intro y hy
        have hy0 : ζ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp only [hΨdef, hy0, zero_mul]
      have hev : Ψ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds hx] with y hy using hzero y hy
      exact continuousAt_const.congr hev.symm
  have hGcont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport ζ
    · have hxΩ : x ∈ Ω := hζts hx
      have hΦx : ContinuousAt Φ x := hΦ.continuousAt (hΩ.mem_nhds hxΩ)
      have hwx : ContinuousAt w x := hw.continuousAt (hΩ.mem_nhds hxΩ)
      exact (hζcont.continuousAt.mul hwx).add (hdζcont.continuousAt.mul hΦx)
    · have hopen : IsOpen ((tsupport ζ)ᶜ) := (isClosed_tsupport ζ).isOpen_compl
      have hzero : ∀ y ∈ (tsupport ζ)ᶜ, G y = 0 := by
        intro y hy
        have hy0 : ζ y = 0 := image_eq_zero_of_notMem_tsupport hy
        have hyd0 : (fderiv ℝ ζ y) (EuclideanSpace.single i 1) = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun z => (fderiv ℝ ζ z) (EuclideanSpace.single i 1))
            (fun hcon =>
              hy ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)) hcon))
        simp only [hGdef, hy0, hyd0, zero_mul, zero_add]
      have hev : G =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds hx] with y hy using hzero y hy
      exact continuousAt_const.congr hev.symm
  -- ## (5) 几乎每个基点上的线段公式
  have hsegf : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ∀ a b : ℝ,
      Ψ (sliceAt i x b) - Ψ (sliceAt i x a) = ∫ t in a..b, G (sliceAt i x t) := by
    filter_upwards [nacl_ae_slice_acl hΨ] with x hx
    obtain ⟨F, -, hFeq, -, hFint⟩ := hx
    -- `F` 连续：由 `F b = F 0 + ∫_0^b G ∘ slice` 与参数积分连续性
    have hFcont : Continuous F := by
      have hrepr : F = fun b : ℝ => F 0 + ∫ t in (0 : ℝ)..b, G (sliceAt i x t) := by
        funext b
        have h := hFint 0 b
        linarith
      rw [hrepr]
      have hcont : Continuous (fun b : ℝ => ∫ t in (0 : ℝ)..b, G (sliceAt i x t)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (μ := volume) (f := fun (b : ℝ) (t : ℝ) => G (sliceAt i x t))
          (hGcont.comp (continuous_sliceAt_snd i x)) continuous_id
      exact continuous_const.add hcont
    have hΨslice : Continuous (fun t : ℝ => Ψ (sliceAt i x t)) :=
      hΨcont.comp (continuous_sliceAt i x)
    have hFeq' : F = fun t : ℝ => Ψ (sliceAt i x t) :=
      MeasureTheory.Measure.eq_of_ae_eq hFeq hFcont hΨslice
    intro a b
    rw [← congrFun hFeq' b, ← congrFun hFeq' a]
    exact hFint a b
  -- ## (6) 升级到每个基点
  have hall : ∀ x : EuclideanSpace ℝ (Fin n), ∀ a b : ℝ,
      Ψ (sliceAt i x b) - Ψ (sliceAt i x a) = ∫ t in a..b, G (sliceAt i x t) := by
    intro x a b
    have hcontL : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        Ψ (sliceAt i y b) - Ψ (sliceAt i y a)) :=
      (hΨcont.comp (continuous_sliceAt_base i b)).sub
        (hΨcont.comp (continuous_sliceAt_base i a))
    have hcontR : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        ∫ t in a..b, G (sliceAt i y t)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) =>
          G (sliceAt i y t)) (hGcont.comp (continuous_sliceAt_uncurry i)) a b
    have hae : (fun y : EuclideanSpace ℝ (Fin n) =>
          Ψ (sliceAt i y b) - Ψ (sliceAt i y a))
        =ᵐ[volume] (fun y : EuclideanSpace ℝ (Fin n) =>
          ∫ t in a..b, G (sliceAt i y t)) := by
      filter_upwards [hsegf] with y hy using hy a b
    exact congrFun (MeasureTheory.Measure.eq_of_ae_eq hae hcontL hcontR) x
  -- ## (7) 在基点 `p` 上收尾：线段上 `ζ ≡ 1`、`∂ᵢζ = 0`，故 `G = w`
  have hfinal := hall p a b
  have hζ1 : ∀ t ∈ Set.Icc a b, ζ (sliceAt i p t) = 1 := by
    intro t ht
    exact hζV _ (hSV ⟨t, ht, rfl⟩)
  have hdζ0 : ∀ t ∈ Set.Icc a b,
      (fderiv ℝ ζ (sliceAt i p t)) (EuclideanSpace.single i 1) = 0 := by
    intro t ht
    have hxt : sliceAt i p t ∈ V := hSV ⟨t, ht, rfl⟩
    have hev : ζ =ᶠ[𝓝 (sliceAt i p t)] (fun _ => (1 : ℝ)) := by
      filter_upwards [hVo.mem_nhds hxt] with y hy using hζV y hy
    rw [Filter.EventuallyEq.fderiv_eq hev]
    simp only [fderiv_const_apply, zero_apply]
  have hGeq : ∀ t ∈ Set.Ioc a b, G (sliceAt i p t) = w (sliceAt i p t) := by
    intro t ht
    have ht' : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
    simp only [hGdef, hζ1 t ht', hdζ0 t ht', one_mul, zero_mul, add_zero]
  have hint : (∫ t in a..b, G (sliceAt i p t)) = ∫ t in a..b, w (sliceAt i p t) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    exact hGeq t (by rwa [Set.uIoc_of_le hab] at ht)
  have hb : Ψ (sliceAt i p b) = Φ (sliceAt i p b) := by
    simp only [hΨdef, hζ1 b (Set.right_mem_Icc.mpr hab), one_mul]
  have ha : Ψ (sliceAt i p a) = Φ (sliceAt i p a) := by
    simp only [hΨdef, hζ1 a (Set.left_mem_Icc.mpr hab), one_mul]
  rw [hb, ha, hint] at hfinal
  exact hfinal

end LeanProject.PDE
