import MathNote.PDE.WeakDeriv.LocalDerivAppend
import MathNote.PDE.Tools.NormalACL
import MathNote.PDE.Approximation.Approximation

/-!
# ACL 重建的解析内核：弱导数为零 ⟹ 沿该方向不变

对应笔记 `Chapter-05/section-04.tex` 的
`\label{corollary:ch05-Wkinfty代表元}` 的 `(⟹)` 方向**剩余缺口的第一步**。

## 这个文件补的是什么

`WeakDeriv/LocalDerivAppend.lean` 已经给出：对每个 `|α| ≤ k-1`，`D^α u` 有局部
Lipschitz 代表元（**各阶导数各自**的代表元）。`(⟹)` 的剩余内容是把这些代表元
拼成**同一个** `C^{k-1,1}` 函数 `ṽ` 的经典迭代导数。

拼接的标准工具是 ACL 重建：从「弱导数」回到「沿每条平行直线的积分」，即
`f(b) - f(a) = ∫_a^b f'`。本文件给出该机制在**局部层、连续函数**情形下的核心形态：

> 若 `Φ` 在开集 `Ω` 上连续、且 `Φ` 沿 `eᵢ` 的局部弱导数为 `0`，
> 则 `Φ` 沿 `eᵢ` 方向在 `Ω` 内的线段上是常数。

即 `ext_slice_const_of_weakDeriv_zero_on`。这正是「弱导数信息 ⟹ 经典逐点信息」的
关键一跳，也是 `Extension/Extension.lean` 记为「Mathlib 无 ACL/Rademacher」
而没做的那一块。

## 证明路线（全部用库内已有工具）

1. 取一条线段 `S = {sliceAt i p t | t ∈ [a,b]} ⊆ Ω`（紧集）。
2. 由 `exists_smoothPartitionOfUnity_compact` 取光滑截断 `ζ`：`ζ ≡ 1` 于 `S` 的
   一个开邻域 `V`、`tsupport ζ ⊆ Ω`。于是在 `S` 上 `∇ζ = 0`。
3. `Ψ := ζ·Φ` 有**全空间**弱导数 `G := (∂ᵢζ)·Φ`
   （`extHasWeakDerivOn.hasWeakDeriv_mul`）。
4. 对 `HasWeakDeriv Ψ G i` 用 `nacl_ae_slice_acl`：对几乎每个基点 `x`，切片
   `t ↦ Ψ (sliceAt i x t)` 有绝对连续代表元 `F`，且
   `F b - F a = ∫_a^b G (sliceAt i x t) dt`。
5. `Ψ` 与 `G` 都连续（`Φ` 在 `tsupport ζ` 上连续，而 `Ψ`、`G` 在 `tsupport` 外为零），
   故 `F = Ψ ∘ slice` 处处成立（`Measure.eq_of_ae_eq`）。
6. 把「几乎每个基点」升级为「每个基点」：两边都对基点连续
   （参数积分连续性 `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`）。
7. 在基点 `p` 处，`[a,b]` 上的点都在 `V` 内，故 `ζ ≡ 1`、`∂ᵢζ = 0`，于是
   `∫_a^b G = 0`，即 `Φ (sliceAt i p b) = Φ (sliceAt i p a)`。

## 尚未完成（`(⟹)` 的剩余缺口，精确表述）

由本文件的结论加上「`Φ` 连续、`∂ᵢΦ = wᵢ`、`wᵢ` 连续」可以推出
`HasDerivAt (fun s => Φ (sliceAt i p s)) (wᵢ (sliceAt i p s)) s`
（对 `Φ - ∫ wᵢ` 用本文件，再用微积分基本定理）。要把这升级为
`corollary:ch05-Wkinfty代表元` 的 `(⟹)`，还差：

* `ext_partialDeriv_eq_of_weakDeriv`：由「沿 `eᵢ` 的单向导数处处存在且等于连续函数
  `wᵢ`」（`i` 遍历全部坐标方向）推出 `fderiv Φ x` 存在且
  `(fderiv Φ x) (eᵢ) = wᵢ x`（有限维 telescoping，纯微积分，不涉及 Sobolev 空间）；
* 由此得 `iterDeriv ṽ [i]` 与 `wᵢ` 处处相等，再对 `k = 2` 组装
  （`v` 取一阶主定理的局部 Lipschitz 代表元，`wᵢ` 取 `D^α u` 的局部 Lipschitz
  代表元，两者由 `extMemWkpOnLoc.exists_locallyLipschitzOn_derivRep` 提供）；
* 一般 `k` 再对多指标归纳。

-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 切片族关于基点的连续性 -/

/-- 固定参数时，切片关于基点连续：`x ↦ sliceAt i x c`。 -/
theorem continuous_sliceAt_base (i : Fin n) (c : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => sliceAt i x c) := by
  simp only [sliceAt_apply]
  fun_prop

/-- 切片作为「基点 × 参数」的二元函数连续（`Function.uncurry` 形式）。 -/
theorem continuous_sliceAt_uncurry (i : Fin n) :
    Continuous (Function.uncurry
      (fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) => sliceAt i x t)) := by
  simp only [sliceAt_apply]
  fun_prop

/-- 切片作为「参数 × 参数」的二元函数连续（固定基点、第二分量）。 -/
theorem continuous_sliceAt_snd (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun p : ℝ × ℝ => sliceAt i x p.2) := by
  simp only [sliceAt_apply]
  fun_prop

/-! ## 2. 核心引理：弱导数为零 ⟹ 线段上为常数 -/

set_option maxHeartbeats 2000000 in
/-- **ACL 内核（局部层）**：设 `Ω` 开、`Φ` 在 `Ω` 上连续、`Φ` 沿 `eᵢ` 的局部弱导数
为 `0`。若 `p` 与实数 `a ≤ b` 使线段 `{sliceAt i p t | t ∈ [a,b]}` 落在 `Ω` 内，
则 `Φ (sliceAt i p b) = Φ (sliceAt i p a)`。

证明见文件头。这是 `corollary:ch05-Wkinfty代表元` 的 `(⟹)` 方向所需的
「弱导数 ⟹ 经典逐点信息」的关键一跳。 -/
theorem ext_slice_const_of_weakDeriv_zero_on {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContinuousOn Φ Ω)
    {i : Fin n} (h0 : extHasWeakDerivOn Φ (0 : EuclideanSpace ℝ (Fin n) → ℝ) Ω i)
    {p : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hseg : ∀ t ∈ Set.Icc a b, sliceAt i p t ∈ Ω) :
    Φ (sliceAt i p b) = Φ (sliceAt i p a) := by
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
  -- ## (3) `Ψ = ζ·Φ` 的全空间弱导数 `G = (∂ᵢζ)·Φ`
  set Ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ζ x * Φ x with hΨdef
  set G : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => (fderiv ℝ ζ x) (EuclideanSpace.single i 1) * Φ x with hGdef
  have hΦLI : LocallyIntegrableOn Φ Ω := hΦ.locallyIntegrableOn hΩ.measurableSet
  have h0LI : LocallyIntegrableOn (0 : EuclideanSpace ℝ (Fin n) → ℝ) Ω :=
    locallyIntegrableOn_zero
  have hΨ : HasWeakDeriv Ψ G i := by
    have h := extHasWeakDerivOn.hasWeakDeriv_mul (n := n) hΩ hΦLI h0LI h0 hζcd hζts
    simpa only [hΨdef, hGdef, Pi.zero_apply, mul_zero, zero_add] using h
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
    by_cases hx : x ∈ tsupport (fun y => (fderiv ℝ ζ y) (EuclideanSpace.single i 1))
    · have hxΩ : x ∈ Ω := hsuppG hx
      have hΦx : ContinuousAt Φ x := hΦ.continuousAt (hΩ.mem_nhds hxΩ)
      exact hdζcont.continuousAt.mul hΦx
    · have hopen : IsOpen
          ((tsupport (fun y => (fderiv ℝ ζ y) (EuclideanSpace.single i 1)))ᶜ) :=
        (isClosed_tsupport _).isOpen_compl
      have hzero : ∀ y ∈ (tsupport
          (fun z => (fderiv ℝ ζ z) (EuclideanSpace.single i 1)))ᶜ, G y = 0 := by
        intro y hy
        have hy0 : (fderiv ℝ ζ y) (EuclideanSpace.single i 1) = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun z => (fderiv ℝ ζ z) (EuclideanSpace.single i 1)) hy
        simp only [hGdef, hy0, zero_mul]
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
  -- ## (7) 在基点 `p` 上收尾：线段上 `ζ ≡ 1`、`∂ᵢζ = 0`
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
  have hGzero : ∀ t ∈ Set.Ioc a b, G (sliceAt i p t) = 0 := by
    intro t ht
    have ht' : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
    simp only [hGdef, hdζ0 t ht', zero_mul]
  have hintzero : (∫ t in a..b, G (sliceAt i p t)) = 0 := by
    have h : (∫ t in a..b, G (sliceAt i p t)) = ∫ t in a..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      exact hGzero t (by rwa [Set.uIoc_of_le hab] at ht)
    simpa using h
  have hb : Ψ (sliceAt i p b) = Φ (sliceAt i p b) := by
    simp only [hΨdef, hζ1 b (Set.right_mem_Icc.mpr hab), one_mul]
  have ha : Ψ (sliceAt i p a) = Φ (sliceAt i p a) := by
    simp only [hΨdef, hζ1 a (Set.left_mem_Icc.mpr hab), one_mul]
  rw [hb, ha, hintzero] at hfinal
  linarith

end LeanProject.PDE
