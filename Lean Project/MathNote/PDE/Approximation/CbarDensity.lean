import Mathlib
import MathNote.PDE.Extension.Extension
import MathNote.PDE.Extension.ExtensionExists
import MathNote.PDE.WeakDeriv.MultiUniqueness
import MathNote.PDE.Tools.LpTools
import MathNote.PDE.Approximation.Approximation

/-!
# 「直到边界光滑」的整体逼近（Evans §5.3.3，定理 3 的 `C^∞(Ω̄)` 版本）

对应 LaTeX：`Chapter-05/section-03.tex` 的
`theorem:ch05-直到边界光滑的函数整体逼近定理`。

## 与本库既有结果的区别

`Approximation.approxBoundary` 的陈述只要求逼近序列在开集 `U` 上光滑
（`ContDiffOn ℝ ⊤ · U`），那只是 Meyers–Serrin 型结果（`approxGlobal`）。
Evans 定理 3 要求的「直到边界光滑」即 `C^∞(Ω̄)`：逼近序列必须能光滑地延拓到
`Ω` 的一个开邻域上。二者确有区别（`t ↦ 1/t` 在 `{t > 0}` 上光滑但无光滑延拓到
`t = 0`），因此必须另证。

## 本文件证明的路线（Evans 的「拉平 + 反射 + 磨光」，把拉平一步抽成假设）

1. **弱导数在开集上的局部性**（本文件 `cb_hasWeakDerivMulti_ae_eq_on_open`）：
   两个函数在开集 `U` 上几乎处处相等，则它们的迭代弱导数也在 `U` 上几乎处处相等。
   底层是「试验函数密度的开集版本」
   `cb_ae_eq_zero_of_forall_integral_mul_eq_zero_of_isOpen`：
   若局部可积函数与一切支撑含于 `U` 的试验函数的积分都为零，则它在 `U` 上几乎处处为零。
   证明用 `ms_exists_cutoff` 给出的紧穷尽截断 `ζ_k`（`= 1` 于 `msExh U k`）把
   条件化归到全局版本 `ae_eq_zero_of_forall_integral_mul_eq_zero`。
2. **全局延拓 + 平移磨光**（本文件 `cbApprox_of_extension`）：
   若 `u ∈ W^{k,p}(U)` 有一个**全局**延拓 `ũ ∈ W^{k,p}(ℝⁿ)`（`ũ|_U = u`），
   则 `uₘ := η_{1/(m+1)} * ũ` 全空间光滑，且
   * `D^α uₘ = η_{1/(m+1)} * D^α ũ → D^α ũ` 于 `L^p(ℝⁿ)`（`mollify_tendsto_Lp'`），
     限制到 `U` 即得 `W^{k,p}(U)` 中的收敛；极限 `D^α ũ` 与 `u` 的弱导数
     `D^α u` 在 `U` 上几乎处处相等由第 1 步给出；
   * `uₘ ∈ W^{k,p}(U)` 由磨光的 `L^p` 压缩性
     `lpTools_eLpNorm_mollify_le` 与 `Measure.restrict_le_self` 得到。
   这一步对**任意**开集 `U` 成立，且不需要 `k ≥ 1`。
3. **半空间**（本文件 `cbApprox_halfSpace`）：
   `H = {x | 0 ≤ x t}`。`k ≥ 1` 时用已证的半空间高阶反射
   `exists_reflectHalfSpace_memWkp` 得到全局延拓，再走第 2 步；`k = 0` 时用
   `H` 上的零延拓（`Set.indicator`）作为全局延拓。
   `H` 本身不是开集，故第 2 步施于开半空间 `interior H = {0 < x t}`，
   再利用 `H` 与 `interior H` 只差坐标超平面（`volume_coordHyperplane_eq_zero`，
   零测集）把结论搬回 `H`。

## 一般 `C¹` 区域：精确的剩余缺口

第 2 步对任意开集成立，所以一般有界 `C¹` 区域 `U` 的定理只剩**一个**输入：
`W^{k,p}(U)` 函数的**全局延拓**（Evans §5.4 的扩张定理），即本库
`Extension.extension_exists`（目前尚未证明）。它需要的组件是
「有限拉平覆盖 + 从属单位分解 + 半空间高阶反射」（都已证）以及
**`C^k` 微分同胚下 `W^{k,p}` 范数的双侧控制**（本库只有 `k = 1` 的换元与链式法则，
`k ≥ 2` 尚缺，`Extension.lean` 的 `extension_exists` docstring 有同样的说明）。
一旦 `extension_exists` 给出（甚至只给出
`∃ ũ, MemWkpOn p k Set.univ ũ ∧ Set.EqOn ũ u U`，不需要范数估计），
`cbApprox_of_extension` 立刻给出一般区域的结论。

**2026-11-27 进展**：上述「只需存在性」的弱形式已在以下情形证明（`Extension.lean`）：
`k = 0` 的任意可测 `U`（`ext_extension_exists_zero`，零延拓）、闭半空间与开半空间上的
任意 `k ≥ 1` 与任意 `p`（`ext_extension_exists_halfSpace` /
`ext_extension_exists_halfSpace_open`）。据此本文件新增了**无条件**定理
`cbApprox_of_isC1Boundary_zero`（`k = 0`）。一般有界 `C¹` 区域的 `k ≥ 1` 情形仍恰好缺
**一条**链式法则——拉平坐标卡下的 `MemWkpOn` 拉回 / 推前；其 `k = 1` 情形的可行路线已在
`Extension.extension_exists` 文档末尾记录。
另新增 `cb_memWkpOn_univ_of_tsupport_subset`：若 `tsupport u ⊆ U`，则 `MemWkpOn p k U u`
直接给出 `MemWkpOn p k Set.univ u`——这是扩张定理中**不需要**拉平坐标卡的
「内部片」（边界片仍需上述链式法则）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 1600000

set_option linter.unusedVariables false

/-! ## 1. 试验函数密度的开集版本 -/

/-- **变分法基本引理（开集版本）**。

设 `U` 开、`g` 局部可积。若 `g` 与一切支撑含于 `U` 的试验函数的积分都为零，
则 `g = 0` 于 `U` 上几乎处处。

证明：取 `ms_exists_cutoff` 给出的截断 `ζ_k`（`C^∞`、紧支撑、
`tsupport (ζ_k) ⊆ U`、`ζ_k = 1` 于紧集 `msExh U k` 上）。对任意试验函数 `ψ`，
`ζ_k ψ` 仍是支撑含于 `U` 的试验函数，故 `∫ (g ζ_k) ψ = 0`；由全局版本的
基本引理（`ae_eq_zero_of_forall_integral_mul_eq_zero`）得 `g ζ_k = 0` a.e.，
于是在 `msExh U k` 上 `g = 0` a.e.。而 `⋃_k msExh U k = U`
（`msExh_mem_interior`），故 `g = 0` a.e. 于 `U`。 -/
theorem cb_ae_eq_zero_of_forall_integral_mul_eq_zero_of_isOpen
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LocallyIntegrable g volume)
    (h : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ → tsupport φ ⊆ U → ∫ x, g x * φ x = 0) :
    g =ᵐ[volume.restrict U] 0 := by
  classical
  obtain ⟨ζ, hζd, hζc, hζt, -, -, hζone⟩ := ms_exists_cutoff (n := n) hUo
  -- 第一步：每个 `g * ζ_k` 都与一切试验函数的积分为零，故 a.e. 为零。
  have hprod : ∀ k : ℕ, g * ζ k =ᵐ[volume] 0 := by
    intro k
    refine ae_eq_zero_of_forall_integral_mul_eq_zero (hg.mul_continuous (hζd k).continuous) ?_
    intro ψ hψ hc
    have hphi : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ζ k x * ψ x) := (hζd k).mul hψ
    have hcphi : HasCompactSupport (fun x => ζ k x * ψ x) := hc.mul_left (f := ζ k) (f' := ψ)
    have hsupp : tsupport (fun x => ζ k x * ψ x) ⊆ U :=
      (tsupport_mul_subset_left (f := ζ k) (g := ψ)).trans (hζt k)
    have h0 := h (fun x => ζ k x * ψ x) hphi hcphi hsupp
    simpa only [Pi.mul_apply, mul_assoc] using h0
  -- 第二步：在每个紧集 `msExh U k` 上 `g = 0` a.e.。
  have hnull : ∀ k : ℕ, g =ᵐ[volume.restrict (msExh U k)] 0 := by
    intro k
    have hmeas : MeasurableSet (msExh U k) := (msExh_isCompact U k).isClosed.measurableSet
    have hz : (volume.restrict (msExh U k)) {x : EuclideanSpace ℝ (Fin n) | g x * ζ k x ≠ 0} = 0 := by
      simpa using (ae_iff.mp ((hprod k).filter_mono (ae_mono Measure.restrict_le_self)))
    have hz' : volume ({x : EuclideanSpace ℝ (Fin n) | g x * ζ k x ≠ 0} ∩ msExh U k) = 0 := by
      rwa [Measure.restrict_apply' hmeas] at hz
    have h1 : volume ({x : EuclideanSpace ℝ (Fin n) | g x ≠ 0} ∩ msExh U k) = 0 := by
      refine measure_mono_null (s := {x : EuclideanSpace ℝ (Fin n) | g x ≠ 0} ∩ msExh U k) ?_ hz'
      intro x hx
      obtain ⟨hxg, hxmem⟩ := hx
      refine ⟨?_, hxmem⟩
      show g x * ζ k x ≠ 0
      rw [hζone k x hxmem, mul_one]
      exact hxg
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hmeas]
    simpa using h1
  -- 第三步：`⋃_k msExh U k = U`，故 `g = 0` a.e. 于 `U`。
  have hcover : {x : EuclideanSpace ℝ (Fin n) | g x ≠ 0} ∩ U ⊆
      ⋃ k, {x : EuclideanSpace ℝ (Fin n) | g x ≠ 0} ∩ msExh U k := by
    intro x hx
    obtain ⟨hxne, hxU⟩ := hx
    obtain ⟨k, hk⟩ := msExh_mem_interior hUo hxU
    exact Set.mem_iUnion.2 ⟨k, ⟨hxne, interior_subset hk⟩⟩
  have hUnull : volume ({x : EuclideanSpace ℝ (Fin n) | g x ≠ 0} ∩ U) = 0 := by
    refine measure_mono_null hcover (measure_iUnion_null (fun k => ?_))
    have h1 : (volume.restrict (msExh U k)) {x : EuclideanSpace ℝ (Fin n) | g x ≠ 0} = 0 := by
      simpa using (ae_iff.mp (hnull k))
    rwa [Measure.restrict_apply' (msExh_isCompact U k).isClosed.measurableSet] at h1
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hUo.measurableSet]
  simpa using hUnull

/-! ## 2. 弱导数在开集上的局部性 -/

/-- **一阶弱导数在开集上的局部性**。

若 `u = v` a.e. 于开集 `U`，且 `g`、`h` 分别是 `u`、`v` 沿 `i` 方向的弱导数，
则 `g = h` a.e. 于 `U`。

证明：对一切支撑含于 `U` 的试验函数 `φ`，`∂ᵢφ` 的支撑也含于 `U`
（`tsupport_fderiv_apply_subset`），故 `∫ u ∂ᵢφ = ∫ v ∂ᵢφ`；两次分部积分给出
`∫ (g - h) φ = 0`，再用开集版本的基本引理。 -/
theorem cb_hasWeakDeriv_ae_eq_on_open
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u v g h : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h₁ : HasWeakDeriv u g i) (h₂ : HasWeakDeriv v h i)
    (huv : u =ᵐ[volume.restrict U] v) :
    g =ᵐ[volume.restrict U] h := by
  classical
  have hdiff : LocallyIntegrable (fun x => g x - h x) volume := h₁.2.1.sub h₂.2.1
  have hcond : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ → tsupport φ ⊆ U → ∫ x, (g x - h x) * φ x = 0 := by
    intro φ hφ hc hsupp
    -- `u` 与 `v` 在 `∂ᵢφ` 的支撑上 a.e. 相等
    have huv' : ∀ᵐ x ∂volume, x ∈ U → u x = v x := by
      rw [← ae_restrict_iff' hUo.measurableSet]
      exact huv
    have hpt : (fun x => u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
        =ᵐ[volume] fun x => v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
      filter_upwards [huv'] with x hx
      by_cases hmem : x ∈ tsupport φ
      · rw [hx (hsupp hmem)]
      · have hzero : (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
          have hnot : x ∉ Function.support
              (fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) := by
            intro hcon
            exact hmem ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1))
              (subset_tsupport _ hcon))
          exact Function.notMem_support.mp hnot
        rw [hzero, mul_zero, mul_zero]
    have heq : ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        = ∫ x, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := integral_congr_ae hpt
    have e1 := h₁.integral_eq_neg hφ hc
    have e2 := h₂.integral_eq_neg hφ hc
    have i1 : Integrable fun x => g x * φ x := by
      simpa only [smul_eq_mul] using
        h₁.2.1.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
    have i2 : Integrable fun x => h x * φ x := by
      simpa only [smul_eq_mul] using
        h₂.2.1.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
    have hsplit : ∫ x, (g x - h x) * φ x = (∫ x, g x * φ x) - ∫ x, h x * φ x := by
      rw [show (fun x => (g x - h x) * φ x)
          = (fun x => g x * φ x) - (fun x => h x * φ x) from by
        funext x
        simp only [Pi.sub_apply]
        ring]
      exact integral_sub i1 i2
    have hgrev : ∫ x, g x * φ x
        = -∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by linarith
    have hhrev : ∫ x, h x * φ x
        = -∫ x, v x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by linarith
    rw [hsplit, hgrev, hhrev, heq]
    ring
  have hzero := cb_ae_eq_zero_of_forall_integral_mul_eq_zero_of_isOpen hUo hdiff hcond
  filter_upwards [hzero] with x hx
  have hx' : g x - h x = 0 := by simpa using hx
  linarith

/-- **迭代弱导数在开集上的局部性**：`u = v` a.e. 于开集 `U` 时，
`D^α u` 与 `D^α v` 也在 `U` 上 a.e. 相等。

证明：对 `α` 归纳。`α = i :: is` 时先用归纳假设得两个 `D^{is}` 导数在 `U` 上
a.e. 相等，再把 `cb_hasWeakDeriv_ae_eq_on_open` 用于它们。 -/
theorem cb_hasWeakDerivMulti_ae_eq_on_open
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (huv : u =ᵐ[volume.restrict U] v) :
    ∀ {is : MultiIndex n} {g h : EuclideanSpace ℝ (Fin n) → ℝ},
      HasWeakDerivMulti u is g → HasWeakDerivMulti v is h → g =ᵐ[volume.restrict U] h
  | [], g, h, h₁, h₂ => by
      rw [show g = u from h₁, show h = v from h₂]
      exact huv
  | _ :: is, g, h, h₁, h₂ => by
      obtain ⟨g', hg', hg⟩ := h₁
      obtain ⟨h', hh', hh⟩ := h₂
      exact cb_hasWeakDeriv_ae_eq_on_open hUo hg hh
        (cb_hasWeakDerivMulti_ae_eq_on_open hUo huv hg' hh')

/-! ## 3. 有全局延拓时的整体逼近 -/

/-- **有全局 `W^{k,p}(ℝⁿ)` 延拓时的「直到边界光滑」逼近**。

设 `U` 开、`1 ≤ p < ∞`、`u ∈ W^{k,p}(U)`，并设 `u` 有一个全局延拓
`ũ ∈ W^{k,p}(ℝⁿ)`（即 `ũ = u` 于 `U` 上逐点成立）。则存在**全空间** `C^∞` 的
`uₘ`，使 `uₘ ∈ W^{k,p}(U)` 且各阶弱导数在 `L^p(U)` 中收敛。

证明：取 `uₘ := η_{1/(m+1)} * ũ`（磨光核的平移版本）。
* 全空间光滑：`mollify_contDiff`；
* `uₘ ∈ W^{k,p}(U)`：`D^α uₘ = η * D^α ũ`（`approx_hasWeakDerivMulti_mollify`），
  磨光是 `L^p` 压缩（`lpTools_eLpNorm_mollify_le`），再限制到 `U`；
* 收敛：`D^α uₘ = η * D^α ũ → D^α ũ` 于 `L^p(ℝⁿ)`（`mollify_tendsto_Lp'`），
  而 `D^α ũ = D^α u` a.e. 于 `U`（局部性，第 2 步）。 -/
theorem cbApprox_of_extension {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u)
    {ũ : EuclideanSpace ℝ (Fin n) → ℝ} (hũ : MemWkpOn p k Set.univ ũ)
    (hũu : Set.EqOn ũ u U) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (uₘ m)) ∧
      (∀ m, MemWkpOn p k U (uₘ m)) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g, HasWeakDerivMulti u α g ∧
        Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
          (volume.restrict U)) atTop (nhds 0) := by
  classical
  have hũLI : LocallyIntegrable ũ volume := by
    obtain ⟨g, hg, hl⟩ := hũ [] (Nat.zero_le _)
    rw [show g = ũ from hg] at hl
    simpa using hl.locallyIntegrable hp1
  have hεpos : ∀ m : ℕ, (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := fun m => by positivity
  have hεtend : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall hεpos⟩
  have huv : u =ᵐ[volume.restrict U] ũ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
    filter_upwards with x hx
    exact (hũu hx).symm
  refine ⟨fun m => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) ũ, ?_, ?_, ?_⟩
  · intro m
    exact mollify_contDiff hũLI _ (hεpos m)
  · intro m α hα
    obtain ⟨G, hG, hGmem⟩ := hũ α hα
    have hGmem' : MemLp G p volume := by simpa using hGmem
    have hmG : MemLp (mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) G) p volume :=
      lt_of_le_of_lt (lpTools_eLpNorm_mollify_le _ (hεpos m) hp1 hp hGmem') hGmem'
    exact ⟨mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) G,
      approx_hasWeakDerivMulti_mollify α hG _ (hεpos m),
      hmG.mono_measure Measure.restrict_le_self⟩
  · intro α hα
    obtain ⟨g, hg, -⟩ := hu α hα
    obtain ⟨G, hG, hGmem⟩ := hũ α hα
    have hGmem' : MemLp G p volume := by simpa using hGmem
    have hgG : g =ᵐ[volume.restrict U] G :=
      cb_hasWeakDerivMulti_ae_eq_on_open hUo huv hg hG
    refine ⟨g, hg, ?_⟩
    have hconv := (mollify_tendsto_Lp' (n := n) hp1 hp hGmem').comp hεtend
    have hconv' : Tendsto (fun m : ℕ => eLpNorm (fun x =>
        mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) G x - G x) p volume)
        atTop (nhds 0) := by
      refine hconv.congr' (Eventually.of_forall (fun m => ?_))
      simp only [Function.comp_apply, lpToolsMollify_of_pos (hεpos m)]
    rw [ENNReal.tendsto_nhds_zero] at hconv' ⊢
    intro a ha
    filter_upwards [hconv' a ha] with m hm
    have hiter : iterDeriv (mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) ũ) α
        = mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) G :=
      approx_iterDeriv_mollify α hG _ (hεpos m)
    rw [hiter]
    have heqae : (fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) G x - g x)
        =ᵐ[volume.restrict U]
        fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) G x - G x := by
      filter_upwards [hgG] with x hx
      rw [hx]
    calc eLpNorm (fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) G x - g x) p
          (volume.restrict U)
        = eLpNorm (fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) G x - G x) p
            (volume.restrict U) := eLpNorm_congr_ae heqae
      _ ≤ eLpNorm (fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) G x - G x) p
            volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ a := hm

/-! ## 4. 半空间 -/

/-- **半空间的「直到边界光滑」逼近**（Evans §5.3.3 的平直模型）。

设 `H = {x | 0 ≤ x t}`（`t = lastCoord` 为法向坐标），`1 ≤ p < ∞`，
`u ∈ W^{k,p}(H)`。则存在全空间 `C^∞` 的 `uₘ`，使
`uₘ → u` 于 `W^{k,p}(H)`（逐多指标），且 `uₘ ∈ W^{k,p}(H)`。
特别地 `uₘ` 在 `closure H = H` 的邻域上光滑，故 `uₘ` 可视为 `C^∞(H̄)` 中元素。

* `k ≥ 1`：`exists_reflectHalfSpace_memWkp` 给出全局延拓
  `ũ ∈ W^{k,p}(ℝⁿ)`（沿法向用 `∑_j c_j u(x', -t/(j+1))` 反射，系数由
  Vandermonde 条件 `∑_j c_j (-1/(j+1))^l = 1`（`l ≤ k-1`）确定，
  保证跨过边界时直到 `k-1` 阶导数连续），再走 `cbApprox_of_extension`；
  由于 `H` 不是开集，该定理施于开半空间 `interior H = {0 < x t}`，
  最后用「`H` 与 `interior H` 只差坐标超平面」把 `L^p` 范数搬回 `H`。
* `k = 0`：零延拓 `H.indicator u ∈ L^p(ℝⁿ)` 即全局延拓。 -/
theorem cbApprox_halfSpace [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p k {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} u) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (uₘ m)
        (closure {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))})) ∧
      (∀ m, MemWkpOn p k {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} (uₘ m)) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g, HasWeakDerivMulti u α g ∧
        Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
          (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}))
          atTop (nhds 0) := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) :=
    {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} with hH
  have hεpos : ∀ m : ℕ, (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := fun m => by positivity
  have hεtend : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall hεpos⟩
  have hHmeas : MeasurableSet H :=
    (isClosed_le continuous_const (by fun_prop :
      Continuous fun x : EuclideanSpace ℝ (Fin n) => x (lastCoord (n := n)))).measurableSet
  -- `H` 与开半空间 `interior H` 只差坐标超平面，故限制测度相同
  have hnull_diff : volume (H \ interior H) = 0 := by
    refine measure_mono_null ?_ (volume_coordHyperplane_eq_zero (lastCoord (n := n)))
    intro x hx
    have hxH : 0 ≤ x (lastCoord (n := n)) := hx.1
    have hxnot : x ∉ interior H := hx.2
    show x (lastCoord (n := n)) = 0
    by_contra hne
    have hpos : 0 < x (lastCoord (n := n)) := lt_of_le_of_ne hxH (Ne.symm hne)
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))} :=
      isOpen_lt continuous_const (by fun_prop)
    have hsub : {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))} ⊆ H := by
      intro y hy
      have hy' : 0 < y (lastCoord (n := n)) := hy
      exact le_of_lt hy'
    exact hxnot (interior_maximal hsub hopen hpos)
  have hHae : H =ᵐ[volume] interior H := by
    rw [← measure_symmDiff_eq_zero_iff]
    refine measure_mono_null ?_ hnull_diff
    intro x hx
    rcases (show x ∈ H \ interior H ∨ x ∈ interior H \ H from hx) with h | h
    · exact h
    · exact absurd (interior_subset h.1) h.2
  have hrestr : volume.restrict H = volume.restrict (interior H) :=
    Measure.restrict_congr_set hHae
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · -- `k = 0`：零延拓的磨光
    subst hk0
    have hu_mem : MemLp u p (volume.restrict H) := by
      obtain ⟨g, hg, hmem⟩ := hu [] (Nat.zero_le _)
      rwa [show g = u from hg] at hmem
    have hf_mem : MemLp (H.indicator u) p volume := by
      rw [memLp_indicator_iff_restrict hHmeas.nullMeasurableSet]
      exact hu_mem
    have hfLI : LocallyIntegrable (H.indicator u) volume := hf_mem.locallyIntegrable hp1
    have hfae : (H.indicator u) =ᵐ[volume.restrict H] u := by
      filter_upwards [ae_restrict_mem hHmeas] with x hx
      exact Set.indicator_of_mem hx u
    have hconv : Tendsto (fun m : ℕ => eLpNorm (fun x =>
        mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) (H.indicator u) x
          - H.indicator u x) p volume) atTop (nhds 0) := by
      have h := (mollify_tendsto_Lp' (n := n) hp1 hp hf_mem).comp hεtend
      refine h.congr' (Eventually.of_forall (fun m => ?_))
      simp only [Function.comp_apply, lpToolsMollify_of_pos (hεpos m)]
    refine ⟨fun m => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) (H.indicator u), ?_, ?_, ?_⟩
    · intro m
      exact (mollify_contDiff hfLI _ (hεpos m)).contDiffOn
    · intro m α hα
      have hα' : α = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hα)
      subst hα'
      have hm : MemLp (mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) (H.indicator u)) p volume :=
        lt_of_le_of_lt (lpTools_eLpNorm_mollify_le _ (hεpos m) hp1 hp hf_mem) hf_mem
      exact ⟨_, rfl, hm.mono_measure Measure.restrict_le_self⟩
    · intro α hα
      have hα' : α = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hα)
      subst hα'
      refine ⟨u, rfl, ?_⟩
      rw [ENNReal.tendsto_nhds_zero] at hconv ⊢
      intro a ha
      filter_upwards [hconv a ha] with m hm
      have heqae : (fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) (H.indicator u) x
            - u x)
          =ᵐ[volume.restrict H]
          fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) (H.indicator u) x
            - H.indicator u x := by
        filter_upwards [hfae] with x hx
        rw [hx]
      calc eLpNorm (fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) (H.indicator u) x
            - u x) p (volume.restrict H)
          = eLpNorm (fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) (H.indicator u) x
              - H.indicator u x) p (volume.restrict H) := eLpNorm_congr_ae heqae
        _ ≤ eLpNorm (fun x => mollify (n := n) (((m : ℝ) + 1)⁻¹) (hεpos m) (H.indicator u) x
              - H.indicator u x) p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
        _ ≤ a := hm
  · -- `k ≥ 1`：反射得到全局延拓
    have hk1 : 1 ≤ k := hkpos
    have hu' : MemWkpOn p (k - 1 + 1) H u := by
      rwa [Nat.sub_add_cancel hk1]
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_reflectHalfSpace_memWkp (n := n) (m := k - 1) (p := p) hu'
    have hc_mem' : MemWkpOn p k Set.univ (reflectHalfSpace (k - 1) c u) := by
      rwa [Nat.sub_add_cancel hk1] at hc_mem
    have hHopen_int : IsOpen (interior H) := isOpen_interior
    have hu_int : MemWkpOn p k (interior H) u := MemWkpOn.mono_set interior_subset hu
    have hc_eq_int : Set.EqOn (reflectHalfSpace (k - 1) c u) u (interior H) :=
      fun x hx => hc_eq (interior_subset hx)
    obtain ⟨uₘ, hcd, hmem, hconv⟩ :=
      cbApprox_of_extension hHopen_int hp1 hp hu_int hc_mem' hc_eq_int
    refine ⟨uₘ, fun m => (hcd m).contDiffOn, ?_, ?_⟩
    · intro m α hα
      obtain ⟨g, hg, hgl⟩ := hmem m α hα
      exact ⟨g, hg, by rwa [← hrestr] at hgl⟩
    · intro α hα
      obtain ⟨g, hg, hgconv⟩ := hconv α hα
      exact ⟨g, hg, by rwa [← hrestr] at hgconv⟩

/-! ## 5. 半空间内的子开集 -/

/-- **半空间内开集的「直到边界光滑」逼近**。

设 `U ⊆ H` 开（如 `U = H ∩ B(0,R)`），`u ∈ W^{k,p}(H)`。上半空间的逼近序列
（`cbApprox_halfSpace`）全空间光滑，限制到 `U` 即得 `W^{k,p}(U)` 中的逼近，
且仍在 `closure U` 的邻域上光滑。

这是 Evans 定理 3 在半空间局部片上的形式：一般 `C¹` 区域用有限拉平坐标卡
覆盖边界后，每片都由本定理处理（组装缺口见文件头的说明）。 -/
theorem cbApprox_halfSpace_subset [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U)
    (hUH : U ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))})
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p k {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} u) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (uₘ m) (closure U)) ∧
      (∀ m, MemWkpOn p k U (uₘ m)) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g, HasWeakDerivMulti u α g ∧
        Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
          (volume.restrict U)) atTop (nhds 0) := by
  obtain ⟨uₘ, hcd, hmem, hconv⟩ := cbApprox_halfSpace (n := n) hp1 hp hu
  refine ⟨uₘ, fun m => (hcd m).mono (closure_mono hUH), ?_, ?_⟩
  · intro m
    exact MemWkpOn.mono_set hUH (hmem m)
  · intro α hα
    obtain ⟨g, hg, hgconv⟩ := hconv α hα
    refine ⟨g, hg, ?_⟩
    have hle : ∀ m, eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p (volume.restrict U)
        ≤ eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
            (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}) :=
      fun m => eLpNorm_mono_measure _
        (Measure.restrict_mono hUH le_rfl)
    rw [ENNReal.tendsto_nhds_zero] at hgconv ⊢
    intro a ha
    filter_upwards [hgconv a ha] with m hm
    exact (hle m).trans hm

/-! ## 6. 一般有界 `C¹` 区域（以扩张定理为假设） -/

/-- **一般有界 `C¹` 区域上的定理（把扩张定理当作假设）**。

Evans 定理 3 的完整陈述：设 `U` 有界开、`∂U` 为 `C¹`、`1 ≤ p < ∞`、
`u ∈ W^{k,p}(U)`，并设 `u` 有**全局** `W^{k,p}(ℝⁿ)` 延拓
（Evans §5.4 扩张定理的结论）。则存在全空间 `C^∞` 的 `uₘ`，使
`uₘ ∈ W^{k,p}(U)` 且 `uₘ → u` 于 `W^{k,p}(U)`。

本库唯一缺的输入是 `Extension.extension_exists`（目前尚未证明）：
该定理只需给出 `∃ ũ, MemWkpOn p k Set.univ ũ ∧ Set.EqOn ũ u U`
（不需要 `Extension.extension_exists` 陈述中的范数估计），本定理即为无条件形式。
组装缺口与原因的完整说明见文件头。 -/
theorem cbApprox_of_isC1Boundary [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : IsC1Boundary U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u)
    (hext : ∃ ũ : EuclideanSpace ℝ (Fin n) → ℝ, MemWkpOn p k Set.univ ũ ∧ Set.EqOn ũ u U) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (uₘ m)) ∧
      (∀ m, MemWkpOn p k U (uₘ m)) ∧
      ∀ α : MultiIndex n, α.length ≤ k → ∃ g, HasWeakDerivMulti u α g ∧
        Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
          (volume.restrict U)) atTop (nhds 0) :=
  cbApprox_of_extension (ũ := hext.choose) hUo hp1 hp hu hext.choose_spec.1 hext.choose_spec.2
/-! ## 扩张定理的「内部片」：紧支集落在 `U` 内时零延拓即全局 `W^{k,p}` -/

/-- **紧支集落在 `U` 内部的 `W^{k,p}(U)` 函数自动属于 `W^{k,p}(ℝⁿ)`**。

这是 Evans 扩张定理（`Extension.extension_exists`）中**不需要**拉平坐标卡的那一片：
若 `tsupport u ⊆ U`，则 `u = 0` 于开集 `Ω = (tsupport u)ᶜ ⊇ Uᶜ`，于是各阶弱导数
`D^α u` 也几乎处处为零于 `Ω`（弱导数在开集上的局部性，
`cb_hasWeakDerivMulti_ae_eq_on_open`），从而 `D^α u` 的 `Lᵖ` 质量全部落在 `U` 上，
`MemLp (D^α u) p (volume.restrict U)` 可以换成 `MemLp (D^α u) p volume`。

结论的用法：把 `ũ` 取成 `u` 本身，即得「支集远离边界」情形的全局扩张
`∃ ũ, MemWkpOn p k Set.univ ũ ∧ Set.EqOn ũ u U`。一般 `C¹` 区域的扩张由
「内部片（本引理）+ 边界片（拉平坐标卡 + 半空间反射）」经单位分解拼成。 -/
theorem cb_memWkpOn_univ_of_tsupport_subset {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p k U u) (hsub : tsupport u ⊆ U) :
    MemWkpOn p k Set.univ u := by
  intro is his
  obtain ⟨g, hg, hl⟩ := hu is his
  have hΩo : IsOpen ((tsupport u)ᶜ) := (isClosed_tsupport u).isOpen_compl
  have hpt : ∀ x ∈ (tsupport u)ᶜ, u x = 0 := by
    intro x hx
    by_contra h
    exact hx (subset_tsupport u (Function.mem_support.mpr h))
  have hu0 : u =ᵐ[volume.restrict ((tsupport u)ᶜ)] (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩo.measurableSet]
    filter_upwards with x hx using hpt x hx
  have hg0 : g =ᵐ[volume.restrict ((tsupport u)ᶜ)] (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
    cb_hasWeakDerivMulti_ae_eq_on_open hΩo hu0 hg (hasWeakDerivMulti_zero is)
  have hUc_le : volume.restrict (Uᶜ) ≤ volume.restrict ((tsupport u)ᶜ) :=
    Measure.restrict_mono (Set.compl_subset_compl.mpr hsub) le_rfl
  have hUc : g =ᵐ[volume.restrict (Uᶜ)] (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
    hg0.filter_mono (ae_mono hUc_le)
  have hmemUc : MemLp g p (volume.restrict (Uᶜ)) :=
    (memLp_congr_ae hUc.symm).mp MemLp.zero
  have hfull : MemLp g p (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ,
      ← Measure.restrict_add_restrict_compl (μ := volume) (s := U) hU]
    exact MemLp.add_measure hl hmemUc
  exact ⟨g, hg, hfull⟩

/-- **`k = 0` 时一般有界 `C¹` 区域上的「直到边界光滑」逼近（无条件）**。

`k = 0` 时全局扩张总存在（`Extension.ext_extension_exists_zero`：零延拓
`U.indicator u ∈ Lᵖ(ℝⁿ)`），故 `cbApprox_of_isC1Boundary` 的扩张假设可以消去。
于是对 `k = 0`、任意有界开集 `U` 本定理无条件成立。 -/
theorem cbApprox_of_isC1Boundary_zero [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : IsC1Boundary U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 0 U u) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (uₘ m)) ∧
      (∀ m, MemWkpOn p 0 U (uₘ m)) ∧
      ∀ α : MultiIndex n, α.length ≤ 0 → ∃ g, HasWeakDerivMulti u α g ∧
        Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
          (volume.restrict U)) Filter.atTop (nhds 0) :=
  cbApprox_of_isC1Boundary hUo hUb hC1 hp1 hp hu
    (ext_extension_exists_zero hUo.measurableSet hu)

/-- **`k = 1` 时一般有界 `C¹` 区域上的「直到边界光滑」逼近（无条件）**。

`cbApprox_of_isC1Boundary` 把 Evans §5.4 扩张定理当作假设 `hext`。当 `k = 1` 且
`p ≠ ⊤` 时该假设可以消去：`ExtensionExists.extension_exists` 对一个有界开、`∂U` 为
`C¹` 的区域上任意 `u ∈ W^{1,p}(U)` 无条件给出全局延拓
`ũ ∈ W^{1,p}(ℝⁿ)`（`ũ = u` 于 `U`）。于是 `CbarDensity.cbApprox_of_extension`
直接给出 `C^∞` 逼近序列。

与 `cbApprox_of_isC1Boundary_zero`（`k = 0`，用零延拓）平行；这两条合起来覆盖了
`k = 0` 与 `k = 1`（任意有限 `p`）的无条件情形。 -/
theorem cbApprox_of_isC1Boundary_one [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : IsC1Boundary U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 U u) :
    ∃ uₘ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (uₘ m)) ∧
      (∀ m, MemWkpOn p 1 U (uₘ m)) ∧
      ∀ α : MultiIndex n, α.length ≤ 1 → ∃ g, HasWeakDerivMulti u α g ∧
        Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
          (volume.restrict U)) Filter.atTop (nhds 0) :=
  cbApprox_of_isC1Boundary hUo hUb hC1 hp1 hp hu
    (extension_exists hUo hUb hC1 hp1 hp hu)

end LeanProject.PDE
