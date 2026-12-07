import MathNote.PDE.Ch05.S09k_Commute

/-!
# 第 5 章 §9 定理 4：`Step 2` 的一阶部分（第 32–34、37 条）与 `Step 3`（第 33 条）

对应 LaTeX：`contents/Chapter-05/section-09.tex`
（`theorem:ch05-更好空间映射`，L327–379；`Step 2` L358–370、`Step 3` L372–376）。

## 一、`Step 2` 的一阶部分：`t ↦ ‖Dū(t)‖²` 的能量恒等式

笔记 L360–362 写 `d/dt ∫_V |Dū|² = 2∫_V Dū·Dū' = -2∫_V Δū·ū'`。第 32、34、37 条
指出这条链的三处问题：`ū` 不会因 `u` 光滑而跨界面光滑（第 32 条）；要对 `t` 积分须有
`t ↦ ∫|Dū|²` 的绝对连续性（第 34 条）；而 `Dū'` 在 `m = 0` 这一层**不存在**
（第 37 条），故中间那个等号只能在**配对层**理解。§1 按第 37 条把这一串拆成三步
（`S` 是 `∂ᵢ` 的抽象替身，配对层的一切代数内容都在这里）：

| 步骤 | 数学内容 | Lean 声明 |
|---|---|---|
| (a) | `t ↦ ⟪y, ū(t)⟫` 绝对连续，导数为 `⟪y, ū'(t)⟫` | `exists_AC_pairing` |
| (b) | `t ↦ ‖Sū(t)‖²` 绝对连续，导数为 `2⟪Sū', Sū⟫` | `exists_AC_norm_sq_clm` |
| (c) | `S` 斜伴随时 `2⟪Sv, Su⟫ = -2⟪S²u, v⟫` | `exists_AC_norm_sq_clm_skew` |

(a) 就是把 `⟨(∂ᵢū)', ψ⟩ = -⟨ū', ∂ᵢψ⟩` 说清楚：左边的 `(∂ᵢū)'` 不是 `L²` 函数，
而是配对 `t ↦ ⟪ψ, ū(t)⟫` 的导数。(c) 是「把 `∂ᵢ` 从 `ū'` 移到 `ū` 上」：
`Sᵢ²` 只作用在 `ū` 上，故只需要 `ū(t) ∈ H²`（第 37 条强调的正是不需要 `Dū'` 存在）；
对 `S = ∂ᵢ` 取和即笔记的 `-2∫_V Δū·ū'`（`∑ᵢ Sᵢ² = Δ`）。

## 二、`Step 3`（第 33 条）：把 `m = 0` 的结论逐个用于 `v = D^α u`

第 33 条指出 `Step 3` 原文只导出 (ii)（极大值估计），(i)（`u ∈ C([0,T];H^{m+1}(U))`）
不能由 (ii) 推出。修正的实质是：`m = 0` 的结论逐个用于 `v = D^αu`（`|α| ≤ m`），
取**有限个**零测集之并（`α` 只有有限多个），并验证重新定义后 `u` 的各阶空间弱导数
恰为这些连续代表元。§2 的交付：

* `hkFamENorm`：给定各级代表元时的 `H^k` 半范数 `∑_γ ‖D^γw‖_{L²(Ω)}`；
* `hkFamENorm_eq_hmENorm`：这族代表元确实是 `w` 的弱导数时，它等于库里的 `hmENorm`
  —— 这就是「验证各阶弱导数恰为这些代表元」那一步的形式内容；
* `step3_continuity`：逐 `α` 的 `L²` 连续性拼成 `MemCTimeHm Ω T (m+1) ũ`（(i)）；
* `step3_bound`：逐 `α` 的极大值估计求和（(ii)）。
`step3_continuity` / `step3_bound` 的假设 `hder`（「`W γ t` 就是 `ũ t` 的 `γ` 阶弱导数」，
对**每个** `t` 成立）与 `hcont`（各类在 `t` 上连续）是 `Step 2` 逐 `α` 的输出接口：
`hcont` 由 `Step 2` 直接给出；`hder` 只在 a.e. `t` 处由 `Step 2` 给出，逐点处要靠
「代表元连续 ⟹ 弱导数关系对极限封闭」补上 —— 本库的 `HasWeakDerivMulti` 是全空间谓词、
而给定的是 `L²(Ω)` 收敛，故此处把 `hder` 作为接口保留。
-/

set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

/-! ## 1. `Step 2` 一阶部分的配对层（第 37 条）

`X` 是 `L²(ℝⁿ)` 的抽象替身；`S : X →L[ℝ] X` 是「`∂ᵢ`（经磨光/差商截断后）」的有界模型。
`Step 2` 的严格证明要在最后取极限，本节的 (a)(b)(c) 是不含极限步骤的全部代数内容。 -/

section PairingClm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- **连续线性算子的像仍属于 `L²(0,T;X)`**：`‖S (u t)‖ ≤ ‖S‖ ‖u t‖`。 -/
theorem memLpTime_clm {T : ℝ} {u : ℝ → X} (hu : MemLpTime 2 T u) (S : X →L[ℝ] X) :
    MemLpTime 2 T (fun t => S (u t)) := by
  have hsm : AEStronglyMeasurable (fun t => S (u t))
      (volume.restrict (Set.Ioo 0 T)) :=
    S.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
  refine MemLp.of_le_mul (c := ‖S‖) hu.norm hsm (Filter.Eventually.of_forall fun t => ?_)
  simpa only [norm_norm] using S.le_opNorm (u t)

/-- **时间弱导数推过连续线性算子**（`S09k` 的 `HasWeakDerivTime.map_clm` 的包装）。 -/
theorem hasWeakDerivTime_clm {T : ℝ} {u v : ℝ → X}
    (hu : MemLpTime 2 T u) (hv : MemLpTime 2 T v) (h : HasWeakDerivTime T u v)
    (S : X →L[ℝ] X) :
    HasWeakDerivTime T (fun t => S (u t)) (fun t => S (v t)) :=
  HasWeakDerivTime.map_clm hu hv h S

end PairingClm

section PairingLayer

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **第 37 条 (a)：配对层的绝对连续性**。

设 `v` 是 `u` 的时间弱导数，`u, v ∈ L²(0,T;X)`。则对每个 `y : X`，
`t ↦ ⟪y, u(t)⟫` 有在 `[0,T]` 上绝对连续的代表元 `U`，且
`U t = U s + ∫_s^t ⟪y, v(τ)⟫ dτ`。

把 `y` 取成 `D^{α.reverse}ψ`（`ψ ∈ C_c^∞`）、`u` 取成 `ū`、`v` 取成 `ū'`，
就是笔记里 `⟨(∂ᵢū)', ψ⟩ = -⟨ū', ∂ᵢψ⟩` 的严格含义：左边的 `(∂ᵢū)'` 不是某个 `L²` 函数，
而是配对 `t ↦ ⟪ψ, ū(t)⟫` 的导数。 -/
theorem exists_AC_pairing {T : ℝ} (hT : 0 < T) {u v : ℝ → X}
    (hu : MemLpTime 2 T u) (hv : MemLpTime 2 T v) (hderiv : HasWeakDerivTime T u v)
    (y : X) :
    ∃ U : ℝ → ℝ, MemCTime T U ∧
      (fun t => ⟪y, u t⟫) =ᵐ[volume.restrict (Set.Ioo 0 T)] U ∧
      AbsolutelyContinuousOnInterval U 0 T ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        U t = U s + ∫ τ in s..t, ⟪y, v τ⟫ := by
  -- 弱导数推过连续线性泛函 `· ↦ ⟪y, ·⟫`
  have hL : HasWeakDerivTime T (fun t => ⟪y, u t⟫) (fun t => ⟪y, v t⟫) := by
    have h0 := HasWeakDerivTime.map_clm hu hv hderiv (innerSL ℝ y)
    simpa only [innerSL_apply_apply] using h0
  -- 两端的 `L²(0,T;ℝ)` 归属
  have hmemu : MemLpTime 2 T (fun t => ⟪y, u t⟫) := by
    have hsm : AEStronglyMeasurable (fun t => ⟪y, u t⟫)
        (volume.restrict (Set.Ioo 0 T)) := by
      have h := (innerSL ℝ y).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
      simpa only [innerSL_apply_apply] using h
    refine MemLp.of_le_mul (c := ‖y‖) hu.norm hsm (Filter.Eventually.of_forall fun t => ?_)
    simpa only [norm_norm] using norm_inner_le_norm (𝕜 := ℝ) y (u t)
  have hmemv : MemLpTime 2 T (fun t => ⟪y, v t⟫) := by
    have hsm : AEStronglyMeasurable (fun t => ⟪y, v t⟫)
        (volume.restrict (Set.Ioo 0 T)) := by
      have h := (innerSL ℝ y).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable
      simpa only [innerSL_apply_apply] using h
    refine MemLp.of_le_mul (c := ‖y‖) hv.norm hsm (Filter.Eventually.of_forall fun t => ?_)
    simpa only [norm_norm] using norm_inner_le_norm (𝕜 := ℝ) y (v t)
  have hW : MemW1pTime 2 T (fun t => ⟪y, u t⟫) := ⟨hmemu, ⟨_, hL, hmemv⟩⟩
  obtain ⟨U, hC, hme, hFTC, hAC, _⟩ :=
    osp_w1pTime_calculus (X := ℝ) hT (p := 2) (by norm_num) (by simp) hW hL hmemv
  exact ⟨U, hC, hme, hAC, hFTC⟩

/-- **第 37 条 (b)：`t ↦ ‖Sū(t)‖²` 的绝对连续性与能量恒等式**。

设 `v` 是 `u` 的时间弱导数，`S` 连续线性。则 `t ↦ ‖S(u t)‖²` 有绝对连续代表元 `Φ`，
`Φ t = Φ s + ∫_s^t 2⟪S v, S u⟫`。这是抽象微积分（`osp_hilbertMoreCalculus`）
用在曲线 `t ↦ S(u t)` 上的直接结果。「配对层」体现在 `S` 作用在**同一条曲线**上，
不需要 `S v` 本身是某个 `L²` 函数的空间导数。 -/
theorem exists_AC_norm_sq_clm {T : ℝ} (hT : 0 < T) {u v : ℝ → X}
    (hu : MemLpTime 2 T u) (hv : MemLpTime 2 T v) (hderiv : HasWeakDerivTime T u v)
    (S : X →L[ℝ] X) :
    ∃ Φ : ℝ → ℝ, AbsolutelyContinuousOnInterval Φ 0 T ∧
      (fun t => ‖S (u t)‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 T)] Φ ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        Φ t = Φ s + ∫ τ in s..t, 2 * ⟪S (v τ), S (u τ)⟫ := by
  have huS : MemLpTime 2 T (fun t => S (u t)) := memLpTime_clm hu S
  have hvS : MemLpTime 2 T (fun t => S (v t)) := memLpTime_clm hv S
  have hdS : HasWeakDerivTime T (fun t => S (u t)) (fun t => S (v t)) :=
    hasWeakDerivTime_clm hu hv hderiv S
  have hW : MemW1pTime 2 T (fun t => S (u t)) := ⟨huS, ⟨_, hdS, hvS⟩⟩
  obtain ⟨ut, _hC, hme, hAC, _hder, hFTC, _hbd⟩ :=
    osp_hilbertMoreCalculus (X := X) hT hW hdS hvS
  -- 由 `hme : S(u ·) =ᵐ ut` 得到全空间版本
  have hglob : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo 0 T → ut t = S (u t) :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp hme.symm
  refine ⟨fun t => ‖ut t‖ ^ 2, hAC, ?_, ?_⟩
  · filter_upwards [hme] with t ht
    rw [ht]
  · intro s t hs hst htT
    have hkey := hFTC s t hs hst htT
    -- 把 `⟪S v, ut⟫` 换成 `⟪S v, S u⟫`
    have hcongr : (∫ τ in s..t, 2 * ⟪S (v τ), ut τ⟫)
        = ∫ τ in s..t, 2 * ⟪S (v τ), S (u τ)⟫ := by
      refine intervalIntegral.integral_congr_ae ?_
      have hnull : volume ({t} : Set ℝ) = 0 := by simp
      filter_upwards [hglob, compl_mem_ae_iff.mpr hnull] with τ hτ hτt hτmem
      have hτt' : τ ≠ t := hτt
      have h1 : τ ∈ Set.Ioo 0 T := by
        rw [Set.uIoc_of_le hst] at hτmem
        exact ⟨lt_of_le_of_lt hs hτmem.1,
          lt_of_lt_of_le (lt_of_le_of_ne hτmem.2 hτt') htT⟩
      rw [hτ h1]
    change ‖ut t‖ ^ 2 = ‖ut s‖ ^ 2 + ∫ τ in s..t, 2 * ⟪S (v τ), S (u τ)⟫
    rw [hkey, hcongr]

/-- **第 37 条 (c)：斜伴随算子把导数搬到 `u` 上**。

设 `S` 斜伴随：`⟪S x, y⟫ = -⟪x, S y⟫`（对 `S = ∂ᵢ` 这就是分部积分）。则 (b) 的右端
`2⟪S v, S u⟫ = -2⟪S² u, v⟫`。对 `S = ∂ᵢ` 求和即笔记的 `-2⟪Δū, ū'⟫`：
`∑ᵢ Sᵢ² = ∑ᵢ ∂ᵢ² = Δ`，而 `Sᵢ²` 作用在**属于 `H²` 的 `ū`** 上，故不需要 `ū'`
的空间导数（这正是第 37 条强调的「`Dū'` 一般不存在」的规避方式）。 -/
theorem exists_AC_norm_sq_clm_skew {T : ℝ} (hT : 0 < T) {u v : ℝ → X}
    (hu : MemLpTime 2 T u) (hv : MemLpTime 2 T v)
    (hderiv : HasWeakDerivTime T u v) (S : X →L[ℝ] X)
    (hS : ∀ x y : X, ⟪S x, y⟫ = -⟪x, S y⟫) :
    ∃ Φ : ℝ → ℝ, AbsolutelyContinuousOnInterval Φ 0 T ∧
      (fun t => ‖S (u t)‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 T)] Φ ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        Φ t = Φ s - 2 * ∫ τ in s..t, ⟪S (S (u τ)), v τ⟫ := by
  obtain ⟨Φ, hAC, hme, hFTC⟩ := exists_AC_norm_sq_clm hT hu hv hderiv S
  refine ⟨Φ, hAC, hme, ?_⟩
  intro s t hs hst htT
  have hkey := hFTC s t hs hst htT
  -- 逐点把 `2⟪Sv, Su⟫` 写成 `-2⟪S²u, v⟫`
  have hpt : (fun τ => 2 * ⟪S (v τ), S (u τ)⟫)
      = fun τ => -(2 * ⟪S (S (u τ)), v τ⟫) := by
    funext τ
    rw [hS (v τ) (S (u τ)), real_inner_comm (v τ) (S (S (u τ)))]
    ring
  rw [hkey, hpt, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  ring

end PairingLayer

/-! ## 2. `Step 3`（第 33 条） -/

section Step3

variable [NeZero n]

/-- **给定各级代表元时的 `H^k` 半范数**：`∑_{|γ|≤k} ‖D^γ w‖_{L²(Ω)}`。 -/
noncomputable def hkFamENorm (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (W : ↥(listsUpTo (n := n) k) → EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ∑ γ : ↥(listsUpTo (n := n) k), eLpNorm (W γ) 2 (volume.restrict Ω)

omit [NeZero n] in
/-- 有限和取 `toReal`（各项有限）。 -/
theorem toReal_sum_famENorm {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {W : ↥(listsUpTo (n := n) k) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hmem : ∀ γ, MemLp (W γ) 2 (volume.restrict Ω)) :
    (∑ γ, eLpNorm (W γ) 2 (volume.restrict Ω)).toReal
      = ∑ γ, (eLpNorm (W γ) 2 (volume.restrict Ω)).toReal := by
  rw [ENNReal.toReal_sum (fun γ _ => (hmem γ).eLpNorm_lt_top.ne)]

omit [NeZero n] in
/-- `‖[f] - [g]‖_{L²(Ω)} = ‖[f - g]‖_{L²(Ω)}`（`h1ZeroLp` 层，供 `Step 3` 用）。 -/
theorem norm_h1ZeroLp_sub {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    ‖h1ZeroLp Ω f - h1ZeroLp Ω g‖ = (eLpNorm (f - g) 2 (volume.restrict Ω)).toReal := by
  rw [h1ZeroLp_eq_toLp hf, h1ZeroLp_eq_toLp hg, ← MemLp.toLp_sub hf hg, Lp.norm_toLp]

omit [NeZero n] in
/-- 弱导数对减法线性（第 33 条里对「代表元之差」用）。 -/
theorem hasWeakDerivMulti_sub {u₁ g₁ u₂ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {is : MultiIndex n} (h₁ : HasWeakDerivMulti u₁ is g₁)
    (h₂ : HasWeakDerivMulti u₂ is g₂) :
    HasWeakDerivMulti (u₁ - u₂) is (g₁ - g₂) := by
  have h := HasWeakDerivMulti.add h₁ (HasWeakDerivMulti.neg h₂)
  simpa only [sub_eq_add_neg] using h

omit [NeZero n] in
/-- **第 33 条的「验证」步：`hkFamENorm` 就是 `hmENorm`**。

若每个 `W γ` 都是 `w` 的 `γ` 阶弱导数（`HasWeakDerivMulti`），则
`∑_γ ‖W γ‖_{L²(Ω)} = ‖w‖_{H^k(Ω)}`。证明用弱导数的 a.e. 唯一性
（`HasWeakDerivMulti.ae_eq`）：库里的 `wkpENorm` 取的是另一组 `Classical.choose`
代表，与 `W γ` 只差一个零测集，而 `eLpNorm` 对 a.e. 相等不变。 -/
theorem hkFamENorm_eq_hmENorm {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {W : ↥(listsUpTo (n := n) k) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hder : ∀ γ, HasWeakDerivMulti w γ.1 (W γ))
    (hmem : ∀ γ, MemLp (W γ) 2 (volume.restrict Ω)) :
    hkFamENorm Ω k W = hmENorm Ω k w := by
  classical
  have hWk : MemHkOn k Ω w := fun is his =>
    ⟨W ⟨is, mem_listsUpTo.mpr his⟩, hder ⟨is, mem_listsUpTo.mpr his⟩,
      hmem ⟨is, mem_listsUpTo.mpr his⟩⟩
  rw [hmz_hmENorm_eq hWk, wkpENorm, hkFamENorm, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  refine eLpNorm_congr_ae ?_
  have h1 : HasWeakDerivMulti w γ.1
      (Classical.choose (hWk γ.1 (mem_listsUpTo.mp γ.2))) :=
    (Classical.choose_spec (hWk γ.1 (mem_listsUpTo.mp γ.2))).1
  exact ae_restrict_of_ae (HasWeakDerivMulti.ae_eq (hder γ) h1)

omit [NeZero n] in
/-- **第 33 条 (i)：连续性的升级**。

设 `ũ` 在每个 `t ∈ [0,T]` 处的 `|γ| ≤ m+1` 阶空间弱导数就是 `W γ t`，且每个
`t ↦ [W γ t]`（`L²(Ω)` 的类）在 `[0,T]` 上连续。则 `ũ ∈ C([0,T];H^{m+1}(Ω))`
（`MemCTimeHm`）。

证明：`H^{m+1}` 半范数在差 `ũ t - ũ t₀` 上等于 `∑_γ ‖W γ t - W γ t₀‖_{L²}`
（`hasWeakDerivMulti_sub` + `hkFamENorm_eq_hmENorm`），而后者作为 `t` 的函数在 `t₀`
连续、在 `t = t₀` 取值为 `0`，于是 ε-δ 直接给出。这里**没有**用 (ii)：有界推不出连续
（第 33 条要的正是这一点）。 -/
theorem step3_continuity {T : ℝ} {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ũ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {W : ↥(listsUpTo (n := n) (m + 1)) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hder : ∀ t ∈ Set.Icc 0 T, ∀ γ, HasWeakDerivMulti (ũ t) γ.1 (W γ t))
    (hmem : ∀ γ t, MemLp (W γ t) 2 (volume.restrict Ω))
    (hcont : ∀ γ,
      ContinuousOn (fun t => h1ZeroLp Ω (W γ t)) (Set.Icc 0 T)) :
    MemCTimeHm Ω T (m + 1) ũ := by
  classical
  constructor
  · -- 每个时刻属于 `H^{m+1}`
    intro t ht
    exact fun is his =>
      ⟨W ⟨is, mem_listsUpTo.mpr his⟩ t, hder t ht ⟨is, mem_listsUpTo.mpr his⟩,
        hmem ⟨is, mem_listsUpTo.mpr his⟩ t⟩
  · -- `H^{m+1}` 半范数下的连续性
    intro t₀ ht₀ ε hε
    -- 差的各级弱导数是代表元之差
    have hdiff : ∀ t ∈ Set.Icc 0 T,
        hkFamENorm Ω (m + 1) (fun γ => W γ t - W γ t₀)
          = hmENorm Ω (m + 1) (fun x => ũ t x - ũ t₀ x) := by
      intro t ht
      exact hkFamENorm_eq_hmENorm
        (fun γ => hasWeakDerivMulti_sub (hder t ht γ) (hder t₀ ht₀ γ))
        (fun γ => (hmem γ t).sub (hmem γ t₀))
    -- 把半范数写成 `∑_γ ‖[W γ t] - [W γ t₀]‖`
    have hnorm : ∀ t ∈ Set.Icc 0 T,
        (hmENorm Ω (m + 1) (fun x => ũ t x - ũ t₀ x)).toReal
          = ∑ γ : ↥(listsUpTo (n := n) (m + 1)),
              ‖h1ZeroLp Ω (W γ t) - h1ZeroLp Ω (W γ t₀)‖ := by
      intro t ht
      rw [← hdiff t ht, hkFamENorm,
        toReal_sum_famENorm (W := fun γ => W γ t - W γ t₀)
          (fun γ => (hmem γ t).sub (hmem γ t₀))]
      exact Finset.sum_congr rfl
        (fun γ _ => (norm_h1ZeroLp_sub (hmem γ t) (hmem γ t₀)).symm)
    -- 那个和作为 `t` 的函数在 `t₀` 连续，且取值 `0`
    set F : ℝ → ℝ := fun t => ∑ γ : ↥(listsUpTo (n := n) (m + 1)),
      ‖h1ZeroLp Ω (W γ t) - h1ZeroLp Ω (W γ t₀)‖ with hF
    have hF0 : F t₀ = 0 := by
      simp only [hF, sub_self, norm_zero, Finset.sum_const_zero]
    have hFcont : ContinuousWithinAt F (Set.Icc 0 T) t₀ := by
      have hterm : ∀ γ : ↥(listsUpTo (n := n) (m + 1)),
          Tendsto (fun t => ‖h1ZeroLp Ω (W γ t) - h1ZeroLp Ω (W γ t₀)‖)
            (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
        intro γ
        have h1 : Tendsto (fun t => h1ZeroLp Ω (W γ t)) (𝓝[Set.Icc 0 T] t₀)
            (𝓝 (h1ZeroLp Ω (W γ t₀))) := hcont γ t₀ ht₀
        have hc : Tendsto (fun _ : ℝ => h1ZeroLp Ω (W γ t₀)) (𝓝[Set.Icc 0 T] t₀)
            (𝓝 (h1ZeroLp Ω (W γ t₀))) := tendsto_const_nhds
        have h2 : Tendsto (fun t => h1ZeroLp Ω (W γ t) - h1ZeroLp Ω (W γ t₀))
            (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
          simpa using h1.sub hc
        simpa using h2.norm
      show Tendsto F (𝓝[Set.Icc 0 T] t₀) (𝓝 (F t₀))
      rw [hF0, hF]
      have hsum : ∀ s : Finset ↥(listsUpTo (n := n) (m + 1)),
          Tendsto (fun t => ∑ γ ∈ s, ‖h1ZeroLp Ω (W γ t) - h1ZeroLp Ω (W γ t₀)‖)
            (𝓝[Set.Icc 0 T] t₀) (𝓝 (∑ γ ∈ s, (0 : ℝ))) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using tendsto_const_nhds
        | insert a s ha ih =>
            have h1 : Tendsto
                (fun t => ‖h1ZeroLp Ω (W a t) - h1ZeroLp Ω (W a t₀)‖
                  + ∑ γ ∈ s, ‖h1ZeroLp Ω (W γ t) - h1ZeroLp Ω (W γ t₀)‖)
                (𝓝[Set.Icc 0 T] t₀) (𝓝 (0 + ∑ γ ∈ s, (0 : ℝ))) :=
              (hterm a).add ih
            simpa [Finset.sum_insert ha] using h1
      simpa using hsum Finset.univ
    rw [Metric.continuousWithinAt_iff] at hFcont
    obtain ⟨δ, hδ, hδprop⟩ := hFcont ε hε
    refine ⟨δ, hδ, fun t ht htdist => ?_⟩
    rw [hnorm t ht]
    change F t < ε
    have hlt : dist (F t) (F t₀) < ε := hδprop (x := t) ht htdist
    rw [hF0, Real.dist_eq, sub_zero] at hlt
    exact (abs_lt.mp hlt).2

omit [NeZero n] in
/-- **第 33 条 (ii)：极大值估计的求和**。

若逐 `γ` 有 `(eLpNorm (W γ t)).toReal ≤ B γ`（这是 `m = 0` 的估计逐 `α` 用于
`v = D^α u` 的结果），则 `‖ũ(t)‖_{H^{m+1}} ≤ ∑_γ B γ`。 -/
theorem step3_bound {T : ℝ} {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ũ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {W : ↥(listsUpTo (n := n) (m + 1)) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hder : ∀ t ∈ Set.Icc 0 T, ∀ γ, HasWeakDerivMulti (ũ t) γ.1 (W γ t))
    (hmem : ∀ γ t, MemLp (W γ t) 2 (volume.restrict Ω))
    {B : ↥(listsUpTo (n := n) (m + 1)) → ℝ}
    (hB : ∀ γ, ∀ t ∈ Set.Icc 0 T,
      (eLpNorm (W γ t) 2 (volume.restrict Ω)).toReal ≤ B γ) :
    ∀ t ∈ Set.Icc 0 T, (hmENorm Ω (m + 1) (ũ t)).toReal ≤ ∑ γ, B γ := by
  intro t ht
  rw [← hkFamENorm_eq_hmENorm (fun γ => hder t ht γ) (fun γ => hmem γ t), hkFamENorm,
    toReal_sum_famENorm (W := fun γ => W γ t) (fun γ => hmem γ t)]
  exact Finset.sum_le_sum (fun γ _ => hB γ t ht)

end Step3

end ch05s09

end LeanProject.PDE
