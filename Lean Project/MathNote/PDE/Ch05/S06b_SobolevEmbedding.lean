import MathNote.PDE.Ch05.S06_SobolevIneq
import MathNote.PDE.Ch05.S04e_ExtTheorem

/-!
# 第 5 章 §6（续）Sobolev 嵌入：定量扩张定理的应用

对应 LaTeX：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-06.tex`

本文件在 `S06_SobolevIneq.lean`（共轭指数、GNS、Morrey、`W^{1,p}_0` 估计、可微性、Rademacher）
之上，把 `S04e_ExtTheorem.extension_exists_norm`（定量扩张定理）接到 §5.6 的嵌入定理：

| 环境 | Lean | 范围 |
|---|---|---|
| `theorem:ch05-W1p估计` | `s06_w1p_estimate` | 全部 |
| `corollary:Sobolev嵌入Lqq大于n` | `s06_sobolev_embedding_ln` | `n ≥ 2` 的主嵌入；`n = 1` 分支由 `s06_one_dim_sobolev_embedding`（`S05i_Rest.lean`）与 `s08k_one_dim_sup_le`（`S06b2_OneDimSup.lean`）承担 |
| `theorem:ch05-W1p有界估计` | `s06_w1p_bounded_estimate` | `n < p < ∞`；`p = ∞` 分支为 `ext_w1p_bounded_estimate_infty`（`S04aa_PInfExt.lean`） |

## 载体

定理陈述一律用笔记的 `extMemWkpOnLoc p k U u`（`u ∈ W^{k,p}(U)`，检验函数取遍
`C_c^∞(U)`）。证明的第一步是笔记的延拓
`Eu = ū ∈ W^{k,p}(ℝⁿ)`（带范数估计与紧支集），把问题搬到全空间；
此后调用建在 `MemWkpOn`（全空间载体）上的库内整体估计，最后限制回 `U`。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、紧支撑延拓砖（笔记 `eq:iwejofiw232333`，`section-06.tex` 第 382–387 行） -/

/-- **紧支撑 + 范数估计的延拓**：`U` 有界开、`∂U` 为 `C¹`、`1 ≤ p < ∞`、
`u ∈ W^{1,p}(U)`（笔记载体）时，存在 `ũ ∈ W^{1,p}(ℝⁿ)`（全空间载体），
`ũ = u` 于 `U`、`ũ` 具紧支撑，且
`‖ũ‖_{W^{1,p}(ℝⁿ)} ≤ C‖u‖_{W^{1,p}(U)}`，`C > 0` 只依赖 `n, p, U`。

证明按笔记 348–353 行：先用 `extension_exists_norm` 取延拓 `ū`（`k = 1` 的定量扩张定理），
再乘一个在 `U` 上恒等于 `1` 的截断 `χ ∈ C_c^∞(ℝⁿ)`（`U` 有界故可取），
用 `ext_exists_interior_piece`（`U = ℝⁿ` 的截断估计）把 `χū` 升级为全空间载体并保持范数。 -/
theorem s06_exists_extension_compact [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p 1 U u),
      ∃ (ũ : EuclideanSpace ℝ (Fin n) → ℝ) (hũ : MemWkpOn p 1 Set.univ ũ),
        Set.EqOn ũ u U ∧ HasCompactSupport ũ ∧
        wkpENorm p 1 Set.univ ũ hũ ≤ ENNReal.ofReal C * wkpENormLoc p 1 U u hu := by
  classical
  -- ── 笔记 347 行：扩张定理给出 ū = Eu ∈ W^{1,p}(ℝⁿ)，带范数估计
  obtain ⟨Cext, hCext, hext⟩ := extension_exists_norm hUo hUb hC1 hp1 hp
  -- ── 取截断 `χ`：`U ⊆ B(0,R) ⊆ {χ = 1}`，`tsupport χ ⊆ B(0,2R)`
  obtain ⟨R, hR, hRU⟩ := hUb.subset_ball_lt (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))
  set χb : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ContDiffBump.mk R (2 * R) hR (by linarith) with hχb
  set χ : EuclideanSpace ℝ (Fin n) → ℝ := (χb : EuclideanSpace ℝ (Fin n) → ℝ) with hχdef
  have hχcd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ := χb.contDiff
  have hχc : HasCompactSupport χ := χb.hasCompactSupport
  have hχs : tsupport χ ⊆ Set.univ := Set.subset_univ _
  have hχone : ∀ x ∈ U, χ x = 1 := by
    intro x hx
    refine ContDiffBump.one_of_mem_closedBall χb ?_
    exact Metric.ball_subset_closedBall (hRU hx)
  -- ── 截断估计（`U = ℝⁿ`）：`‖χ·v‖_{W^{1,p}(ℝⁿ)} ≤ C_χ‖v‖_{W^{1,p}(ℝⁿ)}`
  obtain ⟨Cχ, hCχ0, hχ⟩ := ext_exists_interior_piece hp1 isOpen_univ hχcd hχc hχs
  refine ⟨Cχ * Cext + 1, by positivity, ?_⟩
  intro u hu
  obtain ⟨ū, hū, hagree, hnorm⟩ := hext u hu
  -- ── 笔记 354–357 行：乘截断，保持紧支撑与范数
  obtain ⟨hũ, hle⟩ := hχ ū hū
  refine ⟨fun x => χ x * ū x, hũ, ?_, hχc.mul_right, ?_⟩
  · -- ũ = u 于 U
    intro x hx
    show χ x * ū x = u x
    rw [hχone x hx, one_mul]
    exact hagree hx
  · -- 范数：‖χū‖ ≤ C_χ‖ū‖ ≤ C_χ C_ext‖u‖ ≤ (C_χ C_ext + 1)‖u‖
    calc wkpENorm p 1 Set.univ (fun x => χ x * ū x) hũ
        ≤ ENNReal.ofReal Cχ * wkpENormLoc p 1 Set.univ ū hū := hle
      _ ≤ ENNReal.ofReal Cχ * (ENNReal.ofReal Cext * wkpENormLoc p 1 U u hu) :=
          mul_le_mul' le_rfl hnorm
      _ = ENNReal.ofReal (Cχ * Cext) * wkpENormLoc p 1 U u hu := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCχ0]
      _ ≤ ENNReal.ofReal (Cχ * Cext + 1) * wkpENormLoc p 1 U u hu :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)) le_rfl

/-! ## 二、`theorem:ch05-W1p估计`（`section-06.tex` 第 373–404 行） -/

/-- **`W^{1,p}` 的估计，`1 ≤ p < n`**（`theorem:ch05-W1p估计`，`section-06.tex` 第 373–379 行）。

设 `U ⊆ ℝⁿ` 有界开、`∂U` 为 `C¹`，`1 ≤ p < n`，`u ∈ W^{1,p}(U)`。则 `u ∈ L^{p*}(U)`，且
`‖u‖_{L^{p*}(U)} ≤ C‖u‖_{W^{1,p}(U)}`，`C` 只依赖 `p`、`n` 与 `U`。

证明按笔记 346–370 行：
1. （347 行）扩张定理：`ū = Eu ∈ W^{1,p}(ℝⁿ)`，`ū = u` 于 `U`，`ū` 紧支撑，
   `‖ū‖_{W^{1,p}(ℝⁿ)} ≤ C‖u‖_{W^{1,p}(U)}`；
2. （358–365 行）对 `ū` 用 GNS：`‖ū‖_{L^{p*}(ℝⁿ)} ≤ C‖Dū‖_{L^{p}(ℝⁿ)}`；
   这一步在 Lean 中用 `w1p_univ_estimate`（紧支撑弱导数版 GNS，
   即笔记「磨光逼近 + Fatou」那一步的现成版本）；
3. （366–369 行）`L^{p*}(U)` 范数 ≤ `L^{p*}(ℝⁿ)` 范数（`ū = u` 于 `U`），
   再把三条估计串起来。 -/
theorem s06_w1p_estimate [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p : ℝ} (hp : 1 ≤ p) (hpn : p < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc (ENNReal.ofReal p) 1 U u),
      MemLp u (ENNReal.ofReal (s06SobolevConjugate n p)) (volume.restrict U) ∧
      eLpNorm u (ENNReal.ofReal (s06SobolevConjugate n p)) (volume.restrict U) ≤
        ENNReal.ofReal C *
          wkpENormLoc (ENNReal.ofReal p) 1 U u hu := by
  classical
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hpetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  -- ── Step 1（笔记 347 行）：扩张定理
  have hpe1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  obtain ⟨Cext, hCext, hext⟩ :=
    s06_exists_extension_compact hUo hUb hC1 (p := ENNReal.ofReal p) hpe1 hpetop
  -- ── Step 2（笔记 358–365 行）：GNS（紧支撑弱导数版）
  obtain ⟨Cgns, hCgns, hgns⟩ := w1p_univ_estimate (n := n) hp hpn
  refine ⟨Cgns * Cext, mul_nonneg hCgns hCext.le, ?_⟩
  intro u hu
  obtain ⟨ū, hū, hagree, hcs, hnorm⟩ := hext u hu
  obtain ⟨hmem, hle⟩ := hgns ū hū hcs
  -- `u = ū` 于 `U`，故 `‖u‖_{L^{p*}(U)} = ‖ū‖_{L^{p*}(U)}`
  have hae : u =ᵐ[volume.restrict U] ū := by
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    exact (hagree hx).symm
  have heq : eLpNorm u (ENNReal.ofReal (s06SobolevConjugate n p)) (volume.restrict U)
      = eLpNorm ū (ENNReal.ofReal (s06SobolevConjugate n p)) (volume.restrict U) :=
    eLpNorm_congr_ae hae
  -- ── Step 3（笔记 366–369 行）：限制回 `U` 并串联常数
  have hrestrict : eLpNorm ū (ENNReal.ofReal (s06SobolevConjugate n p)) (volume.restrict U)
      ≤ eLpNorm ū (ENNReal.ofReal (s06SobolevConjugate n p)) volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hfinal : eLpNorm u (ENNReal.ofReal (s06SobolevConjugate n p)) (volume.restrict U)
      ≤ ENNReal.ofReal (Cgns * Cext) * wkpENormLoc (ENNReal.ofReal p) 1 U u hu := by
    calc eLpNorm u (ENNReal.ofReal (s06SobolevConjugate n p)) (volume.restrict U)
        = eLpNorm ū (ENNReal.ofReal (s06SobolevConjugate n p)) (volume.restrict U) := heq
      _ ≤ eLpNorm ū (ENNReal.ofReal (s06SobolevConjugate n p)) volume := hrestrict
      _ ≤ ENNReal.ofReal Cgns * wkpENorm (ENNReal.ofReal p) 1 Set.univ ū hū := by
          rw [s06SobolevConjugate_eq]; exact hle
      _ ≤ ENNReal.ofReal Cgns * (ENNReal.ofReal Cext * wkpENormLoc (ENNReal.ofReal p) 1 U u hu) :=
          mul_le_mul' le_rfl hnorm
      _ = ENNReal.ofReal (Cgns * Cext) * wkpENormLoc (ENNReal.ofReal p) 1 U u hu := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCgns]
  refine ⟨?_, hfinal⟩
  -- `u ∈ L^{p*}(U)`：`L^p` 归属 + 有限的 `L^{p*}` 半范数
  have hmemU : MemLp u (ENNReal.ofReal p) (volume.restrict U) := by
    obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
    rw [show g = u from hg] at hgm
    exact hgm
  have hWtop : wkpENormLoc (ENNReal.ofReal p) 1 U u hu < ⊤ := by
    rw [wkpENormLoc]
    exact wkpENormLocJet_lt_top _
  exact lt_of_le_of_lt hfinal (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWtop)


/-- **Fatou 型 `eLpNorm` 极限引理（a.e. 强可测版）**：与
`sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le` 的陈述相同，但每个 `f k`
只要求 a.e. 强可测（截断片 `ζ_k u` 只知其属于 `L^p`，不保证可测）。证明逐行照搬。 -/
theorem s06_eLpNorm_le_of_tendsto_ae_of_eventually_le_aesm {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hp : 0 < p)
    {C : ℕ → ℝ≥0∞} {Clim : ℝ≥0∞}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) (hg : AEStronglyMeasurable g μ)
    (hae : ∀ᵐ x ∂μ, Filter.Tendsto (fun k => f k x) Filter.atTop (𝓝 (g x)))
    (hb : ∀ᶠ k in Filter.atTop, eLpNorm (f k) (ENNReal.ofReal p) μ ≤ C k)
    (hC : Filter.Tendsto C Filter.atTop (𝓝 Clim)) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ Clim := by
  rcases eq_or_ne Clim ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hb' : ∀ᶠ k in Filter.atTop, ∫⁻ x, ‖f k x‖ₑ ^ p ∂μ ≤ C k ^ p := by
    filter_upwards [hb] with k hk
    have hfin : eLpNorm (f k) (ENNReal.ofReal p) μ
        = (∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
        ENNReal.ofReal_ne_top (hf k), ENNReal.toReal_ofReal hp.le]
    have hle : (∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ C k := by rw [← hfin]; exact hk
    have h1 : ((∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) ^ (1 / p)) ^ p = ∫⁻ x, ‖f k x‖ₑ ^ p ∂μ := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    calc ∫⁻ x, ‖f k x‖ₑ ^ p ∂μ
        = ((∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) ^ (1 / p)) ^ p := h1.symm
      _ ≤ C k ^ p := ENNReal.rpow_le_rpow hle hp.le
  have hlimC : Filter.Tendsto (fun k => C k ^ p) Filter.atTop (𝓝 (Clim ^ p)) :=
    (ENNReal.continuous_rpow_const (y := p)).tendsto Clim |>.comp hC
  have hliminf : Filter.atTop.liminf (fun k => ∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) ≤ Clim ^ p := by
    have h1 := Filter.liminf_le_liminf (f := Filter.atTop)
      (u := fun k => C k ^ p) (v := fun k => ∫⁻ x, ‖f k x‖ₑ ^ p ∂μ) hb'
    rwa [hlimC.liminf_eq] at h1
  have hfat := lintegral_liminf_le' (μ := μ) (u := Filter.atTop)
    (f := fun k x => ‖f k x‖ₑ ^ p)
    (fun k => ((hf k).aemeasurable).eNorm |>.pow_const p)
  have hlim : ∀ᵐ x ∂μ, Filter.liminf (fun k => ‖f k x‖ₑ ^ p) Filter.atTop = ‖g x‖ₑ ^ p := by
    filter_upwards [hae] with x hx
    have h1 : Filter.Tendsto (fun k => ‖f k x‖ₑ) Filter.atTop (𝓝 ‖g x‖ₑ) :=
      (continuous_eNorm.tendsto (g x)).comp hx
    have h2 : Filter.Tendsto (fun k => ‖f k x‖ₑ ^ p) Filter.atTop (𝓝 (‖g x‖ₑ ^ p)) := by
      have hcont : Continuous fun y : ℝ≥0∞ => y ^ p := ENNReal.continuous_rpow_const (y := p)
      exact (hcont.tendsto (‖g x‖ₑ)).comp h1
    exact h2.liminf_eq
  have hInt : ∫⁻ x, ‖g x‖ₑ ^ p ∂μ ≤ Clim ^ p := by
    rw [← lintegral_congr_ae hlim]
    exact le_trans hfat hliminf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hp.le]
  calc (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ (Clim ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hInt (by positivity)
    _ = Clim := by
        rw [← ENNReal.rpow_mul, mul_one_div, div_self hp.ne', ENNReal.rpow_one]

/-! ## 三、截断族（`ζ_R u` + Fatou：`NOTES_ISSUES` 第 11 条的修正）

`corollary:Sobolev嵌入Lqq大于n` 的笔记证明（LaTeX 314–323 行）对磨光函数直接使用 Step 2
的估计，但 Step 2 只对 `C_c^1(ℝⁿ)` 证明，磨光后的函数没有紧支集。修正（`NOTES_ISSUES` 第 11 条）
是对截断 `ζ_R u` 用 Step 2、再令 `R → ∞` 用 Fatou。本节的截断族 `ζ_R(x) = ψ(x/R)`
（`ψ` 是固定的 `C_c^∞` 轮廓）满足：一阶偏导被**与 `R` 无关**的常数控制，
这正是让 Fatou 中的常数对一切 `R` 一致的关键。 -/

/-- 固定轮廓 `ψ ∈ C_c^∞(ℝⁿ)`：`ψ = 1` 于 `B(0,1)`，`supp ψ = B(0,2)`，`0 ≤ ψ ≤ 1`。 -/
noncomputable def s06Bump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ContDiffBump.mk 1 2 (by norm_num) (by norm_num)

theorem s06Bump_contDiff (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (s06Bump n : EuclideanSpace ℝ (Fin n) → ℝ) :=
  ContDiffBump.contDiff (s06Bump n)

theorem s06Bump_hasCompactSupport (n : ℕ) :
    HasCompactSupport (s06Bump n : EuclideanSpace ℝ (Fin n) → ℝ) :=
  ContDiffBump.hasCompactSupport (s06Bump n)

/-- 轮廓的一阶偏导 `∂ᵢψ` 的固定上界（与截断半径无关）。 -/
noncomputable def s06BumpDerivBound (n : ℕ) (i : Fin n) : ℝ :=
  Classical.choose (ext_exists_abs_bound_of_continuous
    (ext_contDiff_fderiv_apply (s06Bump_contDiff n) (EuclideanSpace.single i 1)).continuous
    (hasCompactSupport_fderiv_apply (s06Bump_hasCompactSupport n) (EuclideanSpace.single i 1)))

theorem s06BumpDerivBound_nonneg (n : ℕ) (i : Fin n) : 0 ≤ s06BumpDerivBound n i := by
  rw [s06BumpDerivBound]
  exact (Classical.choose_spec (ext_exists_abs_bound_of_continuous
    (ext_contDiff_fderiv_apply (s06Bump_contDiff n) (EuclideanSpace.single i 1)).continuous
    (hasCompactSupport_fderiv_apply (s06Bump_hasCompactSupport n) (EuclideanSpace.single i 1)))).1

theorem s06BumpDerivBound_le (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    |(fderiv ℝ (s06Bump n : EuclideanSpace ℝ (Fin n) → ℝ) x) (EuclideanSpace.single i 1)|
      ≤ s06BumpDerivBound n i := by
  rw [s06BumpDerivBound]
  exact (Classical.choose_spec (ext_exists_abs_bound_of_continuous
    (ext_contDiff_fderiv_apply (s06Bump_contDiff n) (EuclideanSpace.single i 1)).continuous
    (hasCompactSupport_fderiv_apply (s06Bump_hasCompactSupport n) (EuclideanSpace.single i 1)))).2 x

/-- 截断族：`ζ_R(x) = ψ(x/R)`。 -/
noncomputable def s06Cut (n : ℕ) (R : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => (s06Bump n : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • x)

theorem s06Cut_contDiff (n : ℕ) (R : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (s06Cut n R) := by
  change ContDiff ℝ (↑(⊤ : ℕ∞))
    (fun x => (s06Bump n : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • x))
  exact (s06Bump_contDiff n).comp (by fun_prop)

theorem s06Cut_abs_le (n : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |s06Cut n R x| ≤ 1 := by
  change |(s06Bump n : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • x)| ≤ 1
  have h1 := ContDiffBump.nonneg (s06Bump n) (x := R⁻¹ • x)
  have h2 := ContDiffBump.le_one (s06Bump n) (x := R⁻¹ • x)
  rw [abs_of_nonneg h1]
  exact h2

theorem s06Cut_apply_one (n : ℕ) {R : ℝ} (hR : 1 ≤ R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ R) : s06Cut n R x = 1 := by
  change (s06Bump n : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • x) = 1
  refine ContDiffBump.one_of_mem_closedBall (s06Bump n) ?_
  rw [Metric.mem_closedBall, dist_zero_right, show (s06Bump n).rIn = 1 from rfl]
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  calc ‖R⁻¹ • x‖ = R⁻¹ * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRpos]
    _ ≤ R⁻¹ * R := by gcongr
    _ = 1 := by rw [inv_mul_cancel₀ hRpos.ne']

theorem s06Cut_hasCompactSupport (n : ℕ) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (s06Cut n R) := by
  rw [HasCompactSupport]
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R)).of_isClosed_subset
    (isClosed_tsupport _) ?_
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  rw [not_le] at h
  refine hx ?_
  change (s06Bump n : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • x) = 0
  refine ContDiffBump.zero_of_le_dist (s06Bump n) ?_
  rw [dist_zero_right, show (s06Bump n).rOut = 2 from rfl]
  have hnorm : ‖R⁻¹ • x‖ = R⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
  rw [hnorm]
  exact le_of_lt (by
    calc (2 : ℝ) = R⁻¹ * (2 * R) := by field_simp
      _ < R⁻¹ * ‖x‖ := by gcongr)

theorem s06Cut_fderiv_le (n : ℕ) {R : ℝ} (hR : 1 ≤ R) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    |(fderiv ℝ (s06Cut n R) x) (EuclideanSpace.single i 1)| ≤ s06BumpDerivBound n i := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := (s06Bump n : EuclideanSpace ℝ (Fin n) → ℝ) with hψdef
  have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ := s06Bump_contDiff n
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => R⁻¹ • y)
      ((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := by
    have h : HasFDerivAt
        (⇑((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))
        ((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      ContinuousLinearMap.hasFDerivAt _
    exact h
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ (R⁻¹ • x)) (R⁻¹ • x) :=
    (hψcd.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y => ψ (R⁻¹ • y))
      ((fderiv ℝ ψ (R⁻¹ • x)).comp ((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin n)))) x := hψd.comp x hlin
  have hcut : s06Cut n R = fun y => ψ (R⁻¹ • y) := rfl
  rw [hcut, hcomp.fderiv]
  have hcomp_app : ((fderiv ℝ ψ (R⁻¹ • x)).comp
      ((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))
      (EuclideanSpace.single i 1)
      = R⁻¹ * ((fderiv ℝ ψ (R⁻¹ • x)) (EuclideanSpace.single i 1)) := by
    rw [ContinuousLinearMap.comp_apply]
    have h1 : ((R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
        (EuclideanSpace.single i 1) = R⁻¹ • (EuclideanSpace.single i 1) := rfl
    rw [h1, map_smul, smul_eq_mul]
  rw [hcomp_app, abs_mul, abs_inv, abs_of_pos hRpos]
  calc R⁻¹ * |(fderiv ℝ ψ (R⁻¹ • x)) (EuclideanSpace.single i 1)|
      ≤ 1 * s06BumpDerivBound n i := by
        refine mul_le_mul (inv_le_one_of_one_le₀ hR) (s06BumpDerivBound_le n i _)
          (abs_nonneg _) zero_le_one
    _ = s06BumpDerivBound n i := one_mul _

/-- `wkpENormLoc` 在 `univ` 上有限。 -/
theorem s06_wkpENormLoc_univ_lt_top {p : ℝ≥0∞} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemWkpOnLoc p 1 Set.univ u) :
    wkpENormLoc p 1 Set.univ u hu < ⊤ := by
  rw [wkpENormLoc]
  exact wkpENormLocJet_lt_top _

/-- **截断片的定量估计（常数显式且与半径无关）**：用固定的轮廓界 `1` 与 `s06BumpDerivBound`。 -/
theorem s06_cut_piece_le {R : ℝ} (hR : 1 ≤ R) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc p 1 Set.univ u) :
    ∃ h : MemWkpOn p 1 Set.univ (fun x => s06Cut n R x * u x),
      wkpENorm p 1 Set.univ (fun x => s06Cut n R x * u x) h
        ≤ ENNReal.ofReal (1 + ∑ i : Fin n, s06BumpDerivBound n i) *
            wkpENormLoc p 1 Set.univ u hu := by
  classical
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (s06Cut n R) := s06Cut_contDiff n R
  have hcs : HasCompactSupport (s06Cut n R) := s06Cut_hasCompactSupport n hRpos
  obtain ⟨J, -, hJc, hJle⟩ :=
    ext_exists_truncation_jet_le_const (p := p) hp1 isOpen_univ hu hcd hcs
      (Set.subset_univ _) (by norm_num : (0 : ℝ) ≤ 1) (fun x => s06Cut_abs_le n R x)
      (fun i => s06BumpDerivBound_nonneg n i) (fun i x => s06Cut_fderiv_le n hR i x)
  have hφc : HasCompactSupport (fun x => s06Cut n R x * u x) := hcs.mul_right
  have hφs : tsupport (fun x => s06Cut n R x * u x) ⊆ Set.univ := Set.subset_univ _
  obtain ⟨h, heq⟩ := ext_exists_memWkpOn_univ_norm_of_jet hp1 isOpen_univ hφc hφs J
    (fun _ _ => Set.subset_univ _) hJc
  refine ⟨h, ?_⟩
  rw [heq]
  exact hJle

/-- **`W^{1,n}(ℝⁿ) ⊆ L^q(ℝⁿ)`，`n ≤ q < ∞`，`2 ≤ n`**
（`corollary:Sobolev嵌入Lqq大于n` 的主嵌入部分，LaTeX 166–174 行）。

设 `2 ≤ n`、`n ≤ q < ∞`，`u ∈ W^{1,n}(ℝⁿ)`（笔记载体）。则 `u ∈ L^q(ℝⁿ)` 且
`‖u‖_{L^q(ℝⁿ)} ≤ C‖u‖_{W^{1,n}(ℝⁿ)}`，`C` 只依赖 `n` 与 `q`。

证明（按 `NOTES_ISSUES` 第 11 条的修正）：对截断 `ζ_R u`（`R = k+1`）用
`si_limiting_ln`（`W^{1,n}` 紧支撑的 `L^q` 估计），截断常数由 §三 的一致导数界
控制、与 `R` 无关；再令 `R → ∞`，用 Fatou 型极限引理
（`eLpNorm_le_of_tendsto_ae_of_eventually_le`）把估计搬到 `u` 本身。 -/
theorem s06_sobolev_embedding_ln {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : (n : ℝ) ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc (ENNReal.ofReal (n : ℝ)) 1 Set.univ u),
      MemLp u (ENNReal.ofReal q) volume ∧
      eLpNorm u (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal (n : ℝ)) 1 Set.univ u hu := by
  classical
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hn)
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (by linarith) hq
  obtain ⟨Cln, hCln, hln⟩ := si_limiting_ln (n := n) hn (q := q) hq
  set Ctr : ℝ := 1 + ∑ i : Fin n, s06BumpDerivBound n i with hCtrdef
  have hCtr0 : 0 ≤ Ctr := by
    rw [hCtrdef]
    exact add_nonneg zero_le_one (Finset.sum_nonneg (fun i _ => s06BumpDerivBound_nonneg n i))
  have hCtrpos : 0 < Ctr := by
    rw [hCtrdef]
    exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
      (Finset.sum_nonneg (fun i _ => s06BumpDerivBound_nonneg n i)))
  refine ⟨Cln * Ctr, mul_nonneg hCln hCtr0, ?_⟩
  intro u hu
  -- 每个半径的截断片满足 `L^q` 估计，且常数一致
  have hbound : ∀ k : ℕ,
      eLpNorm (fun x => s06Cut n ((k : ℝ) + 1) x * u x) (ENNReal.ofReal q) volume
        ≤ ENNReal.ofReal (Cln * Ctr) *
            wkpENormLoc (ENNReal.ofReal (n : ℝ)) 1 Set.univ u hu := by
    intro k
    have hR1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
    obtain ⟨h, hle⟩ := s06_cut_piece_le (n := n) hR1 (p := ENNReal.ofReal (n : ℝ))
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hn1) hu
    obtain ⟨-, hq_le⟩ := hln (fun x => s06Cut n ((k : ℝ) + 1) x * u x) h
      (s06Cut_hasCompactSupport n (by linarith)).mul_right
    calc eLpNorm (fun x => s06Cut n ((k : ℝ) + 1) x * u x) (ENNReal.ofReal q) volume
        ≤ ENNReal.ofReal Cln *
            wkpENorm (ENNReal.ofReal (n : ℝ)) 1 Set.univ
              (fun x => s06Cut n ((k : ℝ) + 1) x * u x) h := hq_le
      _ ≤ ENNReal.ofReal Cln *
            (ENNReal.ofReal Ctr * wkpENormLoc (ENNReal.ofReal (n : ℝ)) 1 Set.univ u hu) :=
          mul_le_mul' le_rfl hle
      _ = ENNReal.ofReal (Cln * Ctr) *
            wkpENormLoc (ENNReal.ofReal (n : ℝ)) 1 Set.univ u hu := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCln]
  -- a.e. 收敛到 `u`
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      Filter.Tendsto (fun k : ℕ => s06Cut n ((k : ℝ) + 1) x * u x) Filter.atTop (𝓝 (u x)) := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    have hev : ∀ᶠ k : ℕ in Filter.atTop, ‖x‖ ≤ (k : ℝ) + 1 := by
      refine Filter.eventually_atTop.2 ⟨Nat.ceil ‖x‖, fun k hk => ?_⟩
      have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
      have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hev] with k hk
    rw [s06Cut_apply_one n (by have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith) hk, one_mul]
  -- 可测性
  have hmem_u : MemLp u (ENNReal.ofReal (n : ℝ)) volume := by
    obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
    rw [show g = u from hg, Measure.restrict_univ] at hgm
    exact hgm
  have haesm : ∀ k : ℕ, AEStronglyMeasurable
      (fun x => s06Cut n ((k : ℝ) + 1) x * u x) volume := by
    intro k
    have hcont : AEStronglyMeasurable (s06Cut n ((k : ℝ) + 1)) volume :=
      (s06Cut_contDiff n _).continuous.aestronglyMeasurable
    exact hcont.mul hmem_u.aestronglyMeasurable
  have hfin : eLpNorm u (ENNReal.ofReal q) volume
      ≤ ENNReal.ofReal (Cln * Ctr) * wkpENormLoc (ENNReal.ofReal (n : ℝ)) 1 Set.univ u hu :=
    s06_eLpNorm_le_of_tendsto_ae_of_eventually_le_aesm hq0 haesm
      hmem_u.aestronglyMeasurable hae (Filter.Eventually.of_forall hbound) tendsto_const_nhds
  exact ⟨lt_of_le_of_lt hfin (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (s06_wkpENormLoc_univ_lt_top hu)), hfin⟩



/-! ## 五、`theorem:ch05-W1p有界估计`（`section-06.tex` 第 673–798 行，`n < p < ∞` 情形）

笔记的证明：扩张定理（`theorem:ch05-扩张定理`，`section-04.tex` 第 2749–2760 行）→ Morrey 不等式（`theorem:Morrey不等式`，`section-06.tex` 第 524 行起）。
本文件把「扩张 + Morrey + 限制回 `U`」接起来；`p = ∞` 分支（笔记第 646–650 行）
需要 `W^{1,∞}` 的 Lipschitz 代表元与 `p = ∞` 的定量扩张，见 `NOTES_ISSUES` 第 12 条。 -/

/-- **`W^{1,p}` 的估计，`n < p < ∞`**（`theorem:ch05-W1p有界估计`，`section-06.tex` 第 673–679 行）。

设 `U ⊆ ℝⁿ` 有界开、`∂U` 为 `C¹`，`n < q < ∞`，`u ∈ W^{1,q}(U)`。则 `u` 有等价形
`u* ∈ C^{0,γ}(U)`，`γ = 1 - n/q`，且
`‖u*‖_{C^{0,γ}(U)} ≤ C‖u‖_{W^{1,q}(U)}`（即一致范数与 Hölder 半范数分别被控制），
`C` 只依赖 `n`、`q` 与 `U`。

证明按笔记 610–646 行：扩张 `ū = Eu ∈ W^{1,q}(ℝⁿ)` 具紧支撑、`‖ū‖ ≤ C₁‖u‖`；
对 `ū` 用 Morrey 不等式得连续等价形 `u*` 与
`|u*(x)| ≤ C₂‖ū‖`、`|u*(x)-u*(y)| ≤ C₂‖ū‖‖x-y‖^γ`；
限制回 `U` 并用扩张估计即得。 -/
theorem s06_w1p_bounded_estimate [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {q : ℝ} (hnq : (n : ℝ) < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc (ENNReal.ofReal q) 1 U u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict U] u ∧
        HolderOn U (s06MorreyExponent n (ENNReal.ofReal q)) u' ∧
        supNormOn U u' ≤ ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal q) 1 U u hu ∧
        holderSeminorm U (s06MorreyExponent n (ENNReal.ofReal q)) u' ≤
          ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal q) 1 U u hu := by
  classical
  have hn : 0 < n := NeZero.pos n
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q := lt_trans hn0 hnq
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hq1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
  have hqt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hγ : 0 < sobolevIneq.morreyExponent n q := sobolevIneq.morreyExponent_pos hn0 hnq
  -- ── Step 1（笔记 610–616 行）：扩张定理
  obtain ⟨Cext, hCext, hext⟩ :=
    s06_exists_extension_compact hUo hUb hC1 (p := ENNReal.ofReal q) hq1' hqt
  -- ── Step 2（笔记 633–641 行）：对 `ū` 用 Morrey，取连续等价形
  obtain ⟨Cw, hCw, hmor⟩ := si_morrey_global (n := n) hn hnq
  refine ⟨Cw * Cext, mul_nonneg hCw hCext.le, ?_⟩
  intro u hu
  obtain ⟨ū, hū, hagree, hcs, hnorm⟩ := hext u hu
  obtain ⟨u', hae, -, hsup, hhold⟩ := hmor ū hū
  -- 记号
  set W : ℝ≥0∞ := wkpENorm (ENNReal.ofReal q) 1 Set.univ ū hū with hWdef
  have hWtop : W ≠ ⊤ := (wkpENorm_lt_top hū).ne
  have hWeq : ENNReal.ofReal W.toReal = W := ENNReal.ofReal_toReal hWtop
  have hWle : W ≤ ENNReal.ofReal Cext * wkpENormLoc (ENNReal.ofReal q) 1 U u hu := by
    rw [hWdef]; exact hnorm
  -- 常数链：`ofReal (Cw * W.toReal) ≤ ofReal (Cw * Cext) * wkpENormLoc`
  have hconst : ENNReal.ofReal (Cw * W.toReal)
      ≤ ENNReal.ofReal (Cw * Cext) * wkpENormLoc (ENNReal.ofReal q) 1 U u hu := by
    rw [ENNReal.ofReal_mul hCw, hWeq]
    calc ENNReal.ofReal Cw * W
        ≤ ENNReal.ofReal Cw *
            (ENNReal.ofReal Cext * wkpENormLoc (ENNReal.ofReal q) 1 U u hu) :=
          mul_le_mul' le_rfl hWle
      _ = ENNReal.ofReal (Cw * Cext) * wkpENormLoc (ENNReal.ofReal q) 1 U u hu := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCw]
  refine ⟨u', ?_, ?_, ?_, ?_⟩
  · -- `u* = u` a.e. 于 `U`：`u* = ū` a.e.、`ū = u` 于 `U`
    have h1 : u' =ᵐ[volume.restrict U] ū := ae_mono Measure.restrict_le_self hae
    have h2 : ū =ᵐ[volume.restrict U] u := by
      filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
      exact hagree hx
    exact h1.trans h2
  · -- Hölder（笔记 633–641 行）
    rw [s06MorreyExponent_ofReal (n := n) (q := q) hq0.le]
    exact ⟨Cw * W.toReal, mul_nonneg hCw ENNReal.toReal_nonneg,
      fun x _ y _ => hhold x y⟩
  · -- 一致范数
    calc supNormOn U u' ≤ ENNReal.ofReal (Cw * W.toReal) := by
          rw [supNormOn]
          refine iSup_le (fun x => ?_)
          exact ENNReal.ofReal_le_ofReal (hsup x.1)
      _ ≤ _ := hconst
  · -- Hölder 半范数
    calc holderSeminorm U (s06MorreyExponent n (ENNReal.ofReal q)) u'
        = holderSeminorm U (sobolevIneq.morreyExponent n q) u' := by
          rw [s06MorreyExponent_ofReal (n := n) (q := q) hq0.le, sobolevIneq.morreyExponent]
      _ ≤ ENNReal.ofReal (Cw * W.toReal) := by
          rw [holderSeminorm]
          refine sSup_le (fun a ha => ?_)
          obtain ⟨r, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩ := ha
          refine ENNReal.ofReal_le_ofReal ?_
          have hd : 0 < ‖x - y‖ ^ sobolevIneq.morreyExponent n q :=
            Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
          rw [div_le_iff₀ hd]
          calc |u' x - u' y| ≤ Cw * W.toReal * ‖x - y‖ ^ sobolevIneq.morreyExponent n q :=
                hhold x y
            _ = Cw * W.toReal * ‖x - y‖ ^ sobolevIneq.morreyExponent n q := rfl
      _ ≤ _ := hconst


end LeanProject.PDE
