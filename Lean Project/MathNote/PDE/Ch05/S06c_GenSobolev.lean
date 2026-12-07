import MathNote.PDE.Ch05.S06b_Remaining
import MathNote.PDE.Ch05.S07b_RellichKondrachov
import MathNote.PDE.Ch05.S04f_W1infty
import MathNote.PDE.Ch05.S04v_Asm

/-!
# 第 5 章 §6（续）一般的 Sobolev 不等式

对应 LaTeX：`contents/Chapter-05/section-06.tex`

* `theorem:ch05-一般Sobolev不等式`（L867–1257）
* `theorem:ch05-Winfty光滑性`（L1260–1298）
* `corollary:ch05-Morrey局部估计`（L683–800）
* `theorem:ch05-W1p有界估计` 的 `p = ∞` 分支（L645–680）
* `corollary:Sobolev嵌入Lqq大于n` 的 `n = 1` 分支（L209–240）

本文件把 `S04v` 的定量扩张定理 `extension_exists_norm_gen` 接到 §5.6 的嵌入定理上。
所有定理的输入载体都是笔记的 `extMemWkpOnLoc`；证明的第一步总是笔记第 1 步的
「紧支撑延拓」，之后调用 `SobolevInequality.lean` 中已证的（不带 `HasExtension`
假设的）整体估计，最后把结论限制回 `U`。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 0. 定量扩张定理 ⟹ 紧支撑延拓 -/

/-- **紧支撑延拓（一般 `k`，定量）**：`U` 有界开、`∂U` 为 `C^k`、`1 ≤ p < ∞`、
`k ≥ 1`。则存在 `C > 0`，使每个 `u ∈ W^{k,p}(U)`（笔记载体）都有
`ũ ∈ W^{k,p}(ℝⁿ)`：`ũ = u` 于 `U`、`ũ` 紧支撑、`‖ũ‖ ≤ C‖u‖`。

构造：`extension_exists_norm_gen` 给定量延拓（不带紧支撑），再乘
`ζ ∈ C_c^∞`（`ζ ≡ 1` 于 `U`，`fk_cutoff_exists`）；`ζũ` 的范数由
`ext_exists_interior_piece_k`（取 `Ω = ℝⁿ`）控制。 -/
theorem s06c_exists_ext_compact [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {k : ℕ} (hk : 1 ≤ k) (hCk : IsCkBoundary U k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p k U u),
      ∃ (ũ : EuclideanSpace ℝ (Fin n) → ℝ) (hũ : MemWkpOn p k Set.univ ũ),
        Set.EqOn ũ u U ∧ HasCompactSupport ũ ∧
        wkpENorm p k Set.univ ũ hũ ≤ ENNReal.ofReal C * wkpENormLoc p k U u hu := by
  classical
  obtain ⟨C₁, hC₁, hext⟩ := extension_exists_norm_gen (n := n) hUo hUb hk hCk hp1 hp
  obtain ⟨R, ζ, -, hζcd, hζc, hζ1, hζ0, hζle, -⟩ := fk_cutoff_exists (n := n) hUo hUb
  obtain ⟨C₂, hC₂0, hC₂⟩ := ext_exists_interior_piece_k (n := n) (p := p) (k := k) hp1
    (U := Set.univ) isOpen_univ hζcd hζc (Set.subset_univ (tsupport ζ))
  obtain ⟨C₂'⟩ : ∃ C₂' : ℝ, C₂' = C₂ := ⟨C₂, rfl⟩
  refine ⟨C₂ * C₁ + 1, by nlinarith [mul_nonneg hC₂0 hC₁.le], ?_⟩
  intro u hu
  obtain ⟨ũ, hũ, hũeq, hũbd⟩ := hext u hu
  obtain ⟨hf, hfbd⟩ := hC₂ ũ hũ
  refine ⟨fun x => ζ x * ũ x, hf, ?_, hζc.mul_right, ?_⟩
  · intro x hx
    show ζ x * ũ x = u x
    rw [hζ1 x hx, one_mul, hũeq hx]
  · refine le_trans hfbd ?_
    calc ENNReal.ofReal C₂ * wkpENormLoc p k Set.univ ũ hũ
        ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * wkpENormLoc p k U u hu) :=
          mul_le_mul' le_rfl hũbd
      _ = ENNReal.ofReal (C₂ * C₁) * wkpENormLoc p k U u hu := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC₂0]
      _ ≤ ENNReal.ofReal (C₂ * C₁ + 1) * wkpENormLoc p k U u hu :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

/-- **定量扩张定理推出 `sobolevIneq.HasExtension`（一般 `k`）**。 -/
theorem s06c_hasExtension_gen [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {k : ℕ} (hk : 1 ≤ k) (hCk : IsCkBoundary U k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    sobolevIneq.HasExtension p k U := by
  obtain ⟨C, hC, h⟩ := s06c_exists_ext_compact hUo hUb hk hCk hp1 hp
  refine ⟨C, hC.le, ?_⟩
  intro u hu
  obtain ⟨u', hu', heq, hcs, hnorm⟩ := h u (extMemWkpOnLoc.of_memWkpOn hu)
  have hnormU : wkpENormLoc p k U u (extMemWkpOnLoc.of_memWkpOn hu) = wkpENorm p k U u hu :=
    ext_wkpENormLoc_eq_wkpENorm hp1 hUo _ hu
  refine ⟨u', hu', heq, hcs, fun hu'' => ?_⟩
  rw [wkpENorm_congr hu'' hu', ← hnormU]
  exact hnorm

/-- **`HasExtension p 0 U`**：`k = 0` 时延拓就是零延拓 `U.indicator u`，
紧支撑（`tsupport ⊆ closure U`）且范数不变。 -/
theorem s06c_hasExtension_zero {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) {p : ℝ≥0∞} :
    sobolevIneq.HasExtension p 0 U := by
  classical
  refine ⟨1, zero_le_one, ?_⟩
  intro u hu
  have hmemU : MemLp u p (volume.restrict U) := by
    obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
    rw [show g = u from hg] at hgm
    exact hgm
  have hmeas : NullMeasurableSet U volume := hUo.measurableSet.nullMeasurableSet
  set u' : EuclideanSpace ℝ (Fin n) → ℝ := U.indicator u with hu'def
  have hmemL : MemLp u' p volume :=
    (memLp_indicator_iff_restrict hmeas).mpr hmemU
  have hu' : MemWkpOn p 0 Set.univ u' := by
    intro is his
    have his' : is = [] := List.eq_nil_of_length_eq_zero (by simpa using his)
    subst his'
    exact ⟨u', hasWeakDerivMulti_nil u', by simpa using hmemL⟩
  have hsupp : Function.support u' ⊆ U := by
    intro x hx
    by_contra hxU
    exact hx (Set.indicator_of_notMem hxU u)
  have hcs : HasCompactSupport u' :=
    hUb.isCompact_closure.of_isClosed_subset (isClosed_tsupport u') (closure_mono hsupp)
  refine ⟨u', hu', ?_, hcs, ?_⟩
  · intro x hx
    simp only [hu'def, Set.indicator_of_mem hx]
  · intro hu''
    have hnorm : wkpENorm p 0 Set.univ u' hu'' = eLpNorm u' p volume := by
      rw [wkpENorm_zero_eq p Set.univ u' hu'', Measure.restrict_univ]
    have hnormU : wkpENorm p 0 U u hu = eLpNorm u p (volume.restrict U) :=
      wkpENorm_zero_eq p U u hu
    have hleft : eLpNorm u' p volume = eLpNorm u p (volume.restrict U) := by
      rw [hu'def, eLpNorm_indicator_eq_eLpNorm_restrict hmeas]
    rw [hnorm, hnormU, hleft, ENNReal.ofReal_one, one_mul]

/-- **`HasExtension` 对所有阶 `k` 成立**。 -/
theorem s06c_hasExtension_all [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hCk : ∀ k : ℕ, IsCkBoundary U k)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∀ k : ℕ, sobolevIneq.HasExtension p k U := by
  intro k
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0
    exact s06c_hasExtension_zero hUo hUb
  · exact s06c_hasExtension_gen hUo hUb hk (hCk k) hp1 hp

/-! ## 1. `theorem:ch05-一般Sobolev不等式` (i)：`k < n/p` 的 `L^q` 估计

笔记 `\textbf{Step 1}`（L887–975）：扩张定理 → 对 `u_m ∈ C_c^∞` 按 `k` 归纳迭代 GNS
（每步指数 `p_{j+1}` 由 `1/p_{j+1} = 1/p_j - 1/n` 给出）→ 取极限。
Lean 中这一步由 `general_sobolev_lt_global`（对 `k` 归纳的整体估计）一次给出。 -/

/-- **一般的 Sobolev 不等式 (i)**（`theorem:ch05-一般Sobolev不等式` (i)，L867–889）。

设 `U ⊆ ℝⁿ` 有界开、`∂U` 为 `C^k`、`1 ≤ p`、`k ≥ 1`，且 `k < n/p`（即 `k p < n`）。
则 `u ∈ L^q(U)`，`1/q = 1/p - k/n`，且 `‖u‖_{L^q(U)} ≤ C‖u‖_{W^{k,p}(U)}`，
`C` 只依赖 `k, p, n, U`。 -/
theorem s06c_general_sobolev_lt [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {k : ℕ} (hk : 1 ≤ k) (hCk : IsCkBoundary U k)
    {p : ℝ} (hp : 1 ≤ p) (hkp : (k : ℝ) * p < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc (ENNReal.ofReal p) k U u),
      MemLp u (ENNReal.ofReal (sobolevIneq.generalExponent n k p)) (volume.restrict U) ∧
      eLpNorm u (ENNReal.ofReal (sobolevIneq.generalExponent n k p)) (volume.restrict U) ≤
        ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal p) k U u hu := by
  classical
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  -- ── 笔记 Step 1 第一式：扩张定理（紧支撑 + 范数估计）
  obtain ⟨C₁, hC₁, hext⟩ :=
    s06c_exists_ext_compact (n := n) hUo hUb hk hCk hp1 ENNReal.ofReal_ne_top
  -- ── 笔记 Step 1 的归纳结论（整体、紧支撑）
  obtain ⟨C₂, hC₂0, hg⟩ := general_sobolev_lt_global (n := n) k hp hkp
  have hC20 : (0 : ℝ) ≤ C₂ * C₁ := mul_nonneg hC₂0 hC₁.le
  refine ⟨C₂ * C₁ + 1, by linarith, ?_⟩
  intro u hu
  obtain ⟨ũ, hũ, heq, hcs, hnorm⟩ := hext u hu
  have hle := hg ũ hũ hcs
  -- `u` 与 `ũ` 在 `U` 上逐点相等 ⟹ `L^q(U)` 半范数相等
  have haesm_u : AEStronglyMeasurable u (volume.restrict U) := by
    obtain ⟨g0, hg0, hgm0⟩ := hu [] (by simp)
    rw [show g0 = u from hg0] at hgm0
    exact hgm0.aestronglyMeasurable
  have haesm_t : AEStronglyMeasurable ũ (volume.restrict U) := by
    obtain ⟨g0, hg0, hgm0⟩ := hũ [] (by simp)
    rw [show g0 = ũ from hg0, Measure.restrict_univ] at hgm0
    exact hgm0.aestronglyMeasurable.restrict
  have hae : u =ᵐ[volume.restrict U] ũ :=
    ae_eq_restrict_of_forall_mem haesm_u haesm_t (fun x hx => (heq hx).symm)
  have hWtop : wkpENormLoc (ENNReal.ofReal p) k U u hu < ⊤ := by
    rw [wkpENormLoc]
    exact wkpENormLocJet_lt_top _
  have hfin : eLpNorm u (ENNReal.ofReal (sobolevIneq.generalExponent n k p))
        (volume.restrict U) ≤
      ENNReal.ofReal (C₂ * C₁ + 1) * wkpENormLoc (ENNReal.ofReal p) k U u hu := by
    calc eLpNorm u (ENNReal.ofReal (sobolevIneq.generalExponent n k p))
          (volume.restrict U)
        = eLpNorm ũ (ENNReal.ofReal (sobolevIneq.generalExponent n k p))
            (volume.restrict U) := eLpNorm_congr_ae hae
      _ ≤ eLpNorm ũ (ENNReal.ofReal (sobolevIneq.generalExponent n k p)) volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal C₂ * wkpENorm (ENNReal.ofReal p) k Set.univ ũ hũ := hle
      _ ≤ ENNReal.ofReal C₂ *
            (ENNReal.ofReal C₁ * wkpENormLoc (ENNReal.ofReal p) k U u hu) :=
          mul_le_mul' le_rfl hnorm
      _ = ENNReal.ofReal (C₂ * C₁) * wkpENormLoc (ENNReal.ofReal p) k U u hu := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC₂0]
      _ ≤ ENNReal.ofReal (C₂ * C₁ + 1) * wkpENormLoc (ENNReal.ofReal p) k U u hu :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  exact ⟨lt_of_le_of_lt hfin (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWtop), hfin⟩


/-! ## 2. `theorem:ch05-一般Sobolev不等式` (ii)：`k > n/p` 的 `C^{k-[n/p]-1,γ}` 估计

笔记 `\textbf{Step 2}`（`n/p` 非整数，L979–1113）与 `\textbf{Step 3}`（`n/p` 为整数，
L1119–1257）：扩张定理 → 迭代 GNS 把指数升到 `r > n`（或 `W^{k-m+1,n}`）→
Morrey 不等式（`n/p` 非整数）或 `W^{1,n} ⊆ L^q` + Morrey（`n/p` 整数）→
用完备性取连续代表元。「迭代 + Morrey + 取代表元」由 `si_gsob_gt_global` /
`si_gsob_int_global` 一次给出；本节的活是把结论从 `ℝⁿ` 搬回 `U`。 -/

/-- **逐点在 `U` 上相等 ⟹ 在 `restrict U` 下 a.e. 相等**（`u` 取笔记载体、
`v` 取全空间载体，各自的 a.e. 强可测性由 `[]` 阶弱导数给出）。 -/
theorem s06c_ae_eq_of_eqOn {U : Set (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} {k : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : extMemWkpOnLoc p k U u) (hv : MemWkpOn p k Set.univ v)
    (heq : ∀ x ∈ U, v x = u x) : v =ᵐ[volume.restrict U] u := by
  refine ae_eq_restrict_of_forall_mem ?_ ?_ heq
  · obtain ⟨g0, hg0, hgm0⟩ := hv [] (by simp)
    rw [show g0 = v from hg0, Measure.restrict_univ] at hgm0
    exact hgm0.aestronglyMeasurable.restrict
  · obtain ⟨g0, hg0, hgm0⟩ := hu [] (by simp)
    rw [show g0 = u from hg0] at hgm0
    exact hgm0.aestronglyMeasurable

/-- **整体 `C^{m,γ}` 估计的 `U` 版本**。

输入 `H` 是 `f` 在 `ℝⁿ` 上的连续弱导数 jet（`si_gsob_gt_global` / `si_gsob_int_global`
的输出：连续、逐层弱导数、一致范数与一致 Hölder 界）。输出代表元 `H []` 在 `U` 上的
`C^{m,γ}` 成员性与两个半范数界。关键在于 `si_iterDeriv_eq_of_truncJet`：连续弱导数 jet
的经典迭代导数就是 jet 本身。 -/
theorem s06c_transfer_CkGamma {m : ℕ} {γ : ℝ} (hγ : 0 < γ) {K : ℝ} (hK : 0 ≤ K)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (H : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hcont : ∀ α : MultiIndex n, α.length ≤ m → Continuous (H α))
    (hder : ∀ (α : MultiIndex n) (i : Fin n), (i :: α).length ≤ m →
      HasWeakDeriv (H α) (H (i :: α)) i)
    (hsup : ∀ α : MultiIndex n, α.length ≤ m → ∀ x, |H α x| ≤ K)
    (hhol : ∀ α : MultiIndex n, α.length ≤ m → ∀ x y,
      |H α x - H α y| ≤ K * ‖x - y‖ ^ γ) :
    MemCkGamma m γ U (H []) ∧
      (∀ α : MultiIndex n, α.length ≤ m →
        supNormOn U (iterDeriv (H []) α) ≤ ENNReal.ofReal K) ∧
      (∀ α : MultiIndex n, α.length = m →
        holderSeminorm U γ (iterDeriv (H []) α) ≤ ENNReal.ofReal K) := by
  classical
  have hiter : ∀ α : MultiIndex n, α.length ≤ m → iterDeriv (H []) α = H α :=
    si_iterDeriv_eq_of_truncJet hder hcont
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact (contDiffOn_univ.mp (si_contDiffOn_of_truncJet hder hcont isOpen_univ)).contDiffOn
  · intro α hα
    rw [hiter α hα]
    exact holderOn_uniformContinuousOnBddSucc hγ ⟨K, hK, fun x _ y _ => hhol α hα x y⟩
  · intro α hα
    rw [hiter α (le_of_eq hα)]
    exact ⟨K, hK, fun x _ y _ => hhol α (le_of_eq hα) x y⟩
  · intro α hα
    rw [hiter α hα, supNormOn]
    exact iSup_le (fun x => ENNReal.ofReal_le_ofReal (hsup α hα x.1))
  · intro α hα
    rw [hiter α (le_of_eq hα)]
    exact holderSeminorm_le_of_bound hK (f := H α)
      (fun x _ y _ => hhol α (le_of_eq hα) x y)

/-- **一般的 Sobolev 不等式 (ii)，`n/p` 非整数**
（`theorem:ch05-一般Sobolev不等式` (ii)，`\textbf{Step 2}`，L979–1113）。

设 `U` 有界开、`∂U` 为 `C^k`、`1 ≤ p`、`k ≥ 1`、`n/p < k` 且 `n/p` 不是整数。
则 `u` 有代表元 `u* ∈ C^{k-[n/p]-1,γ}(Ū)`，`γ = [n/p] + 1 - n/p`，且各阶一致范数与
最高阶 Hölder 半范数都被 `C‖u‖_{W^{k,p}(U)}` 控制。 -/
theorem s06c_general_sobolev_gt_ni [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {k : ℕ} (hk : 1 ≤ k) (hCk : IsCkBoundary U k)
    {p : ℝ} (hp : 1 ≤ p) (hkp : (n : ℝ) < (k : ℝ) * p)
    (hni : sobolevIneq.IsNonInteger n p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc (ENNReal.ofReal p) k U u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict U] u ∧
        MemCkGamma (sobolevIneq.regularityOrder n k p) (sobolevIneq.gammaIndex n p) U u' ∧
        (∀ α : MultiIndex n, α.length ≤ sobolevIneq.regularityOrder n k p →
          supNormOn U (iterDeriv u' α) ≤
            ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal p) k U u hu) ∧
        (∀ α : MultiIndex n, α.length = sobolevIneq.regularityOrder n k p →
          holderSeminorm U (sobolevIneq.gammaIndex n p) (iterDeriv u' α) ≤
            ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal p) k U u hu) := by
  classical
  have hp1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  obtain ⟨C₁, hC₁, hext⟩ :=
    s06c_exists_ext_compact (n := n) hUo hUb hk hCk hp1e ENNReal.ofReal_ne_top
  obtain ⟨Cg, hCg, hglob⟩ := si_gsob_gt_global (n := n) (k := k) (p := p) hp hkp hni
  have hgpos : 0 < sobolevIneq.gammaIndex n p := (sobolevIneq.gammaIndex_mem_Ioo hni).1
  refine ⟨Cg * C₁ + 1, by nlinarith [mul_nonneg hCg hC₁.le], ?_⟩
  intro u hu
  obtain ⟨ũ, hũ, heq, hcs, hnorm⟩ := hext u hu
  obtain ⟨H, hcont, hder, hae, hsup, hhold⟩ := hglob ũ hũ hcs
  have hWtop : wkpENormLoc (ENNReal.ofReal p) k U u hu < ⊤ := by
    rw [wkpENormLoc]
    exact wkpENormLocJet_lt_top _
  -- 常数链：`‖ũ‖.toReal ≤ C₁‖u‖.toReal`
  have hWt : (wkpENorm (ENNReal.ofReal p) k Set.univ ũ hũ).toReal ≤
      C₁ * (wkpENormLoc (ENNReal.ofReal p) k U u hu).toReal := by
    calc (wkpENorm (ENNReal.ofReal p) k Set.univ ũ hũ).toReal
        ≤ (ENNReal.ofReal C₁ * wkpENormLoc (ENNReal.ofReal p) k U u hu).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop.ne) hnorm
      _ = C₁ * (wkpENormLoc (ENNReal.ofReal p) k U u hu).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁.le]
  have hK0 : 0 ≤ Cg * (wkpENorm (ENNReal.ofReal p) k Set.univ ũ hũ).toReal :=
    mul_nonneg hCg ENNReal.toReal_nonneg
  obtain ⟨hmem, hsupb, hholb⟩ :=
    s06c_transfer_CkGamma (U := U) (m := sobolevIneq.regularityOrder n k p)
      (γ := sobolevIneq.gammaIndex n p) hgpos hK0 H hcont hder hsup hhold
  -- 常数比较
  have hconst : ENNReal.ofReal (Cg * (wkpENorm (ENNReal.ofReal p) k Set.univ ũ hũ).toReal) ≤
      ENNReal.ofReal (Cg * C₁ + 1) * wkpENormLoc (ENNReal.ofReal p) k U u hu := by
    have h1 : Cg * (wkpENorm (ENNReal.ofReal p) k Set.univ ũ hũ).toReal ≤
        (Cg * C₁ + 1) * (wkpENormLoc (ENNReal.ofReal p) k U u hu).toReal := by
      nlinarith [hCg, hC₁.le, hWt, ENNReal.toReal_nonneg (a := wkpENormLoc (ENNReal.ofReal p) k U u hu)]
    calc ENNReal.ofReal (Cg * (wkpENorm (ENNReal.ofReal p) k Set.univ ũ hũ).toReal)
        ≤ ENNReal.ofReal ((Cg * C₁ + 1) *
            (wkpENormLoc (ENNReal.ofReal p) k U u hu).toReal) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (Cg * C₁ + 1) * wkpENormLoc (ENNReal.ofReal p) k U u hu := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hWtop.ne]
  refine ⟨H [], ?_, hmem, ?_, ?_⟩
  · have h1 : H [] =ᵐ[volume.restrict U] ũ := ae_mono Measure.restrict_le_self hae
    have h2 : ũ =ᵐ[volume.restrict U] u := s06c_ae_eq_of_eqOn hu hũ heq
    exact h1.trans h2
  · intro α hα
    exact le_trans (hsupb α hα) hconst
  · intro α hα
    exact le_trans (hholb α hα) hconst

/-- **一般的 Sobolev 不等式 (ii)，`n/p` 为整数**（`2 ≤ n`）
（`theorem:ch05-一般Sobolev不等式` (ii)，`\textbf{Step 3}`，L1119–1257）。

设 `U` 有界开、`∂U` 为 `C^k`、`1 ≤ p`、`k ≥ 1`、`n/p < k` 且 `n/p` 是整数。
则对**任一** `0 < γ < 1`，`u` 有代表元 `u* ∈ C^{k-n/p-1,γ}(Ū)`，且各阶一致范数与
最高阶 Hölder 半范数都被 `C‖u‖_{W^{k,p}(U)}` 控制。

（`n = 1` 时 `n/p ∈ ℤ` 迫使 `p = 1`，该一维端点由
`si_exists_memCkClosure_of_one_dim` 单独处理，本定理的 `si_gsob_int_global` 只覆盖
`2 ≤ n`。） -/
theorem s06c_general_sobolev_gt_int [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {k : ℕ} (hk : 1 ≤ k) (hCk : IsCkBoundary U k)
    {p : ℝ} (hp : 1 ≤ p) (hn : 2 ≤ n) (hkp : (n : ℝ) < (k : ℝ) * p)
    (hint : (n : ℝ) / p = (Nat.floor ((n : ℝ) / p) : ℝ))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc (ENNReal.ofReal p) k U u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict U] u ∧
        MemCkGamma (sobolevIneq.regularityOrder n k p) γ U u' ∧
        (∀ α : MultiIndex n, α.length ≤ sobolevIneq.regularityOrder n k p →
          supNormOn U (iterDeriv u' α) ≤
            ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal p) k U u hu) ∧
        (∀ α : MultiIndex n, α.length = sobolevIneq.regularityOrder n k p →
          holderSeminorm U γ (iterDeriv u' α) ≤
            ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal p) k U u hu) := by
  classical
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hp1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  obtain ⟨C₁, hC₁, hext⟩ :=
    s06c_exists_ext_compact (n := n) hUo hUb hk hCk hp1e ENNReal.ofReal_ne_top
  -- `J = [n/p]`，`n/p = J`（整数）
  set J : ℕ := Nat.floor ((n : ℝ) / p) with hJ
  have hJe : (n : ℝ) / p = (J : ℝ) := by
    rw [hJ]
    exact hint
  have hJ1 : 1 ≤ J := by
    have h1 : (0 : ℝ) < (J : ℝ) := by rw [← hJe]; positivity
    exact_mod_cast h1
  have hJk : J + 1 ≤ k := by
    have h1 : (n : ℝ) / p < (k : ℝ) := by
      rw [div_lt_iff₀ hp0]
      nlinarith
    have h2 : (J : ℝ) < (k : ℝ) := by rw [← hJe]; exact h1
    have h3 : J < k := by exact_mod_cast h2
    omega
  have hreg : sobolevIneq.regularityOrder n k p = k - J - 1 := by
    rw [sobolevIneq.regularityOrder, ← hJ]
  obtain ⟨Cg, hCg, hglob⟩ :=
    si_gsob_int_global (n := n) hn (k := k) (p := p) hp (J := J) hJe hJ1 hJk hγ0 hγ1
  rw [hreg]
  refine ⟨Cg * C₁ + 1, by nlinarith [mul_nonneg hCg hC₁.le], ?_⟩
  intro u hu
  obtain ⟨ũ, hũ, heq, hcs, hnorm⟩ := hext u hu
  obtain ⟨H, hcont, hder, hae, hsup, hhold⟩ := hglob ũ hũ hcs
  have hWtop : wkpENormLoc (ENNReal.ofReal p) k U u hu < ⊤ := by
    rw [wkpENormLoc]
    exact wkpENormLocJet_lt_top _
  have hWt : (wkpENorm (ENNReal.ofReal p) k Set.univ ũ hũ).toReal ≤
      C₁ * (wkpENormLoc (ENNReal.ofReal p) k U u hu).toReal := by
    calc (wkpENorm (ENNReal.ofReal p) k Set.univ ũ hũ).toReal
        ≤ (ENNReal.ofReal C₁ * wkpENormLoc (ENNReal.ofReal p) k U u hu).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop.ne) hnorm
      _ = C₁ * (wkpENormLoc (ENNReal.ofReal p) k U u hu).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁.le]
  have hK0 : 0 ≤ Cg * (wkpENorm (ENNReal.ofReal p) k Set.univ ũ hũ).toReal :=
    mul_nonneg hCg ENNReal.toReal_nonneg
  obtain ⟨hmem, hsupb, hholb⟩ :=
    s06c_transfer_CkGamma (U := U) (m := k - J - 1) (γ := γ) hγ0 hK0 H hcont hder hsup hhold
  have hconst : ENNReal.ofReal (Cg * (wkpENorm (ENNReal.ofReal p) k Set.univ ũ hũ).toReal) ≤
      ENNReal.ofReal (Cg * C₁ + 1) * wkpENormLoc (ENNReal.ofReal p) k U u hu := by
    have h1 : Cg * (wkpENorm (ENNReal.ofReal p) k Set.univ ũ hũ).toReal ≤
        (Cg * C₁ + 1) * (wkpENormLoc (ENNReal.ofReal p) k U u hu).toReal := by
      nlinarith [hCg, hC₁.le, hWt,
        ENNReal.toReal_nonneg (a := wkpENormLoc (ENNReal.ofReal p) k U u hu)]
    calc ENNReal.ofReal (Cg * (wkpENorm (ENNReal.ofReal p) k Set.univ ũ hũ).toReal)
        ≤ ENNReal.ofReal ((Cg * C₁ + 1) *
            (wkpENormLoc (ENNReal.ofReal p) k U u hu).toReal) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (Cg * C₁ + 1) * wkpENormLoc (ENNReal.ofReal p) k U u hu := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hWtop.ne]
  refine ⟨H [], ?_, hmem, ?_, ?_⟩
  · have h1 : H [] =ᵐ[volume.restrict U] ũ := ae_mono Measure.restrict_le_self hae
    have h2 : ũ =ᵐ[volume.restrict U] u := s06c_ae_eq_of_eqOn hu hũ heq
    exact h1.trans h2
  · intro α hα
    exact le_trans (hsupb α hα) hconst
  · intro α hα
    exact le_trans (hholb α hα) hconst


/-! ## 3. `theorem:ch05-一般Sobolev不等式` (ii) 的 `p = ∞` 分支

笔记 L977 把 `p = ∞` 一句带过（「结论就是 Morrey 不等式中 `p = ∞` 的情形」），
但 Morrey 的 `p = ∞` 情形只给 `C^{0,1}`（见 `NOTES_ISSUES` 第 24 条），`k ≥ 2` 时
不够用。这里的最小修正路线是：`U` 有界故 `W^{k,∞}(U) ⊆ W^{k,q}(U)`（`q` 任意
`1 ≤ q < ∞`，同一个弱导数 jet）；取 `q = n/(1-γ) > n` 后 `n/q = 1-γ` 非整数、
`k > n/q`，于是 `\textbf{Step 2}` 的结论（`s06c_general_sobolev_gt_ni`）给出
`C^{k-[n/q]-1, γ'}(Ū) = C^{k-1, 1-1/q}(Ū)` 与所需的范数估计，而最后的指数链
把 `C^{k-1,1}`（§5.4 的 `corollary:ch05-Wkinfty代表元`）也一并覆盖。 -/

/-- **升指数**：`U` 有界时 `W^{k,∞}(U) ⊆ W^{k,q}(U)`（`1 ≤ q < ∞`），
同一个弱导数 jet 可用，半范数只多出因子 `|U|^{1/q}`。 -/
theorem s06c_lift_exponent [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ k U u)
    {q : ℝ} (hq : 1 ≤ q) :
    ∃ hq' : extMemWkpOnLoc (ENNReal.ofReal q) k U u,
      wkpENormLoc (ENNReal.ofReal q) k U u hq' ≤
        ENNReal.ofReal ((volume U).toReal ^ (1 / q)) * wkpENormLoc ⊤ k U u hu := by
  classical
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq
  have hUfin : (volume : Measure (EuclideanSpace ℝ (Fin n))) U < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_closure)) hUb.isCompact_closure.measure_lt_top
  -- 常数改写：`(volume U) ^ (1/q) = ofReal ((volume U).toReal ^ (1/q))`
  have hcrw : (volume.restrict U) Set.univ ^
        (1 / (ENNReal.ofReal q).toReal - 1 / (⊤ : ℝ≥0∞).toReal)
      = ENNReal.ofReal ((volume U).toReal ^ (1 / q)) := by
    rw [show (volume.restrict U) Set.univ = volume U from by simp,
      show (1 : ℝ) / (ENNReal.ofReal q).toReal - 1 / (⊤ : ℝ≥0∞).toReal = 1 / q from by
        rw [ENNReal.toReal_ofReal hqpos.le]
        simp]
    conv_lhs => rw [← ENNReal.ofReal_toReal hUfin.ne (a := volume U)]
    exact ENNReal.ofReal_rpow_of_nonneg (x := (volume U).toReal)
      ENNReal.toReal_nonneg (by positivity : (0 : ℝ) ≤ 1 / q)
  -- 逐项估计
  have hpt : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f ⊤ (volume.restrict U) →
      eLpNorm f (ENNReal.ofReal q) (volume.restrict U) ≤
        eLpNorm f ⊤ (volume.restrict U) * ENNReal.ofReal ((volume U).toReal ^ (1 / q)) := by
    intro f hf
    have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict U) (f := f) (p := ENNReal.ofReal q) (q := ⊤)
      le_top hf.aestronglyMeasurable
    rwa [hcrw] at hb
  set J := extWkpJetOf hu with hJdef
  have hmemq : ∀ is : MultiIndex n, is.length ≤ k →
      MemLp (J.jet is) (ENNReal.ofReal q) (volume.restrict U) := by
    intro is his
    refine lt_of_le_of_lt (hpt (J.jet is) (J.memLp is his)) ?_
    exact ENNReal.mul_lt_top (J.memLp is his) ENNReal.ofReal_lt_top
  let Jq : ExtWkpJet (ENNReal.ofReal q) k U u :=
    { jet := J.jet
      nil := J.nil
      memLp := hmemq
      step := J.step }
  refine ⟨Jq.extMemWkpOnLoc, ?_⟩
  rw [wkpENormLoc_eq_jet hUo hq1 Jq.extMemWkpOnLoc Jq,
    wkpENormLoc_eq_jet hUo le_top hu J, wkpENormLocJet, wkpENormLocJet]
  calc (∑ is ∈ listsUpTo (n := n) k,
        eLpNorm (Jq.jet is) (ENNReal.ofReal q) (volume.restrict U))
      ≤ ∑ is ∈ listsUpTo (n := n) k,
          eLpNorm (J.jet is) ⊤ (volume.restrict U) *
            ENNReal.ofReal ((volume U).toReal ^ (1 / q)) := by
        refine Finset.sum_le_sum (fun is his => ?_)
        exact hpt (J.jet is) (J.memLp is (mem_listsUpTo.mp his))
    _ = (∑ is ∈ listsUpTo (n := n) k,
          eLpNorm (J.jet is) ⊤ (volume.restrict U)) *
            ENNReal.ofReal ((volume U).toReal ^ (1 / q)) := (Finset.sum_mul _ _ _).symm
    _ = ENNReal.ofReal ((volume U).toReal ^ (1 / q)) *
          ∑ is ∈ listsUpTo (n := n) k,
            eLpNorm (J.jet is) ⊤ (volume.restrict U) := mul_comm _ _

/-- **一般的 Sobolev 不等式 (ii)，`p = ∞`**（`theorem:ch05-一般Sobolev不等式` (ii)
的 `p = ∞` 分支，L977）。

设 `U` 有界开、`∂U` 为 `C^k`、`k ≥ 1`、`0 < γ < 1`。则 `u ∈ W^{k,∞}(U)` 有代表元
`u* ∈ C^{k-1,γ}(Ū)`，且各阶一致范数与最高阶 Hölder 半范数都被 `C‖u‖_{W^{k,∞}(U)}`
控制（`n/p = 0` 是整数，故按笔记的约定 `γ` 可取 `(0,1)` 中任一数，
`k - [n/p] - 1 = k - 1`）。 -/
theorem s06c_general_sobolev_gt_top [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {k : ℕ} (hk : 1 ≤ k) (hCk : IsCkBoundary U k)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc ⊤ k U u),
      ∃ u' : EuclideanSpace ℝ (Fin n) → ℝ,
        u' =ᵐ[volume.restrict U] u ∧
        MemCkGamma (k - 1) γ U u' ∧
        (∀ α : MultiIndex n, α.length ≤ k - 1 →
          supNormOn U (iterDeriv u' α) ≤ ENNReal.ofReal C * wkpENormLoc ⊤ k U u hu) ∧
        (∀ α : MultiIndex n, α.length = k - 1 →
          holderSeminorm U γ (iterDeriv u' α) ≤
            ENNReal.ofReal C * wkpENormLoc ⊤ k U u hu) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have h1γ : (0 : ℝ) < 1 - γ := by linarith
  set q : ℝ := (n : ℝ) / (1 - γ) with hqdef
  have hn1 : (1 : ℝ) ≤ (n : ℝ) :=
    by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hqn : (1 : ℝ) ≤ q := by
    rw [hqdef, le_div_iff₀ h1γ]
    nlinarith
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hqn
  have hnq : (n : ℝ) / q = 1 - γ := by
    rw [hqdef]
    field_simp
  have hfloor : Nat.floor (1 - γ) = 0 := by
    rw [Nat.floor_eq_zero]
    linarith
  have hreg : sobolevIneq.regularityOrder n k q = k - 1 := by
    rw [sobolevIneq.regularityOrder, hnq, hfloor]
    omega
  have hni : sobolevIneq.IsNonInteger n q := by
    rw [sobolevIneq.IsNonInteger, hnq, hfloor]
    push_cast
    linarith
  have hkq : (n : ℝ) < (k : ℝ) * q := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2 : (n : ℝ) < q := by
      rw [hqdef, lt_div_iff₀ h1γ]
      nlinarith
    nlinarith
  obtain ⟨C₀, hC₀, hmain⟩ :=
    s06c_general_sobolev_gt_ni (n := n) hUo hUb hk hCk hqn hkq hni
  have hc0 : 0 ≤ (volume U).toReal ^ (1 / q) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hCpos : 0 < C₀ * ((volume U).toReal ^ (1 / q)) + 1 := by
    have h1 : 0 ≤ C₀ * ((volume U).toReal ^ (1 / q)) := mul_nonneg hC₀.le hc0
    linarith
  refine ⟨C₀ * ((volume U).toReal ^ (1 / q)) + 1, hCpos, ?_⟩
  intro u hu
  obtain ⟨hq', hlift⟩ := s06c_lift_exponent (n := n) hUo hUb hu hqn
  obtain ⟨u', hae, hmem, hsup, hhol⟩ := hmain u hq'
  have hgi : sobolevIneq.gammaIndex n q = γ := by
    rw [sobolevIneq.gammaIndex, hnq, hfloor]
    push_cast
    ring
  rw [hreg] at hmem hsup hhol
  rw [hgi] at hmem hhol
  -- 常数链
  have hconst : ENNReal.ofReal C₀ * wkpENormLoc (ENNReal.ofReal q) k U u hq' ≤
      ENNReal.ofReal (C₀ * ((volume U).toReal ^ (1 / q)) + 1) * wkpENormLoc ⊤ k U u hu := by
    calc ENNReal.ofReal C₀ * wkpENormLoc (ENNReal.ofReal q) k U u hq'
        ≤ ENNReal.ofReal C₀ *
            (ENNReal.ofReal ((volume U).toReal ^ (1 / q)) * wkpENormLoc ⊤ k U u hu) :=
          mul_le_mul' le_rfl hlift
      _ = ENNReal.ofReal (C₀ * ((volume U).toReal ^ (1 / q))) * wkpENormLoc ⊤ k U u hu := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀.le]
      _ ≤ ENNReal.ofReal (C₀ * ((volume U).toReal ^ (1 / q)) + 1) * wkpENormLoc ⊤ k U u hu :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  exact ⟨u', hae, hmem, fun α hα => le_trans (hsup α hα) hconst,
    fun α hα => le_trans (hhol α hα) hconst⟩

end LeanProject.PDE
