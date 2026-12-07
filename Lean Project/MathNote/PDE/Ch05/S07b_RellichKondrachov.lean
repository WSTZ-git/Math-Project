import MathNote.PDE.Compactness.Compactness
import MathNote.PDE.Ch05.S04e_ExtTheorem
import MathNote.PDE.Ch05.S07_Compactness

/-!
# 第 5 章 §7 Rellich--Kondrachov 紧性定理（按笔记的四个情形）

对应 LaTeX：`contents/Chapter-05/section-07.tex`。

* `theorem:Rellich--Kondrachov紧性定理`（87–459）：四个情形分别形式化；
* `section-07.tex` 第 461–505 行的 `remark`（无 `\label`）：`q` 范围的反例。

## 与 §7 笔记的对应

| 情形 | LaTeX 行号 | Lean |
|---|---|---|
| (1) `1 ≤ p < n`、`1 ≤ q < p*` | 112–277 | `rk_rellich_case1` |
| (2) `p = n`、`1 ≤ q < ∞` | 278–427 | `rk_rellich_case2` |
| (3) `n < p ≤ ∞`、`1 ≤ q ≤ ∞` | 428–449 | S07c: `rk_rellich_case3` |
| (4) `W_0^{1,p}`、`1 ≤ q < p*` | 450–457 | 未完成 |
| 反例 | 461–505 | 未完成 |

笔记把 `W^{1,p}(U) ⊂⊂ L^q(U)` 的证明写成「连续嵌入 (i) + 紧性 (ii)」两步。
本文件的载体与笔记一致：`extMemWkpOnLoc p 1 U u`（`S00_Carrier.lean`）。

定量扩张定理 `extension_exists_norm` 已在 `S04e_ExtTheorem.lean` 证成；本文件
用它推出 `HasExtension`（`hasExtension_of_extension_exists_norm`），
从而可以调用 `Compactness/Compactness.lean` 里已证的 Fréchet--Kolmogorov
机器（`fk_exists_subseq_tendsto`、`fk_translate_le`、`fk_eLpNorm_interp_le`、
`fk_rellich_compact`）——**不再把 `HasExtension` 写进任何定理假设**。
-/

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace LeanProject.PDE.Ch05

open LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 8000000

/-! ## 0. 定量扩张定理 ⟹ `HasExtension` -/

/-- **定量扩张定理推出 `HasExtension`**（`sobolevIneq.HasExtension`，§7 情形 (2)(3)
的连续嵌入要用的旧库接口）。

`HasExtension` 要求延拓 `u'` 具紧支撑。这里取 `u' := ζ·ũ`，其中 `ũ` 是
`extension_exists_norm` 给出的定量延拓、`ζ ∈ C_c^∞` 在 `U` 上等于 `1`
（`fk_cutoff_exists`），再用 §4 的内部片定量估计（`ext_exists_interior_piece`，
取 `Ω = ℝⁿ`）把范数控制成 `C_ζ·C_ext` 倍。 -/
theorem hasExtension_of_extension_exists_norm [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hC1 : IsCkBoundary U 1) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    sobolevIneq.HasExtension p 1 U := by
  classical
  -- ── 定量扩张定理（LaTeX `theorem:ch05-扩张定理`）
  obtain ⟨C₁, hC₁, hext⟩ := extension_exists_norm (n := n) hUo hUb hC1 hp1 hp
  -- ── 截断 `ζ`：`ζ = 1` 于 `U`、紧支撑
  obtain ⟨R, ζ, -, hζcd, hζc, hζ1, hζ0, hζle, -⟩ := fk_cutoff_exists (n := n) hUo hUb
  -- ── 内部片定量估计（`Ω = ℝⁿ`）
  obtain ⟨C₂, hC₂0, hC₂⟩ := ext_exists_interior_piece (n := n) (U := Set.univ) hp1
    isOpen_univ hζcd hζc (Set.subset_univ (tsupport ζ))
  refine ⟨C₂ * C₁, mul_nonneg hC₂0 hC₁.le, ?_⟩
  intro u hu
  have huloc : extMemWkpOnLoc p 1 U u := extMemWkpOnLoc.of_memWkpOn hu
  obtain ⟨ũ, hũ, hũeq, hũbd⟩ := hext u huloc
  obtain ⟨hf, hfbd⟩ := hC₂ ũ hũ
  refine ⟨fun x => ζ x * ũ x, hf, ?_, hζc.mul_right, ?_⟩
  · -- `ζ·ũ = u` 于 `U`
    intro x hx
    show ζ x * ũ x = u x
    rw [hζ1 x hx, one_mul, hũeq hx]
  · -- 范数链：`‖ζũ‖ ≤ C₂‖ũ‖ ≤ C₂C₁‖u‖`
    intro hf'
    rw [wkpENorm_congr hf' hf]
    refine le_trans hfbd ?_
    have hnormU : wkpENormLoc p 1 U u huloc = wkpENorm p 1 U u hu :=
      ext_wkpENormLoc_eq_wkpENorm hp1 hUo huloc hu
    calc ENNReal.ofReal C₂ * wkpENormLoc p 1 Set.univ ũ hũ
        ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * wkpENormLoc p 1 U u huloc) :=
          mul_le_mul' le_rfl hũbd
      _ = ENNReal.ofReal (C₂ * C₁) * wkpENormLoc p 1 U u huloc := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC₂0]
      _ = ENNReal.ofReal (C₂ * C₁) * wkpENorm p 1 U u hu := by rw [hnormU]

/-! ## 0.2 截断-延拓辅助（四个情形共用的「笔记载体 ⟹ 紧支撑全空间载体」） -/

/-- **截断-延拓**：u ∈ W^{1,p}(U)（笔记载体）可以换成全空间 MemWkpOn 的**紧支撑**
函数 `，在 U 上取值不变，且 ‖f‖_{W^{1,p}(ℝⁿ)} ≤ C‖u‖_{W^{1,p}(U)}，C 与 u 无关。

构造：extension_exists_norm 给定量延拓 ũ（ũ = u 于 U），再乘
ζ ∈ C_c^∞、ζ ≡ 1 于 U（`k_cutoff_exists）；ζ·ũ 的范数由 §4 的内部片
估计 ext_exists_interior_piece（Ω = ℝⁿ）控制。 -/
theorem rk_exists_truncation [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc p 1 U u),
      ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : MemWkpOn p 1 Set.univ f),
        (∀ x ∈ U, f x = u x) ∧ HasCompactSupport f ∧
        wkpENorm p 1 Set.univ f hf ≤ ENNReal.ofReal C * wkpENormLoc p 1 U u hu := by
  classical
  obtain ⟨C₁, hC₁, hext⟩ := extension_exists_norm (n := n) hUo hUb hC1 hp1 hp
  obtain ⟨R, ζ, -, hζcd, hζc, hζ1, hζ0, hζle, -⟩ := fk_cutoff_exists (n := n) hUo hUb
  obtain ⟨C₂, hC₂0, hC₂⟩ := ext_exists_interior_piece (n := n) (U := Set.univ) hp1
    isOpen_univ hζcd hζc (Set.subset_univ (tsupport ζ))
  have hCg0 : (0 : ℝ) < C₂ * C₁ + 1 := by
    have := mul_nonneg hC₂0 hC₁.le; linarith
  refine ⟨C₂ * C₁ + 1, hCg0, ?_⟩
  intro u hu
  obtain ⟨ũ, hũ, hũeq, hũbd⟩ := hext u hu
  obtain ⟨hf, hfbd⟩ := hC₂ ũ hũ
  refine ⟨fun x => ζ x * ũ x, hf, ?_, hζc.mul_right, ?_⟩
  · intro x hx
    show ζ x * ũ x = u x
    rw [hζ1 x hx, one_mul, hũeq hx]
  · refine le_trans hfbd ?_
    calc ENNReal.ofReal C₂ * wkpENormLoc p 1 Set.univ ũ hũ
        ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * wkpENormLoc p 1 U u hu) :=
          mul_le_mul' le_rfl hũbd
      _ = ENNReal.ofReal (C₂ * C₁) * wkpENormLoc p 1 U u hu := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC₂0]
      _ ≤ ENNReal.ofReal (C₂ * C₁ + 1) * wkpENormLoc p 1 U u hu := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

/-! ## 情形 (1)：1 ≤ p < n、1 ≤ q < p*（LaTeX 112–276 行） -/

/-- W^{1,p}(U) ⊂⊂ L^q(U)（definition:ch05-紧嵌入）的**序列形式**，载体取笔记的
extMemWkpOnLoc：

* (i) 定量范数不等式 ‖u‖_{L^q(U)} ≤ C‖u‖_{W^{1,p}(U)}；
* (ii) W^{1,p}(U) 中每个（半范数）有界序列都有子列在 L^q(U) 中收敛。 -/
def RkEmbedding (p q : ℝ≥0∞) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc p 1 U u),
      eLpNorm u q (volume.restrict U) ≤ ENNReal.ofReal C * wkpENormLoc p 1 U u hu) ∧
    ∀ (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ m, extMemWkpOnLoc p 1 U (u m)) →
      (∃ C : ℝ, ∀ m (h : extMemWkpOnLoc p 1 U (u m)),
        wkpENormLoc p 1 U (u m) h ≤ ENNReal.ofReal C) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (sub : ℕ → ℕ), StrictMono sub ∧
        MemLp v q (volume.restrict U) ∧
        Filter.Tendsto (fun j => eLpNorm (fun x => u (sub j) x - v x) q (volume.restrict U))
          Filter.atTop (nhds 0)

/-- **情形 (1) 的连续嵌入**（LaTeX 112–116 行，eq::rellich-continuous）：

1 ≤ p < n、1 ≤ q < p* = np/(n-p) 时，‖u‖_{L^q(U)} ≤ C‖u‖_{W^{1,p}(U)}。

笔记：「由 GNS 不等式知 W^{1,p}(U) ⊂ L^q(U)，‖u‖_{L^q(U)} ≤ C‖u‖_{W^{1,p}(U)}」。
证明按笔记的两段估计实现：
* q = p* 处的 L^{p*} 界由 §6 的 	heorem:ch05-W1p估计（sobolevIneq.w1p_estimate）给出，
  其 HasExtension 假设由定量扩张定理提供（hasExtension_of_extension_exists_norm）；
* p ≤ q < p* 时用 `eq:ch05-Lq插值估计`（`section-07.tex` 第 193–202 行）的**实插值**（`k_eLpNorm_interp_le）；
* q < p 时用 U 有限测度上的 L^q–L^p 比较。 -/
theorem rk_case1_continuous [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p q : ℝ} (hp1 : 1 ≤ p) (hpn : p < n) (hq1 : 1 ≤ q)
    (hq : q < sobolevIneq.conjugateExponent n p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc (ENNReal.ofReal p) 1 U u),
      eLpNorm u (ENNReal.ofReal q) (volume.restrict U)
        ≤ ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal p) 1 U u hu := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hpn' : p < (n : ℝ) := by exact_mod_cast hpn
  have hp1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hpetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  -- 截断-延拓常数
  obtain ⟨Cg, hCg, hgad⟩ := rk_exists_truncation (n := n) hUo hUb hC1 hp1e hpetop
  -- L^{p*} 估计的常数（§6 	heorem:ch05-W1p估计）
  obtain ⟨Cs, hCs0, hGs⟩ := sobolevIneq.w1p_estimate (n := n) hp1 hpn'
    (hasExtension_of_extension_exists_norm hUo hUb hC1 hp1e hpetop)
  -- U 的测度有限
  obtain ⟨RU, hRU⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hUfin : volume U ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hRU)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) RU).measure_lt_top)
  have hUuniv : (volume.restrict U) Set.univ = volume U := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  -- q < p 分支的有限测度因子
  set K : ℝ := (volume U).toReal ^ (1 / q - 1 / p) with hKdef
  have hK0 : 0 ≤ K := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨Cg * (K + 1 + Cs) + 1, by nlinarith [hCg.le, hK0, hCs0], ?_⟩
  intro u hu
  -- ── 截断-延拓（LaTeX 118–122 行 eq::j8j39029292--1111）
  obtain ⟨f, hf, hfeq, hfcs, hfbd⟩ := hgad u hu
  have hfU : MemWkpOn (ENNReal.ofReal p) 1 U f := hf.mono_set (Set.subset_univ U)
  set D : ℝ := (wkpENormLoc (ENNReal.ofReal p) 1 U u hu).toReal with hDdef
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDtop : wkpENormLoc (ENNReal.ofReal p) 1 U u hu ≠ ⊤ :=
    ne_of_lt (wkpENormLocJet_lt_top (extWkpJetOf hu))
  have hmem : MemLp u (ENNReal.ofReal p) (volume.restrict U) := by
    have h := (extWkpJetOf hu).memLp ([] : MultiIndex n) (by simp)
    rwa [(extWkpJetOf hu).nil] at h
  have hmeas : AEStronglyMeasurable u (volume.restrict U) := hmem.aestronglyMeasurable
  -- ` = u 于 U，故各 L^r 范数相同
  have hEqOn : f =ᵐ[volume.restrict U] u := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
    exact Filter.Eventually.of_forall (fun x hx => hfeq x hx)
  have hagree : ∀ r : ℝ≥0∞, eLpNorm u r (volume.restrict U) = eLpNorm f r (volume.restrict U) :=
    fun r => (eLpNorm_congr_ae hEqOn).symm
  -- ‖f‖_{W^{1,p}(U)} ≤ Cg·D
  have hWU : wkpENorm (ENNReal.ofReal p) 1 U f hfU ≤ ENNReal.ofReal (Cg * D) := by
    calc wkpENorm (ENNReal.ofReal p) 1 U f hfU
        ≤ wkpENorm (ENNReal.ofReal p) 1 Set.univ f hf :=
          ext_wkpENorm_mono_set (Set.subset_univ U) hf hfU
      _ ≤ ENNReal.ofReal Cg * wkpENormLoc (ENNReal.ofReal p) 1 U u hu := hfbd
      _ = ENNReal.ofReal (Cg * D) := by
          rw [← ENNReal.ofReal_toReal hDtop, ← ENNReal.ofReal_mul hCg.le]
  -- L^p 界
  have hLp : eLpNorm u (ENNReal.ofReal p) (volume.restrict U) ≤ ENNReal.ofReal (Cg * D) := by
    rw [hagree]
    exact le_trans (fk_eLpNorm_le_wkpENorm hfU) hWU
  -- L^{p*} 界
  have hLps : eLpNorm u (ENNReal.ofReal (sobolevIneq.conjugateExponent n p))
        (volume.restrict U) ≤ ENNReal.ofReal (Cs * (Cg * D)) := by
    rw [hagree]
    refine le_trans (hGs f hfU).2 ?_
    calc ENNReal.ofReal Cs * wkpENorm (ENNReal.ofReal p) 1 U f hfU
        ≤ ENNReal.ofReal Cs * ENNReal.ofReal (Cg * D) := mul_le_mul' le_rfl hWU
      _ = ENNReal.ofReal (Cs * (Cg * D)) := (ENNReal.ofReal_mul hCs0).symm
  by_cases hqp : q < p
  · -- ── 分支 q < p：U 有限测度上的 L^q–L^p 比较
    have hqp_inv : (0 : ℝ) ≤ 1 / q - 1 / p := by
      have hlt : 1 / p < 1 / q := one_div_lt_one_div_of_lt hq0 hqp
      linarith
    have hpow : (volume.restrict U) Set.univ ^
          (1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal p).toReal) = ENNReal.ofReal K := by
      rw [hUuniv, ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp0.le]
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hqp_inv]
      rw [ENNReal.ofReal_toReal hUfin]
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U) (f := u)
      (p := ENNReal.ofReal q) (q := ENNReal.ofReal p)
      (ENNReal.ofReal_le_ofReal hqp.le) hmeas
    rw [hpow] at hcmp
    refine le_trans hcmp ?_
    refine le_trans (mul_le_mul' hLp le_rfl) ?_
    rw [show ENNReal.ofReal (Cg * D) * ENNReal.ofReal K
        = ENNReal.ofReal (Cg * K * D) by
      rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf]
    have h2 : ENNReal.ofReal D ≤ wkpENormLoc (ENNReal.ofReal p) 1 U u hu :=
      le_of_eq (ENNReal.ofReal_toReal hDtop)
    calc ENNReal.ofReal (Cg * K * D)
        = ENNReal.ofReal (Cg * K) * ENNReal.ofReal D := by
          rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Cg * (K + 1 + Cs)) * ENNReal.ofReal D := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          exact mul_le_mul_of_nonneg_left (by linarith) hCg.le
      _ ≤ ENNReal.ofReal (Cg * (K + 1 + Cs) + 1) * ENNReal.ofReal D := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
      _ ≤ ENNReal.ofReal (Cg * (K + 1 + Cs) + 1) * wkpENormLoc (ENNReal.ofReal p) 1 U u hu :=
          mul_le_mul' le_rfl h2
  · -- ── 分支 p ≤ q < p*：实插值（`eq:ch05-Lq插值估计`，`section-07.tex` 第 198–202 行）
    push_neg at hqp
    set r : ℝ := sobolevIneq.conjugateExponent n p with hrdef
    have hpr : p < r := sobolevIneq.conjugateExponent_gt_self hp0 hpn'
    have hr1 : 1 < r := sobolevIneq.conjugateExponent_gt_one hp1 hpn
    have hrp : 0 < r - p := by linarith
    have hqr : q < r := by rw [hrdef]; exact hq
    set θ : ℝ := (q - p) * r / (q * (r - p)) with hθdef
    have hθ0 : 0 ≤ θ := by
      rw [hθdef]; exact div_nonneg (mul_nonneg (by linarith) (le_of_lt (lt_trans hp0 hpr))) (by positivity)
    have hθ1 : θ ≤ 1 := by
      rw [hθdef, div_le_one (by positivity)]; nlinarith
    have hθ1' : θ < 1 := by
      rw [hθdef, div_lt_one (by positivity)]; nlinarith
    have hθ : 1 / q = (1 - θ) / p + θ / r := by
      rw [hθdef]
      field_simp [hp0.ne', hq0.ne', (lt_trans hp0 hpr).ne', hrp.ne']
      ring
    have hint := fk_eLpNorm_interp_le (μ := volume.restrict U) (g := u)
      (a := Cg * D) (b := Cs * (Cg * D))
      hp1 hqp hqr.le hr1 hθ0 hθ1 hθ (mul_nonneg hCg.le hD0) (by positivity) hmeas hLp hLps
    refine le_trans hint ?_
    set b : ℝ := Cs * (Cg * D) with hbdef
    have hb0 : 0 ≤ b := by rw [hbdef]; exact mul_nonneg hCs0 (mul_nonneg hCg.le hD0)
    have hCD0 : 0 ≤ Cg * D := mul_nonneg hCg.le hD0
    have hmax : ENNReal.ofReal ((Cg * D) ^ (1 - θ) * b ^ θ)
        ≤ ENNReal.ofReal (Cg * (1 + Cs) * D) := by
      apply ENNReal.ofReal_le_ofReal
      have h1 : (Cg * D) ^ (1 - θ) * b ^ θ ≤ max (Cg * D) b := by
        by_cases hM : max (Cg * D) b ≤ 0
        · have ha0 : Cg * D = 0 := le_antisymm (le_trans (le_max_left _ _) hM) hCD0
          have hb0' : b = 0 := le_antisymm (le_trans (le_max_right _ _) hM) hb0
          rw [ha0, hb0']
          by_cases hθz : θ = 0
          · rw [hθz]; simp
          · rw [Real.zero_rpow (by linarith : (1 : ℝ) - θ ≠ 0), Real.zero_rpow hθz, mul_zero]
            simp
        · push_neg at hM
          have haM : Cg * D ≤ max (Cg * D) b := le_max_left _ _
          have hbM : b ≤ max (Cg * D) b := le_max_right _ _
          have e1 : (Cg * D) ^ (1 - θ) ≤ (max (Cg * D) b) ^ (1 - θ) :=
            Real.rpow_le_rpow hCD0 haM (by linarith)
          have e2 : b ^ θ ≤ (max (Cg * D) b) ^ θ := Real.rpow_le_rpow hb0 hbM hθ0
          calc (Cg * D) ^ (1 - θ) * b ^ θ
              ≤ (max (Cg * D) b) ^ (1 - θ) * (max (Cg * D) b) ^ θ :=
                  mul_le_mul e1 e2 (by positivity) (by positivity)
            _ = (max (Cg * D) b) ^ ((1 - θ) + θ) := by rw [Real.rpow_add hM]
            _ = max (Cg * D) b := by
                rw [show (1 - θ) + θ = (1 : ℝ) by ring, Real.rpow_one]
      refine le_trans h1 (max_le ?_ ?_)
      · calc Cg * D = Cg * D * 1 := by ring
          _ ≤ Cg * D * (1 + Cs) := mul_le_mul_of_nonneg_left (by linarith) hCD0
          _ = Cg * (1 + Cs) * D := by ring
      · rw [hbdef]
        calc Cs * (Cg * D) ≤ (1 + Cs) * (Cg * D) :=
              mul_le_mul_of_nonneg_right (by linarith) hCD0
          _ = Cg * (1 + Cs) * D := by ring
    refine le_trans hmax ?_
    rw [show ENNReal.ofReal (Cg * (1 + Cs) * D)
        = ENNReal.ofReal (Cg * (1 + Cs)) * ENNReal.ofReal D by
      rw [ENNReal.ofReal_mul (by positivity)]]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_)
      (le_of_eq (ENNReal.ofReal_toReal hDtop))
    calc Cg * (1 + Cs) ≤ Cg * (K + 1 + Cs) := mul_le_mul_of_nonneg_left (by linarith) hCg.le
      _ ≤ Cg * (K + 1 + Cs) + 1 := by linarith

/-- **情形 (1) 的紧性**（LaTeX 116–276 行）。

笔记的证明分五步（Fréchet--Kolmogorov 路线）：
1. 由扩张定理把 u_m 换成 ū_m ∈ W^{1,p}(ℝⁿ)，ū_m = u_m 于 U、支撑在固定有界开集、范数一致有界；
2. 设 u_m 都紧支撑于 V（本文件用 `k_cutoff_exists 的截断 ζ 实现）；
3. 磨光 u_m^ε = η_ε * u_m，用 Arzelà--Ascoli 抽出一致收敛子列（本文件用
   `k_exists_subseq_tendsto，它是这条路线在 L^p 上的等价形式）；
4. 对角化（`k_exists_subseq_tendsto 内部完成）；
5. L^q 平移连续性/插值估计（`k_eLpNorm_interp_le）把 L^p 收敛提升为 L^q 收敛。

本文件把 1–5 步整体交给 `k_rellich_compact，只补上**笔记载体到全空间载体的转换**
（
k_exists_truncation：截断-延拓，且 `_m = u_m 于 U）。 -/
theorem rk_case1_compact [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p q : ℝ} (hp1 : 1 ≤ p) (hpn : p < n) (hq1 : 1 ≤ q)
    (hq : q < sobolevIneq.conjugateExponent n p) :
    ∀ (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ m, extMemWkpOnLoc (ENNReal.ofReal p) 1 U (u m)) →
      (∃ C : ℝ, ∀ m (h : extMemWkpOnLoc (ENNReal.ofReal p) 1 U (u m)),
        wkpENormLoc (ENNReal.ofReal p) 1 U (u m) h ≤ ENNReal.ofReal C) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (sub : ℕ → ℕ), StrictMono sub ∧
        MemLp v (ENNReal.ofReal q) (volume.restrict U) ∧
        Filter.Tendsto (fun j => eLpNorm (fun x => u (sub j) x - v x)
          (ENNReal.ofReal q) (volume.restrict U)) Filter.atTop (nhds 0) := by
  classical
  intro u hu huC
  have hp1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hpetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  -- ── 截断-延拓（LaTeX 118–127 行）：`_m = u_m 于 U、紧支撑、范数受控
  obtain ⟨Cg, hCg, hgad⟩ := rk_exists_truncation (n := n) hUo hUb hC1 hp1e hpetop
  choose f hf hfeq hfcs hfbd using fun m => hgad (u m) (hu m)
  have hfU : ∀ m, MemWkpOn (ENNReal.ofReal p) 1 U (f m) :=
    fun m => (hf m).mono_set (Set.subset_univ U)
  -- 原序列的有界性
  obtain ⟨B₀, hB₀⟩ := huC
  set B : ℝ := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  -- ` 序列的有界性
  have hbound : ∀ m (h : MemWkpOn (ENNReal.ofReal p) 1 U (f m)),
      wkpNormReal (ENNReal.ofReal p) 1 U (f m) h ≤ Cg * B := by
    intro m h
    have h1 : wkpENorm (ENNReal.ofReal p) 1 U (f m) h
        ≤ wkpENorm (ENNReal.ofReal p) 1 Set.univ (f m) (hf m) :=
      ext_wkpENorm_mono_set (Set.subset_univ U) (hf m) h
    have h2 : wkpENorm (ENNReal.ofReal p) 1 Set.univ (f m) (hf m)
        ≤ ENNReal.ofReal Cg * wkpENormLoc (ENNReal.ofReal p) 1 U (u m) (hu m) := hfbd m
    have h3 : wkpENormLoc (ENNReal.ofReal p) 1 U (u m) (hu m) ≤ ENNReal.ofReal B :=
      le_trans (hB₀ m (hu m)) (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have h4 : wkpENorm (ENNReal.ofReal p) 1 U (f m) h ≤ ENNReal.ofReal (Cg * B) := by
      calc wkpENorm (ENNReal.ofReal p) 1 U (f m) h
          ≤ ENNReal.ofReal Cg * wkpENormLoc (ENNReal.ofReal p) 1 U (u m) (hu m) :=
            le_trans h1 h2
        _ ≤ ENNReal.ofReal Cg * ENNReal.ofReal B := mul_le_mul' le_rfl h3
        _ = ENNReal.ofReal (Cg * B) := (ENNReal.ofReal_mul hCg.le).symm
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCg.le hB0) h4
  -- ── Fréchet--Kolmogorov + 对角化 + L^q 估计都封装在 `k_rellich_compact
  have hExt := hasExtension_of_extension_exists_norm hUo hUb hC1 hp1e hpetop
  obtain ⟨v, sub, hsub, hv, hconv⟩ :=
    fk_rellich_compact (n := n) hUo hUb hC1 hp1 hpn hExt hq1 hq f hfU ⟨Cg * B, hbound⟩
  -- 零阶：iterDeriv _ [] = _
  obtain ⟨g, hg, hlim⟩ := hconv [] (by simp)
  rw [show g = v from hg] at hlim
  -- 在 U 上 `_m = u_m，换回原序列
  have hEqOn : ∀ m, f m =ᵐ[volume.restrict U] u m := by
    intro m
    rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
    exact Filter.Eventually.of_forall (fun x hx => hfeq m x hx)
  refine ⟨v, sub, hsub, rellich_memLp_of_memWkpOn hv, ?_⟩
  refine hlim.congr' (Filter.Eventually.of_forall fun j => ?_)
  refine eLpNorm_congr_ae ?_
  filter_upwards [hEqOn (sub j)] with x hx
  show f (sub j) x - v x = u (sub j) x - v x
  rw [hx]

/-- **情形 (1)**（LaTeX 110–276 行）：1 ≤ p < n、∂U 为 C¹、1 ≤ q < p* 时
W^{1,p}(U) ⊂⊂ L^q(U)。 -/
theorem rk_rellich_case1 [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p q : ℝ} (hp1 : 1 ≤ p) (hpn : p < n) (hq1 : 1 ≤ q)
    (hq : q < sobolevIneq.conjugateExponent n p) :
    RkEmbedding (ENNReal.ofReal p) (ENNReal.ofReal q) U :=
  ⟨rk_case1_continuous hUo hUb hC1 hp1 hpn hq1 hq,
    rk_case1_compact hUo hUb hC1 hp1 hpn hq1 hq⟩

/-! ## 情形 (2)：p = n、1 ≤ q < ∞（LaTeX 278–427 行） -/

/-- 情形 (2) 中的 p' 的选取（LaTeX 358–361 行）：
max{1, nq/(n+q)} < p' < n。由实数的稠密性取到。 -/
lemma rk_exists_p' {n : ℕ} (hn2 : 2 ≤ n) {q : ℝ} (hq1 : 1 ≤ q) :
    ∃ p' : ℝ, 1 ≤ p' ∧ p' < (n : ℝ) ∧ q < sobolevIneq.conjugateExponent n p' := by
  have hn : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
  have hm_lt : max 1 ((n : ℝ) * q / ((n : ℝ) + q)) < (n : ℝ) := by
    refine max_lt hn ?_
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + q)]
    nlinarith
  obtain ⟨p', hmp', hp'n⟩ := exists_between hm_lt
  refine ⟨p', ?_, hp'n, ?_⟩
  · exact le_trans (le_max_left _ _) hmp'.le
  · have h1 : (n : ℝ) * q / ((n : ℝ) + q) < p' :=
      lt_of_le_of_lt (le_max_right _ _) hmp'
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + q)] at h1
    rw [sobolevIneq.conjugateExponent, lt_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - p')]
    nlinarith

/-- **情形 (2) 的连续嵌入**（LaTeX 362–427 行，eq::rellich-n-continuous）：
p' < n 时 W^{1,n}(U) ⊆ W^{1,p'}(U) 且
‖u‖_{W^{1,p'}(U)} ≤ C‖u‖_{W^{1,n}(U)}。

按笔记的推导，两条 L^{p'} 估计（u 与 D_i u）来自有限测度上的 Hölder 不等式；
逐项求和即得范数估计（笔记随后用 lemma:有限维lp与ln范数 得到更精细的常数，
本文件只需「存在常数」，故逐项相加给出同一个命题）。 -/
theorem rk_case2_lift [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {p' : ℝ} (hp'1 : 1 ≤ p') (hp'n : p' < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc (ENNReal.ofReal (n : ℝ)) 1 U u),
      ∃ (hu' : extMemWkpOnLoc (ENNReal.ofReal p') 1 U u),
        wkpENormLoc (ENNReal.ofReal p') 1 U u hu'
          ≤ ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal (n : ℝ)) 1 U u hu := by
  classical
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hp'1 |>.trans_le hp'n.le
  have hp'1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p' := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp'1
  have hn1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (n : ℝ) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hpne : ENNReal.ofReal p' ≤ ENNReal.ofReal (n : ℝ) := ENNReal.ofReal_le_ofReal hp'n.le
  -- U 的测度有限
  obtain ⟨RU, hRU⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hUfin : volume U ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hRU)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) RU).measure_lt_top)
  have hUuniv : (volume.restrict U) Set.univ = volume U := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  haveI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [hUuniv]; exact lt_top_iff_ne_top.mpr hUfin⟩
  set K : ℝ := (volume U).toReal ^ (1 / p' - 1 / (n : ℝ)) with hKdef
  have hK0 : 0 ≤ K := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hexp0 : (0 : ℝ) ≤ 1 / p' - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) < 1 / p' :=
      one_div_lt_one_div_of_lt (lt_of_lt_of_le zero_lt_one hp'1) hp'n
    linarith
  refine ⟨K + 1, by linarith, ?_⟩
  intro u hu
  -- 同一函数在 p' 下的笔记载体：弱导数不变，只把 L^n 降为 L^{p'}
  let hu' : extMemWkpOnLoc (ENNReal.ofReal p') 1 U u := fun is his => by
    obtain ⟨g, hg, hgm⟩ := hu is his
    exact ⟨g, hg, hgm.mono_exponent hpne⟩
  refine ⟨hu', ?_⟩
  -- 两条射流逐阶 a.e. 相等（弱导数的 a.e. 唯一性）
  have hjet : ∀ is : MultiIndex n, is.length ≤ 1 →
      (extWkpJetOf hu').jet is =ᵐ[volume.restrict U] (extWkpJetOf hu).jet is := by
    intro is his
    exact ExtWkpJet.eq_jet_aux hUo (Filter.EventuallyEq.rfl) (extWkpJetOf hu') (extWkpJetOf hu)
      (fun is his => (extWkpJetOf hu').locallyIntegrableOn hp'1e his)
      (fun is his => (extWkpJetOf hu).locallyIntegrableOn hn1e his) is his
  -- 每个分量上的有限测度 Hölder 比较（LaTeX 367–380 行）
  have hterm : ∀ is : MultiIndex n, is.length ≤ 1 →
      eLpNorm ((extWkpJetOf hu).jet is) (ENNReal.ofReal p') (volume.restrict U)
        ≤ ENNReal.ofReal K *
            eLpNorm ((extWkpJetOf hu).jet is) (ENNReal.ofReal (n : ℝ)) (volume.restrict U) := by
    intro is his
    have hmem := (extWkpJetOf hu).memLp is his
    have hpow : (volume.restrict U) Set.univ ^
          (1 / (ENNReal.ofReal p').toReal - 1 / (ENNReal.ofReal (n : ℝ)).toReal)
          = ENNReal.ofReal K := by
      rw [hUuniv, ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ p'), ENNReal.toReal_ofReal hn0.le]
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hexp0]
      rw [ENNReal.ofReal_toReal hUfin]
    have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U)
      (f := (extWkpJetOf hu).jet is) (p := ENNReal.ofReal p')
      (q := ENNReal.ofReal (n : ℝ)) hpne hmem.aestronglyMeasurable
    rw [hpow] at hcmp
    simpa [mul_comm] using hcmp
  calc wkpENormLoc (ENNReal.ofReal p') 1 U u hu'
      = ∑ is ∈ listsUpTo (n := n) 1,
          eLpNorm ((extWkpJetOf hu').jet is) (ENNReal.ofReal p') (volume.restrict U) := rfl
    _ = ∑ is ∈ listsUpTo (n := n) 1,
          eLpNorm ((extWkpJetOf hu).jet is) (ENNReal.ofReal p') (volume.restrict U) := by
        refine Finset.sum_congr rfl (fun is his => ?_)
        exact eLpNorm_congr_ae (hjet is (mem_listsUpTo.mp his))
    _ ≤ ∑ is ∈ listsUpTo (n := n) 1,
          ENNReal.ofReal K *
            eLpNorm ((extWkpJetOf hu).jet is) (ENNReal.ofReal (n : ℝ)) (volume.restrict U) :=
        Finset.sum_le_sum (fun is his => hterm is (mem_listsUpTo.mp his))
    _ = ENNReal.ofReal K * wkpENormLoc (ENNReal.ofReal (n : ℝ)) 1 U u hu := by
        rw [← Finset.mul_sum]
        rfl
    _ ≤ ENNReal.ofReal (K + 1) * wkpENormLoc (ENNReal.ofReal (n : ℝ)) 1 U u hu :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

/-- **情形 (2) 的连续嵌入**（LaTeX 362–427 行）：W^{1,n}(U) ⊆ L^q(U) 连续（1 ≤ q < ∞）。

合成：W^{1,n}(U) ⊆ W^{1,p'}(U)（
k_case2_lift）+ 情形 (1) 的连续嵌入
（
k_case1_continuous，取 p' < n；这就是笔记第 339 行「由情形 (1)（应用于 p' < n）」）。 -/
theorem rk_case2_continuous [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    (hn2 : 2 ≤ n) {q : ℝ} (hq1 : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc (ENNReal.ofReal (n : ℝ)) 1 U u),
      eLpNorm u (ENNReal.ofReal q) (volume.restrict U)
        ≤ ENNReal.ofReal C * wkpENormLoc (ENNReal.ofReal (n : ℝ)) 1 U u hu := by
  obtain ⟨p', hp'1, hp'n, hqq⟩ := rk_exists_p' hn2 hq1
  obtain ⟨C₁, hC₁, h₁⟩ := rk_case1_continuous hUo hUb hC1 hp'1 hp'n hq1 hqq
  obtain ⟨C₂, hC₂, h₂⟩ := rk_case2_lift (n := n) hUo hUb hp'1 hp'n
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  intro u hu
  obtain ⟨hu', hle⟩ := h₂ u hu
  calc eLpNorm u (ENNReal.ofReal q) (volume.restrict U)
      ≤ ENNReal.ofReal C₁ * wkpENormLoc (ENNReal.ofReal p') 1 U u hu' := h₁ u hu'
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ *
          wkpENormLoc (ENNReal.ofReal (n : ℝ)) 1 U u hu) := mul_le_mul' le_rfl hle
    _ = ENNReal.ofReal (C₁ * C₂) * wkpENormLoc (ENNReal.ofReal (n : ℝ)) 1 U u hu := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁.le]

/-- **情形 (2) 的紧性**（LaTeX 419–427 行）：由 W^{1,n} ⊆ W^{1,p'} 有界，
再用情形 (1) 对 p' 的紧性抽子列。 -/
theorem rk_case2_compact [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    (hn2 : 2 ≤ n) {q : ℝ} (hq1 : 1 ≤ q) :
    ∀ (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ m, extMemWkpOnLoc (ENNReal.ofReal (n : ℝ)) 1 U (u m)) →
      (∃ C : ℝ, ∀ m (h : extMemWkpOnLoc (ENNReal.ofReal (n : ℝ)) 1 U (u m)),
        wkpENormLoc (ENNReal.ofReal (n : ℝ)) 1 U (u m) h ≤ ENNReal.ofReal C) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (sub : ℕ → ℕ), StrictMono sub ∧
        MemLp v (ENNReal.ofReal q) (volume.restrict U) ∧
        Filter.Tendsto (fun j => eLpNorm (fun x => u (sub j) x - v x)
          (ENNReal.ofReal q) (volume.restrict U)) Filter.atTop (nhds 0) := by
  classical
  intro u hu huC
  obtain ⟨p', hp'1, hp'n, hqq⟩ := rk_exists_p' hn2 hq1
  obtain ⟨C₂, hC₂, h₂⟩ := rk_case2_lift (n := n) hUo hUb hp'1 hp'n
  choose hu' hle using fun m => h₂ (u m) (hu m)
  have hp'1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p' := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp'1
  -- 换到 p' 载体后仍一致有界
  obtain ⟨B₀, hB₀⟩ := huC
  set B : ℝ := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hb : ∃ C : ℝ, ∀ m (h : extMemWkpOnLoc (ENNReal.ofReal p') 1 U (u m)),
      wkpENormLoc (ENNReal.ofReal p') 1 U (u m) h ≤ ENNReal.ofReal C := by
    refine ⟨C₂ * B, fun m h => ?_⟩
    have e1 : wkpENormLoc (ENNReal.ofReal p') 1 U (u m) h
        = wkpENormLoc (ENNReal.ofReal p') 1 U (u m) (hu' m) := by
      rw [wkpENormLoc_eq_jet hUo hp'1e h (extWkpJetOf (hu' m)),
        ← wkpENormLoc_eq_jet hUo hp'1e (hu' m) (extWkpJetOf (hu' m))]
    rw [e1]
    calc wkpENormLoc (ENNReal.ofReal p') 1 U (u m) (hu' m)
        ≤ ENNReal.ofReal C₂ * wkpENormLoc (ENNReal.ofReal (n : ℝ)) 1 U (u m) (hu m) := hle m
      _ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal B :=
          mul_le_mul' le_rfl (le_trans (hB₀ m (hu m))
            (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      _ = ENNReal.ofReal (C₂ * B) := (ENNReal.ofReal_mul hC₂.le).symm
  exact rk_case1_compact hUo hUb hC1 hp'1 hp'n hq1 hqq u hu' hb

/-- **情形 (2)**（LaTeX 278–427 行）：p = n、∂U 为 C¹、1 ≤ q < ∞ 时
W^{1,n}(U) ⊂⊂ L^q(U)。 -/
theorem rk_rellich_case2 [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    (hn2 : 2 ≤ n) {q : ℝ} (hq1 : 1 ≤ q) :
    RkEmbedding (ENNReal.ofReal (n : ℝ)) (ENNReal.ofReal q) U :=
  ⟨rk_case2_continuous hUo hUb hC1 hn2 hq1,
    rk_case2_compact hUo hUb hC1 hn2 hq1⟩

end LeanProject.PDE.Ch05
