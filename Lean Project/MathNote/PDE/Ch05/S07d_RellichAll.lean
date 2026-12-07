import MathNote.PDE.Ch05.S07c_BallBoundary
import MathNote.PDE.Ch05.S05i_Rest

/-!
# 第 5 章 §7：Rellich--Kondrachov 紧性定理（四情形合并，含 `n = 1`）

对应 LaTeX：`contents/Chapter-05/section-07.tex` 第 87–109 行
（`theorem:Rellich--Kondrachov紧性定理`）。

笔记的定理是一道 `enumerate` 题，四条分别是

1. `1 ≤ p < n`、`∂U` 为 `C¹`、`1 ≤ q < p*`：`W^{1,p}(U) ⊂⊂ L^q(U)`；
2. `p = n`、`∂U` 为 `C¹`、`1 ≤ q < ∞`：`W^{1,n}(U) ⊂⊂ L^q(U)`；
3. `n < p ≤ ∞`、`∂U` 为 `C¹`、`1 ≤ q ≤ ∞`：`W^{1,p}(U) ⊂⊂ L^q(U)`；
4. `1 ≤ p ≤ ∞`、`1 ≤ q < p*`：`W_0^{1,p}(U) ⊂⊂ L^q(U)`
   （`p* = np/(n-p)`（`p < n`）、`p* = ∞`（`p ≥ n`））。

本文件做三件事：

* 补上情形 (2) 与情形 (4) 在 `n = 1` 时的处理（笔记第 278–356 行「先处理 `n = 1`
  的情形」：一维绝对连续代表元 + 磨光 + Arzelà--Ascoli）；
* 把四条合并成一条与笔记逐条对应的定理 `rk_rellich_kondrachov`；
* 打包 `section-07.tex` 第 461–505 行 `remark`（无 `\label`）的反例。

`n = 1` 的路线的 Lean 对应：

| 笔记 | Lean |
|---|---|
| 一维 W¹¹ 的 AC 代表元、振荡界、绝对值均值界 | `s06_one_dim_linfty_norm_of_compactSupport`（`‖f‖_{L^∞} ≤ ‖f'‖_{L¹}`） |
| 连续嵌入 `‖u‖_{L^q} ≤ C‖u‖_{W^{1,1}}` | `s05i_eLpNorm_interp`（`L¹`/`L^∞` 插值） |
| 磨光 + Arzelà--Ascoli + 对角线 | Fréchet--Kolmogorov 判据 `fk_exists_subseq_tendsto` |
| 平移模 `‖τ_h f - f‖_{L¹} ≤ |h|‖f'‖_{L¹}` | `fk_translate_le`（`p = 1`） |

两处与笔记字面的差别（结论不变，路线等价）：笔记把 AC 代表元的振荡界写成
`∫_I |f'|`，本文件用同一估计的 `L^∞` 形式 `‖f‖_{L^∞} ≤ ‖f'‖_{L¹}`
（`s06_one_dim_linfty_norm_of_compactSupport`，其证明正是磨光 + 微积分基本定理）；
磨光 + Arzelà--Ascoli + 对角线整体交给已证的 Fréchet--Kolmogorov 判据
（与情形 (1) 在 `S07b_RellichKondrachov.lean` 中的处理一致）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

namespace LeanProject.PDE.Ch05

open LeanProject.PDE

variable {n : ℕ}

set_option maxHeartbeats 8000000

/-! ## 0. 支撑固定的截断-延拓 -/

/-- **截断-延拓（带固定支撑半径）**：与 `rk_exists_truncation` 相同，但把截断函数
所在的球半径 `R` 一起给出，使所有 `f` 的支撑都落在**同一个**球内。

构造同 `rk_exists_truncation`：`extension_exists_norm` 给定量延拓 `ũ`（`ũ = u` 于 `U`），
再乘 `ζ ∈ C_c^∞`、`ζ ≡ 1` 于 `U`、`tsupport ζ ⊆ B(0,R)`（`fk_cutoff_exists`）；
`ζ·ũ` 的支撑含于 `tsupport ζ`，范数由内部片估计 `ext_exists_interior_piece` 控制。 -/
theorem rk_exists_truncation_supp [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ (R C : ℝ), 0 < R ∧ 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc p 1 U u),
      ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : MemWkpOn p 1 Set.univ f),
        (∀ x ∈ U, f x = u x) ∧ HasCompactSupport f ∧ tsupport f ⊆ Metric.ball 0 R ∧
        wkpENorm p 1 Set.univ f hf ≤ ENNReal.ofReal C * wkpENormLoc p 1 U u hu := by
  classical
  obtain ⟨C₁, hC₁, hext⟩ := extension_exists_norm (n := n) hUo hUb hC1 hp1 hp
  obtain ⟨R, ζ, hR, hζcd, hζc, hζ1, hζ0, hζle, hζts⟩ := fk_cutoff_exists (n := n) hUo hUb
  obtain ⟨C₂, hC₂0, hC₂⟩ := ext_exists_interior_piece (n := n) (U := Set.univ) hp1
    isOpen_univ hζcd hζc (Set.subset_univ (tsupport ζ))
  have hCg0 : (0 : ℝ) < C₂ * C₁ + 1 := by
    have := mul_nonneg hC₂0 hC₁.le; linarith
  refine ⟨R, C₂ * C₁ + 1, hR, hCg0, ?_⟩
  intro u hu
  obtain ⟨ũ, hũ, hũeq, hũbd⟩ := hext u hu
  obtain ⟨hf, hfbd⟩ := hC₂ ũ hũ
  refine ⟨fun x => ζ x * ũ x, hf, ?_, hζc.mul_right, ?_, ?_⟩
  · intro x hx
    show ζ x * ũ x = u x
    rw [hζ1 x hx, one_mul, hũeq hx]
  · exact (tsupport_mul_subset_left (f := ζ) (g := ũ)).trans hζts
  · refine le_trans hfbd ?_
    calc ENNReal.ofReal C₂ * wkpENormLoc p 1 Set.univ ũ hũ
        ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ * wkpENormLoc p 1 U u hu) :=
          mul_le_mul' le_rfl hũbd
      _ = ENNReal.ofReal (C₂ * C₁) * wkpENormLoc p 1 U u hu := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC₂0]
      _ ≤ ENNReal.ofReal (C₂ * C₁ + 1) * wkpENormLoc p 1 U u hu := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

/-! ## 1. `n = 1` 的 `L^∞` 界与连续嵌入 -/

/-- `MemWkpOn` 的零阶分量。 -/
theorem rk_memLp_one_of_wkp {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemWkpOn (ENNReal.ofReal (1 : ℝ)) 1 Set.univ f) :
    MemLp f (ENNReal.ofReal (1 : ℝ)) volume := by
  classical
  set g : EuclideanSpace ℝ (Fin n) → ℝ := Classical.choose (hf [] (by simp)) with hgdef
  have hspec : HasWeakDerivMulti f [] g := by
    have h := (Classical.choose_spec (hf [] (by simp))).1
    rwa [← hgdef] at h
  have hmem : MemLp g (ENNReal.ofReal (1 : ℝ)) (volume.restrict Set.univ) := by
    have h := (Classical.choose_spec (hf [] (by simp))).2
    rwa [← hgdef] at h
  rw [Measure.restrict_univ] at hmem
  rwa [show g = f from hspec] at hmem

/-- 从 `MemWkpOn p 1 univ` 取出一阶弱导数 `g`，并要求 `‖g‖_{L^p} ≤ ‖f‖_{W^{1,p}}`。 -/
theorem rk_wkp_first_deriv {p : ℝ≥0∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemWkpOn p 1 Set.univ f) (i : Fin n) :
    ∃ g, HasWeakDeriv f g i ∧ MemLp g p volume ∧
      eLpNorm g p volume ≤ wkpENorm p 1 Set.univ f hf := by
  classical
  set g : EuclideanSpace ℝ (Fin n) → ℝ := Classical.choose (hf [i] (by simp)) with hgdef
  have hspec : HasWeakDerivMulti f [i] g := by
    have h := (Classical.choose_spec (hf [i] (by simp))).1
    rwa [← hgdef] at h
  have hmem : MemLp g p (volume.restrict Set.univ) := by
    have h := (Classical.choose_spec (hf [i] (by simp))).2
    rwa [← hgdef] at h
  rw [Measure.restrict_univ] at hmem
  have hwkp : eLpNorm g p (volume.restrict Set.univ) ≤ wkpENorm p 1 Set.univ f hf := by
    have h := wkpENorm_ge_choose hf [i] (by simp)
    rwa [← hgdef] at h
  rw [Measure.restrict_univ] at hwkp
  obtain ⟨h0, hh0, hgw⟩ := hspec
  have hh0' : h0 = f := hh0
  subst hh0'
  exact ⟨g, hgw, hmem, hwkp⟩

/-- **`n = 1`：`W^{1,1}(ℝ)` 的 `L^∞` 界**（笔记第 316–330 行
`eq::rellich-n1-lipschitz`、`eq::rellich-n1-bound` 的 `L^∞` 形式）：

`‖f‖_{L^∞} ≤ ‖f'‖_{L¹} ≤ ‖f‖_{W^{1,1}}`。

笔记在 `n = 1` 时取 `u_m` 在 `I` 上的绝对连续代表元 `f_m`，由微积分基本定理
得到 `|f_m(x) - f_m(y)| ≤ ∫_I |Du_m|`，再对 `y` 取平均得到 `|f_m(x)|` 的界。
本文件直接引用同一估计的 `L^∞` 形式（§5.6 `n = 1` 分支已证的
`s06_one_dim_linfty_norm_of_compactSupport`）。 -/
theorem rk_one_dim_sup_le_of_wkp {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : MemWkpOn (ENNReal.ofReal (1 : ℝ)) 1 Set.univ f) (hfcs : HasCompactSupport f) :
    eLpNorm f ⊤ volume ≤ wkpENorm (ENNReal.ofReal (1 : ℝ)) 1 Set.univ f hf := by
  obtain ⟨g, hgw, hgmem, hwkp⟩ := rk_wkp_first_deriv hf (0 : Fin 1)
  calc eLpNorm f ⊤ volume ≤ eLpNorm g (ENNReal.ofReal (1 : ℝ)) volume :=
        s06_one_dim_linfty_norm_of_compactSupport hgw hgmem hfcs
    _ ≤ wkpENorm (ENNReal.ofReal (1 : ℝ)) 1 Set.univ f hf := hwkp

/-- `n = 1`、`1 ≤ q < ∞` 时 `‖f‖_{L^q} ≤ ‖f‖_{W^{1,1}}`（`L¹`/`L^∞` 插值，
笔记第 328–334 行 `eq::rellich-n1-bound` 之后的 `L^q` 界）。 -/
theorem rk_one_dim_lq_le_wkp {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : MemWkpOn (ENNReal.ofReal (1 : ℝ)) 1 Set.univ f) (hfcs : HasCompactSupport f)
    {q : ℝ} (hq1 : 1 ≤ q) :
    eLpNorm f (ENNReal.ofReal q) volume ≤ wkpENorm (ENNReal.ofReal (1 : ℝ)) 1 Set.univ f hf := by
  classical
  have hmem := rk_memLp_one_of_wkp hf
  have hW1 : eLpNorm f (ENNReal.ofReal (1 : ℝ)) volume
      ≤ wkpENorm (ENNReal.ofReal (1 : ℝ)) 1 Set.univ f hf := by
    simpa only [Measure.restrict_univ] using fk_eLpNorm_le_wkpENorm hf
  have hWtop : eLpNorm f ⊤ volume
      ≤ wkpENorm (ENNReal.ofReal (1 : ℝ)) 1 Set.univ f hf := rk_one_dim_sup_le_of_wkp hf hfcs
  have hexp : (0 : ℝ) ≤ 1 - 1 / q := by
    have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
    rw [sub_nonneg, div_le_one hq0]
    exact hq1
  have hinterp := s05i_eLpNorm_interp hmem hq1
  calc eLpNorm f (ENNReal.ofReal q) volume
      ≤ eLpNorm f (ENNReal.ofReal (1 : ℝ)) volume ^ (1 / q)
          * eLpNorm f ⊤ volume ^ (1 - 1 / q) := hinterp
    _ ≤ wkpENorm (ENNReal.ofReal (1 : ℝ)) 1 Set.univ f hf ^ (1 / q)
          * wkpENorm (ENNReal.ofReal (1 : ℝ)) 1 Set.univ f hf ^ (1 - 1 / q) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hW1 (by positivity))
          (ENNReal.rpow_le_rpow hWtop hexp)
    _ = wkpENorm (ENNReal.ofReal (1 : ℝ)) 1 Set.univ f hf := s05i_rpow_interp_self _ hq1

/-! ## 2. 情形 (2) 在 `n = 1` 时 -/

/-- **情形 (2) 的 `n = 1` 分支**（LaTeX 第 278–356 行）：`p = n = 1`、
`∂U` 为 `C¹`、`1 ≤ q < ∞` 时 `W^{1,1}(U) ⊂⊂ L^q(U)`。

证明按笔记 `n = 1` 的分支：
1. 由扩张定理把 `u_m` 换成紧支撑的 `f_m ∈ W^{1,1}(ℝ)`，支撑落在固定球 `B(0,R)` 内，
   `‖f_m‖_{W^{1,1}} ≤ C‖u_m‖_{W^{1,1}(U)}`（`rk_exists_truncation_supp`）；
2. 一维 AC 代表元给出 `‖f_m‖_{L^∞} ≤ ‖f_m'‖_{L¹}`（`rk_one_dim_sup_le_of_wkp`）；
3. 由 `‖f_m‖_{L^∞} ≤ M` 与 `L¹`/`L^∞` 插值，`L^q` 平移模由 `L¹` 平移模控制
   （`fk_translate_le` 给 `‖τ_z f - f‖_{L¹} ≤ ‖z‖·‖f'‖_{L¹}`）；
4. Fréchet--Kolmogorov 判据（磨光 + Arzelà--Ascoli + 对角线）给出子列在
   `L^q(ℝ)` 中收敛；限制回 `U`。 -/
theorem rk_rellich_case2_dim_one {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {q : ℝ} (hq1 : 1 ≤ q) :
    RkEmbedding (ENNReal.ofReal (1 : ℝ)) (ENNReal.ofReal q) U := by
  classical
  obtain ⟨R, Cg, hR, hCg, htrunc⟩ :=
    rk_exists_truncation_supp (n := 1) hUo hUb hC1 (p := ENNReal.ofReal (1 : ℝ))
      le_rfl ENNReal.ofReal_ne_top
  have hexp : (0 : ℝ) ≤ 1 - 1 / q := by
    have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
    rw [sub_nonneg, div_le_one hq0]
    exact hq1
  constructor
  · -- ── (i) 连续嵌入
    refine ⟨Cg, hCg, ?_⟩
    intro u hu
    obtain ⟨f, hf, hfeq, hfcs, hfball, hfbd⟩ := htrunc u hu
    have hEqOn : f =ᵐ[volume.restrict U] u := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
      exact Filter.Eventually.of_forall (fun x hx => hfeq x hx)
    have hbound := rk_one_dim_lq_le_wkp hf hfcs hq1
    calc eLpNorm u (ENNReal.ofReal q) (volume.restrict U)
        = eLpNorm f (ENNReal.ofReal q) (volume.restrict U) := (eLpNorm_congr_ae hEqOn).symm
      _ ≤ eLpNorm f (ENNReal.ofReal q) volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ wkpENorm (ENNReal.ofReal (1 : ℝ)) 1 Set.univ f hf := hbound
      _ ≤ ENNReal.ofReal Cg * wkpENormLoc (ENNReal.ofReal (1 : ℝ)) 1 U u hu := hfbd
  · -- ── (ii) 紧性
    intro u hu huC
    obtain ⟨B₀, hB₀⟩ := huC
    set B : ℝ := max B₀ 0 with hBdef
    have hB0 : 0 ≤ B := le_max_right _ _
    choose f hf hfeq hfcs hfball hfbd using fun m => htrunc (u m) (hu m)
    set M : ℝ := max (Cg * B) 0 with hMdef
    have hM0 : 0 ≤ M := le_max_right _ _
    have hWbd : ∀ m, wkpENorm (ENNReal.ofReal (1 : ℝ)) 1 Set.univ (f m) (hf m)
        ≤ ENNReal.ofReal M := by
      intro m
      have h3 : wkpENormLoc (ENNReal.ofReal (1 : ℝ)) 1 U (u m) (hu m) ≤ ENNReal.ofReal B :=
        le_trans (hB₀ m (hu m)) (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      calc wkpENorm (ENNReal.ofReal (1 : ℝ)) 1 Set.univ (f m) (hf m)
          ≤ ENNReal.ofReal Cg * wkpENormLoc (ENNReal.ofReal (1 : ℝ)) 1 U (u m) (hu m) := hfbd m
        _ ≤ ENNReal.ofReal Cg * ENNReal.ofReal B := mul_le_mul' le_rfl h3
        _ = ENNReal.ofReal (Cg * B) := (ENNReal.ofReal_mul hCg.le).symm
        _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hL1bd : ∀ m, eLpNorm (f m) (ENNReal.ofReal (1 : ℝ)) volume ≤ ENNReal.ofReal M :=
      fun m => le_trans (by simpa only [Measure.restrict_univ] using fk_eLpNorm_le_wkpENorm (hf m))
        (hWbd m)
    have hTopBd : ∀ m, eLpNorm (f m) ⊤ volume ≤ ENNReal.ofReal M :=
      fun m => le_trans (rk_one_dim_sup_le_of_wkp (hf m) (hfcs m)) (hWbd m)
    have hmem1 : ∀ m, MemLp (f m) (ENNReal.ofReal (1 : ℝ)) volume :=
      fun m => rk_memLp_one_of_wkp (hf m)
    -- ── 支撑含于固定球 `B(0,R)`
    have hsupp : ∀ k, ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R → f k x = 0 := by
      intro k x hx
      by_contra h
      exact hx (hfball k (subset_tsupport _ (Function.mem_support.mpr h)))
    -- ── 平移模（指数 `q`）：由 `L¹` 平移模 + `L¹`/`L^∞` 插值
    have htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ k (z : EuclideanSpace ℝ (Fin 1)), ‖z‖ < δ →
          eLpNorm (fun x => f k (x + z) - f k x) (ENNReal.ofReal q) volume ≤ ε := by
      intro ε hε
      by_cases hεtop : ε = ⊤
      · subst hεtop
        exact ⟨1, one_pos, fun k z _ => le_top⟩
      have hε0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
      have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
      have hM1 : (0 : ℝ) < M + 1 := by linarith
      have h2M1 : (0 : ℝ) < 2 * M + 1 := by linarith
      set e : ℝ := ε.toReal with hedef
      set d : ℝ := e / (2 * M + 1) with hddef
      have hd0 : 0 < d := div_pos hε0 h2M1
      have hdq : (0 : ℝ) < d ^ q := Real.rpow_pos_of_pos hd0 q
      refine ⟨d ^ q / (M + 1), ?_, ?_⟩
      · exact div_pos hdq hM1
      · intro k z hz
        -- `L¹` 平移模
        have hA : eLpNorm (fun x => f k (x + z) - f k x) (ENNReal.ofReal (1 : ℝ)) volume
            ≤ ENNReal.ofReal (‖z‖ * M) := by
          refine le_trans (fk_translate_le (p := 1) le_rfl (hf k) z) ?_
          have hsum : (∑ i : Fin 1,
              eLpNorm (Classical.choose ((hf k) [i] (by simp)))
                (ENNReal.ofReal (1 : ℝ)) volume) ≤ ENNReal.ofReal M := by
            have hsingle : ∀ i : Fin 1,
                eLpNorm (Classical.choose ((hf k) [i] (by simp)))
                  (ENNReal.ofReal (1 : ℝ)) volume ≤ ENNReal.ofReal M := by
              intro i
              set gg : EuclideanSpace ℝ (Fin 1) → ℝ :=
                Classical.choose ((hf k) [i] (by simp)) with hggdef
              have hh : eLpNorm gg (ENNReal.ofReal (1 : ℝ)) volume
                  ≤ wkpENorm (ENNReal.ofReal (1 : ℝ)) 1 Set.univ (f k) (hf k) := by
                have h := wkpENorm_ge_choose (hf k) [i] (by simp)
                rw [← hggdef] at h
                rwa [Measure.restrict_univ] at h
              exact le_trans hh (hWbd k)
            calc (∑ i : Fin 1, eLpNorm (Classical.choose ((hf k) [i] (by simp)))
                  (ENNReal.ofReal (1 : ℝ)) volume)
                ≤ ∑ _i : Fin 1, ENNReal.ofReal M := Finset.sum_le_sum (fun i _ => hsingle i)
              _ = ENNReal.ofReal M := by simp
          calc ENNReal.ofReal ‖z‖ * (∑ i : Fin 1,
                eLpNorm (Classical.choose ((hf k) [i] (by simp)))
                  (ENNReal.ofReal (1 : ℝ)) volume)
              ≤ ENNReal.ofReal ‖z‖ * ENNReal.ofReal M := mul_le_mul' le_rfl hsum
            _ = ENNReal.ofReal (‖z‖ * M) := (ENNReal.ofReal_mul (norm_nonneg z)).symm
        -- `L^∞` 平移模
        have hB : eLpNorm (fun x => f k (x + z) - f k x) ⊤ volume ≤ ENNReal.ofReal (2 * M) := by
          have hshift : eLpNorm (fun x : EuclideanSpace ℝ (Fin 1) => f k (x + z)) ⊤ volume
              = eLpNorm (f k) ⊤ volume := by
            have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x + z)
                volume volume := measurePreserving_add_right volume z
            exact eLpNorm_comp_measurePreserving (hmem1 k).aestronglyMeasurable hmp
          have hsub := eLpNorm_sub_le (p := ⊤) (μ := volume)
            (f := fun x : EuclideanSpace ℝ (Fin 1) => f k (x + z)) (g := f k) le_top
          rw [hshift] at hsub
          refine le_trans hsub ?_
          refine le_trans (add_le_add (hTopBd k) (hTopBd k)) ?_
          rw [← ENNReal.ofReal_add hM0 hM0]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        -- 插值
        have hmem : MemLp (fun x => f k (x + z) - f k x) (ENNReal.ofReal (1 : ℝ)) volume := by
          have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x + z)
              volume volume := measurePreserving_add_right volume z
          exact ((hmem1 k).comp_measurePreserving hmp).sub (hmem1 k)
        have hqz : eLpNorm (fun x => f k (x + z) - f k x) (ENNReal.ofReal q) volume
            ≤ ENNReal.ofReal ((‖z‖ * M) ^ (1 / q) * (2 * M) ^ (1 - 1 / q)) := by
          have hinterp := s05i_eLpNorm_interp hmem hq1
          calc eLpNorm (fun x => f k (x + z) - f k x) (ENNReal.ofReal q) volume
              ≤ eLpNorm (fun x => f k (x + z) - f k x) (ENNReal.ofReal (1 : ℝ)) volume ^ (1 / q)
                * eLpNorm (fun x => f k (x + z) - f k x) ⊤ volume ^ (1 - 1 / q) := hinterp
            _ ≤ ENNReal.ofReal (‖z‖ * M) ^ (1 / q)
                * ENNReal.ofReal (2 * M) ^ (1 - 1 / q) :=
                mul_le_mul' (ENNReal.rpow_le_rpow hA (by positivity))
                  (ENNReal.rpow_le_rpow hB hexp)
            _ = ENNReal.ofReal ((‖z‖ * M) ^ (1 / q) * (2 * M) ^ (1 - 1 / q)) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                  ENNReal.ofReal_rpow_of_nonneg (by linarith) hexp,
                  ← ENNReal.ofReal_mul (by positivity)]
        -- 数值估计：`(‖z‖M)^{1/q}(2M)^{1-1/q} ≤ ε`
        have htM0 : (0 : ℝ) ≤ ‖z‖ * M := mul_nonneg (norm_nonneg z) hM0
        have hle1 : ‖z‖ * M ≤ d ^ q := by
          have h1 : ‖z‖ * M ≤ (d ^ q / (M + 1)) * M :=
            mul_le_mul_of_nonneg_right hz.le hM0
          have h2 : (d ^ q / (M + 1)) * M ≤ d ^ q := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hM1]
            nlinarith [hdq]
          linarith
        have hr1 : (‖z‖ * M) ^ (1 / q) ≤ d := by
          have h1 : (‖z‖ * M) ^ (1 / q) ≤ (d ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow htM0 hle1 (by positivity)
          have h2 : (d ^ q) ^ (1 / q) = d := by
            rw [← Real.rpow_mul hd0.le, mul_one_div, div_self hq0.ne', Real.rpow_one]
          rwa [h2] at h1
        have hr2 : (2 * M) ^ (1 - 1 / q) ≤ 2 * M + 1 := by
          by_cases hc : (1 : ℝ) ≤ 2 * M
          · have hq0 : (0 : ℝ) < q := by linarith
            have h := Real.rpow_le_self_of_one_le hc
              (by linarith [one_div_pos.mpr hq0] : 1 - 1 / q ≤ 1)
            linarith
          · have h := Real.rpow_le_one (by linarith) (le_of_lt (lt_of_not_ge hc)) hexp
            linarith
        have hnum : (‖z‖ * M) ^ (1 / q) * (2 * M) ^ (1 - 1 / q) ≤ e := by
          have h1 : (‖z‖ * M) ^ (1 / q) * (2 * M) ^ (1 - 1 / q) ≤ d * (2 * M + 1) :=
            mul_le_mul hr1 hr2 (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * M) _) hd0.le
          have h2 : d * (2 * M + 1) = e := by
            rw [hddef]
            exact div_mul_cancel₀ e h2M1.ne'
          rwa [h2] at h1
        calc eLpNorm (fun x => f k (x + z) - f k x) (ENNReal.ofReal q) volume
            ≤ ENNReal.ofReal ((‖z‖ * M) ^ (1 / q) * (2 * M) ^ (1 - 1 / q)) := hqz
          _ ≤ ENNReal.ofReal e := ENNReal.ofReal_le_ofReal hnum
          _ = ε := by rw [hedef, ENNReal.ofReal_toReal hεtop]
    -- ── `L^q` 一致有界
    have hqbdd : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ k, eLpNorm (f k) (ENNReal.ofReal q) volume ≤ C := by
      refine ⟨ENNReal.ofReal M, ENNReal.ofReal_ne_top, fun k => ?_⟩
      calc eLpNorm (f k) (ENNReal.ofReal q) volume
          ≤ eLpNorm (f k) (ENNReal.ofReal (1 : ℝ)) volume ^ (1 / q)
            * eLpNorm (f k) ⊤ volume ^ (1 - 1 / q) := s05i_eLpNorm_interp (hmem1 k) hq1
        _ ≤ ENNReal.ofReal M ^ (1 / q) * ENNReal.ofReal M ^ (1 - 1 / q) :=
            mul_le_mul' (ENNReal.rpow_le_rpow (hL1bd k) (by positivity))
              (ENNReal.rpow_le_rpow (hTopBd k) hexp)
        _ = ENNReal.ofReal M := s05i_rpow_interp_self _ hq1
    -- ── Fréchet--Kolmogorov
    obtain ⟨v, sub, hsub, hv, hconv⟩ :=
      fk_exists_subseq_tendsto (E := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)
        measurableSet_ball Metric.isBounded_ball
        (p := ENNReal.ofReal q)
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1)
        ENNReal.ofReal_ne_top hsupp (fun k => (hmem1 k).aestronglyMeasurable) hqbdd htrans
    -- ── 限制回 `U`，并把 `f` 换回 `u`
    refine ⟨v, sub, hsub, hv.mono_measure Measure.restrict_le_self, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun j => bot_le) (fun j => ?_)
    have h1 : eLpNorm (fun x => u (sub j) x - v x) (ENNReal.ofReal q) (volume.restrict U)
        = eLpNorm (fun x => f (sub j) x - v x) (ENNReal.ofReal q) (volume.restrict U) := by
      refine eLpNorm_congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
      exact Filter.Eventually.of_forall (fun x hx => by rw [hfeq (sub j) x hx])
    rw [h1]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-! ## 3. 情形 (2)、(4) 去掉 `2 ≤ n` 的限制 -/

/-- **情形 (2)**（LaTeX 第 278–427 行）：`p = n`、`∂U` 为 `C¹`、`1 ≤ q < ∞` 时
`W^{1,n}(U) ⊂⊂ L^q(U)`。`n = 1` 由 `rk_rellich_case2_dim_one` 处理，
`n ≥ 2` 由 `rk_rellich_case2` 处理（笔记第 358–361 行取 `p'` 需 `n ≥ 2`）。 -/
theorem rk_rellich_case2' [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsCkBoundary U 1)
    {q : ℝ} (hq1 : 1 ≤ q) :
    RkEmbedding (ENNReal.ofReal (n : ℝ)) (ENNReal.ofReal q) U := by
  rcases eq_or_ne n 1 with hn1 | hn1
  · subst hn1
    simpa using rk_rellich_case2_dim_one hUo hUb hC1 hq1
  · have hn2 : 2 ≤ n := by
      have h0 : n ≠ 0 := NeZero.ne n
      omega
    exact rk_rellich_case2 hUo hUb hC1 hn2 hq1

/-- **情形 (4) 的 `n = 1` 分支**（LaTeX 第 450–457 行）：`n = 1` 时
`p ≥ 1 = n`，故 `p* = ∞`；`1 ≤ q < ∞` 时 `W_0^{1,p}(U) ⊂⊂ L^q(U)`。

证明按笔记：取包含 `U` 的球 `V`（`isCkBoundary_ball`），由情形 (2)（`p = 1`）
或情形 (3)（`p > 1`）得 `RkEmbedding p q V`，再用零延拓拉回 `U`
（`rk_rellich0_of_rk`）。 -/
theorem rk_rellich_case4_dim_one {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hpq : q < rkPstar 1 p) :
    RkEmbedding0 p q U := by
  classical
  obtain ⟨S, hS⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
  set V : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 (|S| + 1) with hVdef
  have hUV : U ⊆ V := by
    rw [hVdef]
    intro z hz
    have h1 : dist z (0 : EuclideanSpace ℝ (Fin 1)) ≤ S := by
      have h := hS hz
      rwa [Metric.mem_closedBall] at h
    rw [Metric.mem_ball]
    have h2 : S ≤ |S| := le_abs_self S
    linarith
  have hVopen : IsOpen V := by rw [hVdef]; exact Metric.isOpen_ball
  have hVb : Bornology.IsBounded V := by rw [hVdef]; exact Metric.isBounded_ball
  have hC1 : IsCkBoundary V 1 := by
    rw [hVdef]
    exact isCkBoundary_ball (n := 1) 0 (by positivity) (k := 1) le_rfl
  have hqtop : q ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hpq le_top)
  have hq1' : (1 : ℝ) ≤ q.toReal := by
    have h := ENNReal.toReal_mono hqtop hq1
    simpa using h
  have hEmb : RkEmbedding p q V := by
    rcases lt_or_eq_of_le hp1 with hpgt | hpeq
    · -- `1 < p`：因 `n = 1 < p`，用情形 (3)
      have hlt : ENNReal.ofReal (1 : ℝ) < p := by
        rwa [ENNReal.ofReal_one]
      exact rk_rellich_case3 hVopen hVb hC1 hlt q hq1
    · -- `p = 1 = n`：用情形 (2) 的 `n = 1` 分支
      rw [← hpeq]
      simpa only [ENNReal.ofReal_toReal hqtop, ENNReal.ofReal_one] using
        rk_rellich_case2_dim_one hVopen hVb hC1 (q := q.toReal) hq1'
  exact rk_rellich0_of_rk hUo hUb hUV hVopen hp1 hq1 hEmb

/-- **情形 (4)**（LaTeX 第 450–457 行）：`U` 为 `ℝⁿ` 的有界开子集、`1 ≤ p ≤ ∞`、
`1 ≤ q < p*` 时 `W_0^{1,p}(U) ⊂⊂ L^q(U)`（`p*` 见 `rkPstar`）。

`n = 1` 由 `rk_rellich_case4_dim_one` 处理，`n ≥ 2` 由 `rk_rellich_case4` 处理。 -/
theorem rk_rellich_case4' [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hpq : q < rkPstar n p) :
    RkEmbedding0 p q U := by
  rcases eq_or_ne n 1 with hn1 | hn1
  · subst hn1
    exact rk_rellich_case4_dim_one hUo hUb hp1 hq1 hpq
  · have hn2 : 2 ≤ n := by
      have h0 : n ≠ 0 := NeZero.ne n
      omega
    exact rk_rellich_case4 hn2 hUo hUb hp1 hq1 hpq

/-! ## 4. 合并：与笔记逐条对应的 `theorem:Rellich--Kondrachov紧性定理` -/

/-- **Rellich--Kondrachov 紧性定理**（`theorem:Rellich--Kondrachov紧性定理`，
LaTeX 第 87–109 行）。设 `n ∈ ℕ`、`U` 为 `ℝⁿ` 的有界开子集，则

1. 若 `1 ≤ p < n` 且 `∂U` 为 `C¹`，则对每个 `1 ≤ q < p*` 有 `W^{1,p}(U) ⊂⊂ L^q(U)`；
2. 若 `p = n` 且 `∂U` 为 `C¹`，则对每个 `1 ≤ q < ∞` 有 `W^{1,n}(U) ⊂⊂ L^q(U)`；
3. 若 `n < p ≤ ∞` 且 `∂U` 为 `C¹`，则对每个 `1 ≤ q ≤ ∞` 有 `W^{1,p}(U) ⊂⊂ L^q(U)`；
4. 若 `1 ≤ p ≤ ∞`，则对每个 `1 ≤ q < p*` 有 `W_0^{1,p}(U) ⊂⊂ L^q(U)`，

其中 `p* = np/(n-p)`（`p < n`）、`p* = ∞`（`p ≥ n`）。四条与笔记的
`enumerate` 一一对应；紧嵌入用 `IsCompactEmbedding` 的序列形式 `RkEmbedding` /
`RkEmbedding0`。 -/
theorem rk_rellich_kondrachov [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) :
    (∀ (_hC1 : IsCkBoundary U 1) {p q : ℝ}, 1 ≤ p → p < (n : ℝ) → 1 ≤ q →
        q < sobolevIneq.conjugateExponent n p →
        RkEmbedding (ENNReal.ofReal p) (ENNReal.ofReal q) U) ∧
    (∀ (_hC1 : IsCkBoundary U 1) {q : ℝ}, 1 ≤ q →
        RkEmbedding (ENNReal.ofReal (n : ℝ)) (ENNReal.ofReal q) U) ∧
    (∀ (_hC1 : IsCkBoundary U 1) {p : ℝ≥0∞}, ENNReal.ofReal (n : ℝ) < p →
        ∀ q : ℝ≥0∞, 1 ≤ q → RkEmbedding p q U) ∧
    (∀ {p q : ℝ≥0∞}, 1 ≤ p → 1 ≤ q → q < rkPstar n p → RkEmbedding0 p q U) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hC1 p q hp1 hpn hq1 hq
    exact rk_rellich_case1 hUo hUb hC1 hp1 hpn hq1 hq
  · intro hC1 q hq1
    exact rk_rellich_case2' hUo hUb hC1 hq1
  · intro hC1 p hnp q hq1
    exact rk_rellich_case3 hUo hUb hC1 hnp q hq1
  · intro p q hp1 hq1 hpq
    exact rk_rellich_case4' hUo hUb hp1 hq1 hpq

/-! ## 5. `q` 范围的反例（`section-07.tex` 第 461–505 行，无 `\label` 的 `remark`） -/

/-- **`section-07.tex` 第 461–505 行 `remark`（无 `\label`）的反例**：取 `n = 2`、`p = 1`（`p* = 2`）、
`U = B(0,1)`、`u(x) = χ(x)‖x‖^{-1/2}`，则 `u ∈ W_0^{1,1}(U)`，但 `u ∉ L^4(U)`，
而 `4 > p* = 2`。故情形 (4) 的 `q < p*` 不能放宽到 `q ≥ p*`。

（构造与逐项验证见 `S07b_Rellich0.lean`：`rkU_memWkp0On`、`rkU_not_memLp_four`、
`rk_not_integrableOn_halfBall_norm_rpow`、`rk_integrableOn_halfBall_rpow`。） -/
theorem rk_qrange_counterexample :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen U ∧ Bornology.IsBounded U ∧ MemWkp0On 1 1 U u ∧
        ¬ MemLp u (ENNReal.ofReal 4) (volume.restrict U) ∧
        sobolevIneq.conjugateExponent 2 1 = 2 :=
  ⟨rkU2, rkU, Metric.isOpen_ball, Metric.isBounded_ball, rkU_memWkp0On,
    rkU_not_memLp_four, by norm_num [sobolevIneq.conjugateExponent]⟩

end LeanProject.PDE.Ch05
