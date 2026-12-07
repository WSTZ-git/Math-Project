import MathNote.PDE.Ch05.S09h_Meas
import MathNote.PDE.Approximation.CinftyDenseL2

/-!
# 第 5 章 §9 定理 4：路线 ②（对偶公式 + 可数稠密试验函数族）

对应 LaTeX：`contents/Chapter-05/section-09.tex`，`theorem:ch05-更好空间映射`（L327–379），
证明 `\textbf{Step 1}`（L344–356）、`\textbf{Step 2}`（L358–370）、`\textbf{Step 3}`（L372–376）。

`S09h_Meas.lean` 把 `t ↦ ‖ū(t)‖_{H^{m+2}}` 的可测性归约到一条类层假设

```text
hcls : ∀ α, AEStronglyMeasurable (fun t => [D^α (Eu(t))]) μ
```

（即每个 `α` 阶弱导数类关于 `t` 强可测），并把它的证明留给「`E` 的显式射流」（路线 ①，
`S09i_Jet.lean`）。本文件走**路线 ②**，完全绕开射流：用对偶公式

```text
‖D^α w‖_{L²(ℝⁿ)} = sup_{‖ψ‖ ≤ 1} |∫ w · D^α ψ|
```

把 `‖D^α ū(t)‖` 写成**可数个可测函数的上确界**，从而只需
`t ↦ [ū(t)]`（`L²(ℝⁿ)` 中的类）强可测 —— 而这一条已由 `S09f_CLM` 给出
（`extOp_aestronglyMeasurable_toLp`：`E` 是连续线性算子，保持 `L²` 值函数的强可测性）。
不必造 `E` 的显式射流。

## 本文件的结构（与任务的四项一一对应）

| 任务 | 内容 | Lean 声明 |
|---|---|---|
| 1 | `C_c^∞(ℝⁿ)` 中的可数稠密试验函数族（单位球内） | `exists_countable_dense_L2`、`exists_testApprox`、`exists_dualTest`、`dualTest`、`dualTest_testFunction`、`dualTest_norm_le_one` |
| 2 | 对偶表示 `‖D^α w‖ = sup_j |∫ w D^α ψ_j|` | `hasWeakDerivMulti_integral_byParts`、`norm_toLp_eq_iSup_integral` |
| 3 | `t ↦ ‖D^α ū(t)‖` 可测（可数上确界） | `aestronglyMeasurable_iSup_dualIntegral`、`aestronglyMeasurable_l2ENorm_derivRep_extOp` |
| 4 | 定理 4（Step 1 的无条件版；Step 2/3 见文末说明） | `aestronglyMeasurable_hmENorm_extOp_uncond`、`extOp_memL2HmTime_uncond` |

## 与笔记的对应

* 笔记 Step 1（L344–356）：`ū = Eu ∈ L²(0,T;H²(V))` 与 `‖ū‖ ≤ C‖u‖`。
  本路线下这一步不再需要类层假设：任务 3 直接给出 `t ↦ ‖ū(t)‖_{H^{m+2}}` 可测，
  代入 `S09g` 的 `extOp_memLp_hmENormTime` 即得**无条件**版本
  （`extOp_memLp_hmENormTime_uncond`、`extOp_memL2HmTime_uncond`）。
* 笔记 Step 2（L358–370）：能量恒等式。**第 34 条**指出必须对 `t` 方向磨光后再取极限
  （弱分部积分只给逐时刻 a.e. 的恒等式，不足以保证 `t ↦ ∫|Dū|²` 绝对连续）。
* 笔记 Step 3（L372–376）：对 `v = D^α u` 用 `m = 0` 的结论。**第 33 条**指出 (i) 的
  连续性不能由 (ii) 推出，须把 `m = 0` 的连续性逐个用于 `v = D^α u`，取有限个零测集之并。

## 记号

全文件用 `volume` 上的 `L²`（`Lp ℝ 2 volume`，记作 `L2v`）。
`l2ENorm Set.univ w = eLpNorm w 2 (volume.restrict Set.univ)` 与 `eLpNorm w 2 volume`
由 `Measure.restrict_univ` 等同，故两者可以互换（见 `toReal_l2ENorm_eq_norm_toLp`）。
-/

set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

/-- `volume` 上的 `L²(ℝⁿ)`。 -/
local notation "L2v" => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## 0. 记号与基本桥接 -/

section Basic

/-- `MemLp` 的类（`volume` 上的 `L²`）的全函数版本：属 `L²` 时取类，否则取 `0`。

与 `otherSpaces.h1ZeroLp` 的区别只在测度：这里是 `volume`，那里是 `volume.restrict Ω`。
两种写法由 `Measure.restrict_univ` 等同。 -/
noncomputable def h1ZeroLpVol (w : EuclideanSpace ℝ (Fin n) → ℝ) : L2v := by
  classical
  exact if h : MemLp w 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) then h.toLp w else 0

theorem h1ZeroLpVol_eq_toLp {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemLp w 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    h1ZeroLpVol w = h.toLp w := by
  classical
  rw [h1ZeroLpVol, dite_eq_left h]

/-- `L²` 内积与积分的关系（`volume` 版）。 -/
theorem inner_toLp_eq_integral_vol (y : L2v) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⟪y, hf.toLp f⟫ = ∫ x, y x * f x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf] with x hx
  rw [Real.inner_apply, hx]

/-- `l2ENorm Set.univ` 与 `volume` 上的 `L²` 范数一致。 -/
theorem toReal_l2ENorm_eq_norm_toLp {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemLp g 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (l2ENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n))) g).toReal = ‖h.toLp g‖ := by
  rw [l2ENorm, Measure.restrict_univ, Lp.norm_toLp]

/-- 试验函数的 `L²(ℝⁿ)` 成员性（`volume` 版）。 -/
theorem memLp_of_testFunction_univ {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) φ) :
    MemLp φ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have h1 : MemLp φ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    MemWkpOn.memLp (k := 0) (memWkpOn_of_testFunction (k := 0) h)
  rwa [Measure.restrict_univ] at h1

/-- `‖[f] - [g]‖ = ‖[f - g]‖`：`L²` 类之差的范数等于差的类之范数。 -/
theorem norm_toLp_sub_toLp {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hg : MemLp g 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖hf.toLp f - hg.toLp g‖ = (eLpNorm (f - g) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n)))).toReal := by
  rw [← MemLp.toLp_sub, Lp.norm_toLp]

end Basic

/-! ## 1. 可数稠密的试验函数族

三步：

1. `L²(ℝⁿ)` 可分（`Lp.SecondCountableTopology` + 伪度量 ⟹ 可分），取可数稠密子集；
2. 每个稠密点用 `C_c^∞` 试验函数逼近（`hmz_testFunction_dense_L2_class`），
   得到 `φ : ℕ × ℕ → ℝⁿ → ℝ`，`‖[φ (k,m)] - f k‖ ≤ 1/(m+1)`；
3. 归一化 `ψ (k,m) := (max 1 ‖[φ (k,m)]‖)⁻¹ • φ (k,m)`，使 `‖[ψ]‖ ≤ 1`，
   且仍然「逼近一切单位向量」，于是 `‖g‖ = sup_j |⟪g, [ψ j]⟫|` 对一切 `g` 成立。 -/

section TestFamily

/-- `L²(ℝⁿ)` 存在可数稠密子集（`n = 0` 时也成立：空间是单点）。 -/
theorem exists_countable_dense_L2 :
    ∃ D : Set L2v, D.Countable ∧ Dense D := by
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  haveI : IsSeparable (volume : Measure (EuclideanSpace ℝ (Fin n))) := inferInstance
  haveI : TopologicalSpace.SeparableSpace L2v := inferInstance
  exact TopologicalSpace.exists_countable_dense _

/-- 由 `L²(ℝⁿ)` 的可分性得到稠密序列。 -/
theorem exists_dense_seq_L2 : ∃ f : ℕ → L2v, Dense (Set.range f) := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense_L2 (n := n)
  obtain ⟨f, hf⟩ := hDc.exists_eq_range hDd.nonempty
  exact ⟨f, hf ▸ hDd⟩

/-- **第二步**：稠密序列 `f` 与逐点的 `C_c^∞` 逼近 `φ`，逼近误差 `≤ 1/(m+1)`。 -/
theorem exists_testApprox :
    ∃ (f : ℕ → L2v) (φ : ℕ → ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      Dense (Set.range f) ∧
        (∀ k m, TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (φ k m)) ∧
        ∀ k m, eLpNorm ((f k : EuclideanSpace ℝ (Fin n) → ℝ) - φ k m) 2
          (volume : Measure (EuclideanSpace ℝ (Fin n)))
            ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
  obtain ⟨f, hf⟩ := exists_dense_seq_L2 (n := n)
  have hex : ∀ k m : ℕ, ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ψ ∧
        eLpNorm ((f k : EuclideanSpace ℝ (Fin n) → ℝ) - ψ) 2
          (volume : Measure (EuclideanSpace ℝ (Fin n)))
            ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    intro k m
    have hmem : MemLp (f k : EuclideanSpace ℝ (Fin n) → ℝ) 2
        (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) := by
      rw [Measure.restrict_univ]
      exact Lp.memLp (f k)
    obtain ⟨ψ, hψtest, hψε⟩ :=
      hmz_testFunction_dense_L2 (Ω := Set.univ) isOpen_univ hmem
        (ε := 1 / ((m : ℝ) + 1)) (by positivity)
    refine ⟨ψ, hψtest, ?_⟩
    rwa [Measure.restrict_univ] at hψε
  choose φ hφtest hφε using hex
  exact ⟨f, φ, hf, hφtest, hφε⟩

/-- **归一化系数的关键估计**：`c = (max 1 N)⁻¹` 时 `|c - 1| ≤ |N - 1|`、`c ≤ 1`。 -/
theorem abs_inv_max_one_sub_one_le {N : ℝ} :
    |(max 1 N)⁻¹ - 1| ≤ |N - 1| ∧ (max 1 N)⁻¹ ≤ 1 := by
  have hmax : 1 ≤ max 1 N := le_max_left 1 N
  have hpos : (0 : ℝ) < max 1 N := lt_of_lt_of_le one_pos hmax
  constructor
  · rcases le_or_gt N 1 with h | h
    · rw [max_eq_left h, inv_one, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_right h.le, inv_eq_one_div,
        show (1 : ℝ) / N - 1 = -((N - 1) / N) by field_simp; ring, abs_neg,
        abs_of_pos (a := (N - 1) / N) (by positivity),
        abs_of_pos (a := N - 1) (by linarith)]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < N)]
      nlinarith
  · rw [inv_eq_one_div]
    exact (div_le_one hpos).mpr hmax

/-- `|⟪g, x⟫| - ‖g‖‖x - y‖ ≤ |⟪g, y⟫|`：内积的下界估计。 -/
theorem abs_inner_ge_sub {g x y : L2v} :
    |⟪g, x⟫| - ‖g‖ * ‖x - y‖ ≤ |⟪g, y⟫| := by
  have h1 : (⟪g, x⟫ : ℝ) = ⟪g, y⟫ - ⟪g, y - x⟫ := by
    rw [inner_sub_right]
    abel
  have h2 : |⟪g, x⟫| ≤ |⟪g, y⟫| + |⟪g, y - x⟫| := by
    rw [h1]
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (⟪g, y⟫) (-⟪g, y - x⟫)
  have h3 : |⟪g, y - x⟫| ≤ ‖g‖ * ‖x - y‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) g (y - x)
    rwa [norm_sub_rev] at h
  linarith

/-- **任务 1**：存在 `C_c^∞(ℝⁿ)` 中的可数试验函数族 `ψ`，满足

* 每个 `ψ j` 是试验函数（光滑、紧支撑、支撑含于 `ℝⁿ`）；
* `‖[ψ j]‖_{L²} ≤ 1`（在单位球内）；
* 对偶公式 `‖g‖ = sup_j |⟪g, [ψ j]⟫|` 对一切 `g ∈ L²(ℝⁿ)` 成立。

证明（第三条）：`≤` 由 `‖[ψ j]‖ ≤ 1` 与内积的界；`≥` 由归一化不损失逼近性 ——
若 `φ` 逼近单位向量 `G = ‖g‖⁻¹ • g`（`‖[φ] - G‖ < δ`），则
`ψ = (max 1 ‖[φ]‖)⁻¹ • φ` 仍逼近 `G`（`‖[ψ] - G‖ ≤ 2‖[φ] - G‖`）。 -/
theorem exists_dualTest :
    ∃ ψ : (ℕ × ℕ) → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ p, TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (ψ p)) ∧
        (∀ p, ‖h1ZeroLpVol (ψ p)‖ ≤ 1) ∧
        ∀ g : L2v, ‖g‖ = ⨆ p, |⟪g, h1ZeroLpVol (ψ p)⟫| := by
  classical
  obtain ⟨f, φ, hfdense, hφtest, hφε⟩ := exists_testApprox (n := n)
  -- 归一化
  set C : ℕ → ℕ → ℝ := fun k m => max 1 ‖h1ZeroLpVol (φ k m)‖ with hCdef
  set ψ : (ℕ × ℕ) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p => (C p.1 p.2)⁻¹ • φ p.1 p.2 with hψdef
  -- 试验函数性（数乘保持）
  have hψtest : ∀ p, TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (ψ p) := by
    intro p
    have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (C p.1 p.2)⁻¹ * φ p.1 p.2 x) :=
      contDiff_const.mul (hφtest p.1 p.2).1
    have hcs : HasCompactSupport (fun x => (C p.1 p.2)⁻¹ * φ p.1 p.2 x) :=
      HasCompactSupport.mul_left (hφtest p.1 p.2).2.1
    have hsub : tsupport (fun x => (C p.1 p.2)⁻¹ * φ p.1 p.2 x) ⊆ Set.univ :=
      Set.subset_univ _
    exact ⟨hc, hcs, hsub⟩
  have hφmem : ∀ k m, MemLp (φ k m) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    fun k m => memLp_of_testFunction_univ (hφtest k m)
  have hψmem : ∀ p, MemLp (ψ p) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    fun p => memLp_of_testFunction_univ (hψtest p)
  have hψcoe : ∀ p, h1ZeroLpVol (ψ p) = (C p.1 p.2)⁻¹ • h1ZeroLpVol (φ p.1 p.2) := by
    intro p
    rw [h1ZeroLpVol_eq_toLp (hψmem p), h1ZeroLpVol_eq_toLp (hφmem p.1 p.2)]
    exact MemLp.toLp_const_smul _ _
  -- 单位球
  have hψunit : ∀ p, ‖h1ZeroLpVol (ψ p)‖ ≤ 1 := by
    intro p
    rw [hψcoe p, norm_smul]
    have hCpos : (0 : ℝ) < C p.1 p.2 := lt_of_lt_of_le one_pos (le_max_left 1 _)
    rw [Real.norm_of_nonneg (le_of_lt (inv_pos.mpr hCpos))]
    calc (C p.1 p.2)⁻¹ * ‖h1ZeroLpVol (φ p.1 p.2)‖
        ≤ (C p.1 p.2)⁻¹ * C p.1 p.2 :=
          mul_le_mul_of_nonneg_left (le_max_right 1 _) (le_of_lt (inv_pos.mpr hCpos))
      _ = 1 := inv_mul_cancel₀ hCpos.ne'
  refine ⟨ψ, hψtest, hψunit, ?_⟩
  -- 对偶公式
  intro g
  have hbound : ∀ p, |⟪g, h1ZeroLpVol (ψ p)⟫| ≤ ‖g‖ := by
    intro p
    have h1 : |⟪g, h1ZeroLpVol (ψ p)⟫| ≤ ‖g‖ * ‖h1ZeroLpVol (ψ p)‖ :=
      norm_inner_le_norm (𝕜 := ℝ) g _
    calc |⟪g, h1ZeroLpVol (ψ p)⟫| ≤ ‖g‖ * ‖h1ZeroLpVol (ψ p)‖ := h1
      _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left (hψunit p) (norm_nonneg g)
      _ = ‖g‖ := mul_one _
  have hBdd : BddAbove (Set.range fun p => |⟪g, h1ZeroLpVol (ψ p)⟫|) :=
    ⟨‖g‖, by rintro _ ⟨p, rfl⟩; exact hbound p⟩
  refine le_antisymm ?_ (ciSup_le hbound)
  by_cases hg : g = 0
  · subst hg
    simp
  · -- 下界：归一化保持逼近性
    have hgpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    set G : L2v := ‖g‖⁻¹ • g with hGdef
    have hGnorm : ‖G‖ = 1 := by
      rw [hGdef, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
        inv_mul_cancel₀ hgpos.ne']
    have hGG : |⟪g, G⟫| = ‖g‖ := by
      rw [hGdef, real_inner_smul_right, real_inner_self_eq_norm_mul_norm, abs_of_nonneg]
      · field_simp
      · positivity
    refine le_of_forall_pos_le_add fun η hη => ?_
    -- 取 δ
    set δ : ℝ := min (1 / 2) (η / (4 * ‖g‖ + 4)) with hδdef
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδη : 4 * ‖g‖ * δ ≤ η := by
      have h1 : δ ≤ η / (4 * ‖g‖ + 4) := min_le_right _ _
      have h2 : (0 : ℝ) < 4 * ‖g‖ + 4 := by positivity
      rw [le_div_iff₀ h2] at h1
      nlinarith [norm_nonneg g]
    -- 稠密性：`f k` 逼近 `G`
    obtain ⟨y, hy, hdist⟩ := hfdense.exists_dist_lt G hδpos
    obtain ⟨k, rfl⟩ := hy
    have hk : ‖f k - G‖ < δ := by
      rw [dist_eq_norm] at hdist
      rwa [norm_sub_rev]
    -- `φ k m` 逼近 `f k`
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδpos
    have hφclose : ‖h1ZeroLpVol (φ k m) - f k‖ ≤ δ := by
      have hfk : f k = (Lp.memLp (f k)).toLp (f k : EuclideanSpace ℝ (Fin n) → ℝ) :=
        (Lp.toLp_coeFn (f k) (Lp.memLp (f k))).symm
      rw [h1ZeroLpVol_eq_toLp (hφmem k m), hfk, norm_toLp_sub_toLp]
      have h1 : eLpNorm ((φ k m) - (f k : EuclideanSpace ℝ (Fin n) → ℝ)) 2
          (volume : Measure (EuclideanSpace ℝ (Fin n)))
          = eLpNorm ((f k : EuclideanSpace ℝ (Fin n) → ℝ) - φ k m) 2
            (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
        rw [show ((f k : EuclideanSpace ℝ (Fin n) → ℝ) - φ k m)
            = -((φ k m) - (f k : EuclideanSpace ℝ (Fin n) → ℝ)) by
          funext x
          simp only [Pi.sub_apply, Pi.neg_apply]
          ring, eLpNorm_neg]
      rw [h1]
      calc (eLpNorm ((f k : EuclideanSpace ℝ (Fin n) → ℝ) - φ k m) 2
            (volume : Measure (EuclideanSpace ℝ (Fin n)))).toReal
          ≤ (ENNReal.ofReal (1 / ((m : ℝ) + 1))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hφε k m)
        _ = 1 / ((m : ℝ) + 1) := ENNReal.toReal_ofReal (by positivity)
        _ ≤ δ := le_of_lt hm
    -- 归一化后的逼近估计 `‖[ψ] - G‖ ≤ 2‖[φ] - G‖`
    have hψgap : ‖h1ZeroLpVol (ψ (k, m)) - G‖ ≤ 2 * ‖h1ZeroLpVol (φ k m) - G‖ := by
      set x : L2v := h1ZeroLpVol (φ k m) with hxdef
      set c : ℝ := (C k m)⁻¹ with hcdef
      have hψeq : h1ZeroLpVol (ψ (k, m)) = c • x := hψcoe (k, m)
      have hcnn : 0 ≤ c := le_of_lt (inv_pos.mpr (lt_of_lt_of_le one_pos (le_max_left 1 _)))
      have hcle : c ≤ 1 := (abs_inv_max_one_sub_one_le (N := ‖x‖)).2
      have hc1 : |c - 1| ≤ |‖x‖ - 1| := (abs_inv_max_one_sub_one_le (N := ‖x‖)).1
      have hrev : |‖x‖ - 1| ≤ ‖x - G‖ := by
        have h := abs_norm_sub_norm_le x G
        rwa [hGnorm] at h
      rw [hψeq]
      have hdecomp : c • x - G = c • (x - G) + (c - 1) • G := by
        rw [smul_sub, sub_smul, one_smul]
        abel
      rw [hdecomp]
      calc ‖c • (x - G) + (c - 1) • G‖
          ≤ ‖c • (x - G)‖ + ‖(c - 1) • G‖ := norm_add_le _ _
        _ = c * ‖x - G‖ + |c - 1| * 1 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hcnn, Real.norm_eq_abs, hGnorm,
              mul_one]
        _ ≤ ‖x - G‖ + ‖x - G‖ := by
            have h1 : c * ‖x - G‖ ≤ 1 * ‖x - G‖ :=
              mul_le_mul_of_nonneg_right hcle (norm_nonneg _)
            have h2 : |c - 1| * 1 ≤ ‖x - G‖ := by
              rw [mul_one]
              exact hc1.trans hrev
            linarith
        _ = 2 * ‖x - G‖ := by ring
    have hclose : ‖h1ZeroLpVol (ψ (k, m)) - G‖ ≤ 4 * δ := by
      have h2 : ‖h1ZeroLpVol (φ k m) - G‖ < 2 * δ := by
        calc ‖h1ZeroLpVol (φ k m) - G‖
            ≤ ‖h1ZeroLpVol (φ k m) - f k‖ + ‖f k - G‖ := by
              rw [show h1ZeroLpVol (φ k m) - G
                  = (h1ZeroLpVol (φ k m) - f k) + (f k - G) from by abel]
              exact norm_add_le _ _
          _ < δ + δ := by linarith
          _ = 2 * δ := by ring
      calc ‖h1ZeroLpVol (ψ (k, m)) - G‖
          ≤ 2 * ‖h1ZeroLpVol (φ k m) - G‖ := hψgap
        _ ≤ 2 * (2 * δ) := by linarith
        _ = 4 * δ := by ring
    -- 结论
    have hkey : ‖g‖ - η ≤ |⟪g, h1ZeroLpVol (ψ (k, m))⟫| := by
      have h1 := abs_inner_ge_sub (g := g) (x := G) (y := h1ZeroLpVol (ψ (k, m)))
      rw [hGG, norm_sub_rev] at h1
      have h2 : ‖g‖ * ‖h1ZeroLpVol (ψ (k, m)) - G‖ ≤ ‖g‖ * (4 * δ) :=
        mul_le_mul_of_nonneg_left hclose (norm_nonneg g)
      nlinarith [hδη]
    have hfin : ‖g‖ ≤ (⨆ p, |⟪g, h1ZeroLpVol (ψ p)⟫|) + η := by
      linarith [hkey.trans (le_ciSup hBdd (k, m))]
    exact hfin

/-- **试验函数族**（任务 1 的成品）：`C_c^∞(ℝⁿ)` 中在单位球内的可数族，对偶公式成立。 -/
noncomputable def dualTest : (ℕ × ℕ) → EuclideanSpace ℝ (Fin n) → ℝ :=
  Classical.choose (exists_dualTest (n := n))

theorem dualTest_testFunction (p : ℕ × ℕ) :
    TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (dualTest p) :=
  (Classical.choose_spec (exists_dualTest (n := n))).1 p

theorem dualTest_norm_le_one (p : ℕ × ℕ) :
    ‖h1ZeroLpVol (n := n) (dualTest (n := n) p)‖ ≤ 1 :=
  (Classical.choose_spec (exists_dualTest (n := n))).2.1 p

/-- **任务 1 的对偶公式**：`‖g‖ = sup_j |⟪g, [ψ_j]⟫|`。 -/
theorem norm_eq_iSup_dualTest (g : L2v) :
    ‖g‖ = ⨆ p, |⟪g, h1ZeroLpVol (dualTest p)⟫| :=
  (Classical.choose_spec (exists_dualTest (n := n))).2.2 g

end TestFamily

/-! ## 2. 对偶表示 `‖D^α w‖_{L²} = sup_j |∫ w · D^α ψ_j|`

两步：

1. `hasWeakDerivMulti_integral_byParts`：迭代弱导数的分部积分恒等式
   `∫ w · D^{is}φ = (-1)^{|is|} ∫ (D^{is}w) · φ`（对 `φ ∈ C_c^∞`）；
2. `norm_toLp_eq_iSup_integral`：把任务 1 的 `‖g‖ = sup_j |⟪g, [ψ_j]⟫|` 逐项用 1 换成
   `∫ w · D^α ψ_j`。 -/

section Dual

/-- **迭代弱导数的分部积分**：`HasWeakDerivMulti w is g` ⟹ 对一切 `φ ∈ C_c^∞(ℝⁿ)`，

```text
∫ w · D^{is}φ = (-1)^{|is|} ∫ g · φ,      D^{is}φ := iterDeriv φ is.reverse.
```

证明：对 `is` 归纳。`is = i :: is'` 时链给出中间函数 `h = D^{is'}w` 与 `∂ᵢh = g`；
把 `iterDeriv φ (i::is').reverse` 写成 `iterDeriv (∂ᵢφ) is'.reverse`
（`iterDeriv_append_single`），对 `h` 用归纳假设（试验函数取光滑紧支撑的 `∂ᵢφ`），
再对 `∂ᵢh = g` 用一次单方向弱导数恒等式，符号两次变号抵消。 -/
theorem hasWeakDerivMulti_integral_byParts {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    ∀ (is : MultiIndex n) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      HasWeakDerivMulti u is g →
        ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
          HasCompactSupport φ →
            ∫ x, u x * iterDeriv φ is.reverse x = (-1 : ℝ) ^ is.length * ∫ x, g x * φ x := by
  intro is
  induction is with
  | nil =>
      intro g hg φ _ _
      have hgu : g = u := hg
      subst hgu
      simp
  | cons i is' ih =>
      intro g hg φ hφ hc
      obtain ⟨h', hh', hg'⟩ := hg
      rw [List.reverse_cons, iterDeriv_append_single]
      have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv φ [i]) := contDiff_iterDeriv hφ [i]
      have hψc : HasCompactSupport (iterDeriv φ [i]) := hasCompactSupport_iterDeriv hc [i]
      rw [ih h' hh' (iterDeriv φ [i]) hψcd hψc]
      have hstep : ∫ x, h' x * iterDeriv φ [i] x = -∫ x, g x * φ x := by
        simpa only [iterDeriv_cons, iterDeriv_nil] using HasWeakDeriv.integral_eq_neg hg' hφ hc
      rw [hstep]
      simp only [List.length_cons]
      rw [pow_succ]
      ring

/-- **任务 2：对偶表示**。设 `g` 是 `w` 的 `is` 阶弱导数且 `g ∈ L²(ℝⁿ)`，则

```text
‖D^{is} w‖_{L²(ℝⁿ)} = sup_j |∫_{ℝⁿ} w · D^{is}ψ_j|,
```

`ψ_j` 是任务 1 的可数稠密试验函数族（`dualTest`），`D^{is}ψ_j = iterDeriv ψ_j is.reverse`。 -/
theorem norm_toLp_eq_iSup_integral {w g : EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n}
    (hwk : HasWeakDerivMulti w is g)
    (hgLp : MemLp g 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖hgLp.toLp g‖ = ⨆ p, |∫ x, w x * iterDeriv (dualTest p) is.reverse x| := by
  have hmain := norm_eq_iSup_dualTest (n := n) (hgLp.toLp g)
  have hterm : ∀ p : ℕ × ℕ,
      |⟪hgLp.toLp g, h1ZeroLpVol (dualTest p)⟫|
        = |∫ x, w x * iterDeriv (dualTest p) is.reverse x| := by
    intro p
    have hψmem : MemLp (dualTest p) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      memLp_of_testFunction_univ (dualTest_testFunction p)
    rw [h1ZeroLpVol_eq_toLp hψmem, inner_toLp_eq_integral_vol]
    have h1 : (∫ x, (hgLp.toLp g : EuclideanSpace ℝ (Fin n) → ℝ) x * dualTest p x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))))
        = ∫ x, g x * dualTest p x := by
      exact integral_congr_ae (by
        filter_upwards [MemLp.coeFn_toLp hgLp] with x hx
        rw [hx])
    rw [h1, hasWeakDerivMulti_integral_byParts is g hwk (dualTest p)
      (dualTest_testFunction p).1 (dualTest_testFunction p).2.1]
    have hsign : |((-1 : ℝ) ^ is.length)| = 1 := by
      rw [abs_pow]
      simp
    rw [abs_mul, hsign, one_mul]
  rw [hmain]
  exact iSup_congr hterm

end Dual

/-! ## 3. 可测性：`t ↦ ‖D^α ū(t)‖_{L²}` 是可数上确界

关键：`t ↦ ∫ ū(t) · χ` 可测（`E` 是连续线性算子，`t ↦ [ū(t)]` 强可测，
而 `y ↦ ⟪y, [χ]⟫` 连续），再取 `p` 上的可数上确界；逐时刻用任务 2 的公式。 -/

section Meas

variable [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))

set_option maxHeartbeats 8000000 in
/-- **单项可测**：`t ↦ ∫ (D.op (u t)) · χ` 关于 `t` 强可测（`χ ∈ C_c^∞` 固定）。 -/
theorem aestronglyMeasurable_dualIntegral_testFunction {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume.restrict D.U))
    (huT : otherSpaces.MemLpTime 2 T fun t => (hu t).toLp (u t))
    {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχ : TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) χ) :
    AEStronglyMeasurable (fun t => ∫ x, D.op (u t) x * χ x)
      (volume.restrict (Set.Ioo 0 T)) := by
  have hχmem : MemLp χ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    memLp_of_testFunction_univ hχ
  have hV : AEStronglyMeasurable
      (fun t => (extOp_memLp D (hu t)).toLp (D.op (u t)))
      (volume.restrict (Set.Ioo 0 T)) :=
    extOp_aestronglyMeasurable_toLp D hu huT.aestronglyMeasurable
  have hcont : Continuous fun y : L2v => ⟪y, h1ZeroLpVol χ⟫ :=
    continuous_id.inner continuous_const
  have h1 : AEStronglyMeasurable
      (fun t => ⟪(extOp_memLp D (hu t)).toLp (D.op (u t)), h1ZeroLpVol χ⟫)
      (volume.restrict (Set.Ioo 0 T)) :=
    hcont.comp_aestronglyMeasurable hV
  refine h1.congr ?_
  filter_upwards with t
  rw [h1ZeroLpVol_eq_toLp hχmem, inner_toLp_eq_integral_vol]
  exact integral_congr_ae (by
    filter_upwards [MemLp.coeFn_toLp (extOp_memLp D (hu t))] with x hx
    rw [hx])

/-- **任务 3 的上确界**：`t ↦ sup_j |∫ ū(t) · D^{is}ψ_j|` 强可测（可数上确界）。 -/
theorem aestronglyMeasurable_iSup_dualIntegral {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume.restrict D.U))
    (huT : otherSpaces.MemLpTime 2 T fun t => (hu t).toLp (u t))
    (is : MultiIndex n) :
    AEStronglyMeasurable
      (fun t => ⨆ p, |∫ x, D.op (u t) x * iterDeriv (dualTest p) is.reverse x|)
      (volume.restrict (Set.Ioo 0 T)) := by
  have hχtest : ∀ p : ℕ × ℕ,
      TestFunction (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (iterDeriv (dualTest p) is.reverse) :=
    fun p => ⟨contDiff_iterDeriv (dualTest_testFunction p).1 is.reverse,
      hasCompactSupport_iterDeriv (dualTest_testFunction p).2.1 is.reverse, Set.subset_univ _⟩
  have hsingle : ∀ p : ℕ × ℕ, AEMeasurable
      (fun t => |∫ x, D.op (u t) x * iterDeriv (dualTest p) is.reverse x|)
      (volume.restrict (Set.Ioo 0 T)) := by
    intro p
    exact ((aestronglyMeasurable_dualIntegral_testFunction D hu huT (hχtest p)).norm).aemeasurable
  exact (AEMeasurable.iSup hsingle).aestronglyMeasurable

/-- **任务 3：`t ↦ ‖D^α ū(t)‖_{L²(ℝⁿ)}` 可测**。

设 `u(t) ∈ H^{m+2}(U)` 对一切 `t`、`t ↦ [u(t)]` 强可测（`huT`），则对每个 `|α| ≤ m+2`，
`t ↦ ‖D^α (Eu)(t)‖_{L²(ℝⁿ)}` 强可测 —— **不需要 `E` 的显式射流**。 -/
theorem aestronglyMeasurable_l2ENorm_derivRep_extOp
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume.restrict D.U))
    (huT : otherSpaces.MemLpTime 2 T fun t => (hu t).toLp (u t))
    (huW : ∀ t, extMemWkpOnLoc (p := 2) (m + 1 + 1) D.U (u t))
    (α : ↥(listsUpTo (n := n) (m + 1 + 1))) :
    AEStronglyMeasurable
      (fun t => (l2ENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
        (hmzDerivRep (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1 + 1)
          (fun t => D.op (u t)) α t)).toReal)
      (volume.restrict (Set.Ioo 0 T)) := by
  have hsup := aestronglyMeasurable_iSup_dualIntegral D hu huT α.1
  refine hsup.congr ?_
  filter_upwards with t
  have hV : MemHkOn (m + 1 + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (D.op (u t)) :=
    memWkpOn_extOp_of_loc (n := n) (m := m) D hUb hC1 (huW t)
  have hwk : HasWeakDerivMulti (D.op (u t)) α.1
      (hmzDerivRep (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1 + 1)
        (fun t => D.op (u t)) α t) := by
    rw [hmzDerivRep_of_mem α hV]
    exact (Classical.choose_spec (hV.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1
  have hLp : MemLp (hmzDerivRep (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1 + 1)
      (fun t => D.op (u t)) α t) 2
      (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    memLp_hmzDerivRep α hV
  have hLpVol : MemLp (hmzDerivRep (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1 + 1)
      (fun t => D.op (u t)) α t) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have h := hLp
    rwa [Measure.restrict_univ] at h
  rw [toReal_l2ENorm_eq_norm_toLp hLpVol,
    norm_toLp_eq_iSup_integral hwk hLpVol]

end Meas

/-! ## 4. 定理 4 的 `Step 1`（L344–356）：`ū = Eu ∈ L²(0,T;H^{m+2}(ℝⁿ))` 与估计

笔记 `Step 1` 的前半是「`ū ∈ L²(0,T;H²(V))` 且 `‖ū‖ ≤ C‖u‖`」。在 `S09g` 里，
这一步归约到假设

```text
hmeas : t ↦ ‖ū(t)‖_{H^{m+2}} 可测
```

（再由 `extOp_memLp_hmENormTime` 得到 `L²(0,T)` 归属与估计）。本节的
`aestronglyMeasurable_hmENorm_extOp_uncond` 用任务 3 把 `hmeas` **无条件证出**，
于是 `extOp_memLp_hmENormTime_uncond` / `extOp_memL2HmTime_uncond` 是笔记 `Step 1`
的完整形式 —— **不需要 `E` 的显式射流，也不需要任何类层假设**。

（`H^{m+2}` 的成员性用的是 `extOp_memWkpOn_uniform_succ`／`memWkpOn_extOp_of_loc`，
即 §5.4 扩张定理的 `W^{k,2}` 有界性，与本节的可测性无关。） -/

section Thm4

variable [NeZero n] {m : ℕ} (D : ExtOpData (n := n) (m + 1))

/-- **定理 4 的 `Step 1`（可测性部分，无条件）**：`t ↦ ‖ū(t)‖_{H^{m+2}(ℝⁿ)}` 强可测。

证明：`hmENorm_toReal_eq_sum_hmzDerivRep` 把它写成
`∑_α (t ↦ ‖D^α ū(t)‖_{L²})` 的有限和，每项由任务 3 可测。 -/
theorem aestronglyMeasurable_hmENorm_extOp_uncond
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume.restrict D.U))
    (huT : otherSpaces.MemLpTime 2 T fun t => (hu t).toLp (u t))
    (huW : ∀ t, extMemWkpOnLoc (p := 2) (m + 1 + 1) D.U (u t)) :
    AEStronglyMeasurable
      (fun t => (hmENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1 + 1)
        (D.op (u t))).toReal)
      (volume.restrict (Set.Ioo 0 T)) := by
  have hV : ∀ t, MemHkOn (m + 1 + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (D.op (u t)) :=
    fun t => memWkpOn_extOp_of_loc (n := n) (m := m) D hUb hC1 (huW t)
  have hterm : ∀ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
      AEStronglyMeasurable
        (fun t => (l2ENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
          (hmzDerivRep (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1 + 1)
            (fun t => D.op (u t)) α t)).toReal)
        (volume.restrict (Set.Ioo 0 T)) :=
    fun α => aestronglyMeasurable_l2ENorm_derivRep_extOp D hUb hC1 hu huT huW α
  have hsumFun : AEStronglyMeasurable
      (∑ α : ↥(listsUpTo (n := n) (m + 1 + 1)), fun t =>
        (l2ENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
          (hmzDerivRep (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1 + 1)
            (fun t => D.op (u t)) α t)).toReal)
      (volume.restrict (Set.Ioo 0 T)) :=
    Finset.aestronglyMeasurable_sum Finset.univ (fun α _ => hterm α)
  have hsumEq : (∑ α : ↥(listsUpTo (n := n) (m + 1 + 1)), fun t =>
        (l2ENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
          (hmzDerivRep (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1 + 1)
            (fun t => D.op (u t)) α t)).toReal)
      = fun t => ∑ α : ↥(listsUpTo (n := n) (m + 1 + 1)),
        (l2ENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
          (hmzDerivRep (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1 + 1)
            (fun t => D.op (u t)) α t)).toReal := by
    funext t
    rw [Finset.sum_apply]
  refine (hsumEq ▸ hsumFun).congr ?_
  filter_upwards with t
  exact (hmENorm_toReal_eq_sum_hmzDerivRep (V := fun t => D.op (u t)) (hV t)).symm

/-- **定理 4 的 `Step 1`（定量部分，无条件）**：`ū ∈ L²(0,T;H^{m+2}(ℝⁿ))` 且
`‖ū‖_{L²(0,T;H^{m+2})} ≤ C ‖u‖_{L²(0,T;H^{m+2}(U))}`，`C` 与 `u`、`T` 无关。

即 `extOp_memLp_hmENormTime`（`S09g`）把其中的 `hmeas` 换成
`aestronglyMeasurable_hmENorm_extOp_uncond`。 -/
theorem extOp_memLp_hmENormTime_uncond
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume.restrict D.U))
    (huT : otherSpaces.MemLpTime 2 T fun t => (hu t).toLp (u t))
    (huW : ∀ t, extMemWkpOnLoc (p := 2) (m + 1 + 1) D.U (u t))
    (huLp : MemLp (fun t => (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (huW t)).toReal) 2
      (volume.restrict (Set.Ioo 0 T))) :
    MemLp (fun t => (hmENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1 + 1)
        (D.op (u t))).toReal) 2 (volume.restrict (Set.Ioo 0 T)) ∧
      ∃ C : ℝ, 0 < C ∧
        eLpNorm (fun t => (hmENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1 + 1)
            (D.op (u t))).toReal) 2 (volume.restrict (Set.Ioo 0 T))
          ≤ ENNReal.ofReal C *
              eLpNorm (fun t => (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (huW t)).toReal) 2
                (volume.restrict (Set.Ioo 0 T)) :=
  extOp_memLp_hmENormTime D hUb hC1 huW
    (aestronglyMeasurable_hmENorm_extOp_uncond D hUb hC1 hu huT huW) huLp

/-- **定理 4 的 `Step 1`（`MemL2HmTime` 形式，无条件）**：`S09g` 的
`extOp_memL2HmTime` 去掉可测性假设后的版本；四条结论（a.e. `H^{m+2}` 成员性、
半范数的 `L²` 归属、`L²` 值强可测性、范数估计）全部保留。 -/
theorem extOp_memL2HmTime_uncond
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ t, MemLp (u t) 2 (volume.restrict D.U))
    (huT : otherSpaces.MemLpTime 2 T fun t => (hu t).toLp (u t))
    (huW : ∀ t, extMemWkpOnLoc (p := 2) (m + 1 + 1) D.U (u t))
    (huLp : MemLp (fun t => (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (huW t)).toReal) 2
      (volume.restrict (Set.Ioo 0 T))) :
    (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        MemHkOn (m + 1 + 1) (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (D.op (u t))) ∧
      MemLp (fun t => (hmENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1 + 1)
          (D.op (u t))).toReal) 2 (volume.restrict (Set.Ioo 0 T)) ∧
      AEStronglyMeasurable (fun t => (extOp_memLp D (hu t)).toLp (D.op (u t)))
        (volume.restrict (Set.Ioo 0 T)) ∧
      ∃ C : ℝ, 0 < C ∧
        eLpNorm (fun t => (hmENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1 + 1)
            (D.op (u t))).toReal) 2 (volume.restrict (Set.Ioo 0 T))
          ≤ ENNReal.ofReal C *
              eLpNorm (fun t => (wkpENormLoc 2 (m + 1 + 1) D.U (u t) (huW t)).toReal) 2
                (volume.restrict (Set.Ioo 0 T)) :=
  extOp_memL2HmTime D hUb hC1 hu huT huW
    (aestronglyMeasurable_hmENorm_extOp_uncond D hUb hC1 hu huT huW) huLp

end Thm4

/-! ## 5. 余下的工作（诚实声明）

笔记 `Step 2`（能量恒等式）与 `Step 3`（提升到 `m+1` 阶、以及 (i) 的连续性）本文件**未做**。
阻塞点不是可测性（任务 3 已无条件解决），而是一条笔记未写、且不被第 32–34 条覆盖的
独立事实：**空间弱导数与时间弱导数的交换**。

* `Step 2` 的 `d/dt ∫_V |Dū|² = 2∫_V Dū·Dū'` 把 `Dū'` 当作 `t ↦ Dū(t)` 的时间弱导数；
* `Step 3` 的 `v := D^α u` 需要 `v' = D^α u'`（`|α| ≤ m`）；
* 第 34 条的补法里 `t ↦ Dū_ε(t)` 是 `C¹(H¹(V))` 也用了 `D(η_ε *_t ū) = η_ε *_t (Dū)`。

它需要：对试验函数 `φ(t)ψ(x)`（`φ ∈ C_c^∞(0,T)`、`ψ ∈ C_c^∞(ℝⁿ)`）作二维分部积分 ——
先对 `x` 用 `ū(t)` 的 `α` 阶弱导数（对 a.e. `t`），再对 `t` 用「`ū'` 是 `ū` 的时间弱导数」，
最后用 `C_c^∞(ℝⁿ)` 在 `L²` 中稠密把结论从试验函数搬到整个 `L²`。
本文件任务 2、3 给出的是**逐时刻**的 `D^α`（对偶公式），不含这一步。

其余接口均已就位：

* `Step 1` 的定量部分：本文件 `extOp_memLp_hmENormTime_uncond`（此时 `hmeas` 已无条件）；
* `ū' = E(u')` 与 `‖ū'‖ ≤ C‖u'‖`：`S09f_CLM.hasWeakDerivTime_extOp`；
* 抽象三元组的绝对连续性与能量恒等式：`TimeCalculus/MoreCalculusDone.lean` 的 `moreCalculus`
  与 `OtherSpaces.osp_hilbertMoreCalculus`（后者是 `X` 为实 Hilbert 空间的版本，
  可直接用于 `X = L²(ℝⁿ)` 的 `t ↦ ū(t)`，得到 `t ↦ ‖ū(t)‖²_{L²}` 的绝对连续性）。
-/

end ch05s09

end LeanProject.PDE
