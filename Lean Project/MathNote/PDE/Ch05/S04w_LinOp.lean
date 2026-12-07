import MathNote.PDE.Ch05.S04v_Asm

/-!
# 第 5 章 §4 扩张线性算子层（`S04w`）

对应 LaTeX：`contents/Chapter-05/section-04.tex`，`theorem:ch05-扩张定理`（L2508–2918）；
`contents/Chapter-05/section-09.tex` 第 356 行（`theorem:ch05-更好空间映射` 的 Step 1）
所需的是**同一个固定算子** `E` 在 `u` 与 `u'` 上的作用，故本节把 §5.4 的扩张写成
一个由显式公式定义的算子（而非逐函数存在性），并给出算子层性质。

阶数记作 `k = m + 1`（`m : ℕ`），与 `S04q`／`S04u`／`S04v` 的反射阶数约定一致。

## 与 `S04q`／`S04v` 的关系

* `S04q` 的 `E₀` 已有显式公式，但只对 `tsupport v ⊆ U` 的光滑紧支撑 `v` 估计，
  且边界片用 `v ∘ Ψ^{-1}`（`v` 在 `U` 外的取值进入估计）；
* `S04v` 的 `extension_exists_norm_gen` 是**逐函数存在性**（`∀ u, ∃ ũ, …`），
  不能充当「固定算子」，正是 `NOTES_ISSUES.md` 第 30 条与 §5.9 Step 1 的障碍。

本节把 `S04v` 内部实际使用的公式**提到定义层**：对任意函数 `u`（不只是
`W^{k,p}` 元素）逐点定义

`E u = ∑_i θ_i · P_i u`，
`P_i u = θ_i · u`（内部片）或
`P_i u = θ_i · reflect(χ_i · (𝟙_U u ∘ Ψ_i^{-1})) ∘ Ψ_i`（边界片，反射阶 `m`），

其中 `𝟙_U u := U.indicator u` 只在 `U` 上取值，故 `E` 只依赖 `u|_U`；
反射系数是固定的 `D.c`（Vandermonde 矩条件 `D.cmatch`）。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 反射公式的加法性与齐次性 | `ext_reflectHalfSpace_add`、`ext_reflectHalfSpace_smul` |
| 扩张所需的固定数据 | `ExtOpData` |
| 边界片的半空间部分 | `ExtOpData.halfFun` |
| 单片公式 | `ExtOpData.piece` |
| **算子 `E` 的显式定义** | `ExtOpData.op` |
| 算子逐片的加法性／齐次性 | `ExtOpData.piece_add`、`piece_smul` |
| **算子线性性** | `extOp_add`、`extOp_smul`、`extOp_sub` |
| 算子只依赖 `u` 在 `U` 上的值 | `extOp_congr` |
| 换元的 `L^p` 估计 | `ext_eLpNorm_comp_restr_le` |
| **`L^2`（`k=0` 尺度）算子有界性（第 30 条）** | `extOp_eLpNorm_le` |
| **`W^{k,p}` 算子有界性** | `extOp_memWkpOn` |
| 弱导数沿反射算子传递（显式射流公式） | `ext_reflectHalfSpace_hasWeakDerivMulti` |
| **固定数据的存在性** | `extOpData_exists` |
| **算子保持 `U` 上的值（`E u = u` 于 `U`）** | `extOp_eqOn` |
| 算子的 `L^p` Lipschitz 性 | `extOp_eLpNorm_sub_le` |

## 下游用法（§5.9 `theorem:ch05-更好空间映射`）

```text
obtain ⟨D, rfl⟩ := extOpData_exists hUo hUb hCk       -- 固定数据
let E := D.op                                          -- 固定算子
-- E 线性：extOp_add / extOp_smul / extOp_sub
-- E 有界（k = 0 尺度）：extOp_eLpNorm_le               → ‖E v‖_{L²} ≤ C‖v‖_{L²(U)}
-- E 在 W^{k,p} 上有界：extOp_memWkpOn                  → ‖E u‖_{W^{k,p}} ≤ C‖u‖_{W^{k,p}(U)}
-- E 保持 U 上的值：extOp_eqOn                          → (E u)|_U = u
```

故同一个 `E` 可以作用在 `u` 与 `u'` 上：`ū = E u`、`ū' = E u'`，这正是
`section-09.tex` 第 356 行所需的形式（`NOTES_ISSUES.md` 第 30 条）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 反射公式的线性性 -/

/-- 反射公式对函数加法线性（逐点）。 -/
theorem ext_reflectHalfSpace_add [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    reflectHalfSpace m c (f + g) x
      = reflectHalfSpace m c f x + reflectHalfSpace m c g x := by
  simp only [reflectHalfSpace]
  by_cases h : 0 ≤ x (lastCoord (n := n))
  · rw [if_pos h, if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h, if_neg h]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- 反射公式对函数数乘线性（逐点）。 -/
theorem ext_reflectHalfSpace_smul [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    (a : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    reflectHalfSpace m c (a • f) x = a * reflectHalfSpace m c f x := by
  simp only [reflectHalfSpace]
  by_cases h : 0 ≤ x (lastCoord (n := n))
  · rw [if_pos h, if_pos h]
    rfl
  · rw [if_neg h, if_neg h]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)

/-! ## 2. 扩张所需的固定数据

`ExtOpData` 只装**公式本身**需要的数据（覆盖、拉平卡、单位分解、截断、反射系数）
及其结构性质；各种定量常数不出现在结构里，它们在估计的证明中由这些数据算出。 -/

/-- **扩张算子的固定数据**（第 5 章 §5.4 `theorem:ch05-扩张定理` 的 Step 1–3）。

阶数为 `m + 1`。

* `Ψ i`：把 `U ∩ V i` 拉平成上半空间的卡；
* `θ i`：从属于覆盖 `{U} ∪ {V i}` 的单位分解；
* `j i`：第 `i` 片是内部片（`none`）还是边界片（`some l`，用卡 `Ψ l`）；
* `χ i`：边界片的截断（在 `Ψ l '' tsupport (θ i)` 附近等于 `1`）；
* `c`：固定反射系数（满足 Vandermonde 矩条件 `∑_j c_j (-1/(j+1))^l = 1`）。 -/
structure ExtOpData (n : ℕ) [NeZero n] (m : ℕ) where
  /-- 区域 -/
  U : Set (EuclideanSpace ℝ (Fin n))
  /-- 区域是开集 -/
  Uopen : IsOpen U
  /-- 边界卡的个数 -/
  L : ℕ
  /-- 拉平卡 -/
  Ψ : Fin L → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  /-- 边界卡的定义域 -/
  V : Fin L → Set (EuclideanSpace ℝ (Fin n))
  hVo : ∀ i, IsOpen (V i)
  Vsub : ∀ i, V i ⊆ (Ψ i).source
  Ψcd : ∀ i, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞) (⇑(Ψ i)) (Ψ i).source
  Ψscd : ∀ i, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞) (⇑(Ψ i).symm) (Ψ i).target
  /-- 拉平性质：`U ∩ V i` 映到上半空间 -/
  flat : ∀ i, (Ψ i) '' (U ∩ V i)
    = {y | y ∈ (Ψ i).target ∧ 0 < y (lastCoord (n := n))}
  /-- 单位分解的片数 -/
  N : ℕ
  /-- 每片用哪张卡（`none` 表示内部片） -/
  j : Fin N → Option (Fin L)
  /-- 单位分解 -/
  θ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ
  θcd : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (θ i)
  θc : ∀ i, HasCompactSupport (θ i)
  θs : ∀ i, tsupport (θ i) ⊆ (match j i with | none => U | some l => V l)
  θsum : ∀ x ∈ closure U, ∑ i : Fin N, θ i x = 1
  /-- 边界片的截断 -/
  χ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ
  χcd : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (χ i)
  χc : ∀ i, HasCompactSupport (χ i)
  χs : ∀ i l, j i = some l → tsupport (χ i) ⊆ (Ψ l).target
  χone : ∀ i l, j i = some l → ∀ x ∈ tsupport (θ i), x ∈ U → χ i ((Ψ l) x) = 1
  /-- 固定反射系数 -/
  c : Fin (m + 1) → ℝ
  /-- Vandermonde 矩条件 -/
  cmatch : ∀ l : ℕ, l ≤ m → ∑ jj : Fin (m + 1), c jj * (-(((jj : ℝ) + 1)⁻¹)) ^ l = 1

namespace ExtOpData

variable [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m)

/-! ## 3. 边界片的半空间部分、单片公式与算子 -/

/-- **边界片的半空间部分**：`y ↦ χ i y · (𝟙_U u)((Ψ l)^{-1} y)`（在 `{0 < y_t}` 外取 `0`）。

它的支撑含于 `tsupport (χ i) ∩ {0 < y_t} ⊆ (Ψ l).target`，且只依赖 `u|_U`。 -/
noncomputable def halfFun (i : Fin D.N) (l : Fin D.L)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y => if 0 < y (lastCoord (n := n)) then
    D.χ i y * D.U.indicator u ((D.Ψ l).symm y) else 0

/-- **单片公式**（对任意函数 `u` 定义）。

* 内部片（`j i = none`）：`θ i · u`；
* 边界片（`j i = some l`）：`θ i · (reflect (halfFun i l u) ∘ Ψ l)`。 -/
noncomputable def piece (i : Fin D.N) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  match D.j i with
  | none => fun x => D.θ i x * u x
  | some l => fun x => D.θ i x * reflectHalfSpace m D.c (D.halfFun i l u) ((D.Ψ l) x)

/-- **扩张算子 `E`**（第 5 章 §5.4 的显式公式，对任意函数定义）：
`E u = ∑_i P_i u`。 -/
noncomputable def op (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => ∑ i : Fin D.N, D.piece i u x

/-! ### 3.1 半空间部分与单片的线性性 -/

theorem halfFun_add (i : Fin D.N) (l : Fin D.L)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    D.halfFun i l (u + v) = D.halfFun i l u + D.halfFun i l v := by
  funext y
  have e1 : D.halfFun i l (u + v) y
      = (if 0 < y (lastCoord (n := n)) then
          D.χ i y * D.U.indicator (u + v) ((D.Ψ l).symm y) else 0) := rfl
  have e2 : D.halfFun i l u y
      = (if 0 < y (lastCoord (n := n)) then
          D.χ i y * D.U.indicator u ((D.Ψ l).symm y) else 0) := rfl
  have e3 : D.halfFun i l v y
      = (if 0 < y (lastCoord (n := n)) then
          D.χ i y * D.U.indicator v ((D.Ψ l).symm y) else 0) := rfl
  rw [Pi.add_apply, e1, e2, e3]
  by_cases hy : 0 < y (lastCoord (n := n))
  · rw [if_pos hy, if_pos hy, if_pos hy]
    by_cases hyU : (D.Ψ l).symm y ∈ D.U
    · rw [Set.indicator_of_mem hyU, Set.indicator_of_mem hyU, Set.indicator_of_mem hyU,
        Pi.add_apply]
      ring
    · rw [Set.indicator_of_notMem hyU, Set.indicator_of_notMem hyU,
        Set.indicator_of_notMem hyU]
      ring
  · rw [if_neg hy, if_neg hy, if_neg hy]
    simp

theorem halfFun_smul (i : Fin D.N) (l : Fin D.L) (a : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    D.halfFun i l (a • u) = a • D.halfFun i l u := by
  funext y
  have e1 : D.halfFun i l (a • u) y
      = (if 0 < y (lastCoord (n := n)) then
          D.χ i y * D.U.indicator (a • u) ((D.Ψ l).symm y) else 0) := rfl
  have e2 : D.halfFun i l u y
      = (if 0 < y (lastCoord (n := n)) then
          D.χ i y * D.U.indicator u ((D.Ψ l).symm y) else 0) := rfl
  rw [Pi.smul_apply, e1, e2]
  by_cases hy : 0 < y (lastCoord (n := n))
  · rw [if_pos hy, if_pos hy]
    by_cases hyU : (D.Ψ l).symm y ∈ D.U
    · rw [Set.indicator_of_mem hyU, Set.indicator_of_mem hyU]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · rw [Set.indicator_of_notMem hyU, Set.indicator_of_notMem hyU]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  · rw [if_neg hy, if_neg hy]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem piece_add_apply (i : Fin D.N) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    D.piece i (u + v) x = D.piece i u x + D.piece i v x := by
  cases hji : D.j i with
  | none =>
      simp only [piece, hji, Pi.add_apply]
      ring
  | some l =>
      have hR : reflectHalfSpace m D.c (D.halfFun i l u + D.halfFun i l v)
          = reflectHalfSpace m D.c (D.halfFun i l u)
            + reflectHalfSpace m D.c (D.halfFun i l v) := by
        funext z
        exact ext_reflectHalfSpace_add z
      simp only [piece, hji]
      rw [D.halfFun_add i l u v, hR, Pi.add_apply]
      ring

theorem piece_add (i : Fin D.N) (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    D.piece i (u + v) = D.piece i u + D.piece i v :=
  funext fun x => D.piece_add_apply i u v x

theorem piece_smul_apply (i : Fin D.N) (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    D.piece i (a • u) x = a * D.piece i u x := by
  cases hji : D.j i with
  | none =>
      simp only [piece, hji, Pi.smul_apply, smul_eq_mul]
      ring
  | some l =>
      have hR : reflectHalfSpace m D.c (D.halfFun i l (a • u))
          = a • reflectHalfSpace m D.c (D.halfFun i l u) := by
        rw [D.halfFun_smul i l a u]
        funext z
        rw [ext_reflectHalfSpace_smul]
        rfl
      simp only [piece, hji]
      rw [hR]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

theorem piece_smul (i : Fin D.N) (a : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    D.piece i (a • u) = a • D.piece i u :=
  funext fun x => D.piece_smul_apply i a u x

theorem piece_sub_apply (i : Fin D.N) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    D.piece i (u - v) x = D.piece i u x - D.piece i v x := by
  cases hji : D.j i with
  | none =>
      simp only [piece, hji, Pi.sub_apply]
      ring
  | some l =>
      have hsub : u - v = u + (-1 : ℝ) • v := by
        funext z
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
        ring
      have hR : reflectHalfSpace m D.c (D.halfFun i l u + (-1 : ℝ) • D.halfFun i l v)
          = reflectHalfSpace m D.c (D.halfFun i l u)
            + (-1 : ℝ) • reflectHalfSpace m D.c (D.halfFun i l v) := by
        funext z
        rw [ext_reflectHalfSpace_add z, ext_reflectHalfSpace_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [piece, hji]
      rw [hsub, D.halfFun_add i l u ((-1 : ℝ) • v), D.halfFun_smul i l (-1) v, hR]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring

theorem piece_sub (i : Fin D.N) (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    D.piece i (u - v) = D.piece i u - D.piece i v :=
  funext fun x => D.piece_sub_apply i u v x

end ExtOpData

/-! ## 4. 算子的线性性 -/

/-- **算子对加法线性**（逐点，对任意函数成立）。 -/
theorem extOp_add [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    D.op (u + v) = D.op u + D.op v := by
  funext x
  simp only [ExtOpData.op, ExtOpData.piece_add_apply, Pi.add_apply, Finset.sum_add_distrib]

/-- **算子对实数数乘线性**（逐点，对任意函数成立）。 -/
theorem extOp_smul [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m) (a : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    D.op (a • u) = a • D.op u := by
  funext x
  simp only [ExtOpData.op, ExtOpData.piece_smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]

/-- **算子对减法线性**（逐点，对任意函数成立）。 -/
theorem extOp_sub [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    D.op (u - v) = D.op u - D.op v := by
  funext x
  simp only [ExtOpData.op, ExtOpData.piece_sub_apply, Pi.sub_apply, Finset.sum_sub_distrib]

/-! ## 5. 换元的 `L^p` 估计（源限制到相对紧开集）

`ext_eLpNorm_comp_le` 要求行列式界在整个 `Φ.symm.source` 上一致。逐片估计里
`Φ = Ψ i` 的 target 可能无界，故先把**源**限制到 `tsupport θ` 的加厚 `V'`
（相对紧、闭包含于 `Φ.source`），于是 target 也落进紧集，行列式界可取。

输出同时给出复合函数的 a.e. 强可测性，供后面的乘积估计使用。 -/

theorem ext_eLpNorm_comp_restr_le [NeZero n]
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦscd : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {V' : Set (EuclideanSpace ℝ (Fin n))} (hV'o : IsOpen V')
    (hV'c : IsCompact (closure V')) (hV'sub : closure V' ⊆ Φ.source)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : EuclideanSpace ℝ (Fin n) → ℝ,
      AEStronglyMeasurable F (volume.restrict Φ.target) →
      AEStronglyMeasurable (fun x => F (Φ x)) (volume.restrict V') ∧
      eLpNorm (fun x => F (Φ x)) p (volume.restrict V')
        ≤ ENNReal.ofReal C * eLpNorm F p (volume.restrict Φ.target) := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hKc : IsCompact (Φ '' closure V') :=
    hV'c.image_of_continuousOn (Φ.continuousOn_toFun.mono hV'sub)
  have hKsub : Φ '' closure V' ⊆ Φ.target := by
    rintro y ⟨x, hx, rfl⟩
    exact Φ.map_source (hV'sub hx)
  obtain ⟨M, hM0, hM⟩ := ext_exists_det_fderiv_bound Φ.open_target hΦscd hKc hKsub
  refine ⟨M ^ (1 / p.toReal), Real.rpow_nonneg hM0 _, fun F hF => ?_⟩
  set Φ' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    Φ.restr V' with hΦ'def
  have hΦ'coe : ⇑Φ' = ⇑Φ := by rw [hΦ'def]; simp [OpenPartialHomeomorph.restr]
  have hΦ'coes : ⇑Φ'.symm = ⇑Φ.symm := by rw [hΦ'def]; simp [OpenPartialHomeomorph.restr]
  have hΦ'src : Φ'.source = V' := by
    rw [hΦ'def, OpenPartialHomeomorph.restr_source' Φ V' hV'o]
    exact Set.inter_eq_self_of_subset_right (fun x hx => hV'sub (subset_closure hx))
  have hΦ'tgt : Φ'.target = Φ.target ∩ Φ.symm ⁻¹' V' := by
    rw [hΦ'def, OpenPartialHomeomorph.restr_toPartialEquiv' Φ V' hV'o,
      PartialEquiv.restr_target]
    rfl
  have hΦ'tgt_sub : Φ'.target ⊆ Φ '' closure V' := by
    intro y hy
    rw [hΦ'tgt] at hy
    exact ⟨Φ.symm y, subset_closure hy.2, Φ.right_inv hy.1⟩
  have hΦ'tgt_sub' : Φ'.target ⊆ Φ.target := by
    rw [hΦ'tgt]
    exact Set.inter_subset_left
  have hΦ'scd : ContDiffOn ℝ 1 (⇑Φ'.symm) Φ'.target := by
    rw [hΦ'coes]
    exact hΦscd.mono hΦ'tgt_sub'
  have hdet := ext_hasFDerivAt_symm_of_contDiffOn Φ' hΦ'scd
  have hqmp := ext_quasiMeasurePreserving_chart Φ' hdet
  have hC : ∀ y ∈ Φ'.symm.source,
      ENNReal.ofReal |(fderiv ℝ (⇑Φ'.symm) y).det| ≤ ENNReal.ofReal M := by
    intro y hy
    rw [hΦ'coes]
    have hy' : y ∈ Φ'.target := by rwa [OpenPartialHomeomorph.symm_source] at hy
    exact ENNReal.ofReal_le_ofReal (hM y (hΦ'tgt_sub hy'))
  have hF' : AEStronglyMeasurable F (volume.restrict Φ'.target) :=
    hF.mono_measure (Measure.restrict_mono hΦ'tgt_sub' le_rfl)
  have hFc : AEStronglyMeasurable (fun x => F (Φ' x)) (volume.restrict Φ'.source) :=
    hF'.comp_quasiMeasurePreserving hqmp
  have hkey : eLpNorm (fun x => F (Φ' x)) p (volume.restrict Φ'.source)
      ≤ ENNReal.ofReal (M ^ (1 / p.toReal)) * eLpNorm F p (volume.restrict Φ'.target) := by
    have h := ext_eLpNorm_comp_le Φ' hqmp hdet hC ENNReal.ofReal_ne_top hp0 hp hF'
    rwa [ENNReal.ofReal_rpow_of_nonneg hM0 (by positivity : (0 : ℝ) ≤ 1 / p.toReal)] at h
  have hL : eLpNorm (fun x => F (Φ x)) p (volume.restrict V')
      = eLpNorm (fun x => F (Φ' x)) p (volume.restrict Φ'.source) := by
    rw [hΦ'src, hΦ'coe]
  have hmeas : AEStronglyMeasurable (fun x => F (Φ x)) (volume.restrict V') := by
    rw [← hΦ'src, ← hΦ'coe]
    exact hFc
  refine ⟨hmeas, ?_⟩
  rw [hL]
  exact hkey.trans
    (mul_le_mul' le_rfl (eLpNorm_mono_measure F (Measure.restrict_mono hΦ'tgt_sub' le_rfl)))

/-- **反射的 `L^p` 估计**（`reflectHalfSpace` 形式，直接引用 `S04_Extension` 的射流估计）。 -/
theorem ext_eLpNorm_reflectHalfSpace_le [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : MemLp w p (volume.restrict {y : EuclideanSpace ℝ (Fin n)
      | 0 ≤ y (lastCoord (n := n))})) :
    eLpNorm (reflectHalfSpace m c w) p volume
      ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |c j| * ((j : ℝ) + 1) ^ (1 / p.toReal))
          * eLpNorm w p (volume.restrict {y : EuclideanSpace ℝ (Fin n)
            | 0 ≤ y (lastCoord (n := n))}) := by
  have h := ext_eLpNorm_reflFamily_le (m := m) (c := c) (g := fun _ => w)
    (is := ([] : MultiIndex n)) hp1 (by simpa using hw)
  rwa [ext_extReflFamily_nil m c (g := fun _ => w) (u := w) rfl] at h

/-! ## 6. 算子各片的 `L^p` 估计（`k = 0` 尺度，第 30 条）

这一节**只用点值公式与换元**，不用任何弱导数；反射阶数 `m` 只进入常数
`1 + ∑_j |c_j|(j+1)^{1/p}`。这正是 `NOTES_ISSUES.md` 第 30 条要求的
「扩张定理未覆盖的 `k = 0` 情形」。 -/

/-- **内部片的 `L^p` 估计**。 -/
theorem extOp_piece_eLpNorm_le_none [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m)
    (i : Fin D.N) (hji : D.j i = none) {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLp u p (volume.restrict D.U) →
      eLpNorm (D.piece i u) p volume
        ≤ ENNReal.ofReal C * eLpNorm u p (volume.restrict D.U) := by
  classical
  obtain ⟨M, hM0, hM⟩ := ext_exists_abs_bound_of_continuous (D.θcd i).continuous (D.θc i)
  refine ⟨M, hM0, fun u hu => ?_⟩
  have hpiece : D.piece i u = fun x => D.θ i x * u x := by
    funext x
    simp only [ExtOpData.piece, hji]
  have hsupp : Function.support (fun x => D.θ i x * u x) ⊆ D.U := by
    intro x hx
    have hx' : D.θ i x * u x ≠ 0 := hx
    have hxθ : x ∈ Function.support (D.θ i) := by
      intro h0
      exact hx' (by rw [h0, zero_mul])
    have hsub : tsupport (D.θ i) ⊆ D.U := by simpa [hji] using D.θs i
    exact hsub (subset_tsupport (D.θ i) hxθ)
  have hvol : eLpNorm (fun x => D.θ i x * u x) p volume
      = eLpNorm (fun x => D.θ i x * u x) p (volume.restrict D.U) := by
    conv_lhs => rw [← Measure.restrict_univ (μ := volume)]
    exact (ext_eLpNorm_restrict_eq_of_support_subset MeasurableSet.univ
      D.Uopen.measurableSet p hsupp).trans (by simp only [Set.univ_inter])
  rw [hpiece, hvol]
  exact ext_eLpNorm_mul_le_of_bound hM0 hu.aestronglyMeasurable
    ((D.θcd i).continuous.aestronglyMeasurable) (Filter.Eventually.of_forall hM)

set_option maxHeartbeats 2000000 in
/-- **边界片的 `L^p` 估计**（反射项把法向体积放大 `(j+1)` 倍）。 -/
theorem extOp_piece_eLpNorm_le_some [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m)
    (i : Fin D.N) (l : Fin D.L) (hji : D.j i = some l) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLp u p (volume.restrict D.U) →
      eLpNorm (D.piece i u) p volume
        ≤ ENNReal.ofReal C * eLpNorm u p (volume.restrict D.U) := by
  classical
  obtain ⟨Mθ, hMθ0, hMθ⟩ := ext_exists_abs_bound_of_continuous (D.θcd i).continuous (D.θc i)
  obtain ⟨Mχ, hMχ0, hMχ⟩ := ext_exists_abs_bound_of_continuous (D.χcd i).continuous (D.χc i)
  have h1cd : ContDiffOn ℝ 1 (⇑(D.Ψ l)) (D.Ψ l).source :=
    (D.Ψcd l).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  have h1scd : ContDiffOn ℝ 1 (⇑(D.Ψ l).symm) (D.Ψ l).target :=
    (D.Ψscd l).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
  -- 两张卡上的换元常数
  have hθsrc : tsupport (D.θ i) ⊆ (D.Ψ l).source := by
    have hsub : tsupport (D.θ i) ⊆ D.V l := by simpa [hji] using D.θs i
    exact hsub.trans (D.Vsub l)
  obtain ⟨ε₁, hε₁0, hε₁⟩ :=
    (D.θc i).isCompact.exists_cthickening_subset_open (D.Ψ l).open_source hθsrc
  obtain ⟨ε₂, hε₂0, hε₂⟩ :=
    (D.χc i).isCompact.exists_cthickening_subset_open (D.Ψ l).open_target (D.χs i l hji)
  set W₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε₁ (tsupport (D.θ i)) with hW₁
  set W₂ : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε₂ (tsupport (D.χ i)) with hW₂
  have hW₁o : IsOpen W₁ := Metric.isOpen_thickening
  have hW₁c : IsCompact (closure W₁) :=
    (D.θc i).isCompact.cthickening (r := ε₁) |>.of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening ε₁ _)
  have hW₁sub : closure W₁ ⊆ (D.Ψ l).source :=
    (Metric.closure_thickening_subset_cthickening ε₁ _).trans hε₁
  have hW₂o : IsOpen W₂ := Metric.isOpen_thickening
  have hW₂c : IsCompact (closure W₂) :=
    (D.χc i).isCompact.cthickening (r := ε₂) |>.of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening ε₂ _)
  have hW₂sub : closure W₂ ⊆ (D.Ψ l).target :=
    (Metric.closure_thickening_subset_cthickening ε₂ _).trans hε₂
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    ext_eLpNorm_comp_restr_le (Φ := D.Ψ l) h1scd hW₁o hW₁c hW₁sub hp1 hp
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    ext_eLpNorm_comp_restr_le (Φ := (D.Ψ l).symm) h1cd
      hW₂o hW₂c hW₂sub hp1 hp
  refine ⟨Mθ * (C₁ * ((1 + ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal))
      * (Mχ * C₂))), ?_, fun u hu => ?_⟩
  · have h1 : (0 : ℝ) ≤ 1 + ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal) := by
      have hnn : (0 : ℝ) ≤ ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal) :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))
      linarith
    exact mul_nonneg hMθ0 (mul_nonneg hC₁0 (mul_nonneg h1 (mul_nonneg hMχ0 hC₂0)))
  · -- ═══ w 侧：‖w‖ ≤ Mχ·C₂·‖u‖ ═══
    have hsuppInd : Function.support (D.U.indicator u) ⊆ D.U := by
      intro x hx
      by_contra hxU
      exact hx (Set.indicator_of_notMem hxU u)
    have hindU : eLpNorm (D.U.indicator u) p (volume.restrict (D.Ψ l).source)
        ≤ eLpNorm u p (volume.restrict D.U) := by
      calc eLpNorm (D.U.indicator u) p (volume.restrict (D.Ψ l).source)
          = eLpNorm (D.U.indicator u) p
              (volume.restrict ((D.Ψ l).source ∩ D.U)) :=
            ext_eLpNorm_restrict_eq_of_support_subset (D.Ψ l).open_source.measurableSet
              D.Uopen.measurableSet p hsuppInd
        _ ≤ eLpNorm (D.U.indicator u) p (volume.restrict D.U) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_right le_rfl)
        _ = eLpNorm (D.U.indicator u) p volume := by
            conv_rhs => rw [← Measure.restrict_univ (μ := volume)]
            exact ((ext_eLpNorm_restrict_eq_of_support_subset MeasurableSet.univ
              D.Uopen.measurableSet p hsuppInd).trans (by simp only [Set.univ_inter])).symm
        _ = eLpNorm u p (volume.restrict D.U) :=
            eLpNorm_indicator_eq_eLpNorm_restrict D.Uopen.measurableSet.nullMeasurableSet
    have hIndVol : MemLp (D.U.indicator u) p volume :=
      (memLp_indicator_iff_restrict D.Uopen.measurableSet.nullMeasurableSet).mpr hu
    have hIndMeas : AEStronglyMeasurable (D.U.indicator u)
        (volume.restrict (D.Ψ l).source) :=
      hIndVol.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    obtain ⟨hCompMeas, hCompBound⟩ := hC₂ (D.U.indicator u) hIndMeas
    have hCompBound' : eLpNorm (fun y => D.U.indicator u ((D.Ψ l).symm y)) p
        (volume.restrict W₂)
        ≤ ENNReal.ofReal C₂ * eLpNorm u p (volume.restrict D.U) := by
      have hsrc : (D.Ψ l).symm.target = (D.Ψ l).source := (D.Ψ l).symm_target
      rw [hsrc] at hCompBound
      exact hCompBound.trans (mul_le_mul' le_rfl hindU)
    -- 点值界 `|halfFun| ≤ |χ·(ind u ∘ Ψ^{-1})|`
    have hwMeas : AEStronglyMeasurable (D.halfFun i l u) (volume.restrict W₂) := by
      have hchi : AEStronglyMeasurable (D.χ i) (volume.restrict W₂) :=
        (D.χcd i).continuous.aestronglyMeasurable
      have hHmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))} := by
        measurability
      have hind : AEStronglyMeasurable (fun y => (if 0 < y (lastCoord (n := n)) then (1 : ℝ) else 0))
          (volume.restrict W₂) := by
        have h1 : (fun y : EuclideanSpace ℝ (Fin n) =>
            (if 0 < y (lastCoord (n := n)) then (1 : ℝ) else 0))
            = {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))}.indicator
                (fun _ => (1 : ℝ)) := by
          funext y
          by_cases hy : 0 < y (lastCoord (n := n))
          · rw [if_pos hy, Set.indicator_of_mem hy]
          · rw [if_neg hy, Set.indicator_of_notMem (by simpa using hy)]
        rw [h1]
        exact AEStronglyMeasurable.indicator aestronglyMeasurable_const hHmeas
      refine (hind.mul (hchi.mul hCompMeas)).congr ?_
      filter_upwards with y
      simp only [ExtOpData.halfFun, Pi.mul_apply]
      by_cases hy : 0 < y (lastCoord (n := n))
      · rw [if_pos hy, if_pos hy, one_mul]
      · rw [if_neg hy, if_neg hy, zero_mul]
    have hwLe : eLpNorm (D.halfFun i l u) p (volume.restrict W₂)
        ≤ eLpNorm (fun y => D.χ i y * D.U.indicator u ((D.Ψ l).symm y)) p
            (volume.restrict W₂) := by
      refine eLpNorm_mono hwMeas (fun y => ?_)
      simp only [ExtOpData.halfFun, Real.norm_eq_abs]
      by_cases hy : 0 < y (lastCoord (n := n))
      · rw [if_pos hy]
      · rw [if_neg hy, abs_zero]
        exact abs_nonneg _
    have hmul : eLpNorm (fun y => D.χ i y * D.U.indicator u ((D.Ψ l).symm y)) p
        (volume.restrict W₂)
        ≤ ENNReal.ofReal Mχ * eLpNorm (fun y => D.U.indicator u ((D.Ψ l).symm y)) p
            (volume.restrict W₂) :=
      ext_eLpNorm_mul_le_of_bound hMχ0 hCompMeas
        (D.χcd i).continuous.aestronglyMeasurable (Filter.Eventually.of_forall hMχ)
    have hwBound : eLpNorm (D.halfFun i l u) p (volume.restrict W₂)
        ≤ ENNReal.ofReal (Mχ * C₂) * eLpNorm u p (volume.restrict D.U) := by
      refine (hwLe.trans hmul).trans ?_
      calc ENNReal.ofReal Mχ * eLpNorm (fun y => D.U.indicator u ((D.Ψ l).symm y)) p
              (volume.restrict W₂)
          ≤ ENNReal.ofReal Mχ * (ENNReal.ofReal C₂ * eLpNorm u p (volume.restrict D.U)) :=
            mul_le_mul' le_rfl hCompBound'
        _ = ENNReal.ofReal (Mχ * C₂) * eLpNorm u p (volume.restrict D.U) := by
            rw [ENNReal.ofReal_mul hMχ0]
            ring
    -- w ∈ L^p
    have hsuppW₂ : Function.support (D.halfFun i l u) ⊆ W₂ := by
      intro y hy
      simp only [ExtOpData.halfFun, Function.mem_support, ne_eq] at hy
      by_cases hyh : 0 < y (lastCoord (n := n))
      · rw [if_pos hyh] at hy
        have hychi : y ∈ Function.support (D.χ i) := by
          intro h0
          rw [h0, zero_mul] at hy
          exact hy rfl
        exact Metric.self_subset_thickening hε₂0 _ (subset_tsupport (D.χ i) hychi)
      · rw [if_neg hyh] at hy
        exact absurd rfl hy
    have hMemLpW₂ : MemLp (D.halfFun i l u) p (volume.restrict W₂) :=
      lt_of_le_of_lt hwBound
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top)
    have hMemLpVol : MemLp (D.halfFun i l u) p volume := by
      have hind : W₂.indicator (D.halfFun i l u) = D.halfFun i l u := by
        funext y
        by_cases hy : y ∈ W₂
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy]
          by_contra h
          exact hy (hsuppW₂ (Function.mem_support.mpr (Ne.symm h)))
      rw [← hind]
      exact (memLp_indicator_iff_restrict hW₂o.measurableSet.nullMeasurableSet).mpr hMemLpW₂
    have hMemLpH : MemLp (D.halfFun i l u) p
        (volume.restrict {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y (lastCoord (n := n))}) :=
      hMemLpVol.mono_measure Measure.restrict_le_self
    have hsuppH : Function.support (D.halfFun i l u) ⊆
        {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y (lastCoord (n := n))} := by
      intro y hy
      simp only [ExtOpData.halfFun, Function.mem_support, ne_eq] at hy
      by_cases hyh : 0 < y (lastCoord (n := n))
      · rw [if_pos hyh] at hy
        exact le_of_lt hyh
      · rw [if_neg hyh] at hy
        exact absurd rfl hy
    have hmeasH : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y (lastCoord (n := n))} := by
      measurability
    have hMemEq : eLpNorm (D.halfFun i l u) p
        (volume.restrict {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y (lastCoord (n := n))})
        = eLpNorm (D.halfFun i l u) p (volume.restrict W₂) := by
      rw [ext_eLpNorm_restrict_eq_of_support_subset hmeasH hW₂o.measurableSet p hsuppW₂,
        ext_eLpNorm_restrict_eq_of_support_subset hW₂o.measurableSet hmeasH p hsuppH,
        Set.inter_comm]
    have hwBound' : eLpNorm (D.halfFun i l u) p
        (volume.restrict {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y (lastCoord (n := n))})
        ≤ ENNReal.ofReal (Mχ * C₂) * eLpNorm u p (volume.restrict D.U) := by
      rw [hMemEq]
      exact hwBound
    -- 反射
    set R : EuclideanSpace ℝ (Fin n) → ℝ :=
      reflectHalfSpace m D.c (D.halfFun i l u) with hR
    have hRMemLp : MemLp R p volume := by
      have h := ext_memLp_reflFamily (m := m) (c := D.c) (g := fun _ => D.halfFun i l u)
        (is := ([] : MultiIndex n)) hMemLpH
      rw [ext_extReflFamily_nil m D.c (g := fun _ => D.halfFun i l u)
        (u := D.halfFun i l u) rfl] at h
      exact h
    have hRBound : eLpNorm R p volume
        ≤ ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal))
          * eLpNorm (D.halfFun i l u) p
              (volume.restrict {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y (lastCoord (n := n))}) :=
      ext_eLpNorm_reflectHalfSpace_le (m := m) (c := D.c) hp1 hMemLpH
    -- 推前
    obtain ⟨hPushMeas, hPushBound⟩ := hC₁ R
      (hRMemLp.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    have hsupp1 : Function.support (fun x => D.θ i x * R ((D.Ψ l) x)) ⊆ W₁ := by
      intro x hx
      have hx' : D.θ i x * R ((D.Ψ l) x) ≠ 0 := hx
      have hxθ : x ∈ Function.support (D.θ i) := by
        intro h0
        exact hx' (by rw [h0, zero_mul])
      exact Metric.self_subset_thickening hε₁0 _ (subset_tsupport (D.θ i) hxθ)
    have hpieceEq : D.piece i u = fun x => D.θ i x * R ((D.Ψ l) x) := by
      funext x
      simp only [ExtOpData.piece, hji, hR]
    have hvol1 : eLpNorm (fun x => D.θ i x * R ((D.Ψ l) x)) p volume
        = eLpNorm (fun x => D.θ i x * R ((D.Ψ l) x)) p (volume.restrict W₁) := by
      conv_lhs => rw [← Measure.restrict_univ (μ := volume)]
      exact (ext_eLpNorm_restrict_eq_of_support_subset MeasurableSet.univ
        hW₁o.measurableSet p hsupp1).trans (by simp only [Set.univ_inter])
    -- 常数打包
    have hCrefl0 : (0 : ℝ) ≤ 1 + ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal) := by
      have hnn : (0 : ℝ) ≤ ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal) :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))
      linarith
    have hCtot0 : (0 : ℝ) ≤ Mθ * (C₁ *
        ((1 + ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal)) * (Mχ * C₂))) :=
      mul_nonneg hMθ0 (mul_nonneg hC₁0 (mul_nonneg hCrefl0 (mul_nonneg hMχ0 hC₂0)))
    have hconst : ENNReal.ofReal (Mθ * (C₁ *
          ((1 + ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal)) * (Mχ * C₂))))
        = ENNReal.ofReal Mθ * (ENNReal.ofReal C₁ *
            (ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal))
              * ENNReal.ofReal (Mχ * C₂))) := by
      rw [ENNReal.ofReal_mul hMθ0, ENNReal.ofReal_mul hC₁0, ENNReal.ofReal_mul hCrefl0,
        ENNReal.ofReal_mul hMχ0]
    calc eLpNorm (D.piece i u) p volume
        = eLpNorm (fun x => D.θ i x * R ((D.Ψ l) x)) p volume := by rw [hpieceEq]
      _ = eLpNorm (fun x => D.θ i x * R ((D.Ψ l) x)) p (volume.restrict W₁) := hvol1
      _ ≤ ENNReal.ofReal Mθ * eLpNorm (fun x => R ((D.Ψ l) x)) p (volume.restrict W₁) :=
          ext_eLpNorm_mul_le_of_bound hMθ0 hPushMeas
            (D.θcd i).continuous.aestronglyMeasurable (Filter.Eventually.of_forall hMθ)
      _ ≤ ENNReal.ofReal Mθ * (ENNReal.ofReal C₁ *
            eLpNorm R p (volume.restrict (D.Ψ l).target)) :=
          mul_le_mul' le_rfl hPushBound
      _ ≤ ENNReal.ofReal Mθ * (ENNReal.ofReal C₁ * eLpNorm R p volume) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self))
      _ ≤ ENNReal.ofReal Mθ * (ENNReal.ofReal C₁ *
            (ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal))
              * eLpNorm (D.halfFun i l u) p (volume.restrict {y : EuclideanSpace ℝ (Fin n)
                | 0 ≤ y (lastCoord (n := n))}))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hRBound)
      _ ≤ ENNReal.ofReal Mθ * (ENNReal.ofReal C₁ *
            (ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal))
              * (ENNReal.ofReal (Mχ * C₂) * eLpNorm u p (volume.restrict D.U)))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hwBound'))
      _ = ENNReal.ofReal (Mθ * (C₁ * ((1 + ∑ j : Fin (m + 1), |D.c j| *
              ((j : ℝ) + 1) ^ (1 / p.toReal)) * (Mχ * C₂))))
            * eLpNorm u p (volume.restrict D.U) := by
          rw [hconst]
          ring

/-- **扩张算子的 `L^p`（`k = 0` 尺度）有界性** —— `NOTES_ISSUES.md` 第 30 条、
`section-09.tex` 第 356 行所需的 `E : L^p(U) → L^p(ℝⁿ)` 有界线性算子。

结论只用到**点值公式**：反射把法向体积放大 `(j+1)` 倍（常数
`1 + ∑_j |c_j|(j+1)^{1/p}`），截断与换元都是 `L^p` 有界的，单位分解是有限和。
故与阶数 `m` 无关、也不需要 `u` 有弱导数。 -/
theorem extOp_eLpNorm_le [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLp u p (volume.restrict D.U) →
      eLpNorm (D.op u) p volume
        ≤ ENNReal.ofReal C * eLpNorm u p (volume.restrict D.U) := by
  classical
  have hpiece : ∀ i : Fin D.N, ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      MemLp u p (volume.restrict D.U) →
      eLpNorm (D.piece i u) p volume
        ≤ ENNReal.ofReal C * eLpNorm u p (volume.restrict D.U) := by
    intro i
    cases hji : D.j i with
    | none => exact extOp_piece_eLpNorm_le_none D i hji hp1
    | some l => exact extOp_piece_eLpNorm_le_some D i l hji hp1 hp
  choose C hC0 hC using hpiece
  refine ⟨∑ i : Fin D.N, C i, Finset.sum_nonneg (fun i _ => hC0 i), fun u hu => ?_⟩
  calc eLpNorm (D.op u) p volume
      = eLpNorm (fun x => ∑ i : Fin D.N, D.piece i u x) p volume := rfl
    _ ≤ ∑ i : Fin D.N, eLpNorm (D.piece i u) p volume := by
        have hfun : (∑ i : Fin D.N, fun x => D.piece i u x)
            = fun x => ∑ i : Fin D.N, D.piece i u x := by
          funext x
          rw [Finset.sum_apply]
        have h := eLpNorm_sum_le (p := p) (μ := volume)
          (f := fun i x => D.piece i u x) (s := Finset.univ) hp1
        rw [hfun] at h
        simpa using h
    _ ≤ ∑ i : Fin D.N, ENNReal.ofReal (C i) * eLpNorm u p (volume.restrict D.U) :=
        Finset.sum_le_sum (fun i _ => hC i u hu)
    _ = ENNReal.ofReal (∑ i : Fin D.N, C i) * eLpNorm u p (volume.restrict D.U) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hC0 i), Finset.sum_mul]

/-! ## 7. 算子只依赖 `u` 在 `U` 上的值

公式里的边界片用 `𝟙_U u`，内部片乘了支撑含于 `U` 的 `θ i`，故 `E u` 的逐点值
只由 `u|_U` 决定。这条使 `E` 可以作用在 `L^p(U)` 的 a.e. 等价类上
（§5.9 的 `u'` 只在 a.e. 意义下有定义）。 -/

theorem extOp_congr [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (h : ∀ x ∈ D.U, u x = v x) :
    D.op u = D.op v := by
  classical
  have hind : D.U.indicator u = D.U.indicator v := by
    funext x
    by_cases hx : x ∈ D.U
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h x hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hhalf : ∀ (i : Fin D.N) (l : Fin D.L), D.halfFun i l u = D.halfFun i l v := by
    intro i l
    funext y
    simp only [ExtOpData.halfFun, hind]
  have hpiece : ∀ i : Fin D.N, D.piece i u = D.piece i v := by
    intro i
    cases hji : D.j i with
    | none =>
        funext x
        simp only [ExtOpData.piece, hji]
        by_cases hx : x ∈ D.U
        · rw [h x hx]
        · have hsub : tsupport (D.θ i) ⊆ D.U := by simpa [hji] using D.θs i
          have h0 : D.θ i x = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hc => hx (hsub hc))
          rw [h0, zero_mul, zero_mul]
    | some l =>
        funext x
        simp only [ExtOpData.piece, hji, hhalf i l]
  funext x
  simp only [ExtOpData.op]
  exact Finset.sum_congr rfl (fun i _ => by rw [hpiece i])

/-! ## 8. 弱导数沿反射算子传递（显式射流公式）

反射算子是**逐点**公式，但它与弱导数交换：`D^α(reflect w)` 仍是同一个反射族
`extReflFamily m c G α`，其中 `G` 是 `w` 在开半空间 `{0 < x_t}` 上的 `W^{k,p}` 射流。
这就是 §5.9 里 `ū' = E(u')` 在 §5.4 的射流层面的对应物。 -/

/-- **反射算子与弱导数交换**：`w` 在开半空间上有相容射流 `g` 时，
`reflectHalfSpace m c (g [])` 的 `α` 阶弱导数就是 `extReflFamily m c g α`。 -/
theorem ext_reflectHalfSpace_hasWeakDerivMulti [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {m : ℕ} {c : Fin (m + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hgLI : ∀ is : MultiIndex n, is.length ≤ m + 1 → LocallyIntegrable (g is) volume)
    (hgLp : ∀ is : MultiIndex n, is.length ≤ m + 1 →
      MemLp (g is) p (volume.restrict {x : EuclideanSpace ℝ (Fin n)
        | 0 < x (lastCoord (n := n))}))
    (hstep : ∀ (is : MultiIndex n) (i : Fin n), (i :: is).length ≤ m + 1 →
      extHasWeakDerivOn (g is) (g (i :: is))
        {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} i)
    {is : MultiIndex n} (his : is.length ≤ m + 1) :
    HasWeakDerivMulti (reflectHalfSpace m c (g [])) is (extReflFamily m c g is) := by
  classical
  set G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := extReflFamily m c g with hGdef
  have hG0 : G [] = reflectHalfSpace m c (g []) := ext_extReflFamily_nil m c rfl
  have hstepG : ∀ (is : MultiIndex n) (i : Fin n), is.length ≤ m →
      HasWeakDeriv (G is) (G (i :: is)) i := by
    intro is i hlen
    exact ext_hasWeakDeriv_reflFamily_loc (m := m) (c := c) hp1 hmatch hlen
      (hgLI is (by omega)) (hgLI (i :: is) (by simp only [List.length_cons]; omega))
      (hgLp is (by omega))
      (hgLp (i :: is) (by simp only [List.length_cons]; omega))
      (hstep is i (by simp only [List.length_cons]; omega))
  induction is with
  | nil =>
      rw [hGdef, ext_extReflFamily_nil m c (g := g) (u := g []) rfl]
      exact hasWeakDerivMulti_nil (reflectHalfSpace m c (g []))
  | cons i is ih =>
      have hlen : is.length ≤ m := by simp only [List.length_cons] at his; omega
      have hlen' : is.length ≤ m + 1 := by omega
      exact ⟨G is, ih hlen', hstepG is i hlen⟩

/-! ## 9. 算子的 `W^{k,p}` 有界性

这一节把 `S04v` 边界片证明中实际使用的公式**固定下来**（截断 `χ i` 与反射系数 `c`
都来自 `ExtOpData`），逐步复现 `\textbf{Step 2}`–`\textbf{Step 3}` 的估计链：

```
‖θ·(R∘Ψ)‖  ≤ Cpf ‖R‖  ≤ Cpf·Cf ‖w‖_{W^{k,p}(H⁰)}
           ≤ Cpf·Cf·Ctr ‖χ·(u∘Θ)‖  ≤ Cpf·Cf·Ctr·Ccomp·Cdet^{1/p} ‖u‖_{W^{k,p}(U)}
```

差别只在最后一步：输出的函数是**定义层**的 `D.piece i u`，而不是逐 `u` 取出的存在量。 -/

set_option maxHeartbeats 4000000 in
theorem extOp_piece_memWkp_le [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {m : ℕ} (D : ExtOpData (n := n) m) (i : Fin D.N)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc p (m + 1) D.U u),
      ∃ h : MemWkpOn p (m + 1) Set.univ (D.piece i u),
        wkpENorm p (m + 1) Set.univ (D.piece i u) h
          ≤ ENNReal.ofReal C * wkpENormLoc p (m + 1) D.U u hu := by
  classical
  cases hji : D.j i with
  | none =>
      -- ── 内部片：`θ·u`，直接用 `S04i` 的内部片估计 ──
      have hθU : tsupport (D.θ i) ⊆ D.U := by simpa [hji] using D.θs i
      obtain ⟨C, hC0, hC⟩ :=
        ext_exists_interior_piece_k (n := n) (p := p) hp1 (k := m + 1) D.Uopen
          (D.θcd i) (D.θc i) hθU
      refine ⟨C, hC0, fun u hu => ?_⟩
      have hpiece : D.piece i u = fun x => D.θ i x * u x := by
        funext x
        simp only [ExtOpData.piece, hji]
      obtain ⟨h, hle⟩ := hC u hu
      rw [hpiece]
      exact ⟨h, hle⟩
  | some l =>
      -- ── 边界片：复现 `S04v` §3 的估计链 ──
      -- 第 1 步：目标侧的截断
      have hχcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (D.χ i) := D.χcd i
      have hχc : HasCompactSupport (D.χ i) := D.χc i
      have hχs : tsupport (D.χ i) ⊆ (D.Ψ l).target := D.χs i l hji
      have hθs : tsupport (D.θ i) ⊆ D.V l := by simpa [hji] using D.θs i
      have hSk : tsupport (D.θ i) ⊆ (D.Ψ l).source := hθs.trans (D.Vsub l)
      -- 第 2 步：加厚 U₀、半空间 B 与受限卡 Θ = Ψ.symm|_B
      obtain ⟨ε, hε0, hε⟩ := hχc.isCompact.exists_cthickening_subset_open
        (D.Ψ l).open_target hχs
      set H0 : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < y (lastCoord (n := n))} with hH0def
      have hH0open : IsOpen H0 := isOpen_lt continuous_const (by fun_prop)
      set U0 : Set (EuclideanSpace ℝ (Fin n)) := Metric.thickening ε (tsupport (D.χ i)) with hU0def
      set B : Set (EuclideanSpace ℝ (Fin n)) := U0 ∩ H0 with hBdef
      have hU0open : IsOpen U0 := Metric.isOpen_thickening
      have hBopen : IsOpen B := hU0open.inter hH0open
      have hBU0 : B ⊆ U0 := Set.inter_subset_left
      have hBH0 : B ⊆ H0 := Set.inter_subset_right
      have hχU0 : tsupport (D.χ i) ⊆ U0 := Metric.self_subset_thickening hε0 _
      have hU0tgt : U0 ⊆ (D.Ψ l).target :=
        (Metric.thickening_subset_cthickening ε _).trans hε
      have hBtgt : B ⊆ (D.Ψ l).target := hBU0.trans hU0tgt
      set Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
        (D.Ψ l).symm.restrOpen B hBopen with hΘdef
      have hΘsrc : Θ.source = B := by
        rw [hΘdef, OpenPartialHomeomorph.restrOpen_source]
        exact Set.inter_eq_self_of_subset_right hBtgt
      have hΘtgt : Θ.target = (D.Ψ l).source ∩ (D.Ψ l) ⁻¹' B := by
        rw [hΘdef, OpenPartialHomeomorph.restrOpen_toPartialEquiv,
          PartialEquiv.restr_target]
        simp
      have hΘcoe : ⇑Θ = ⇑(D.Ψ l).symm := rfl
      have hΘcoes : ⇑Θ.symm = ⇑(D.Ψ l) := rfl
      have hΩH : Θ.source ⊆ H0 := by
        rw [hΘsrc]
        exact hBH0
      have hΘcd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞) (⇑Θ) Θ.source := by
        rw [hΘsrc, hΘcoe]
        exact (D.Ψscd l).mono (fun y hy => hU0tgt (hBU0 hy))
      have h1cd : ContDiffOn ℝ 1 (⇑(D.Ψ l)) (D.Ψ l).source :=
        (D.Ψcd l).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
      have hΘsymmcd : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target := by
        rw [hΘcoes]
        exact h1cd.mono (fun y hy => hy.1)
      have hΘtgtU : Θ.target ⊆ D.U := by
        intro y hy
        rw [hΘtgt] at hy
        obtain ⟨hysrc, hyB⟩ := hy
        have hymem : (D.Ψ l) y ∈ (D.Ψ l) '' (D.U ∩ D.V l) := by
          rw [D.flat l]
          exact ⟨hBtgt hyB, hBH0 hyB⟩
        obtain ⟨x, hxUV, hxy⟩ := hymem
        have h1 : (D.Ψ l).symm ((D.Ψ l) y) = y := (D.Ψ l).left_inv hysrc
        have h2 : (D.Ψ l).symm ((D.Ψ l) x) = x := (D.Ψ l).left_inv (D.Vsub l hxUV.2)
        rw [← h1, ← hxy, h2]
        exact hxUV.1
      -- 第 3 步：行列式界与卡的 k 阶导数界
      set Kc : Set (EuclideanSpace ℝ (Fin n)) :=
        (D.Ψ l).symm '' Metric.cthickening ε (tsupport (D.χ i)) with hKcdef
      have hKcpt : IsCompact Kc :=
        (hχc.isCompact.cthickening (r := ε)).image_of_continuousOn
          ((D.Ψscd l).continuousOn.mono hε)
      have hKsrc : Kc ⊆ (D.Ψ l).source := by
        rintro y ⟨z, hz, rfl⟩
        exact (D.Ψ l).map_target (hε hz)
      obtain ⟨Cdet, hCdet0, hCdet⟩ :=
        ext_exists_det_fderiv_bound (Ψ := ⇑(D.Ψ l)) (D.Ψ l).open_source h1cd hKcpt hKsrc
      have hCbd : ∀ y ∈ Θ.symm.source,
          ENNReal.ofReal |(fderiv ℝ (⇑Θ.symm) y).det| ≤ ENNReal.ofReal Cdet := by
        intro y hy
        have hy' : y ∈ Θ.target := by rwa [OpenPartialHomeomorph.symm_source] at hy
        rw [hΘtgt] at hy'
        obtain ⟨hysrc, hyB⟩ := hy'
        have hyK : y ∈ Kc := by
          refine ⟨(D.Ψ l) y, ?_, ?_⟩
          · exact Metric.thickening_subset_cthickening ε _ (hBU0 hyB)
          · exact (D.Ψ l).left_inv hysrc
        rw [hΘcoes]
        exact ENNReal.ofReal_le_ofReal (hCdet y hyK)
      have hBtgt' : closure B ⊆ (D.Ψ l).target :=
        (closure_mono hBU0).trans ((Metric.closure_thickening_subset_cthickening ε _).trans hε)
      have hBcpt : IsCompact (closure B) :=
        (hχc.isCompact.cthickening (r := ε)).of_isClosed_subset isClosed_closure
          ((closure_mono hBU0).trans (Metric.closure_thickening_subset_cthickening ε _))
      have hex : ∀ (γ : MultiIndex n), γ.length ≤ m + 1 → ∀ l' : Fin n, ∃ Mb : ℝ, 0 ≤ Mb ∧
          ∀ x ∈ closure B, |iterDeriv (fun y => ((D.Ψ l).symm : EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n)) y l') γ x| ≤ Mb := by
        intro γ hγ l'
        have hcd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞)
            (fun y => (D.Ψ l).symm y l') (D.Ψ l).target := by
          rw [ext_phi_component_eq l']
          exact (ContinuousLinearMap.contDiff _).comp_contDiffOn (D.Ψscd l)
        have hcont : ContDiffOn ℝ ((0 : ℕ) : ℕ∞)
            (fun x => iterDeriv (fun y => (D.Ψ l).symm y l') γ x) (D.Ψ l).target :=
          ext_contDiffOn_iterDeriv_fin (D.Ψ l).open_target hcd γ 0 (by simpa using hγ)
        have hcont' : ContinuousOn (fun x => iterDeriv (fun y => (D.Ψ l).symm y l') γ x)
            (D.Ψ l).target := by
          simpa using hcont.continuousOn
        obtain ⟨Mb, hMb⟩ := hBcpt.exists_bound_of_continuousOn (hcont'.mono hBtgt')
        exact ⟨max Mb 0, le_max_right _ _, fun x hx => (hMb x hx).trans (le_max_left _ _)⟩
      set Mf : MultiIndex n → Fin n → ℝ := fun γ l' =>
        if h : γ.length ≤ m + 1 then Classical.choose (hex γ h l') else 0 with hMfdef
      have hMfnonneg : ∀ (γ : MultiIndex n) (hγ : γ.length ≤ m + 1) (l' : Fin n),
          0 ≤ Mf γ l' := by
        intro γ hγ l'
        simp only [hMfdef]
        rw [dite_eq_left hγ]
        exact (Classical.choose_spec (hex γ hγ l')).1
      set M : ℝ := ∑ γ ∈ listsUpTo (n := n) (m + 1), ∑ l' : Fin n, Mf γ l' with hMdef
      have hM0 : 0 ≤ M :=
        Finset.sum_nonneg (fun γ hγ =>
          Finset.sum_nonneg (fun l' _ => hMfnonneg γ (mem_listsUpTo.mp hγ) l'))
      have hMb : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ m + 1 →
          ∀ (l' : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
            |iterDeriv (fun y => Θ y l') γ x| ≤ M := by
        intro γ _ hγk l' x hx
        have hx' : x ∈ closure B := subset_closure (by rwa [hΘsrc] at hx)
        have hfun : (fun y => Θ y l') = (fun y => (D.Ψ l).symm y l') := by rw [hΘcoe]
        have h1 : |iterDeriv (fun y => Θ y l') γ x| ≤ Classical.choose (hex γ hγk l') := by
          rw [hfun]
          exact (Classical.choose_spec (hex γ hγk l')).2 x hx'
        have h2 : Classical.choose (hex γ hγk l') ≤ Mf γ l' := by
          simp only [hMfdef]
          rw [dite_eq_left hγk]
        have h3 : Mf γ l' ≤ ∑ l'' : Fin n, Mf γ l'' :=
          Finset.single_le_sum (f := fun l'' : Fin n => Mf γ l'')
            (fun l'' _ => hMfnonneg γ hγk l'') (Finset.mem_univ l')
        have h4 : (∑ l'' : Fin n, Mf γ l'') ≤ M :=
          Finset.single_le_sum
            (f := fun γ' : MultiIndex n => ∑ l'' : Fin n, Mf γ' l'')
            (fun γ' hmem => Finset.sum_nonneg (fun l'' _ => hMfnonneg γ' (mem_listsUpTo.mp hmem) l''))
            (mem_listsUpTo.mpr hγk)
        exact h1.trans (h2.trans (h3.trans h4))
      -- 第 4 步：截断常数与固定反射系数
      have hdχ : ∀ γ : MultiIndex n, ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv (D.χ i) γ) :=
        fun γ => contDiff_iterDeriv hχcd γ
      have hdχc : ∀ γ : MultiIndex n, HasCompactSupport (iterDeriv (D.χ i) γ) :=
        fun γ => hasCompactSupport_iterDeriv hχc γ
      choose Mder hMder0 hMder using fun γ : MultiIndex n =>
        ext_exists_abs_bound_of_continuous (hdχ γ).continuous (hdχc γ)
      set Ctr : ℝ := ∑ α ∈ listsUpTo (n := n) (m + 1), ∑ σ : Mask α, Mder (subIdx α σ)
        with hCtrdef
      have hCtr0 : 0 ≤ Ctr :=
        Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun σ _ => hMder0 _))
      have hComp0 : 0 ≤ extCompConstK n (m + 1) M := by
        rw [extCompConstK]
        exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j))
      have hD0 : 0 ≤ Cdet ^ (1 / p.toReal) := Real.rpow_nonneg hCdet0 _
      set Cf : ℝ := 1 + ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal)
        with hCfdef
      have hCf0 : 0 ≤ Cf := by
        rw [hCfdef]
        have hnn : (0 : ℝ) ≤ ∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal) :=
          Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))
        linarith
      obtain ⟨Cpf, hCpf0, hCpf⟩ :=
        ext_exists_comp_truncation_le_k (n := n) (p := p) hp1 hp
          (k := m + 1) (Nat.succ_le_succ (Nat.zero_le m))
          (D.Ψ l) (D.Vsub l |> fun h => D.hVo l) (D.Vsub l) (D.Ψcd l) (D.Ψscd l)
          (D.θcd i) (D.θc i) hθs
      -- 第 5 步：逐 `u` 的估计
      refine ⟨Cpf * (Cf * (Ctr * (extCompConstK n (m + 1) M * Cdet ^ (1 / p.toReal)))),
        ?_, fun u hu => ?_⟩
      · exact mul_nonneg hCpf0 (mul_nonneg hCf0 (mul_nonneg hCtr0 (mul_nonneg hComp0 hD0)))
      · -- 复合估计（拉回）
        obtain ⟨hcomp, hcomple⟩ :=
          ext_exists_comp_loc_le_k (k := m + 1) Θ hΘcd hΘsymmcd hCbd ENNReal.ofReal_ne_top
            hp1 hp D.Uopen hUb hC1 hu hΘtgtU hM0 hMb
        -- 截断（显式常数 `Ctr`）
        let Jt : ExtWkpJet p (m + 1) Θ.source (fun x => D.χ i x * u (Θ x)) :=
          extTruncJetKcf hp1 (extWkpJetOf hcomp) hχcd hχc
        have htrunc : extMemWkpOnLoc p (m + 1) Θ.source (fun x => D.χ i x * u (Θ x)) :=
          Jt.extMemWkpOnLoc
        have htrle : wkpENormLoc p (m + 1) Θ.source (fun x => D.χ i x * u (Θ x)) htrunc
            ≤ ENNReal.ofReal Ctr * wkpENormLoc p (m + 1) Θ.source (fun x => u (Θ x)) hcomp := by
          have h1 : wkpENormLoc p (m + 1) Θ.source (fun x => D.χ i x * u (Θ x)) htrunc
              = wkpENormLocJet p (m + 1) Θ.source Jt :=
            wkpENormLoc_eq_jet Θ.open_source hp1 htrunc Jt
          have h2 : wkpENormLoc p (m + 1) Θ.source (fun x => u (Θ x)) hcomp
              = wkpENormLocJet p (m + 1) Θ.source (extWkpJetOf hcomp) :=
            wkpENormLoc_eq_jet Θ.open_source hp1 hcomp (extWkpJetOf hcomp)
          obtain ⟨-, -, hle⟩ :=
            ext_exists_truncation_jet_le_kcf (p := p) hp1 Θ.open_source (extWkpJetOf hcomp)
              hχcd hχc hMder0 hMder
          rw [h1, h2]
          exact hle
        -- 把 `w = halfFun` 作为 `Θ.source = B` 上的局部载体
        set w : EuclideanSpace ℝ (Fin n) → ℝ := D.halfFun i l u with hwdef
        have hPsymmU : ∀ y ∈ B, (D.Ψ l).symm y ∈ D.U := by
          intro y hy
          have hyU0 : y ∈ Metric.thickening ε (tsupport (D.χ i)) := hy.1
          have hyH : y ∈ H0 := hy.2
          have hytgt : y ∈ (D.Ψ l).target := hU0tgt hyU0
          have hymem : y ∈ (D.Ψ l) '' (D.U ∩ D.V l) := by
            rw [D.flat l]
            exact ⟨hytgt, hyH⟩
          obtain ⟨x, hxUV, hxy⟩ := hymem
          rw [← hxy, (D.Ψ l).left_inv (D.Vsub l hxUV.2)]
          exact hxUV.1
        have hae : (fun x => D.χ i x * u (Θ x)) =ᵐ[volume.restrict Θ.source] w := by
          filter_upwards [ae_restrict_mem Θ.open_source.measurableSet] with y hy
          have hyB : y ∈ B := by rwa [hΘsrc] at hy
          have hyH : y ∈ H0 := hBH0 hyB
          have hyH' : 0 < y (lastCoord (n := n)) := by
            rw [hH0def] at hyH
            exact hyH
          show D.χ i y * u (Θ y) = w y
          rw [hwdef]
          simp only [ExtOpData.halfFun]
          rw [if_pos hyH', Set.indicator_of_mem (hPsymmU y hyB)]
          rfl
        have hwB : extMemWkpOnLoc p (m + 1) Θ.source w :=
          extMemWkpOnLoc_congr Θ.open_source hp1 hae htrunc
        have hwsupH : Function.support w ⊆ H0 := by
          intro y hy
          rw [hwdef] at hy
          simp only [ExtOpData.halfFun, Function.mem_support, ne_eq] at hy
          by_cases hyh : 0 < y (lastCoord (n := n))
          · exact hyh
          · rw [if_neg hyh] at hy
            exact absurd rfl hy
        have hwsupχ : Function.support w ⊆ Function.support (D.χ i) := by
          intro y hy
          rw [hwdef] at hy
          simp only [ExtOpData.halfFun, Function.mem_support, ne_eq] at hy
          by_cases hyh : 0 < y (lastCoord (n := n))
          · rw [if_pos hyh] at hy
            intro h0
            rw [h0, zero_mul] at hy
            exact hy rfl
          · rw [if_neg hyh] at hy
            exact absurd rfl hy
        have hwtsup : tsupport w ⊆ tsupport (D.χ i) := closure_mono hwsupχ
        have hwc : HasCompactSupport w :=
          hχc.isCompact.of_isClosed_subset (isClosed_tsupport w) hwtsup
        have hwsub : tsupport w ∩ H0 ⊆ Θ.source := by
          intro y hy
          rw [hΘsrc]
          exact ⟨hχU0 (hwtsup hy.1), hy.2⟩
        obtain ⟨G, hGsup, hGle⟩ :=
          extMemWkpOnLoc.exists_halfSpace_jet (H := H0) (Ω := Θ.source) hp1 hH0open
            Θ.open_source hΩH hwB hwc hwsupH hwsub
        have hGLI : ∀ (is : MultiIndex n), is.length ≤ m + 1 → LocallyIntegrable (G.jet is) volume := by
          intro is his
          have hsuppH : Function.support (G.jet is) ⊆ H0 := (hGsup is).trans hΩH
          have hind : H0.indicator (G.jet is) = G.jet is := by
            funext x
            by_cases hx : x ∈ H0
            · rw [Set.indicator_of_mem hx]
            · rw [Set.indicator_of_notMem hx]
              by_contra h
              exact hx (hsuppH (Function.mem_support.mpr (Ne.symm h)))
          have hvol : MemLp (G.jet is) p volume := by
            rw [← hind]
            exact (memLp_indicator_iff_restrict hH0open.measurableSet.nullMeasurableSet).mpr
              (G.memLp is his)
          exact hvol.locallyIntegrable hp1
        -- 反射（固定系数）
        obtain ⟨hR, hEq, hRle⟩ :=
          ext_reflect_halfspaceOn_loc_k_fixed (p := p) (m := m) (c := D.c) hp1
            (D.cmatch) (g := G.jet) hGLI
            (fun is his => G.memLp is his) (fun is i' his => G.step is i' his)
        -- 推回：反射后的函数写成 `reflect (G.jet [])`，最后再用 `G.nil` 换回 `halfFun`
        obtain ⟨hP, hPle⟩ := hCpf (reflectHalfSpace m D.c (G.jet [])) hR
        have hpiecEq : D.piece i u
            = fun x => D.θ i x * reflectHalfSpace m D.c (G.jet []) ((D.Ψ l) x) := by
          funext x
          simp only [ExtOpData.piece, hji, G.nil, hwdef]
        rw [hpiecEq]
        refine ⟨hP, ?_⟩
        · 
          -- 范数链条
          have hsum : (∑ is ∈ (listsUpTo (n := n) (m + 1)).attach,
                eLpNorm (G.jet is.1) p (volume.restrict H0))
              = wkpENormLoc p (m + 1) H0 w G.extMemWkpOnLoc := by
            rw [wkpENormLoc_eq_jet hH0open hp1 G.extMemWkpOnLoc G, wkpENormLocJet]
            exact Finset.sum_attach (s := listsUpTo (n := n) (m + 1))
              (f := fun is => eLpNorm (G.jet is) p (volume.restrict H0))
          have hweq : wkpENormLoc p (m + 1) Θ.source w hwB
              = wkpENormLoc p (m + 1) Θ.source (fun x => D.χ i x * u (Θ x)) htrunc :=
            ext_wkpENormLoc_congr_ae (Ω := Θ.source)
              (u := fun x => D.χ i x * u (Θ x)) (v := w) Θ.open_source hp1 hae htrunc hwB
          have hRbound : wkpENorm p (m + 1) Set.univ (reflectHalfSpace m D.c (G.jet [])) hR
              ≤ ENNReal.ofReal Cf * wkpENormLoc p (m + 1) Θ.source w hwB := by
            have hsplit : wkpENorm p (m + 1) Set.univ (reflectHalfSpace m D.c (G.jet [])) hR
                ≤ ENNReal.ofReal Cf * (∑ is ∈ (listsUpTo (n := n) (m + 1)).attach,
                    eLpNorm (G.jet is.1) p (volume.restrict H0)) := by
              have h := hRle
              rw [show (∑ j : Fin (m + 1), |D.c j| * ((j : ℝ) + 1) ^ (1 / p.toReal)) = Cf - 1
                from by rw [hCfdef]; ring] at h
              rw [show (1 : ℝ) + (Cf - 1) = Cf from by ring] at h
              exact h
            calc wkpENorm p (m + 1) Set.univ (reflectHalfSpace m D.c (G.jet [])) hR
                ≤ ENNReal.ofReal Cf * (∑ is ∈ (listsUpTo (n := n) (m + 1)).attach,
                    eLpNorm (G.jet is.1) p (volume.restrict H0)) := hsplit
              _ = ENNReal.ofReal Cf * wkpENormLoc p (m + 1) H0 w G.extMemWkpOnLoc := by
                  rw [hsum]
              _ ≤ ENNReal.ofReal Cf * wkpENormLoc p (m + 1) Θ.source w hwB :=
                  mul_le_mul' le_rfl hGle
          have hpow : ENNReal.ofReal (Cdet ^ (1 / p.toReal))
              = ENNReal.ofReal Cdet ^ (1 / p.toReal) :=
            (ENNReal.ofReal_rpow_of_nonneg (x := Cdet) (p := 1 / p.toReal) hCdet0
              (by positivity : (0 : ℝ) ≤ 1 / p.toReal)).symm
          have hD : 0 ≤ extCompConstK n (m + 1) M * Cdet ^ (1 / p.toReal) :=
            mul_nonneg hComp0 hD0
          calc wkpENorm p (m + 1) Set.univ
                  (fun x => D.θ i x * reflectHalfSpace m D.c (G.jet []) ((D.Ψ l) x)) hP
              ≤ ENNReal.ofReal Cpf * wkpENorm p (m + 1) Set.univ
                  (reflectHalfSpace m D.c (G.jet [])) hR := hPle
            _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf *
                  wkpENormLoc p (m + 1) Θ.source w hwB) :=
                mul_le_mul' le_rfl hRbound
            _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf *
                  (ENNReal.ofReal Ctr * wkpENormLoc p (m + 1) Θ.source
                    (fun x => u (Θ x)) hcomp)) := by
                rw [hweq]
                exact mul_le_mul' le_rfl (mul_le_mul' le_rfl htrle)
            _ ≤ ENNReal.ofReal Cpf * (ENNReal.ofReal Cf *
                  (ENNReal.ofReal Ctr * (ENNReal.ofReal (extCompConstK n (m + 1) M) *
                    (ENNReal.ofReal Cdet ^ (1 / p.toReal) *
                      wkpENormLoc p (m + 1) D.U u hu)))) :=
                mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hcomple))
            _ = ENNReal.ofReal (Cpf * (Cf * (Ctr * (extCompConstK n (m + 1) M *
                    Cdet ^ (1 / p.toReal))))) * wkpENormLoc p (m + 1) D.U u hu := by
                rw [← hpow]
                rw [← mul_assoc (ENNReal.ofReal (extCompConstK n (m + 1) M))
                  (ENNReal.ofReal (Cdet ^ (1 / p.toReal))) (wkpENormLoc p (m + 1) D.U u hu)]
                rw [← ENNReal.ofReal_mul hComp0]
                rw [ext_ofReal_mul_four hCpf0 hCf0 hCtr0 hD]

set_option maxHeartbeats 4000000 in
/-- **扩张算子的 `W^{k,p}` 有界性**（`theorem:ch05-扩张定理` (iii) 的算子层形式）：
存在只依赖固定数据的常数 `C > 0`，使每个 `u ∈ W^{k,p}(U)` 的**固定公式** `E u`
属于 `W^{k,p}(ℝⁿ)` 且 `‖E u‖ ≤ C‖u‖`。

与 `extension_exists_norm_gen` 的差别：后者对每个 `u` **另取**一个延拓 `ũ`；
这里延拓函数是定义层的 `D.op u`，故下游可以写 `ū' = E(u')`。 -/
theorem extOp_memWkpOn [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {m : ℕ} (D : ExtOpData (n := n) m)
    (hUb : Bornology.IsBounded D.U) (hC1 : traceIsC1Boundary D.U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc p (m + 1) D.U u),
      ∃ h : MemWkpOn p (m + 1) Set.univ (D.op u),
        wkpENorm p (m + 1) Set.univ (D.op u) h
          ≤ ENNReal.ofReal C * wkpENormLoc p (m + 1) D.U u hu := by
  classical
  have hpiece : ∀ i : Fin D.N, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : extMemWkpOnLoc p (m + 1) D.U u),
        ∃ h : MemWkpOn p (m + 1) Set.univ (D.piece i u),
          wkpENorm p (m + 1) Set.univ (D.piece i u) h
            ≤ ENNReal.ofReal C * wkpENormLoc p (m + 1) D.U u hu :=
    fun i => extOp_piece_memWkp_le (p := p) hp1 hp D i hUb hC1
  choose C hC0 hC using hpiece
  refine ⟨(∑ i : Fin D.N, C i) + 1, by
    have h1 : (0 : ℝ) ≤ ∑ i : Fin D.N, C i := Finset.sum_nonneg (fun i _ => hC0 i)
    linarith, fun u hu => ?_⟩
  choose hP hPle using fun i => hC i u hu
  have hsumMem : MemWkpOn p (m + 1) Set.univ (fun x => ∑ i : Fin D.N, D.piece i u x) :=
    ext_memWkpOn_sum Finset.univ (fun i => D.piece i u) (fun i _ => hP i)
  refine ⟨hsumMem, ?_⟩
  refine (ext_wkpENorm_finset_sum_le_k (n := n) hp1 Finset.univ (g := hP) hsumMem).trans ?_
  have h2 : (∑ i : Fin D.N, wkpENorm p (m + 1) Set.univ (D.piece i u) (hP i))
      ≤ ∑ i : Fin D.N, ENNReal.ofReal (C i) * wkpENormLoc p (m + 1) D.U u hu :=
    Finset.sum_le_sum (fun i _ => hPle i)
  refine h2.trans ?_
  rw [← Finset.sum_mul]
  have hsumC : ENNReal.ofReal (∑ i : Fin D.N, C i)
      = ∑ i : Fin D.N, ENNReal.ofReal (C i) :=
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hC0 i)
  rw [← hsumC]
  refine mul_le_mul' ?_ le_rfl
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (0 : ℝ) ≤ ∑ i : Fin D.N, C i := Finset.sum_nonneg (fun i _ => hC0 i)
  linarith


/-! ## 10. 固定数据的存在性

把 `S04q`／`S04v` 证明开头的构造（拉平覆盖 → 单位分解 → 逐片截断 → 固定反射系数）
打包成 `ExtOpData`，使算子 `E` 由 `U`、阶数 `m` 唯一确定地给出。 -/

theorem extOpData_exists [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {m : ℕ} (hCk : IsCkBoundary U (m + 1)) :
    ∃ D : ExtOpData (n := n) m, D.U = U := by
  classical
  -- ═══ Step 1：`C^{m+1}` 边界的拉直覆盖 ═══
  obtain ⟨L, Ψ, V, hVo, hcov, hVsub, hΨcd, hΨscd, hflat⟩ :=
    ext_exists_boundaryFlatteningCover_data_k (n := n) hUo hUb hCk
  -- ═══ Step 3 前置：`closure U` 的有限光滑单位分解 ═══
  have hKcpt : IsCompact (closure U) := hUb.isCompact_closure
  have hcov' : closure U ⊆ ⋃ o : Option (Fin L),
      (match o with | none => U | some i => V i) := by
    intro x hx
    have hx' : x ∈ U ∪ frontier U := by
      have h1 : x ∈ interior U ∪ frontier U := by
        rw [← closure_eq_interior_union_frontier]
        exact hx
      rwa [hUo.interior_eq] at h1
    rcases hx' with hxU | hxF
    · exact Set.mem_iUnion.2 ⟨none, hxU⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hxF)
      exact Set.mem_iUnion.2 ⟨some i, hi⟩
  have hWopen : ∀ o : Option (Fin L), IsOpen (match o with | none => U | some i => V i) := by
    intro o
    cases o with
    | none => simpa using hUo
    | some i => simpa using hVo i
  obtain ⟨N, j, θ, hθcd, hθc, hθs, hθsum⟩ :=
    ext_exists_partitionOfUnity_compact (W := fun o : Option (Fin L) =>
      match o with | none => U | some i => V i) hWopen hKcpt hcov'
  -- ═══ 逐片截断 `χ_i`（边界片：在 `Ψ_l '' tsupport θ_i` 的邻域上等于 1） ═══
  have hchi : ∀ i : Fin N, ∃ χ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧ HasCompactSupport χ ∧
      ∀ l : Fin L, j i = some l → tsupport χ ⊆ (Ψ l).target ∧
        ∀ x ∈ tsupport (θ i), x ∈ U → χ ((Ψ l) x) = 1 := by
    intro i
    cases hji : j i with
    | none =>
        refine ⟨0, contDiff_const, HasCompactSupport.zero, fun l hl => ?_⟩
        exact absurd hl (by simp)
    | some l =>
        have hSl : tsupport (θ i) ⊆ (Ψ l).source := by
          have h := hθs i
          rw [hji] at h
          exact h.trans (hVsub l)
        have hKc : IsCompact ((Ψ l) '' tsupport (θ i)) :=
          (hθc i).image_of_continuousOn ((hΨcd l).continuousOn.mono hSl)
        have hKsub : (Ψ l) '' tsupport (θ i) ⊆ (Ψ l).target := by
          rintro y ⟨x, hx, rfl⟩
          exact (Ψ l).map_source (hSl hx)
        obtain ⟨Wχ, hWχo, hKWχ, -, χ, hχcd, hχc, hχs, -, -, hχone⟩ :=
          exists_smoothPartitionOfUnity_compact (U := (Ψ l).target) (Ψ l).open_target hKc hKsub
        refine ⟨χ, hχcd, hχc, fun l' hl' => ?_⟩
        have hll : l' = l := (Option.some.inj hl').symm
        subst hll
        exact ⟨hχs, fun x hx _ => hχone _ (hKWχ ⟨x, hx, rfl⟩)⟩
  choose χ hχcd hχc hχspec using hchi
  -- ═══ 固定反射系数 ═══
  obtain ⟨c, hc⟩ := ext_exists_reflectCoeff_neg m
  exact ⟨⟨U, hUo, L, Ψ, V, hVo, hVsub, hΨcd, hΨscd, hflat, N, j, θ, hθcd, hθc, hθs,
    hθsum, χ, hχcd, hχc, fun i l hl => (hχspec i l hl).1,
    fun i l hl x hx hxU => (hχspec i l hl).2 x hx hxU, c, hc⟩, rfl⟩

/-! ## 11. 算子保持 `U` 上的值（`E u = u` 于 `U`） -/

theorem extOp_eqOn [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set.EqOn (D.op u) u D.U := by
  classical
  intro x hxU
  have hxcl : x ∈ closure D.U := subset_closure hxU
  have hsum : ∑ i : Fin D.N, D.θ i x = 1 := D.θsum x hxcl
  simp only [ExtOpData.op]
  calc ∑ i : Fin D.N, D.piece i u x
      = ∑ i : Fin D.N, D.θ i x * u x := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        cases hji : D.j i with
        | none => simp only [ExtOpData.piece, hji]
        | some l =>
            have hθs' : tsupport (D.θ i) ⊆ D.V l := by simpa [hji] using D.θs i
            by_cases hxθ : x ∈ tsupport (D.θ i)
            · have hxV : x ∈ D.V l := hθs' hxθ
              have hxsrc : x ∈ (D.Ψ l).source := D.Vsub l hxV
              have hxH : 0 < (D.Ψ l) x (lastCoord (n := n)) := by
                have hmem : (D.Ψ l) x ∈ (D.Ψ l) '' (D.U ∩ D.V l) :=
                  ⟨x, ⟨hxU, hxV⟩, rfl⟩
                rw [D.flat l] at hmem
                exact hmem.2
              have hχ1 : D.χ i ((D.Ψ l) x) = 1 := D.χone i l hji x hxθ hxU
              have hsymm : (D.Ψ l).symm ((D.Ψ l) x) = x := (D.Ψ l).left_inv hxsrc
              have hhalf : D.halfFun i l u ((D.Ψ l) x) = u x := by
                simp only [ExtOpData.halfFun, if_pos hxH, hχ1, one_mul]
                rw [hsymm, Set.indicator_of_mem hxU]
              have hrefl : reflectHalfSpace m D.c (D.halfFun i l u) ((D.Ψ l) x)
                  = D.halfFun i l u ((D.Ψ l) x) := by
                simp only [reflectHalfSpace, if_pos (le_of_lt hxH)]
              simp only [ExtOpData.piece, hji]
              rw [hrefl, hhalf]
            · have h0 : D.θ i x = 0 := image_eq_zero_of_notMem_tsupport hxθ
              simp only [ExtOpData.piece, hji]
              rw [h0, zero_mul, zero_mul]
    _ = (∑ i : Fin D.N, D.θ i x) * u x := (Finset.sum_mul ..).symm
    _ = 1 * u x := by rw [hsum]
    _ = u x := one_mul _

/-! ## 12. 算子的 `L^p` Lipschitz 性与差商的连续性

这两条是 §5.9 `ū' = E(u')` 的直接形式：`E` 在 `L^p` 上是 Lipschitz 的，
故与 `t` 方向差商的极限交换。 -/

theorem extOp_eLpNorm_sub_le [NeZero n] {m : ℕ} (D : ExtOpData (n := n) m)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : EuclideanSpace ℝ (Fin n) → ℝ),
      MemLp u p (volume.restrict D.U) → MemLp v p (volume.restrict D.U) →
      eLpNorm (D.op u - D.op v) p volume
        ≤ ENNReal.ofReal C * eLpNorm (u - v) p (volume.restrict D.U) := by
  obtain ⟨C, hC0, hC⟩ := extOp_eLpNorm_le (p := p) D hp1 hp
  refine ⟨C, hC0, fun u v hu hv => ?_⟩
  have hsub : D.op (u - v) = D.op u - D.op v := extOp_sub D u v
  rw [← hsub]
  exact hC (u - v) (hu.sub hv)


end LeanProject.PDE
