import Mathlib
import MathNote.PDE.WeakDeriv.Sobolev
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.DifferenceQuotient.DifferenceQuotient
import MathNote.PDE.Holder.Holder
import MathNote.PDE.Tools.ScalarChain

/-!
# 扩张定理与 `W^{k,∞}` 的刻画（§4 下半）

对应 LaTeX：`Chapter-05/section-04.tex` 第 2 小节
（`subsection:ch05-扩张定理`，行 1391 起）。

* `IsC1Boundary U`：边界 `∂U` 是 `C^1` 的（局部拉平）
* `IsCkBoundary U k`：边界 `∂U` 是 `C^k` 的
* `patchFunction` / `memWkpOn_patch`：片状函数的弱导数（`lemma:ch05-片状Wkp`）
* `reflectHalfSpace`：半空间上的高阶反射（`lemma:ch05-高阶反射`）
* `exists_boundaryFlatteningCover`：边界拉直覆盖（`lemma:ch05-边界拉直覆盖`）
* `extension_exists`：**扩张定理**（`theorem:ch05-扩张定理`）
* `W1infty_iff_lipschitz_norm`：`W^{1,∞}` 的刻画与范数等价
* `Wkinfty_iff_ck_lipschitz`：`W^{k,∞}` 的 `C^{k-1,1}` 刻画

## 声明清单与状态（本轮）

| 声明 | 状态 |
|---|---|
| `IsCkBoundary` / `IsC1Boundary` / `IsCkBoundary.mono` / `BoundedC1Domain` | 定义与已证 |
| `patchFunction` / `memWkpOn_patch` | 已证（可证方向） |
| `exists_boundaryFlatteningCover` | **已证**：`frontier U` 紧闭有界故紧，抽有限子覆盖 |
| `ext_contDiffOn_comp` / `ext_contDiff_mul_of_contDiffOn` / `ext_fderiv_mul_comp` | **已证**：`C¹` 复合、截断复合的 `C¹` 性与截断复合的偏导数公式 |
| `ext_integral_comp_of_contDiffOn` | **已证**：`v` 为 `C¹` 时的局部链式法则恒等式（`k = 1`） |
| `ext_hasWeakDeriv_mul_of_local` | **已证**：截断升级（局部恒等式 ⟹ `θ·w` 的全空间弱导数） |
| `ext_hasWeakDeriv_mul_comp_of_contDiffOn` | **已证**：`v` 为 `C¹` 时 `θ·(v∘Φ)` 的全局弱导数 |
| `ext_memWkpOn_comp_of_contDiff` | **已证**：整体 `C¹` 数据下 `v∘Φ ∈ W^{1,p}(Ω)` 的 `MemWkpOn` 形式（`k = 1`） |
| `W1infty_iff_lipschitz_norm` | **已证（⟸ 方向）**；`↔` 的 `⟹` 为假（见其文档） |
| `exists_reflectCoeff` | **已证**：Vandermonde 方程组 `∑_j c_j (j+1)^{-l} = (-1)^l` 可解 |
| `hasWeakDeriv_piecewise` | **已证**：分片 `C¹` + 界面连续 ⟹ 弱导数 = 分片经典导数（跳跃项抵消，`m = 0`） |
| `memWkpOn_of_hasWeakDeriv` | **已证**：候选导数族的逐方向弱导数 ⟹ `W^{k,p}`（多重指标归纳组装） |
| `exists_reflectHalfSpace_memWkp` | **已证**：`ext_hasWeakDeriv_reflFamily`（(a) 半空间分部积分 + (b) 两次剪切换元的拼接）+ `ext_memLp_reflFamily` + `memWkpOn_of_hasWeakDeriv` |
| `ext_exists_boundaryFlatteningCover_data` | **已证**（组装第 1 步）：带拉平数据的有限覆盖（`V i ⊆ (Ψ i).source`、`Ψ i` 与 `Ψ i.symm` 的 `C¹` 性、`Ψ i '' (U ∩ V i) = target ∩ {0 < y_t}`） |
| `ext_memWkpOn_sum` / `ext_memWkpOn_mul_of_global` | **已证**（组装第 5 步工具）：`W^{k,p}(Ω)` 对有限和封闭；全空间 `W^{1,p}` 乘 `C_c^∞` 截断仍是全空间 `W^{1,p}` |
| `ext_memWkpOn_truncation` | **已证**（组装第 4 步）：`tsupport θ ⊆ U` 时 `θ·u ∈ W^{1,p}(ℝⁿ)`（零延拓），含 `ext_eLpNorm_eq_restrict_of_tsupport_subset` / `ext_memLp_...` / `ext_integrable_...` / `ext_memLp_mul_of_abs_le` / `ext_tsupport_add_subset` |
| `ext_memWkpOn_comp_of_memWkp` | **已证（组装第 (i) 块）**：`C¹` 微分同胚下的局部不变性 `u ∈ W^{1,p}(Ω) ⟹ θ·(u∘Φ) ∈ W^{1,p}(ℝⁿ)`（`tsupport θ ⊆ Φ.source ∩ Φ⁻¹'Ω`）；经 `Φ.restr` 把卡的 target 缩进 `Ω`，复用 `ext_hasWeakDeriv_mul_comp_of_memWkp`，`Lᵖ` 部分用换元估计 `ext_eLpNorm_comp_le` |
| `ext_exists_partitionOfUnity_compact` | **已证（组装第 (iii) 块）**：从属于有限开覆盖的光滑单位分解（`Fin N` 指标、`tsupport (θ k) ⊆ W (j k)`、`∑ θ k = 1` 于紧集上） |
| `extension_exists` | `sorry`（`k ≥ 2` 与 `p = ⊤` 仍缺）。`k = 1`、`p ≠ ⊤` 的三块中**(i) 微分同胚不变性**（`ext_memWkpOn_comp_of_memWkp`）与 **(iii) 单位分解**（`ext_exists_partitionOfUnity_compact`）**已证**；**(ii) 局部反射**未完成，阻塞是**形式问题**：`MemWkpOn` 用全空间弱导数，无法表达「拉平后的半空间片」，需先引入「开集上的局部弱导数」层（详见其文档末尾「第三轮」） |
| `memWkpOn_of_null_diff` | **已证**：`W^{k,p}` 沿零测差集搬到更大的集合 |
| `ext_extension_exists_zero` | **已证**：`k = 0`、任意可测 `U` 的全局扩张存在（零延拓） |
| `ext_extension_exists_halfSpace` / `ext_extension_exists_halfSpace_open` | **已证**：半空间 / 开半空间上任意 `k ≥ 1`、任意 `p` 的全局扩张存在（不带范数估计） |
| `ext_exists_reflectCoeff_neg` / `extShear` / `ext_iterDeriv_comp_extShear` | **已证**：反射尺度下的 Vandermonde 条件、剪切映射及其迭代导数链式法则 |
| `ext_hasWeakDeriv_candidate` / `ext_memLp_candidate` | **已证**：候选导数族的逐方向弱导数与 `L^p` 归属 |
| `ext_exists_reflectHalfSpace_memWkp_of_contDiff` | **已证**：`u` 光滑紧支撑时的半空间高阶反射 |
| `Wkinfty_iff_ck_lipschitz` | **已证（⟸ 方向）**；`↔` 的 `⟹` 为假（ACL/Rademacher，见其文档） |
| `hasWeakDerivMulti_exists_congr_ae` / `memWkpOn_congr_ae` | **已证**：全空间 a.e. 相等保持 `MemWkpOn` |
| `ext_hasWeakDeriv_unique_ae` | **已证**：一阶弱导数相差零测集唯一 |
| `ext_lintegral_comp_pow_le` / `ext_lintegral_comp_mul_le` | **已证**：无需被积函数可测的换元 `Lᵖ` 估计（Jacobi 行列式的界有限即可） |
| `ext_lintegral_abs_ne_top_of_eLpNorm` / `ext_integrable_comp_mul` | **已证**：`x ↦ F(Φx)Ψ(x)` 的可积性（需 `QuasiMeasurePreserving`） |
| `ext_quasiMeasurePreserving_chart` | **已证（块 A）**：坐标卡的推前测度绝对连续（可微同胚把零测集拉回零测集），只用换元公式，**不需**行列式有界或 `Φ.target` 有限测度 |
| `ext_tendsto_const_mul_zero` / `ext_eLpNorm_comp_le` / `ext_clm_apply_eq_sum` / `ext_tendsto_integral_comp_sub` | **已证（块 B 的取极限工具）**：`K·x_m → 0`、换元的 `eLpNorm` 形式、坐标展开 `f w = ∑ k, f (single k 1) * w k`、`∫ ((F_m−F)∘Φ)Ψ → 0` |
| `ext_integral_comp_of_memWkp` | **已证（步骤 5）**：一般 `v ∈ W^{1,p}(W)` 的局部弱导数恒等式 `∫ (v∘Φ)·∂ᵢφ = -∫ (∑_k g_k(Φ·)·∂ᵢΦ_k)·φ` |
| `ext_hasWeakDeriv_mul_comp_of_memWkp` | **已证（步骤 6）**：一般 `v ∈ W^{1,p}` 的截断链式法则（`θ·(v∘Φ)` 的全空间弱导数） |
| `ext_tendsto_integral_comp` / `ext_exists_abs_bound_of_continuous` / `ext_continuousOn_fderiv_coord` / `ext_continuous_of_continuousOn_of_tsupport_subset` / `ext_tsupport_mul_subset_right` / `ext_hasCompactSupport_mul_right` | **已证**：块 B 的辅助工具（实值极限、连续性与紧支撑搬运） |

## 边界正则性的表示

LaTeX 的 `∂U ∈ C^{k,γ}` 意为：对每个边界点存在邻域 `V` 与 `C^{k,γ}` 函数 `γ`
使得（在某个正交标架下）`∂U ∩ V = graph γ`。本文件用谓词
`IsCkBoundary U k` 直接编码「局部可以拉平为半空间」这一等价形式，
并把拉平映射取为 `OpenPartialHomeomorph`。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- 法向坐标（最后一个）。 -/
def lastCoord [NeZero n] : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩

/-! ## 边界正则性 -/

/-- 边界 `∂U` 是 `C^k` 的：每个边界点有邻域，使 `∂U` 在该邻域内是一片
`C^k` 超曲面（等价地：存在拉平到半空间的 `C^k` 微分同胚）。 -/
def IsCkBoundary [NeZero n] (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Prop :=
  ∀ x ∈ frontier U, ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ x ∈ V ∧
    ∃ Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      V ⊆ Ψ.source ∧
      ContDiffOn ℝ (k : ℕ∞) (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        Ψ.source ∧
      ContDiffOn ℝ (k : ℕ∞) (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        Ψ.target ∧
      Ψ '' (U ∩ V) = {y | y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))}

/-- `C^1` 边界。 -/
def IsC1Boundary [NeZero n] (U : Set (EuclideanSpace ℝ (Fin n))) : Prop := IsCkBoundary U 1

/-- `C^k` 边界蕴含 `C^{k-1}` 边界。 -/
theorem IsCkBoundary.mono [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))} {k k' : ℕ}
    (hk : k' ≤ k) (h : IsCkBoundary U k) : IsCkBoundary U k' := by
  intro x hx
  obtain ⟨V, hVo, hxV, Ψ, h1, h2, h3, h4⟩ := h x hx
  exact ⟨V, hVo, hxV, Ψ, h1, h2.of_le (by exact_mod_cast hk), h3.of_le (by exact_mod_cast hk), h4⟩

/-- `C^k` 边界是有界区域上的闭条件（用于定理陈述的便捷包装）。 -/
structure BoundedC1Domain (n : ℕ) [NeZero n] where
  /-- 区域 -/
  carrier : Set (EuclideanSpace ℝ (Fin n))
  /-- 开集 -/
  isOpen : IsOpen carrier
  /-- 有界 -/
  isBounded : Bornology.IsBounded carrier
  /-- 边界 `C^1` -/
  boundary : IsC1Boundary carrier

/-! ## 片状函数 -/

/-- 片状函数：在 `U` 内取 `u`，在 `U` 外取 `v`。 -/
noncomputable def patchFunction (U : Set (EuclideanSpace ℝ (Fin n)))
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ := by
  classical
  exact fun x => if x ∈ U then u x else v x

/-- **片状函数的弱导数**（`lemma:ch05-片状Wkp`）。

**可证的方向**：全局 `W^{k,p}(ℝⁿ)` 函数在两个片段上的限制分别属于各自的
`W^{k,p}`。这是 Evans 拼接论证中真正用到的一半。

**注意（反例）**：无条件的「任取 `u ∈ W^{k,p}(U)`、`v ∈ W^{k,p}(Uᶜ)`，直接拼接
`x ↦ if x ∈ U then u x else v x` 就属于 `W^{k,p}(ℝⁿ)`」是**假的**。
取 `n = 1`、`U = (0,1)`、`u ≡ 1`、`v ≡ 2`：拼接后的一阶弱导数不是函数而是
集中在 `{0, 1}` 上的 Dirac 测度。Evans 原文的拼接使用**反射**，反射的系数
保证了各阶导数在界面上的匹配（见 `exists_reflectHalfSpace_memWkp`）。 -/
theorem memWkpOn_patch [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    (_hUo : IsOpen U) (_hUb : IsC1Boundary U) {p : ℝ≥0∞}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkpOn p k Set.univ w) :
    MemWkpOn p k U w ∧ MemWkpOn p k (Uᶜ) w :=
  ⟨hw.mono_set (Set.subset_univ U), hw.mono_set (Set.subset_univ Uᶜ)⟩

/-! ## 高阶反射 -/

/-- 半空间上的高阶反射（Evans §5.4 的反射公式）。

把 `{x | 0 ≤ x_{n-1}}` 上的函数 `u` 反射到另一侧：当 `t = x_{n-1} < 0` 时取
`∑_j c_j · u(x', -t/(j+1))`（`j : Fin (m+1)`，故 `j+1 ∈ {1,…,m+1}`）。
第 `j` 个镜像点的法向坐标是 `-t/(j+1)`（`t < 0` 时为正值，落在 `u` 的定义域内）。

`m+1` 个待定系数 `c_j` 用于让直到 `m` 阶的**法向导数在超平面 `{t = 0}` 上匹配**，
匹配条件为 `∑_j c_j (j+1)^{-l} = (-1)^l`（`l = 0,…,m`）；节点 `1/(j+1)` 互异，
故这是可解的 Vandermonde 方程组。

`TODO(statement fixed)`（定义修正）：原定义
```
u (x - (2 * x (lastCoord (n := n))) • EuclideanSpace.single (lastCoord (n := n)) 1)
```
中 `j` 只出现在系数 `c_j` 上、参数里是**单一**镜像点 `x - 2 x_{n-1} e_{n-1}`，于是
`else` 分支整体等于 `(∑_j c_j) · u(镜像点)`——只剩一个自由参数（整体倍数），
无法匹配 `m ≥ 1` 阶导数。反例：`n = 1`、`m = 1`、`u(t) = t + t²` 于 `t ≥ 0`，
反射后 `t < 0` 一侧为 `λ(-t + t²)`；无论 `λ` 取何值（`λ = -1` 时 `v'` 连续、
`v''` 单侧值分别为 `-2` 与 `2`；其余 `λ` 时 `v'` 本身已有跳跃），`v''` 在 `0` 处都含
一个非零的 `δ₀` 项，故 `v ∉ W^{2,p}(ℝ)`，原命题为假。Evans 的公式必须带**尺度**
`-t/(j+1)`，这正是下面采用的写法。 -/
noncomputable def reflectHalfSpace [NeZero n] (m : ℕ) (c : Fin (m + 1) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ := by
  classical
  exact fun x => if 0 ≤ x (lastCoord (n := n)) then u x
    else ∑ j : Fin (m + 1), c j *
      u (x - ((1 + ((j : ℝ) + 1)⁻¹) * x (lastCoord (n := n))) •
        EuclideanSpace.single (lastCoord (n := n)) 1)

/-! ### 反射系数的存在性（Vandermonde 方程组） -/

/-- **Vandermonde 方程组的可解性**（Evans §5.4 高阶反射的系数存在性）。

对每个 `m : ℕ`，存在系数 `c : Fin (m+1) → ℝ`，使对一切 `l : Fin (m+1)`，
`∑_j c_j · (j+1)^{-l} = (-1)^l`。

这正是 `reflectHalfSpace` 中各阶法向导数在超平面 `{t = 0}` 上匹配所需的方程组。
节点 `x_j = 1/(j+1)`（`j = 0,…,m`）互异，故系数矩阵 `A_{lj} = x_j^l` 是以 `x_j` 为节点的
Vandermonde 矩阵的转置，行列式非零（`Matrix.det_vandermonde_ne_zero_iff`）；
取 `c = A⁻¹ *ᵥ b`（`b_l = (-1)^l`）即得（`Matrix.mul_nonsing_inv`）。 -/
theorem exists_reflectCoeff (m : ℕ) :
    ∃ c : Fin (m + 1) → ℝ, ∀ l : Fin (m + 1),
      ∑ j : Fin (m + 1), c j * ((((j : ℝ) + 1)⁻¹) ^ (l : ℕ)) = (-1) ^ (l : ℕ) := by
  classical
  set v : Fin (m + 1) → ℝ := fun j => ((j : ℝ) + 1)⁻¹ with hv
  have hvinj : Function.Injective v := by
    intro i j hij
    simp only [hv] at hij
    have h1 : (i : ℝ) + 1 = (j : ℝ) + 1 := inv_inj.mp hij
    have h2 : (i : ℝ) = (j : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h2)
  have hdet : (Matrix.vandermonde v).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact hvinj
  set A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.transpose (Matrix.vandermonde v)
    with hA
  have hAdet : A.det ≠ 0 := by
    rw [hA, Matrix.det_transpose]
    exact hdet
  set b : Fin (m + 1) → ℝ := fun l => (-1) ^ (l : ℕ) with hb
  refine ⟨Matrix.mulVec A⁻¹ b, fun l => ?_⟩
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet
  have hmul : Matrix.mulVec A (Matrix.mulVec A⁻¹ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have h := congrFun hmul l
  simp only [Matrix.mulVec, dotProduct, hb, hA, Matrix.transpose_apply,
    Matrix.vandermonde_apply, hv] at h
  rw [← h]
  simp only [Matrix.mulVec, dotProduct, hb]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-! ## 分片 `C¹` 函数的弱导数（跳跃项抵消，`m = 0`）

Evans §5.4 高阶反射的证明中关键的一步是：**若 `v` 在两个半空间上分别 `C¹`、在界面
`{xᵢ = 0}` 上连续，则 `v` 弱可微，且其弱导数就是分片拼接的经典导数**——界面上的跳跃
项因此完全抵消，不产生 `δ` 型分布。

本节给出：

* `hasWeakDeriv_piecewise`：上述事实（`m = 0` 的基始情形，即跳跃抵消本身）；
* `memWkpOn_of_hasWeakDeriv`：把「逐方向的弱导数」按多重指标归纳组装成
  `HasWeakDerivMulti`，从而把任意阶 `m` 的反射化为「候选导数族的连续性 + 逐方向求导」
  的簿记（见 `exists_reflectHalfSpace_memWkp` 的文档）。

配合 `exists_reflectCoeff`（Vandermonde 条件 `∑_j c_j (j+1)^{-l} = (-1)^l`，保证各阶
单侧导数在界面上匹配，这正是 `hasWeakDeriv_piecewise` 的 `hmatch` 假设），反射函数
的各阶候选导数族都满足所需假设。 -/

/-- 坐标函数 `x ↦ x i` 作为线性映射（用于说明坐标超平面是线性子空间）。 -/
noncomputable def coordLinMap (i : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' x y := by simp
  map_smul' c x := by simp

/-- `coordLinMap i` 的核恰是坐标超平面 `{x | xᵢ = 0}`。 -/
theorem ker_coordLinMap (i : Fin n) :
    (LinearMap.ker (coordLinMap i) : Set (EuclideanSpace ℝ (Fin n))) = {x | x i = 0} := by
  ext x
  exact Iff.rfl

/-- `coordLinMap i` 把 `eᵢ` 送到 `1`。 -/
theorem coordLinMap_single (i : Fin n) :
    (coordLinMap i) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
  change (EuclideanSpace.single i (1 : ℝ)) i = (1 : ℝ)
  simp

/-- `coordLinMap i` 的核不是全空间（故坐标超平面是**真**子空间）。 -/
theorem ker_coordLinMap_ne_top (i : Fin n) : LinearMap.ker (coordLinMap i) ≠ ⊤ := by
  intro h
  have h1 : (EuclideanSpace.single i (1 : ℝ)) ∈ LinearMap.ker (coordLinMap i) := by
    rw [h]
    exact Set.mem_univ _
  rw [LinearMap.mem_ker, coordLinMap_single] at h1
  exact one_ne_zero h1

/-- **坐标超平面是零测集**：`ℒⁿ{x | xᵢ = 0} = 0`。

它是真线性子空间（`ker_coordLinMap_ne_top`），而 Haar 测度在真子空间上为零
（`MeasureTheory.Measure.addHaar_submodule`）。 -/
theorem volume_coordHyperplane_eq_zero (i : Fin n) :
    volume {x : EuclideanSpace ℝ (Fin n) | x i = 0} = 0 := by
  rw [← ker_coordLinMap i]
  exact MeasureTheory.Measure.addHaar_submodule volume _ (ker_coordLinMap_ne_top i)

/-- 每个坐标的绝对值都被 `L²` 范数控制（`L²` 范数支配 `ℓ^∞` 范数）。 -/
theorem abs_coord_le_norm (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : |x i| ≤ ‖x‖ := by
  have h : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le (p := 2) x i
  simpa using h

/-- 沿第 `i₀` 个坐标方向把点投影到坐标超平面：`x ↦ x - (xᵢ₀) eᵢ₀`。 -/
noncomputable def coordProj (i₀ : Fin n) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := u - (u i₀) • EuclideanSpace.single i₀ (1 : ℝ)

/-- 投影落在坐标超平面上。 -/
theorem coordProj_coord (i₀ : Fin n) (u : EuclideanSpace ℝ (Fin n)) :
    coordProj i₀ u i₀ = 0 := by
  simp [coordProj]

/-- 点与其投影的差是法向向量 `(uᵢ₀) eᵢ₀`。 -/
theorem sub_coordProj (i₀ : Fin n) (u : EuclideanSpace ℝ (Fin n)) :
    u - coordProj i₀ u = (u i₀) • EuclideanSpace.single i₀ (1 : ℝ) := by
  simp [coordProj]

/-- 点与其投影的距离恰为 `|uᵢ₀|`。 -/
theorem norm_sub_coordProj (i₀ : Fin n) (u : EuclideanSpace ℝ (Fin n)) :
    ‖u - coordProj i₀ u‖ = |u i₀| := by
  rw [sub_coordProj, norm_smul]
  simp

/-- **分片 `C¹` 函数的一阶弱导数（跳跃项抵消，`m = 0`）**。

设 `g, h` 在全空间 `C¹`，且它们在界面 `{x | xᵢ₀ = 0}` 上**逐点相等**。则分片函数
`v x = if 0 ≤ xᵢ₀ then g x else h x` 弱可微，且其沿方向 `i` 的弱导数就是分片拼接的
经典导数 `x ↦ if 0 ≤ xᵢ₀ then (Dg x)eᵢ else (Dh x)eᵢ`。

证明路线（不依赖任何逼近定理）：

1. `v` 连续：界面上两支取相同的值（`hmatch`），界外 `v` 就是 `g` 或 `h`；
2. `v` 局部 Lipschitz：在任一闭球 `closedBall x R`（`R = 2 + |xᵢ₀|`）上
   `‖Dg‖, ‖Dh‖, ‖D(g-h)‖` 有界，记界为 `Cg, Ch, Cw`。对 `y, z`：
   * 同侧时 `|v y - v z| = |g y - g z|`（或 `h`），由中值不等式控制；
   * 异侧时 `|g y - h z| ≤ |g y - g z| + |g z - h z|`，其中第二项由
     「`g - h` 在界面上为零 ⟹ `|(g-h) z| ≤ Cw |zᵢ₀|`」（沿法向的中值不等式）控制，
     而 `|zᵢ₀| ≤ ‖y - z‖`；
3. 由 `hasWeakDeriv_fderiv_of_lipschitzOn`（局部 Lipschitz ⟹ 弱导数存在且等于
   `fderiv`）得 `HasWeakDeriv v (fun x => (fderiv v x)eᵢ) i`；
4. 界面是零测集（`volume_coordHyperplane_eq_zero`），界外 `v` 与 `g`（或 `h`）在一个
   邻域上相同，故 `fderiv v = fderiv g`（或 `fderiv h`）；用 `HasWeakDeriv.congr`
   把 `fderiv v` 换成分片经典导数。

这一步正是「跳跃项抵消」：若 `g` 与 `h` 在界面上的值不同，则弱导数会出现
`(g - h)·δ_界` 的贡献。 -/
theorem hasWeakDeriv_piecewise {i₀ i : Fin n}
    {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hmatch : ∀ x, x i₀ = 0 → g x = h x) :
    HasWeakDeriv (fun x => if 0 ≤ x i₀ then g x else h x)
      (fun x => if 0 ≤ x i₀ then (fderiv ℝ g x) (EuclideanSpace.single i 1)
                else (fderiv ℝ h x) (EuclideanSpace.single i 1)) i := by
  classical
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => if 0 ≤ x i₀ then g x else h x with hv
  set G : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => if 0 ≤ x i₀ then (fderiv ℝ g x) (EuclideanSpace.single i 1)
      else (fderiv ℝ h x) (EuclideanSpace.single i 1) with hG
  change HasWeakDeriv v G i
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hdh : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  have hdw : Continuous (fderiv ℝ (g - h)) := (hg.sub hh).continuous_fderiv (by simp)
  have hdgi : Differentiable ℝ g := hg.differentiable (by simp)
  have hdhi : Differentiable ℝ h := hh.differentiable (by simp)
  have hdwi : Differentiable ℝ (g - h) := (hg.sub hh).differentiable (by simp)
  -- 局部 Lipschitz
  have hlip : ∀ x : EuclideanSpace ℝ (Fin n), ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, |v y - v z| ≤ C * ‖y - z‖ := by
    intro x
    set R : ℝ := 2 + |x i₀| with hRdef
    have hR0 : 0 ≤ R := by positivity
    have hR2 : (2 : ℝ) ≤ R := by simp [hRdef]
    obtain ⟨Cg, hCg⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
      (hdg.continuousOn (s := Metric.closedBall x R))
    obtain ⟨Ch, hCh⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
      (hdh.continuousOn (s := Metric.closedBall x R))
    obtain ⟨Cw, hCw⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
      (hdw.continuousOn (s := Metric.closedBall x R))
    have hCg0 : 0 ≤ Cg := le_trans (norm_nonneg _) (hCg x (Metric.mem_closedBall_self hR0))
    have hCh0 : 0 ≤ Ch := le_trans (norm_nonneg _) (hCh x (Metric.mem_closedBall_self hR0))
    have hCw0 : 0 ≤ Cw := le_trans (norm_nonneg _) (hCw x (Metric.mem_closedBall_self hR0))
    -- 中值不等式：闭球 `closedBall x R` 上导数有界 ⟹ Lipschitz
    have mvt : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ) (Cf : ℝ),
        (∀ u ∈ Metric.closedBall x R, ‖fderiv ℝ f u‖ ≤ Cf) → Differentiable ℝ f →
        ∀ a ∈ Metric.closedBall x R, ∀ b ∈ Metric.closedBall x R,
          |f a - f b| ≤ Cf * ‖a - b‖ := by
      intro f Cf hb hdiff a ha b hb'
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
        (s := Metric.closedBall x R) (fun u _ => hdiff u) hb (convex_closedBall x R) ha hb'
      have h2 : ‖f b - f a‖ = |f a - f b| := by rw [Real.norm_eq_abs, abs_sub_comm]
      have h3 : ‖b - a‖ = ‖a - b‖ := norm_sub_rev b a
      rw [h2, h3] at h
      exact h
    -- 到闭球的成员关系
    have hmem : ∀ u : EuclideanSpace ℝ (Fin n), u ∈ Metric.ball x 1 →
        u ∈ Metric.closedBall x R := by
      intro u hu
      rw [Metric.mem_closedBall]
      exact le_trans (le_of_lt (Metric.mem_ball.mp hu)) (by linarith)
    -- `g - h` 在界面处为零，故在法向距离上有界
    have hwbound : ∀ u : EuclideanSpace ℝ (Fin n), u ∈ Metric.ball x 1 →
        |(g - h) u| ≤ Cw * |u i₀| := by
      intro u hu
      have huR := hmem u hu
      have hprjR : coordProj i₀ u ∈ Metric.closedBall x R := by
        rw [Metric.mem_closedBall]
        have h1 : dist (coordProj i₀ u) u = |u i₀| := by
          rw [dist_eq_norm, norm_sub_rev, norm_sub_coordProj]
        have h2 : |u i₀| ≤ 1 + |x i₀| := by
          have h3 : |u i₀ - x i₀| ≤ ‖u - x‖ := abs_coord_le_norm i₀ (u - x)
          have h4 : ‖u - x‖ < 1 := by
            have := Metric.mem_ball.mp hu
            rwa [dist_eq_norm] at this
          have h5 : x i₀ + (u i₀ - x i₀) = u i₀ := by ring
          calc |u i₀| = |x i₀ + (u i₀ - x i₀)| := by rw [h5]
            _ ≤ |x i₀| + |u i₀ - x i₀| := abs_add_le _ _
            _ ≤ |x i₀| + 1 := by linarith
            _ = 1 + |x i₀| := by ring
        have h6 : dist (coordProj i₀ u) x ≤ dist (coordProj i₀ u) u + dist u x :=
          dist_triangle _ _ _
        rw [h1] at h6
        have h7 : dist u x < 1 := by
          have h8 := Metric.mem_ball.mp hu
          simpa [dist_comm] using h8
        linarith [hRdef]
      have hzero : (g - h) (coordProj i₀ u) = 0 := by
        simp only [Pi.sub_apply]
        rw [hmatch _ (coordProj_coord i₀ u)]
        ring
      have h := mvt (g - h) Cw hCw hdwi (coordProj i₀ u) hprjR u huR
      rw [hzero, zero_sub, abs_neg] at h
      have hnorm : ‖coordProj i₀ u - u‖ = |u i₀| := by
        rw [norm_sub_rev, norm_sub_coordProj]
      rwa [hnorm] at h
    refine ⟨1, one_pos, Cg + Ch + Cw, by positivity, ?_⟩
    intro y hy z hz
    have hyR := hmem y hy
    have hzR := hmem z hz
    -- 坐标差被范数控制
    have hcoord : ∀ a b : EuclideanSpace ℝ (Fin n), |a i₀ - b i₀| ≤ ‖a - b‖ := by
      intro a b
      exact abs_coord_le_norm i₀ (a - b)
    by_cases hy0 : 0 ≤ y i₀ <;> by_cases hz0 : 0 ≤ z i₀
    · -- 两支都取 `g`
      simp only [hv, if_pos hy0, if_pos hz0]
      have h1 : |g y - g z| ≤ Cg * ‖y - z‖ := mvt g Cg hCg hdgi y hyR z hzR
      calc |g y - g z| ≤ Cg * ‖y - z‖ := h1
        _ ≤ (Cg + Ch + Cw) * ‖y - z‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · -- `y` 取 `g`，`z` 取 `h`
      have hz0' : z i₀ < 0 := lt_of_not_ge hz0
      simp only [hv, if_pos hy0, if_neg hz0]
      have h1 : |g y - g z| ≤ Cg * ‖y - z‖ := mvt g Cg hCg hdgi y hyR z hzR
      have h2 : |g z - h z| ≤ Cw * ‖y - z‖ := by
        have hzsel : |z i₀| ≤ ‖y - z‖ := by
          have hc : |z i₀ - y i₀| ≤ ‖y - z‖ := by
            have h0 := hcoord z y
            rwa [norm_sub_rev] at h0
          calc |z i₀| = -z i₀ := abs_of_neg hz0'
            _ ≤ y i₀ - z i₀ := by linarith
            _ = |z i₀ - y i₀| := by
                rw [abs_of_neg (by linarith : z i₀ - y i₀ < 0)]
                ring
            _ ≤ ‖y - z‖ := hc
        have h3 := hwbound z hz
        have h3' : |(g - h) z| = |g z - h z| := by simp
        rw [h3'] at h3
        calc |g z - h z| ≤ Cw * |z i₀| := h3
          _ ≤ Cw * ‖y - z‖ := mul_le_mul_of_nonneg_left hzsel hCw0
      have hsplit : |g y - h z| ≤ |g y - g z| + |g z - h z| := by
        have : g y - h z = (g y - g z) + (g z - h z) := by ring
        rw [this]
        exact abs_add_le _ _
      calc |g y - h z| ≤ |g y - g z| + |g z - h z| := hsplit
        _ ≤ Cg * ‖y - z‖ + Cw * ‖y - z‖ := by linarith
        _ ≤ (Cg + Ch + Cw) * ‖y - z‖ := by
            have : Cg * ‖y - z‖ + Cw * ‖y - z‖ = (Cg + Cw) * ‖y - z‖ := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · -- `y` 取 `h`，`z` 取 `g`
      have hy0' : y i₀ < 0 := lt_of_not_ge hy0
      simp only [hv, if_neg hy0, if_pos hz0]
      have h1 : |g y - g z| ≤ Cg * ‖y - z‖ := mvt g Cg hCg hdgi y hyR z hzR
      have h2 : |g y - h y| ≤ Cw * ‖y - z‖ := by
        have hysel : |y i₀| ≤ ‖y - z‖ := by
          have hc : |y i₀ - z i₀| ≤ ‖y - z‖ := hcoord y z
          calc |y i₀| = -y i₀ := abs_of_neg hy0'
            _ ≤ z i₀ - y i₀ := by linarith
            _ = |y i₀ - z i₀| := by
                rw [abs_of_neg (by linarith : y i₀ - z i₀ < 0)]
                ring
            _ ≤ ‖y - z‖ := hc
        have h3 := hwbound y hy
        have h3' : |(g - h) y| = |g y - h y| := by simp
        rw [h3'] at h3
        calc |g y - h y| ≤ Cw * |y i₀| := h3
          _ ≤ Cw * ‖y - z‖ := mul_le_mul_of_nonneg_left hysel hCw0
      have hsplit : |h y - g z| ≤ |h y - g y| + |g y - g z| := by
        have : h y - g z = (h y - g y) + (g y - g z) := by ring
        rw [this]
        exact abs_add_le _ _
      calc |h y - g z| ≤ |h y - g y| + |g y - g z| := hsplit
        _ = |g y - h y| + |g y - g z| := by rw [abs_sub_comm (h y) (g y)]
        _ ≤ Cw * ‖y - z‖ + Cg * ‖y - z‖ := by linarith
        _ ≤ (Cg + Ch + Cw) * ‖y - z‖ := by
            have : Cw * ‖y - z‖ + Cg * ‖y - z‖ = (Cw + Cg) * ‖y - z‖ := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · -- 两支都取 `h`
      have hy0' : y i₀ < 0 := lt_of_not_ge hy0
      have hz0' : z i₀ < 0 := lt_of_not_ge hz0
      simp only [hv, if_neg hy0, if_neg hz0]
      have hres : |h y - h z| ≤ Ch * ‖y - z‖ := mvt h Ch hCh hdhi y hyR z hzR
      calc |h y - h z| ≤ Ch * ‖y - z‖ := hres
        _ ≤ (Cg + Ch + Cw) * ‖y - z‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  -- Rademacher 型一阶刻画：局部 Lipschitz ⟹ 弱导数存在
  have hbase : HasWeakDeriv v (fun x => (fderiv ℝ v x) (EuclideanSpace.single i 1)) i :=
    hasWeakDeriv_fderiv_of_lipschitzOn hlip i
  -- 在零测的界面之外把 `fderiv v` 换成分片经典导数
  refine hbase.congr (Filter.EventuallyEq.refl _ _) ?_
  have hnull : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x i₀ ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simpa using volume_coordHyperplane_eq_zero i₀
  filter_upwards [hnull] with x hx
  have hcont_coord : Continuous fun y : EuclideanSpace ℝ (Fin n) => y i₀ := by fun_prop
  have hopen_lt : IsOpen {y : EuclideanSpace ℝ (Fin n) | y i₀ < 0} := by
    have hh := hcont_coord.isOpen_preimage (Set.Iio 0) isOpen_Iio
    simpa [Set.preimage] using hh
  have hopen_gt : IsOpen {y : EuclideanSpace ℝ (Fin n) | 0 < y i₀} := by
    have hh := hcont_coord.isOpen_preimage (Set.Ioi 0) isOpen_Ioi
    simpa [Set.preimage] using hh
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hnb : {y : EuclideanSpace ℝ (Fin n) | y i₀ < 0} ∈ 𝓝 x :=
      hopen_lt.mem_nhds hlt
    have heq : v =ᶠ[𝓝 x] h := by
      filter_upwards [hnb] with y hy
      simp only [hv]
      exact if_neg (not_le.mpr hy)
    rw [heq.fderiv_eq]
    simp only [hG]
    exact (if_neg (not_le.mpr hlt)).symm
  · have hnb : {y : EuclideanSpace ℝ (Fin n) | 0 < y i₀} ∈ 𝓝 x :=
      hopen_gt.mem_nhds hgt
    have heq : v =ᶠ[𝓝 x] g := by
      filter_upwards [hnb] with y hy
      simp only [hv]
      exact if_pos hy.le
    rw [heq.fderiv_eq]
    simp only [hG]
    exact (if_pos hgt.le).symm

/-- **逐方向弱导数的多重指标归纳组装**。

设候选导数族 `G is`（`is : MultiIndex n`）满足：

* `G [] = v`（零阶就是 `v` 本身）；
* 每个 `G is` 沿任意新方向 `i` 的弱导数是 `G (i :: is)`（`|is| ≤ k-1`）；
* 每个 `G is` 在 `|is| ≤ k` 时属于 `L^p(ℝⁿ)`。

则 `v ∈ W^{k,p}(ℝⁿ)`，且各阶弱导数就是 `G is`。

证明：按 `is` 的结构归纳。`HasWeakDerivMulti v (i :: is) g` 按定义就是
`∃ h, HasWeakDerivMulti v is h ∧ HasWeakDeriv h g i`（列表**首元素是最外层导数**），
故取 `h = G is` 即可。这样「反射函数的高阶弱可微性」就被归约为「候选导数族的逐方向
弱导数 + 界面连续性」，前者由 `hasWeakDeriv_piecewise` 提供。 -/
theorem memWkpOn_of_hasWeakDeriv {p : ℝ≥0∞} {k : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hG0 : G [] = v)
    (hstep : ∀ (is : MultiIndex n) (i : Fin n), is.length ≤ k - 1 →
      HasWeakDeriv (G is) (G (i :: is)) i)
    (hLp : ∀ is : MultiIndex n, is.length ≤ k → MemLp (G is) p volume) :
    MemWkpOn p k Set.univ v := by
  have hAll : ∀ is : MultiIndex n, is.length ≤ k → HasWeakDerivMulti v is (G is) := by
    intro is
    induction is with
    | nil => intro _; exact hG0
    | cons i is ih =>
        intro his
        have hlen : is.length ≤ k - 1 := by rw [List.length_cons] at his; omega
        have hlen' : is.length ≤ k := by omega
        exact ⟨G is, ih hlen', hstep is i hlen⟩
  intro is his
  exact ⟨G is, hAll is his, by simpa using hLp is his⟩

/-! ## Vandermonde 系数的 `(-1/(j+1))` 形式 -/

/-- `exists_reflectCoeff` 的等价形式：用反射的尺度 `-1/(j+1)` 表述匹配条件。 -/
theorem ext_exists_reflectCoeff_neg (m : ℕ) :
    ∃ c : Fin (m + 1) → ℝ, ∀ l : ℕ, l ≤ m →
      ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1 := by
  obtain ⟨c, hc⟩ := exists_reflectCoeff m
  refine ⟨c, fun l hl => ?_⟩
  have h1 : ∑ j : Fin (m + 1), c j * ((((j : ℝ) + 1)⁻¹) ^ l) = (-1) ^ l :=
    hc ⟨l, Nat.lt_succ_iff.mpr hl⟩
  have h2 : ∀ j : Fin (m + 1),
      c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = (-1) ^ l * (c j * ((((j : ℝ) + 1)⁻¹) ^ l)) := by
    intro j
    rw [neg_pow]
    ring
  calc ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l
      = ∑ j : Fin (m + 1), (-1) ^ l * (c j * ((((j : ℝ) + 1)⁻¹) ^ l)) :=
        Finset.sum_congr rfl (fun j _ => h2 j)
    _ = (-1) ^ l * ∑ j : Fin (m + 1), c j * ((((j : ℝ) + 1)⁻¹) ^ l) := by
        rw [Finset.mul_sum]
    _ = (-1) ^ l * (-1) ^ l := by rw [h1]
    _ = 1 := by
        rw [← mul_pow]
        norm_num

/-! ## 反射用的剪切线性映射 -/

/-- 反射用的剪切线性映射：法向坐标乘 `-a`，切向坐标不变。
具体地 `x ↦ x - ((1+a) x_t) e_t`。 -/
noncomputable def extShear [NeZero n] (a : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
    (1 + a) • ((PiLp.proj (p := 2) (β := fun _ : Fin n => ℝ) (lastCoord (n := n))).smulRight
      (EuclideanSpace.single (lastCoord (n := n)) (1 : ℝ)))

theorem extShear_apply [NeZero n] (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    extShear a x = x - ((1 + a) * x (lastCoord (n := n))) •
      EuclideanSpace.single (lastCoord (n := n)) (1 : ℝ) := by
  simp [extShear, PiLp.proj_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, smul_smul]

theorem extShear_coord_of_ne [NeZero n] (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) {i : Fin n}
    (hi : i ≠ lastCoord (n := n)) : extShear a x i = x i := by
  rw [extShear_apply]
  simp [hi]

theorem extShear_self_coord [NeZero n] (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    extShear a x (lastCoord (n := n)) = -a * x (lastCoord (n := n)) := by
  rw [extShear_apply]
  simp
  ring

theorem extShear_single_self [NeZero n] (a : ℝ) :
    extShear a (EuclideanSpace.single (lastCoord (n := n)) (1 : ℝ)) =
      (-a) • EuclideanSpace.single (lastCoord (n := n)) (1 : ℝ) := by
  ext i
  by_cases hi : i = lastCoord (n := n)
  · subst hi
    rw [extShear_self_coord]
    simp
  · rw [extShear_coord_of_ne a _ hi]
    simp [hi]

theorem extShear_single_of_ne [NeZero n] (a : ℝ) {i : Fin n}
    (hi : i ≠ lastCoord (n := n)) :
    extShear a (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
  rw [extShear_apply]
  simp [hi]

theorem extShear_eq_of_coord_zero [NeZero n] (a : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x (lastCoord (n := n)) = 0) : extShear a x = x := by
  rw [extShear_apply, hx]
  simp

theorem extShear_extShear_inv [NeZero n] {a : ℝ} (_ha : a ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) : extShear a (extShear a⁻¹ x) = x := by
  ext i
  by_cases hi : i = lastCoord (n := n)
  · subst hi
    rw [extShear_self_coord, extShear_self_coord]
    field_simp
  · rw [extShear_coord_of_ne _ _ hi, extShear_coord_of_ne _ _ hi]

theorem extShear_inv_extShear [NeZero n] {a : ℝ} (_ha : a ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) : extShear a⁻¹ (extShear a x) = x := by
  ext i
  by_cases hi : i = lastCoord (n := n)
  · subst hi
    rw [extShear_self_coord, extShear_self_coord]
    field_simp
  · rw [extShear_coord_of_ne _ _ hi, extShear_coord_of_ne _ _ hi]

/-! ## 迭代导数与剪切的链式法则 -/

/-- 剪切复合的 `fderiv` 公式（常数乘 + 线性映射复合）。 -/
theorem ext_fderiv_const_mul_comp_shear [NeZero n] {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (a K : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun y => K * g (extShear a y)) x) v =
      K * (fderiv ℝ g (extShear a x)) (extShear a v) := by
  have hd : DifferentiableAt ℝ g (extShear a x) := hg.differentiable (by simp) _
  have hderiv : HasFDerivAt (fun y => K * g (extShear a y))
      (K • ((fderiv ℝ g (extShear a x)).comp (extShear a))) x :=
    (hd.hasFDerivAt.comp x (ContinuousLinearMap.hasFDerivAt (extShear a))).const_mul K
  rw [hderiv.fderiv]
  simp [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]

/-- **迭代导数的链式法则**（沿反射剪切）。

若 `f` 光滑，则 `D^is (f ∘ A_a) = (-a)^{#(is 中法向方向的重数)} · (D^is f) ∘ A_a`，
其中 `A_a` 是法向坐标乘 `-a`、切向坐标不变的剪切。 -/
theorem ext_iterDeriv_comp_extShear [NeZero n] (a : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (is : MultiIndex n) :
    iterDeriv (fun x => f (extShear a x)) is =
      fun x => (-a) ^ (is.count (lastCoord (n := n))) * iterDeriv f is (extShear a x) := by
  induction is with
  | nil => funext x; simp [iterDeriv]
  | cons i is ih =>
      funext x
      have hstep : iterDeriv (fun x => f (extShear a x)) (i :: is) x =
          (fderiv ℝ (fun y => (-a) ^ (is.count (lastCoord (n := n))) *
            iterDeriv f is (extShear a y)) x) (EuclideanSpace.single i 1) := by
        rw [iterDeriv_cons, ih]
      rw [hstep]
      have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv f is) := contDiff_iterDeriv hf is
      have hd : DifferentiableAt ℝ (iterDeriv f is) (extShear a x) :=
        hg.differentiable (by simp) _
      have hderiv : HasFDerivAt
          (fun y => (-a) ^ (is.count (lastCoord (n := n))) *
            iterDeriv f is (extShear a y))
          (((-a) ^ (is.count (lastCoord (n := n)))) •
            ((fderiv ℝ (iterDeriv f is) (extShear a x)).comp (extShear a))) x :=
        (hd.hasFDerivAt.comp x (ContinuousLinearMap.hasFDerivAt (extShear a))).const_mul _
      rw [hderiv.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      by_cases hi : i = lastCoord (n := n)
      · subst hi
        rw [extShear_single_self, List.count_cons_self, ContinuousLinearMap.map_smul]
        simp only [smul_eq_mul, iterDeriv_cons]
        rw [pow_succ]
        ring
      · rw [extShear_single_of_ne a hi, List.count_cons_of_ne hi]
        simp only [iterDeriv_cons]

/-! ## 紧支撑的稳定性 -/

/-- 常数乘保持紧支撑。 -/
theorem ext_hasCompactSupport_const_mul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasCompactSupport f) (c : ℝ) :
    HasCompactSupport (fun x => c * f x) := by
  refine IsCompact.of_isClosed_subset hf (isClosed_tsupport _) ?_
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  exact subset_tsupport f (by
    intro hfx
    exact hx (by simp [hfx]))

/-- 有限和保持紧支撑。 -/
theorem ext_hasCompactSupport_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanSpace ℝ (Fin n) → ℝ} (h : ∀ j ∈ s, HasCompactSupport (F j)) :
    HasCompactSupport (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasCompactSupport.zero :
      HasCompactSupport (0 : EuclideanSpace ℝ (Fin n) → ℝ))
  | insert a s ha ih =>
      have h1 : HasCompactSupport (F a) := h a (Finset.mem_insert_self a s)
      have h2 : HasCompactSupport (∑ j ∈ s, F j) :=
        ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      rw [Finset.sum_insert ha]
      exact h1.add h2

/-- 分段函数保持紧支撑。 -/
theorem ext_hasCompactSupport_piecewise {p : EuclideanSpace ℝ (Fin n) → Prop}
    [DecidablePred p] {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasCompactSupport g) (hh : HasCompactSupport h) :
    HasCompactSupport (fun x => if p x then g x else h x) := by
  refine IsCompact.of_isClosed_subset (hg.union hh) (isClosed_tsupport _) ?_
  have hsupp : Function.support (fun x => if p x then g x else h x)
      ⊆ tsupport g ∪ tsupport h := by
    intro x hx
    by_cases hp : p x
    · exact Or.inl (subset_tsupport g (by simpa [hp] using hx))
    · exact Or.inr (subset_tsupport h (by simpa [hp] using hx))
  exact closure_minimal hsupp ((isClosed_tsupport g).union (isClosed_tsupport h))

/-- 剪切复合保持紧支撑（`a ≠ 0` 时剪切是可逆的仿射变换）。 -/
theorem ext_hasCompactSupport_comp_shear [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : HasCompactSupport f) {a : ℝ} (ha : a ≠ 0) :
    HasCompactSupport (fun x => f (extShear a x)) := by
  have hK : IsCompact (extShear a⁻¹ '' tsupport f) :=
    hf.image (extShear a⁻¹).continuous
  refine HasCompactSupport.intro' hK hK.isClosed ?_
  intro x hx
  by_contra h
  have hmem : extShear a x ∈ tsupport f :=
    subset_tsupport f (by simpa using h)
  exact hx ⟨extShear a x, hmem, extShear_inv_extShear ha x⟩

/-! ## 反射的下支候选导数族 -/

/-- 反射的下支（`x_t < 0` 一侧）候选导数：各镜像点导数的加权和。 -/
noncomputable def extLower [NeZero n] (m : ℕ) (c : Fin (m + 1) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => ∑ j : Fin (m + 1),
    (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
      iterDeriv u is (extShear (((j : ℝ) + 1)⁻¹) x)

/-- 下支候选导数光滑。 -/
theorem ext_contDiff_extLower [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (is : MultiIndex n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (extLower m c u is) := by
  refine ContDiff.sum (fun j _ => ?_)
  have h1 : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv u is) := contDiff_iterDeriv hu is
  have h2 : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => iterDeriv u is (extShear (((j : ℝ) + 1)⁻¹) x)) :=
    h1.comp (ContinuousLinearMap.contDiff _)
  simpa only [smul_eq_mul] using ContDiff.const_smul
    (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) h2

/-- 下支候选导数的紧支撑。 -/
theorem ext_hasCompactSupport_extLower [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hc : HasCompactSupport u) (is : MultiIndex n) :
    HasCompactSupport (extLower m c u is) := by
  have hg : HasCompactSupport (iterDeriv u is) := hasCompactSupport_iterDeriv hc is
  have hfun : extLower m c u is = ∑ j : Fin (m + 1),
      fun x => (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
        iterDeriv u is (extShear (((j : ℝ) + 1)⁻¹) x) := by
    funext y
    simp only [extLower, Finset.sum_apply]
  rw [hfun]
  refine ext_hasCompactSupport_finset_sum _ (fun j _ => ?_)
  have ha : (((j : ℝ) + 1)⁻¹) ≠ 0 := by positivity
  exact ext_hasCompactSupport_const_mul
    (ext_hasCompactSupport_comp_shear hg ha) _

/-- 下支候选导数的 `fderiv` 公式：沿方向 `i` 求导后仍是同型的下支候选导数。 -/
theorem ext_fderiv_extLower [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (is : MultiIndex n) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (extLower m c u is) x) (EuclideanSpace.single i 1) =
      extLower m c u (i :: is) x := by
  classical
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv u is) := contDiff_iterDeriv hu is
  have hdiff : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))), DifferentiableAt ℝ
      (fun y => (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
        iterDeriv u is (extShear (((j : ℝ) + 1)⁻¹) y)) x := by
    intro j _
    have hdA : DifferentiableAt ℝ (extShear (((j : ℝ) + 1)⁻¹))
        (x : EuclideanSpace ℝ (Fin n)) :=
      (ContinuousLinearMap.hasFDerivAt _).differentiableAt
    have hd : DifferentiableAt ℝ (iterDeriv u is) ((extShear (((j : ℝ) + 1)⁻¹)) x) :=
      hg.differentiable (by simp) _
    exact (hd.comp x hdA).const_mul _
  have hfun : extLower m c u is = ∑ j : Fin (m + 1),
      fun y => (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
        iterDeriv u is (extShear (((j : ℝ) + 1)⁻¹) y) := by
    funext y
    simp only [extLower, Finset.sum_apply]
  rw [hfun, fderiv_sum hdiff]
  simp only [sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [ext_fderiv_const_mul_comp_shear hg]
  by_cases hi : i = lastCoord (n := n)
  · subst hi
    rw [extShear_single_self, List.count_cons_self, ContinuousLinearMap.map_smul]
    simp only [smul_eq_mul, iterDeriv_cons]
    rw [pow_succ]
    ring
  · rw [extShear_single_of_ne _ hi, List.count_cons_of_ne hi]
    simp only [iterDeriv_cons]

/-- 界面处的匹配：`x_t = 0` 时下支候选导数等于上支（正是 Vandermonde 条件）。 -/
theorem ext_extLower_eq_of_coord_zero [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m →
      ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {is : MultiIndex n} (hlen : is.length ≤ m) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x (lastCoord (n := n)) = 0) :
    extLower m c u is x = iterDeriv u is x := by
  simp only [extLower, extShear_eq_of_coord_zero _ hx]
  rw [← Finset.sum_mul, hmatch (is.count (lastCoord (n := n)))
    (le_trans List.count_le_length hlen), one_mul]

/-! ## 候选导数族与光滑情形的反射 -/

/-- 反射的候选导数族：上支取 `D^is u`，下支取镜像加权和。 -/
noncomputable def extCandidate [NeZero n] (m : ℕ) (c : Fin (m + 1) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => if 0 ≤ x (lastCoord (n := n)) then iterDeriv u is x
    else extLower m c u is x

/-- 零阶候选导数就是反射函数本身。 -/
theorem ext_extCandidate_nil [NeZero n] (m : ℕ) (c : Fin (m + 1) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    extCandidate m c u [] = reflectHalfSpace m c u := by
  funext x
  simp only [extCandidate, extLower, iterDeriv_nil, List.count_nil, pow_zero, mul_one,
    reflectHalfSpace, extShear_apply]

/-- 候选导数族的逐方向弱导数（由分片 `C¹` 函数的跳跃抵消给出）。 -/
theorem ext_hasWeakDeriv_candidate [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hmatch : ∀ l : ℕ, l ≤ m →
      ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {is : MultiIndex n} (hlen : is.length ≤ m) (i : Fin n) :
    HasWeakDeriv (extCandidate m c u is) (extCandidate m c u (i :: is)) i := by
  have hg1 : ContDiff ℝ 1 (iterDeriv u is) :=
    (contDiff_iterDeriv hu is).of_le (by simp)
  have hh1 : ContDiff ℝ 1 (extLower m c u is) :=
    (ext_contDiff_extLower hu is).of_le (by simp)
  have hm : ∀ x : EuclideanSpace ℝ (Fin n), x (lastCoord (n := n)) = 0 →
      iterDeriv u is x = extLower m c u is x := by
    intro x hx
    rw [ext_extLower_eq_of_coord_zero hmatch hlen hx]
  have hpiece := hasWeakDeriv_piecewise (i₀ := lastCoord (n := n)) (i := i) hg1 hh1 hm
  have hderiv_eq : (fun x => if 0 ≤ x (lastCoord (n := n)) then
        (fderiv ℝ (iterDeriv u is) x) (EuclideanSpace.single i 1)
      else (fderiv ℝ (extLower m c u is) x) (EuclideanSpace.single i 1)) =
      extCandidate m c u (i :: is) := by
    funext x
    by_cases hx : 0 ≤ x (lastCoord (n := n))
    · simp only [extCandidate, hx, if_true, iterDeriv_cons]
    · simp only [extCandidate, hx, if_false]
      rw [ext_fderiv_extLower hu is i x]
  rw [hderiv_eq] at hpiece
  have hfun : (fun x => if 0 ≤ x (lastCoord (n := n)) then iterDeriv u is x
      else extLower m c u is x) = extCandidate m c u is := rfl
  rw [← hfun]
  exact hpiece

/-- 候选导数族各阶都在 `L^p`（连续 + 有界 + 紧支撑）。 -/
theorem ext_memLp_candidate [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) (p : ℝ≥0∞) (is : MultiIndex n) :
    MemLp (extCandidate m c u is) p volume := by
  classical
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv u is) := contDiff_iterDeriv hu is
  have hgc : HasCompactSupport (iterDeriv u is) := hasCompactSupport_iterDeriv hc is
  obtain ⟨Bg, hBg⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hBg0 : 0 ≤ Bg := le_trans (norm_nonneg _) (hBg 0)
  set M : ℝ := max Bg (∑ j : Fin (m + 1),
    ‖c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))‖ * Bg) with hM
  have hM0 : 0 ≤ M := le_trans hBg0 (le_max_left _ _)
  have hbound : ∀ x, ‖extCandidate m c u is x‖ ≤ M := by
    intro x
    by_cases hx : 0 ≤ x (lastCoord (n := n))
    · simp only [extCandidate, hx, if_true]
      exact (hBg x).trans (le_max_left _ _)
    · simp only [extCandidate, hx, if_false]
      have h1 : ‖extLower m c u is x‖ ≤
          ∑ j : Fin (m + 1),
            ‖c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))‖ * Bg := by
        simp only [extLower]
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hBg _) (norm_nonneg _)
      exact h1.trans (le_max_right _ _)
  have hmeas : AEStronglyMeasurable (extCandidate m c u is) volume := by
    have hH : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} := by
      exact measurableSet_le measurable_const
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) => x (lastCoord (n := n)))
    have h1 : Measurable (iterDeriv u is) := hg.continuous.measurable
    have h2 : Measurable (extLower m c u is) :=
      (ext_contDiff_extLower hu is).continuous.measurable
    have h3 : Measurable (fun x =>
        if x ∈ {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}
          then iterDeriv u is x else extLower m c u is x) :=
      Measurable.ite hH h1 h2
    refine h3.aestronglyMeasurable.congr ?_
    filter_upwards with x
    by_cases hx : 0 ≤ x (lastCoord (n := n))
    · simp [extCandidate, hx]
    · simp [extCandidate, hx]
  have hsupp : HasCompactSupport (extCandidate m c u is) := by
    exact ext_hasCompactSupport_piecewise hgc (ext_hasCompactSupport_extLower hc is)
  exact memLp_of_bounded_of_hasCompactSupport hM0 hmeas hbound hsupp

/-- **光滑紧支撑情形的半空间高阶反射**。

若 `u` 在全空间 `C^∞` 且紧支撑，则存在反射系数 `c`，使 `reflectHalfSpace m c u`
属于 `W^{m+1,p}(ℝⁿ)`（对任意 `p`），且在 `{x_t ≥ 0}` 上与 `u` 相等。

证明：取 `exists_reflectCoeff` 的系数，用 `memWkpOn_of_hasWeakDeriv` 把候选导数族
`extCandidate m c u is` 组装为弱导数。逐方向求导由 `hasWeakDeriv_piecewise` 给出
（上支 `D^is u`、下支 `extLower` 都光滑，界面处由 Vandermonde 条件
`∑_j c_j (-1/(j+1))^l = 1` 匹配）；下支的导数恒等式由剪切映射在标准基上的作用
`A e_i = e_i (i ≠ t)`、`A e_t = -a e_t` 给出。 -/
theorem ext_exists_reflectHalfSpace_memWkp_of_contDiff [NeZero n] {m : ℕ} {p : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u)
    (hc : HasCompactSupport u) :
    ∃ c : Fin (m + 1) → ℝ,
      MemWkpOn p (m + 1) Set.univ (reflectHalfSpace m c u) ∧
      Set.EqOn (reflectHalfSpace m c u) u
        {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} := by
  obtain ⟨c, hmatch⟩ := ext_exists_reflectCoeff_neg m
  refine ⟨c, ?_, ?_⟩
  · refine memWkpOn_of_hasWeakDeriv (G := extCandidate m c u) (ext_extCandidate_nil m c u)
      (fun is i hlen => ext_hasWeakDeriv_candidate hu hmatch (by omega) i) ?_
    intro is _
    exact ext_memLp_candidate hu hc p is
  · intro x hx
    exact if_pos hx

/-! ## 半空间的高阶反射（组装在文件末尾）

`exists_reflectHalfSpace_memWkp` 的证明用到本文件后半部分的剪切换元引理
（`ext_integral_comp_extShear`、`ext_locallyIntegrable_reflFamily` 等）与反射候选族
`extReflFamily`，故其陈述与证明置于文件末尾（见 `## 半空间高阶反射：最终组装`）。 -/


/-! ## 边界拉直覆盖 -/

/-- **边界拉直覆盖**（`lemma:ch05-边界拉直覆盖`）。

有界 `C^1` 区域 `U` 的边界可以被有限个拉平坐标卡覆盖。 -/
theorem exists_boundaryFlatteningCover [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (_hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsC1Boundary U) :
    ∃ (m : ℕ) (Ψ : Fin m → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) (V : Fin m → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, IsOpen (V i)) ∧ frontier U ⊆ ⋃ i, V i ∧
      (∀ i, V i ⊆ (Ψ i).source) := by
  -- ∂U 闭且有界，故紧；对每点取 IsCkBoundary 给出的拉平坐标卡，再抽有限子覆盖。
  classical
  have hbdd : Bornology.IsBounded (frontier U) :=
    hUb.closure.subset frontier_subset_closure
  have hcomp : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier hbdd
  have hsel : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
        (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
        IsOpen V ∧ x ∈ V ∧ V ⊆ Ψ.source := by
    intro x
    by_cases hx : x ∈ frontier U
    · obtain ⟨V, hVo, hxV, Ψ, hsub, _, _, _⟩ := hC1 x hx
      exact ⟨V, Ψ, hVo, hxV, hsub⟩
    · exact ⟨Set.univ, OpenPartialHomeomorph.refl _,
        isOpen_univ, Set.mem_univ x, Set.subset_univ _⟩
  choose Vf Ψf hVfo hxV hVsub using hsel
  have hcov : frontier U ⊆ ⋃ x, Vf x := fun x hx => Set.mem_iUnion.2 ⟨x, hxV x⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover Vf hVfo hcov
  refine ⟨Fintype.card ↥t, fun i => Ψf ↑((Fintype.equivFin ↥t).symm i),
    fun i => Vf ↑((Fintype.equivFin ↥t).symm i), fun i => hVfo _, ?_, fun i => hVsub _⟩
  intro x hx
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
  refine Set.mem_iUnion.2 ⟨(Fintype.equivFin ↥t) ⟨y, hyt⟩, ?_⟩
  show x ∈ Vf ↑((Fintype.equivFin ↥t).symm ((Fintype.equivFin ↥t) ⟨y, hyt⟩))
  simpa using hxy

/-! ## 拉平坐标卡下的链式法则（`k = 1`）

`extension_exists` 在拉平坐标卡处需要一条链式法则：若 `v ∈ W^{1,p}(Ψ '' (U ∩ V))`
则 `v ∘ Ψ ∈ W^{1,p}(U ∩ V)`（及对 `Ψ.symm` 的逆方向）。`k = 1` 时这条法则
**不需要 Piola 恒等式**，只需「经典链式法则 + 分部积分 + 截断」三步。

本节给出其在 **`v` 为 `C¹`** 时的完整证明（`k = 1`）：

* `ext_integral_comp_of_contDiffOn`：**局部弱导数恒等式**
  `∫ (v∘Φ)·∂ᵢφ = -∫ (Dv(Φ·)·∂ᵢΦ)·φ`，对一切 `tsupport φ ⊆ Ω` 的光滑紧支撑 `φ`；
* `ext_hasWeakDeriv_mul_of_local`：**截断升级** —— 由局部恒等式得到**全空间**的
  `HasWeakDeriv (θ·w) (θ·g + (∂ᵢθ)·w)`（对任意试验函数 `φ`，不再要求其支撑在 `Ω` 内）；
* `ext_hasWeakDeriv_mul_comp_of_contDiffOn`：前两者合成，得到 `θ·(v∘Φ)` 的弱导数；
* `ext_memWkpOn_comp_of_contDiff`：`MemWkpOn` 形式——`v`、`Φ` 整体 `C¹` 时
  `v∘Φ ∈ W^{1,p}(Ω)`（弱导数即经典链式法则，只需两条 `Lᵖ` 归属）。

这三步把「`v` 局部 `C¹`」时的链式法则完全归结为经典分析。一般 `v ∈ W^{1,p}`
的情形还缺「`C^∞` 逼近 + 换元 `Lᵖ` 估计 + 极限」一步，而把 `MemWkpOn` 从截断函数
升回 `v∘Ψ` 自身还需要把 `v∘Ψ` 在 `Ω` 外拼接成全局弱可微函数；两者的精确状态见
`extension_exists` 文档末尾的「2026-11-27 补充」。`k ≥ 2` 还需要 `C^k` 微分同胚下
逐阶导数的链式法则与范数控制。 -/

/-- `Φ` 在开集 `Ω` 上 `C¹`、`v` 在开集 `W` 上 `C¹`、`Φ '' Ω ⊆ W` 时，`v ∘ Φ` 在 `Ω` 上
`C¹`。 -/
theorem ext_contDiffOn_comp {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hv : ContDiffOn ℝ 1 v W) (hW : Set.MapsTo Φ Ω W) :
    ContDiffOn ℝ 1 (fun x => v (Φ x)) Ω :=
  hv.comp hΦ hW

/-- 若 `f` 在开集 `Ω` 上 `C¹`，`θ` 光滑且 `tsupport θ ⊆ Ω`，则 `θ · f` 在全空间 `C¹`。

证明：`x ∈ tsupport θ` 时用乘积法则与 `C¹` 复合（`tsupport θ ⊆ Ω` 保证 `x` 落在 `f`
的 `C¹` 区域内）；`x ∉ tsupport θ` 时 `θ` 在 `x` 的一个邻域内恒为 `0`，故乘积在 `x`
的一个邻域内恒为 `0`，`C¹`。 -/
theorem ext_contDiff_mul_of_contDiffOn {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f θ : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ) (hθs : tsupport θ ⊆ Ω) :
    ContDiff ℝ 1 (fun x => θ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport θ
  · exact (hθ.contDiffAt.of_le (by simp)).mul (hf.contDiffAt (hΩ.mem_nhds (hθs hx)))
  · have hev : ∀ᶠ y in 𝓝 x, θ y = 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hx
    have hzero : (fun y => θ y * f y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hev] with y hy
      simp [hy]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero

/-- **截断复合函数的偏导数公式**：`θ` 的支撑含于 `Φ` 的 `C¹` 定义域 `Ω` 时，
`∂ᵢ(θ · (v∘Φ))(x) = θ(x)·Dv(Φx)∂ᵢΦ(x) + ∂ᵢθ(x)·v(Φx)`。

（在 `x ∈ tsupport θ` 上用乘积法则与经典链式法则 `fderiv_comp_apply`；在
`x ∉ tsupport θ` 上两边都是 `0`，因为 `θ` 与 `∂ᵢθ` 在 `x` 的一个邻域内恒为 `0`。） -/
theorem ext_fderiv_mul_comp {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hW : IsOpen W)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hv : ContDiffOn ℝ 1 v W) (hΦW : Set.MapsTo Φ Ω W)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθs : tsupport θ ⊆ Ω) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun y => θ y * v (Φ y)) x) (EuclideanSpace.single i 1)
      = θ x * ((fderiv ℝ v (Φ x)) ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)))
        + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * v (Φ x) := by
  by_cases hx : x ∈ tsupport θ
  · have hxΩ : x ∈ Ω := hθs hx
    have hdθ : DifferentiableAt ℝ θ x := (hθ.differentiable (by simp)).differentiableAt
    have hdv : DifferentiableAt ℝ (fun y => v (Φ y)) x :=
      (ext_contDiffOn_comp hΦ hv hΦW).contDiffAt (hΩ.mem_nhds hxΩ) |>.differentiableAt (by simp)
    have hchain : (fderiv ℝ (fun y => v (Φ y)) x) (EuclideanSpace.single i 1)
        = (fderiv ℝ v (Φ x)) ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)) :=
      fderiv_comp_apply v Φ x (EuclideanSpace.single i 1)
        ((hv.contDiffAt (hW.mem_nhds (hΦW hxΩ))).differentiableAt (by simp))
        ((hΦ.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by simp))
    rw [fderiv_mul_apply_single i hdθ hdv, hchain]
  · have hev : ∀ᶠ y in 𝓝 x, θ y = 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hx
    have hzero : (fun y => θ y * v (Φ y)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hev] with y hy
      simp [hy]
    have h1 : (fderiv ℝ (fun y => θ y * v (Φ y)) x) (EuclideanSpace.single i 1) = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hzero]
      simp
    have h2 : θ x = 0 := hev.self_of_nhds
    have h3 : (fderiv ℝ θ x) (EuclideanSpace.single i 1) = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hev]
      simp
    rw [h1, h2, h3]
    ring

/-- **`C¹` 情形的链式法则：局部弱导数恒等式**（`k = 1` 链式法则的核心步骤 1）。

`Ω`、`W` 开，`Φ` 在 `Ω` 上 `C¹` 且 `Φ '' Ω ⊆ W`，`v` 在 `W` 上 `C¹`。
则对支撑含于 `Ω` 的光滑紧支撑试验函数 `φ`，
`∫ (v∘Φ)·∂ᵢφ = -∫ (Dv(Φx)·∂ᵢΦ(x))·φ`。

证明：由 `exists_smoothPartitionOfUnity_compact` 取光滑截断 `χ`，使
`χ ≡ 1` 于 `tsupport φ` 的一个开邻域、`tsupport χ ⊆ Ω`。则 `v∘Φ` 在 `χ` 的支撑上
`C¹`，故 `χ·(v∘Φ)` 在全空间 `C¹`（`ext_contDiff_mul_of_contDiffOn`），对它用全空间的
分部积分（`hasWeakDeriv_of_contDiff_one`）。在 `tsupport φ` 上 `χ ≡ 1` 且
`∂ᵢχ ≡ 0`（`χ` 在开集上恒为 `1`），故截断不改变两边的积分。 -/
theorem ext_integral_comp_of_contDiffOn {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hW : IsOpen W)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hv : ContDiffOn ℝ 1 v W) (hΦW : Set.MapsTo Φ Ω W)
    {i : Fin n} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    ∫ x, v (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = -∫ x, ((fderiv ℝ v (Φ x)) ((fderiv ℝ Φ x) (EuclideanSpace.single i 1))) * φ x := by
  classical
  obtain ⟨V, hVo, hKV, hVΩ, χ, hχ, hχc, hχs, hχ0, hχ1, hχV⟩ :=
    exists_smoothPartitionOfUnity_compact hΩ hc.isCompact hsub
  have hF : ContDiff ℝ 1 (fun x => χ x * v (Φ x)) :=
    ext_contDiff_mul_of_contDiffOn hΩ (ext_contDiffOn_comp hΦ hv hΦW) hχ hχs
  have hmain := (hasWeakDeriv_of_contDiff_one hF i).integral_eq_neg hφ hc
  -- 左端：`χ ≡ 1` 于 `tsupport φ`，且 `∂ᵢφ` 在 `tsupport φ` 外为 `0`
  have hleft : ∫ x, (χ x * v (Φ x)) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, v (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [hχV x (hKV hx)]
      ring
    · have hd : (fderiv ℝ φ x) (EuclideanSpace.single i 1) = 0 := by
        rw [fderiv_of_notMem_tsupport ℝ hx]
        simp
      rw [hd]
      ring
  -- 右端：在 `tsupport φ` 上 `∂ᵢ(χ·(v∘Φ)) = Dv(Φx)·∂ᵢΦ(x)`
  have hright : ∫ x, (fderiv ℝ (fun y => χ y * v (Φ y)) x) (EuclideanSpace.single i 1) * φ x
      = ∫ x, ((fderiv ℝ v (Φ x)) ((fderiv ℝ Φ x) (EuclideanSpace.single i 1))) * φ x := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · have hχx : χ x = 1 := hχV x (hKV hx)
      have hdχ : (fderiv ℝ χ x) (EuclideanSpace.single i 1) = 0 := by
        have hev : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
          filter_upwards [hVo.mem_nhds (hKV hx)] with y hy
          exact hχV y hy
        rw [Filter.EventuallyEq.fderiv_eq hev]
        simp
      rw [ext_fderiv_mul_comp hΩ hW hΦ hv hΦW hχ hχs i x, hχx, hdχ]
      ring
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hφ0]
      ring
  rw [hleft, hright] at hmain
  exact hmain

/-- **截断升级**（`k = 1` 链式法则的核心步骤 3）：若 `(w, g)` 在开集 `Ω` 上满足弱导数
的局部恒等式（即对一切紧支撑于 `Ω` 的光滑试验函数 `φ` 有 `∫ w ∂ᵢφ = -∫ g φ`），
则对支撑含于 `Ω` 的光滑截断 `θ`，`θ·w` 的弱导数为 `θ·g + (∂ᵢθ)·w`。

这一步把「局部恒等式」升级为**全空间**的 `HasWeakDeriv`：对一般试验函数 `φ`，
把 `θφ` 与 `φ·∂ᵢθ` 都代入局部恒等式即可（两者都紧支撑于 `Ω`：前者由
`tsupport θ ⊆ Ω`，后者由 `support (∂ᵢθ) ⊆ tsupport θ ⊆ Ω`），再用乘积法则
`∂ᵢ(θφ) = θ∂ᵢφ + (∂ᵢθ)φ` 分配。

可积性假设 `hLIw`、`hLIg` 与 `hIw`、`hIg` 是结论所必需的：`HasWeakDeriv` 的定义里
`LocallyIntegrable` 是显式合取项（否则 Lochner 积分为 0 的退化情形会让定义变成
空条件）。 -/
theorem ext_hasWeakDeriv_mul_of_local {Ω : Set (EuclideanSpace ℝ (Fin n))} (_hΩ : IsOpen Ω)
    {w g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hid : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      ∫ x, w x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = -∫ x, g x * φ x)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθs : tsupport θ ⊆ Ω)
    (hLIw : LocallyIntegrable (fun x => θ x * w x) volume)
    (hLIg : LocallyIntegrable
      (fun x => θ x * g x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * w x) volume)
    (hIw : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → Integrable (fun x => w x * ψ x))
    (hIg : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → Integrable (fun x => g x * ψ x)) :
    HasWeakDeriv (fun x => θ x * w x)
      (fun x => θ x * g x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * w x) i := by
  refine ⟨hLIw, hLIg, ?_⟩
  intro φ hφ hc
  -- `θφ` 与 `φ·∂ᵢθ` 都是紧支撑于 `Ω` 的光滑函数
  have hθφ_cont : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => θ x * φ x) := hθ.mul hφ
  have hθφ_cpt : HasCompactSupport (fun x => θ x * φ x) := hc.mul_left (f := θ) (f' := φ)
  have hθφ_sub : tsupport (fun x => θ x * φ x) ⊆ Ω :=
    (tsupport_mul_subset_left.trans hθs)
  have hψ1_cont : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ (fun y => θ y * φ y) x) (EuclideanSpace.single i 1)) :=
    (hθφ_cont.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const
  have hψ1_cpt : HasCompactSupport
      (fun x => (fderiv ℝ (fun y => θ y * φ y) x) (EuclideanSpace.single i 1)) :=
    hasCompactSupport_fderiv_apply hθφ_cpt _
  have hψ1_sub : tsupport
      (fun x => (fderiv ℝ (fun y => θ y * φ y) x) (EuclideanSpace.single i 1)) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hθφ_sub
  have hψ2_cont : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => φ x * (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
    hφ.mul ((hθ.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const)
  have hψ2_cpt : HasCompactSupport
      (fun x => φ x * (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
    hc.mul_right (f' := fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1))
  have hψ2_sub : tsupport (fun x => φ x * (fderiv ℝ θ x) (EuclideanSpace.single i 1)) ⊆ Ω :=
    (tsupport_mul_subset_right.trans
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1))).trans hθs
  -- 可积性
  have hI1 : Integrable
      (fun x => w x * (fderiv ℝ (fun y => θ y * φ y) x) (EuclideanSpace.single i 1)) :=
    hIw _ hψ1_cont hψ1_cpt hψ1_sub
  have hI2 : Integrable
      (fun x => w x * (φ x * (fderiv ℝ θ x) (EuclideanSpace.single i 1))) :=
    hIw _ hψ2_cont hψ2_cpt hψ2_sub
  have hI3 : Integrable (fun x => g x * (θ x * φ x)) :=
    hIg _ hθφ_cont hθφ_cpt hθφ_sub
  have hI5 : Integrable (fun x => (θ x * g x) * φ x) := by
    refine hI3.congr ?_
    filter_upwards with x
    ring
  have hI6 : Integrable (fun x => ((fderiv ℝ θ x) (EuclideanSpace.single i 1) * w x) * φ x) := by
    refine hI2.congr ?_
    filter_upwards with x
    ring
  -- 逐点乘积法则：`(θw)·∂ᵢφ = w·∂ᵢ(θφ) - w·(φ·∂ᵢθ)`
  have hpt : ∀ x, (θ x * w x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = w x * (fderiv ℝ (fun y => θ y * φ y) x) (EuclideanSpace.single i 1)
        - w x * (φ x * (fderiv ℝ θ x) (EuclideanSpace.single i 1)) := by
    intro x
    have hdθ : DifferentiableAt ℝ θ x := (hθ.differentiable (by simp)).differentiableAt
    have hdφ : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
    rw [fderiv_mul_apply_single i hdθ hdφ]
    ring
  have hkey : ∫ x, w x * (fderiv ℝ (fun y => θ y * φ y) x) (EuclideanSpace.single i 1)
      = -∫ x, g x * (θ x * φ x) := hid _ hθφ_cont hθφ_cpt hθφ_sub
  calc ∫ x, (θ x * w x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x, (w x * (fderiv ℝ (fun y => θ y * φ y) x) (EuclideanSpace.single i 1)
          - w x * (φ x * (fderiv ℝ θ x) (EuclideanSpace.single i 1))) := by
        apply integral_congr_ae
        filter_upwards with x
        exact hpt x
    _ = (∫ x, w x * (fderiv ℝ (fun y => θ y * φ y) x) (EuclideanSpace.single i 1))
          - (∫ x, w x * (φ x * (fderiv ℝ θ x) (EuclideanSpace.single i 1))) :=
        integral_sub hI1 hI2
    _ = (-∫ x, g x * (θ x * φ x))
          - (∫ x, w x * (φ x * (fderiv ℝ θ x) (EuclideanSpace.single i 1))) := by
        rw [hkey]
    _ = -(∫ x, (θ x * g x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * w x) * φ x) := by
        have hcomm : ∫ x, g x * (θ x * φ x) = ∫ x, (θ x * g x) * φ x := by
          apply integral_congr_ae
          filter_upwards with x
          ring
        have hcomm2 : ∫ x, w x * (φ x * (fderiv ℝ θ x) (EuclideanSpace.single i 1))
            = ∫ x, ((fderiv ℝ θ x) (EuclideanSpace.single i 1) * w x) * φ x := by
          apply integral_congr_ae
          filter_upwards with x
          ring
        rw [hcomm, hcomm2]
        have hpt2 : (fun x => (θ x * g x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * w x) * φ x)
            = fun x => (θ x * g x) * φ x
              + ((fderiv ℝ θ x) (EuclideanSpace.single i 1) * w x) * φ x := by
          funext x
          ring
        rw [hpt2, integral_add hI5 hI6]
        ring

/-- **`C¹` 情形的链式法则（全空间弱导数形式，带截断）**：`θ` 光滑、`tsupport θ ⊆ Ω` 时，
`θ·(v∘Φ)` 的弱导数是 `θ·(Dv(Φ·)·∂ᵢΦ) + (∂ᵢθ)·(v∘Φ)`。

这是 `extension_exists` 所需链式法则在「`v` 为 `C¹`」时的完整形式（`k = 1`，
不需要 Piola 恒等式）：由 `ext_contDiff_mul_of_contDiffOn` 知 `θ·(v∘Φ)` 全空间 `C¹`，
其经典偏导数由 `ext_fderiv_mul_comp` 给出，再用 `hasWeakDeriv_of_contDiff_one`。 -/
theorem ext_hasWeakDeriv_mul_comp_of_contDiffOn {Ω W : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hW : IsOpen W)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hv : ContDiffOn ℝ 1 v W) (hΦW : Set.MapsTo Φ Ω W)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθs : tsupport θ ⊆ Ω) (i : Fin n) :
    HasWeakDeriv (fun x => θ x * v (Φ x))
      (fun x => θ x * ((fderiv ℝ v (Φ x)) ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)))
        + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * v (Φ x)) i := by
  have hF : ContDiff ℝ 1 (fun x => θ x * v (Φ x)) :=
    ext_contDiff_mul_of_contDiffOn hΩ (ext_contDiffOn_comp hΦ hv hΦW) hθ hθs
  have h := hasWeakDeriv_of_contDiff_one hF i
  have hfun : (fun x => (fderiv ℝ (fun y => θ y * v (Φ y)) x) (EuclideanSpace.single i 1))
      = fun x => θ x * ((fderiv ℝ v (Φ x)) ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)))
        + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * v (Φ x) :=
    funext fun x => ext_fderiv_mul_comp hΩ hW hΦ hv hΦW hθ hθs i x
  rw [hfun] at h
  exact h

/-- **`k = 1` 链式法则（整体 `C¹` 数据，`MemWkpOn` 形式）**。

若 `v : ℝⁿ → ℝ` 与 `Φ : ℝⁿ → ℝⁿ` 整体 `C¹`，则 `v ∘ Φ` 在 `Ω` 上属于 `W^{1,p}`，
弱导数由经典链式法则 `Dv(Φ·)·∂ᵢΦ` 给出。只需 `v∘Φ` 与其候选导数在 `Ω` 上 `Lʳ`
可积——这两条 `Lᵖ` 归属正是范数估计的内容，本定理不涉及。

这是 `k = 1` 链式法则在「微分同胚整体 `C¹`」时的完整 `MemWkpOn` 版本：
`v∘Φ` 全空间 `C¹`，故其经典导数就是弱导数（`hasWeakDeriv_of_contDiff_one`），
再用 `fderiv_comp_apply` 把 `∂ᵢ(v∘Φ)` 写成 `Dv(Φx)·∂ᵢΦ(x)`。一般
`v ∈ W^{1,p}`（仅在开集上给定）时还缺「`C^∞` 逼近 + 取极限 + 全局化」，
见 `extension_exists` 文档末尾。 -/
theorem ext_memWkpOn_comp_of_contDiff {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : ContDiff ℝ 1 v) (hΦ : ContDiff ℝ 1 Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    (h0 : MemLp (fun x => v (Φ x)) p (volume.restrict Ω))
    (h1 : ∀ i : Fin n, MemLp (fun x => (fderiv ℝ v (Φ x))
      ((fderiv ℝ Φ x) (EuclideanSpace.single i 1))) p (volume.restrict Ω)) :
    MemWkpOn p 1 Ω (fun x => v (Φ x)) := by
  have hcomp : ContDiff ℝ 1 (fun x => v (Φ x)) := hv.comp hΦ
  have hweak : ∀ i : Fin n, HasWeakDeriv (fun x => v (Φ x))
      (fun x => (fderiv ℝ v (Φ x)) ((fderiv ℝ Φ x) (EuclideanSpace.single i 1))) i := by
    intro i
    have h := hasWeakDeriv_of_contDiff_one hcomp i
    have hfun : (fun x => (fderiv ℝ (fun y => v (Φ y)) x) (EuclideanSpace.single i 1))
        = fun x => (fderiv ℝ v (Φ x)) ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)) := by
      funext x
      exact fderiv_comp_apply v Φ x (EuclideanSpace.single i 1)
        ((hv.differentiable (by simp)).differentiableAt)
        ((hΦ.differentiable (by simp)).differentiableAt)
    rwa [hfun] at h
  intro is his
  rcases is with _ | ⟨i, is'⟩
  · exact ⟨_, rfl, h0⟩
  · cases is' with
    | nil => exact ⟨_, ⟨_, rfl, hweak i⟩, h1 i⟩
    | cons j js => exact absurd his (by simp)

/-! ## 扩张定理 -/

/-- **扩张定理**（`theorem:ch05-扩张定理`）。

设 `U` 有界、`∂U` 为 `C^1`、`1 ≤ p ≤ ∞`、`k` 正整数，`u ∈ W^{k,p}(U)`。
则存在 `ū ∈ W^{k,p}(ℝⁿ)` 使 `ū|_U = u`，且 `‖ū‖_{W^{k,p}(ℝⁿ)} ≤ C‖u‖_{W^{k,p}(U)}`。

`TODO(proof)`（按 Evans 的证明顺序，逐块的现状）：

1. **有限拉平覆盖**：`exists_boundaryFlatteningCover`，**已证**；
2. **从属的单位分解**：`exists_smoothPartitionOfUnity_compact`（`Approximation.lean`，
   **已证**）；
3. **半空间的高阶反射**：`exists_reflectHalfSpace_memWkp` **已证**（见文件末尾
   `## 半空间高阶反射：最终组装`）；光滑紧支撑情形另有
   `ext_exists_reflectHalfSpace_memWkp_of_contDiff`；
4. **拉平坐标卡下的链式法则**：需要
   `v ∈ W^{k,p}(Ψ '' (U ∩ V)) → v∘Ψ ∈ W^{k,p}(U ∩ V)`（及其逆方向）。
   `k = 1` 且 `v` 为 `C¹` 的情形**本轮已证**（见 `## 拉平坐标卡下的链式法则`）：
   `ext_integral_comp_of_contDiffOn`（局部恒等式）、
   `ext_hasWeakDeriv_mul_of_local`（截断升级）、
   `ext_hasWeakDeriv_mul_comp_of_contDiffOn`、`ext_memWkpOn_comp_of_contDiff`。
   剩余的只有「一般 `v ∈ W^{1,p}`」一步（`C^∞` 逼近 + 取极限，见下文第 5 条）与
   `k ≥ 2` 的高阶链式法则。范数双侧估计 `wkpENorm` 仍然完全没有
   （本库只有 `ChangeOfVariables.lean` 的 `k = 1` 换元），故本定理的**范数估计**
   部分本轮仍未触及。

**2026-11-27 补充（`k = 1` 链式法则的 `C¹` 情形已证）**：

下游只需要弱形式 `∃ ũ, MemWkpOn p k Set.univ ũ ∧ Set.EqOn ũ u U`（无范数估计）。
本文件已给出该弱形式在 `k = 0`（任意可测 `U`，`ext_extension_exists_zero`）、
闭半空间与开半空间（任意 `k ≥ 1` 与任意 `p`，`ext_extension_exists_halfSpace` /
`ext_extension_exists_halfSpace_open`）下的**完整证明**，并给出零测差集的搬运引理
`memWkpOn_of_null_diff`。

一般有界 `C¹` 区域的剩余缺口归结为**一条**链式法则。设拉平坐标卡
`Ψ : OpenPartialHomeomorph` 满足 `ContDiffOn ℝ 1 Ψ Ψ.source`、
`ContDiffOn ℝ 1 Ψ.symm Ψ.target`、`Ψ '' (U ∩ V) = Ψ.target ∩ {0 < y_t}`（即
`IsC1Boundary` 给出的数据），则需要

```
∀ v, MemWkpOn p k (Ψ '' (U ∩ V)) v → MemWkpOn p k (U ∩ V) (fun x => v (Ψ x))
```

及其逆方向（对 `Ψ.symm` 用同一条）。`k = 1` 时这条路**不需要 Piola 恒等式**。

**本轮已完成**（见 `## 拉平坐标卡下的链式法则（k = 1）`，全部无 `sorry`）：

1. `ext_integral_comp_of_contDiffOn`：**局部弱导数恒等式**。`v` 在 `W` 上 `C¹`、
   `Φ` 在 `Ω` 上 `C¹`、`Φ '' Ω ⊆ W` 时，对一切 `tsupport φ ⊆ Ω` 的光滑紧支撑 `φ`，
   `∫ (v∘Φ)·∂ᵢφ = -∫ (Dv(Φx)·∂ᵢΦ(x))·φ`。证明是「乘紧支撑截断 `χ`（取
   `χ ≡ 1` 于 `tsupport φ` 的邻域、`tsupport χ ⊆ Ω`）+ 全空间分部积分」：
   `χ·(v∘Φ)` 全空间 `C¹`（`ext_contDiff_mul_of_contDiffOn`），对 `χ·(v∘Φ)` 用
   `hasWeakDeriv_of_contDiff_one`；在 `tsupport φ` 上 `χ ≡ 1`、`∂ᵢχ ≡ 0`。
2. `ext_hasWeakDeriv_mul_of_local`：**截断升级**。由上述局部恒等式（对一切
   `tsupport ψ ⊆ Ω` 的 `ψ`）与可积性假设，得到**全空间**的
   `HasWeakDeriv (θ·w) (θ·g + (∂ᵢθ)·w)`（`tsupport θ ⊆ Ω`）：把 `θφ` 与 `φ·∂ᵢθ`
   代入局部恒等式，再用乘积法则分配。注意 `φ·∂ᵢθ` 的支撑由
   `support (∂ᵢθ) ⊆ tsupport θ ⊆ Ω` 保证（`φ` 本身是任意试验函数）。
3. `ext_hasWeakDeriv_mul_comp_of_contDiffOn`：1 与 `ext_contDiff_mul_of_contDiffOn`
   合成的直接推论（`θ·(v∘Φ)` 全空间 `C¹`，经典偏导数由 `ext_fderiv_mul_comp` 给出）。
4. `ext_memWkpOn_comp_of_contDiff`：**`MemWkpOn` 形式**。`v`、`Φ` 整体 `C¹` 时
   `v∘Φ ∈ W^{1,p}(Ω)`（弱导数 = 经典链式法则），只需 `v∘Φ` 与其候选导数在 `Ω` 上
   `Lᵖ` 可积。这是 `k = 1` 链式法则在「微分同胚整体 `C¹`」时的完整陈述。

**仍未完成的部分（精确阻塞）**：

5. **一般 `v ∈ W^{1,p}(W)` 的局部恒等式**（`k = 1` 唯一剩下的分析步骤）。需要
   `Approximation.exists_contDiffOn_approx_memWkp`（已证，要求 `1 ≤ p`、`p ≠ ⊤`）
   给出 `vₖ ∈ C^∞(W)`，使 `eLpNorm (vₖ - v) p (W) → 0` 且
   `eLpNorm (∂ₗvₖ - gₗ) p (W) → 0`（`gₗ` 为 `v` 的弱导数；这些正是 `MemWkpOn p 1 W v`
   的定义数据），对每个 `vₖ` 用第 1 条，再对固定的试验函数 `φ` 取极限：
   `∫ (vₖ∘Φ)∂ᵢφ → ∫ (v∘Φ)∂ᵢφ`、`∫ (Dvₖ(Φ·)∂ᵢΦ)φ → ∫ (g(Φ·)∂ᵢΦ)φ`。
   取极限的**关键技术点**是把 `W` 上的 `Lᵖ` 收敛拉回到 `x ∈ tsupport φ` 上：可用
   `ChangeOfVariables.lintegral_comp_pow_le`（已证）对
   `u := (f · 1_{Φ''K})`（`K = tsupport φ`）得到
   `∫_K |f(Φx)|^p dx ≤ C ∫_{Φ''K} |f|^p`；该引理要求**整个** `Φ.symm.source` 上
   的 Jacobi 行列式有界，故需先把坐标卡限制到 `closure s ⋐ Φ.source`（取
   `s ⊇ K` 开、`closure s` 紧，用 `OpenPartialHomeomorph.restr s`），此时行列式在
   紧集 `closure s` 上连续因而有界。之后 `Lᵖ(K) ⊆ L¹(K)`（`volume K < ∞`、
   `1 ≤ p < ∞`）给出积分收敛。
6. **`Lᵖ` 归属与 `MemWkpOn` 的组装**：对截断后的每一片
   `θ·(v∘Φ)`（`θ ∈ C_c^∞`、`tsupport θ ⊆ Ω`），第 5 条 + 第 2 条
   （`ext_hasWeakDeriv_mul_of_local`）已给出**全空间弱导数**；再补上候选导数的
   `Lᵖ(Ω)` 估计（由第 5 条的换元估计与 `MemWkpOn p 1 W v` 的 `Lᵖ` 数据）即得
   `MemWkpOn p 1 Ω (θ·(v∘Φ))`。

**2026-11-28 进展（块 A 与取极限工具已证；块 B 尚差最后组装）**：

* **块 A 已证**（`ext_quasiMeasurePreserving_chart`）：
  `QuasiMeasurePreserving Φ (volume.restrict Φ.source) (volume.restrict Φ.target)`。
  证明只用 `lintegral_target_eq_lintegral_abs_det_fderiv_mul`（作用于 `Φ.symm`）：
  设 `volume (s ∩ Φ.target) = 0`、`t = Φ ⁻¹' s ∩ Φ.source`，换元给出
  `volume t = ∫⁻_{Φ.target} |det DΦ.symm x| · 1_t(Φ.symm x) ≤ ∫⁻_{s ∩ Φ.target} |det| = 0`。
  **不需要** Jacobi 行列式有界，也**不需要** `Φ.target` 有限测度。
* **取极限工具已证**：
  `ext_eLpNorm_comp_le`（`‖F∘Φ‖_{Lᵖ(Φ.source)} ≤ C^{1/p}·‖F‖_{Lᵖ(Φ.target)}`，被积函数
  只需在 `Φ.target` 上几乎处处强可测）、`ext_clm_apply_eq_sum`
  （`f w = ∑ k, f (single k 1) * w k`）、`ext_tendsto_integral_comp_sub`
  （`F_m → F` 于 `Lᵖ(W)`、`Ψ` 紧支撑含于 `Φ.source` 时 `∫ ((F_m−F)∘Φ)Ψ → 0`）、
  `ext_tendsto_const_mul_zero`（本 rev 的 `Tendsto.mul_const` 实例缺失的替代）。
* **块 B 的精确剩余**（纯组装，无新分析内容）：取
  `Approximation.exists_contDiffOn_approx_memWkp` 给出的 `v_m` 与弱导数 `g_k`
  （`eLpNorm (v_m − v) p W → 0`、`eLpNorm (∂_k v_m − g_k) p W → 0`），对固定的试验函数
  `ψ`（光滑紧支撑、`tsupport ψ ⊆ Ω`）把 `ext_integral_comp_of_contDiffOn` 的恒等式
  `∫ (v_m∘Φ)∂ᵢψ = -∫ (Dv_m(Φ·)·∂ᵢΦ)ψ` 逐项取极限：
  左端用 `ext_tendsto_integral_comp_sub`（`Ψ := ∂ᵢψ`）；右端先用
  `ext_clm_apply_eq_sum` 把 `Dv_m(Φ·)·∂ᵢΦ` 展开成 `∑ k, ∂_k v_m(Φ·)·∂ᵢΦ_k(·)`，
  再对每个 `k` 用 `ext_tendsto_integral_comp_sub`（`Ψ := ∂ᵢΦ_k · ψ`）。
  得到的 `hid` 直接交给已证的 `ext_hasWeakDeriv_mul_of_local`（截断升级）。
  需要的 `Integrable` 拆分由「`v_m` 项连续 + 紧支撑」与
  `hIw` / `hIg` 型假设提供；`LocallyIntegrable` 由 `MemLp`（`p ≥ 1`、紧集上有限测度）提供。

**2026-11-28 第二轮（块 B 已完成：一般 `v ∈ W^{1,p}` 的链式法则已证）**：

* `ext_integral_comp_of_memWkp`（**步骤 5 已证**）：一般 `v ∈ W^{1,p}(W)` 的局部恒等式
  `∫ (v∘Φ)·∂ᵢφ = -∫ (∑_k g_k(Φ·)·∂ᵢΦ_k)·φ`。证明：`exists_contDiffOn_approx_memWkp`
  给出 `v_m` 与 `g_k` 的 `Lᵖ(W)` 逼近；逐 `m` 用 `ext_integral_comp_of_contDiffOn`，再逐项用
  `ext_tendsto_integral_comp`（`ext_tendsto_integral_comp_sub` 的实值形式）取极限；
  逼近定理给出的弱导数与 `g k` 的几乎处处相等由 `ext_hasWeakDeriv_unique_ae` 得到。
* `ext_hasWeakDeriv_mul_comp_of_memWkp`（**步骤 6 已证**）：`tsupport θ ⊆ Ω`、
  `θ` 光滑紧支撑时，`θ·(v∘Φ)` 在全空间有弱导数
  `θ·(∑_k g_k(Φ·)·∂ᵢΦ_k) + (∂ᵢθ)·(v∘Φ)`（`ext_hasWeakDeriv_mul_of_local` + 换元可积性）。

**`extension_exists'`（`k = 1` 存在性形式）的精确剩余**（均为组装，无新分析内容）：

1. **带拉平数据的有限覆盖**：`exists_boundaryFlatteningCover` 目前只给出 `V i ⊆ (Ψ i).source`；
   组装还需 `Ψ i '' (U ∩ V i) = (Ψ i).target ∩ {0 < y_t}`（在该定理的选取处多带一个分量即可）。
2. **从属单位分解**：`exists_smoothPartitionOfUnity_compact`（已证）给出
   `θ₀ + ∑_i θ_i = 1`、`tsupport θ₀ ⊆ U`、`tsupport θ_i ⊆ V i`。
3. **逆方向链式法则**：对每个 `i`，以 `Ψ i` 为卡用步骤 6 得
   `((θ_i·u)∘Ψ i) ∈ W^{1,p}(Ψ i '' (U ∩ V i))`，对它用半空间反射
   `exists_reflectHalfSpace_memWkp`，再以 `Ψ i.symm` 为卡用步骤 6 搬回。
4. **内部片**：`tsupport θ₀ ⊆ U` 时以恒等卡（`restr U`）用步骤 6，零延拓。
5. **拼接**：`MemWkpOn.add`（全空间相加）与逐点 `EqOn`。
6. **坐标卡的行列式界**：步骤 5/6 需要 `∀ y ∈ Φ.target, |det DΦ⁻¹ y| ≤ C` 与
   `volume Φ.target < ⊤`。一般拉平坐标卡不满足（`target` 可能无界），须先限制到
   `s ⊂⊂ Φ.source`（`s` 开、`tsupport ψ ⊆ s`、`closure s` 紧且 `closure s ⊆ Ω`）：
   此时 `Φ '' closure s` 紧，`det DΦ⁻¹` 在其上连续故有界；`Φ '' s` 有界故有限测度。

**一个重要观察（本轮修正）**：`MemWkpOn` 用的是**全空间**弱导数，而
`OpenPartialHomeomorph` 的强制转型在 `source` 外取任意值（mathlib 明确说明这是
「无用数据」），因此对**未截断**的 `v∘Ψ` 无法从局部恒等式推出 `MemWkpOn`。但扩张
定理的每一片本身就是**截断**形式 `θ·(v_j∘Ψ_j)`（`θ ∈ C_c^∞`、
`tsupport θ ⊆ Ψ_j.source`），而截断后 `θ·(v∘Ψ)` 的全局弱导数正是第 2 条所给出的。
所以第 5 条一旦证出，`k = 1` 的 `extension_exists'`（存在性形式，无范数估计）可由
「有限拉平覆盖 + 单位分解 + 半空间反射 `exists_reflectHalfSpace_memWkp` + 第 5/2 条」
组装，**不需要**弱导数的局部化，也不需要全局 `C¹` 复合的链式法则。

**2026-11-28 第三轮（步骤 1、4 已证；其余精确剩余）**：

* **步骤 1 已完成**：`ext_exists_boundaryFlatteningCover_data`（本文件末尾）给出带拉平
  数据的有限覆盖：`V i ⊆ (Ψ i).source`、`ContDiffOn ℝ 1 (Ψ i) (Ψ i).source`、
  `ContDiffOn ℝ 1 (Ψ i).symm (Ψ i).target`、
  `Ψ i '' (U ∩ V i) = (Ψ i).target ∩ {0 < y_t}`。它严格强于
  `exists_boundaryFlatteningCover`：对 `frontier U` 的**子类型**指标抽有限子覆盖，
  故每个卡都来自 `IsC1Boundary` 的定义（不会选到 `refl` 的平凡卡）。
* **步骤 4 已完成**：`ext_memWkpOn_truncation`（本文件末尾）：`1 ≤ p`、
  `u ∈ W^{1,p}(U)`、`θ ∈ C_c^∞`、`tsupport θ ⊆ U` ⟹ `θ·u ∈ W^{1,p}(ℝⁿ)`，其弱导数为
  `θ·∂ᵢu + (∂ᵢθ)·u`（`ext_hasWeakDeriv_mul_of_local`，`Ω := U`）。零延拓的三条工具：
  `ext_eLpNorm_eq_restrict_of_tsupport_subset`（支撑含于 `U` 时 `Lᵖ` 半范数只看 `U`，
  用 `eLpNorm_indicator_eq_eLpNorm_restrict`）、
  `ext_memLp_of_memLp_restrict_of_tsupport_subset`、
  `ext_integrable_of_integrable_restrict_of_tsupport_subset`；另有
  `ext_memLp_mul_of_abs_le`（有界因子乘 `Lᵖ` 元）与 `ext_tsupport_add_subset`。
* **步骤 2 需要修正**：`exists_smoothPartitionOfUnity_compact` 只给出**单个**截断
  函数（`K` 紧、`K ⊆ U` 开、`ζ = 1` 于 `K` 的邻域、`tsupport ζ ⊆ U`），**不是**
  从属于有限开覆盖的单位分解，给不出 `θ₀ + ∑ θ_i = 1`。仍需一次显式构造：
  用含于各 `V i` 的闭球覆盖 `frontier U`，逐个取截断 `χ i`（`= 1` 于这些闭球上），
  再取 `χ₀` 覆盖 `cl(U) \ ⋃` 的剩余紧集（它含于 `U`），令
  `θ i := χ i / (∑ χ)`（分母在 `cl(U)` 的某个邻域上一致有正下界）。
* **仍然缺的两块分析**（不是纯组装，是 `extension_exists'` 的真正阻塞）：
  1. **`C¹` 微分同胚下 `W^{1,p}` 的不变性**：现有
     `ext_hasWeakDeriv_mul_comp_of_memWkp` 要求 `Φ.target ⊆ W`，即 `v` 在**整个**
     `Φ.target` 上已知 `W^{1,p}`；这只够把**目标侧**（半空间侧）的 `W^{1,p}` 函数搬回
     源侧。把 `u ∈ W^{1,p}(U)` 搬到拉平卡的目标侧
     （`u∘Ψ i.symm ∈ W^{1,p}(Ψ i '' (U ∩ V i))`）方向相反，需要该不变性。
     可行路线：`exists_contDiffOn_approx_memWkp` 给出 `C^∞(U)` 逼近，逐项用
     `ext_integral_comp_of_contDiffOn` 的恒等式，再用换元 `Lᵖ` 估计
     `ext_eLpNorm_comp_le` 取极限；仍需 `W^{1,p}` 对弱导数极限的闭性。
  2. **局部（半空间 / 半球的）反射**：`exists_reflectHalfSpace_memWkp` 要求 `u` 在
     **整个**半空间 `{0 ≤ y_t}` 上 `MemWkpOn`；拉平后只知 `u` 在
     `Ψ i.target ∩ {0 < y_t}` 上 `MemWkpOn`。`k = 1` 时局部反射取偶反射
     `v(y) = u(y', |y_t|)` 即可（不需要 Vandermonde 系数），验证时把
     `∫_{y_t<0}` 一侧换元后得对称化试验函数 `Ψ(t) = φ(t) + (…)φ(-t)`，
     它在 `{y_t = 0}` 上为零（`k = 1` 只需奇偶性），故可零延拓成半空间上的
     试验函数并用 `u` 的弱导数恒等式；这与
     `ext_hasWeakDeriv_reflFamily`（整半空间情形）的 (b) 段是同一论证的局部化。
* **其余（步骤 3 的搬回、5、6）**：卡限制到 `s ⊂⊂ Φ.source` 以取得
  `|det DΦ⁻¹|` 的界与 `volume Φ.target < ⊤`、`MemWkpOn.add` 拼接、逐点 `EqOn`，
  确实是纯组装，但依赖上面两块。

`k ≥ 2` 还需要 `C^k` 微分同胚下逐阶导数的链式法则与范数控制
（本库 `CompositionLp` / `ChangeOfVariables` 只到 `k = 1`）。

注：`sobolevIneq.HasExtension`（`SobolevExp.lean`）就是本定理的结论（另加紧支撑），
`sobolevIneq.w1p_estimate` 以它为假设；故本定理一旦证出即可解锁 §6 的
`W^{1,p}` 估计与 §7 的 Rellich–Kondrachov（见 `Compactness.lean`）。 
**2026-11-28 第三轮（(i) 与 (iii) 已证；(ii) 的阻塞已定位为「形式问题」）**：

* **块 (i) 已完成**：`ext_memWkpOn_comp_of_memWkp`（本文件末尾）。设 `Ω` 开、
  `u ∈ W^{1,p}(Ω)`、`Φ` 为双向 `C¹` 的坐标卡、`θ ∈ C_c^∞` 且
  `tsupport θ ⊆ Φ.source ∩ Φ ⁻¹' Ω`，则 `θ·(u∘Φ) ∈ W^{1,p}(ℝⁿ)`，弱导数为
  `θ·(∑_k (∂_k u)(Φ·)·∂ᵢΦ_k) + (∂ᵢθ)·(u∘Φ)`。关键一步：把卡**限制**到
  `s := Φ.source ∩ Φ⁻¹' Ω`（`Φ.restr s`），由 `PartialEquiv.restr_target` 得
  `(Φ.restr s).target = Φ.target ∩ Ω ⊆ Ω`，于是已证的
  `ext_hasWeakDeriv_mul_comp_of_memWkp`（原假设 `Φ.target ⊆ W`）在 `W := Ω` 下可用；
  而 `Φ.restr s` 的强制转型与 `Φ` **定义上相同**（`rfl`），故弱导数正是所要的。
  `Lᵖ` 归属用 `ext_eLpNorm_comp_le`；候选导数的 `Lᵖ` 归属逐 `k` 用
  `IsCompact.exists_bound_of_continuousOn` 在 `tsupport θ` 上界住乘子 `∂ᵢΦ_k`，
  再对有限和用 `eLpNorm_sum_le`。**这是原「精确剩余 1」的完整解答**（需 `p ≠ ⊤`）。
* **块 (iii) 已完成**：`ext_exists_partitionOfUnity_compact`（本文件末尾）。
  原文档所记「步骤 2 需要修正」已解决：真正给出单位分解
  （`N : ℕ`、`j : Fin N → ι`、`θ`，`tsupport (θ k) ⊆ W (j k)`、`∑ θ k = 1` 于紧集 `K`）。
  构造：闭球覆盖 + `exists_smoothPartitionOfUnity_compact` 逐球截断 + 归一化
  `σ := φ / S`（`S = ∑ ζ_k`，`φ = 1` 于 `K` 附近、`tsupport φ ⊆ {S > 0}`），
  `σ` 的全局光滑性由 `contDiffOn_of_locally_contDiffOn` 局部判别给出。
* **块 (ii)（局部反射）仍未完成，且已定位为「形式问题」而非「分析问题」**：
  `exists_reflectHalfSpace_memWkp`（取 `m = 0`）已经给出 `k = 1` 的反射：
  `MemWkpOn p 1 {0 ≤ y_t} v ⟹ ∃ c, MemWkpOn p 1 univ (reflectHalfSpace 0 c v) ∧ EqOn …`。
  问题在于**前提无法满足**：拉平后只知 `v` 在**开**半空间 `T ∩ {0 < y_t}` 上满足弱导数
  恒等式（即块 (i) 给出的形式），而 `MemWkpOn p 1 {0 ≤ y_t} v` 要求 `v` 是**全局**函数
  且**全局**弱导数存在。后者对零延拓型函数等价于迹为零：例如
  `v = 1_H`（`H = {0 ≤ y_t}`、`H^c` 上取 0）的分布导数含界面上的测度 `-δ_{y_t=0}`，
  不可能等于任何函数，故 `MemWkpOn p 1 H 1_H` 为**假**。于是「先拉平、再反射」的
  分解在本库的 `MemWkpOn`（全空间弱导数）语义下无法走通，与 `k` 无关。
  可行修正只有两条，且都归结为同一件事：
  1. 引入「**开集上的局部弱导数**」谓词
     `ExtHasWeakDerivOn u g Ω i := ∀ φ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
       tsupport φ ⊆ Ω → ∫ u ∂ᵢφ = -∫ g φ`（只对支撑落在 `Ω` 内的试验函数要求分部积分），
     把整条链（块 (i)、半空间分部积分、反射）都在该谓词下重做；此时
     `ext_integral_halfspace_eq_neg` 的证明要把截断 `η_k(x) = smoothTransition (k x_t)`
     换成 `smoothTransition (k x_t - 1)`（使 `tsupport (η_k ψ) ⊆ {0 < x_t}`），其余不变。
     工作量约 300–500 行。
  2. 或在**源侧**用分段 `C¹` 对合 `Ξ := Ψ⁻¹ ∘ (y ↦ (y', |y_t|)) ∘ Ψ`（`Ξ = id` 于 `U`、
     另一侧为 `C¹` 微分同胚），直接把 `θ·(u∘Ξ)` 当延拓片；此时需
     「分段 `W^{1,p}` + 界面迹匹配 ⟹ `W^{1,p}`」的粘合引理。`∂U` 是弯曲界面，
     `hasWeakDeriv_piecewise` 只覆盖平直界面，需先经坐标卡拉平——同样回到第 1 条。
  结论：**本库缺少「开集上的局部弱导数」这一层**，而 `MemWkpOn` 的全空间语义
  无法表达拉平后的半空间片，这是 `k = 1` 扩张定理唯一剩下的结构缺口。



**占位说明**：原 `extension_exists` 强陈述已改述为 $k = 1$ 的**存在性形式**，
移入 `ExtensionExists.lean`（名称仍为 `extension_exists`，已完整证明）。

`TODO(statement fixed)`：改述理由 —（1）范数估计部分（`wkpENorm`/`wkpNormReal` 在
$C^1$ 微分同胚下的双侧控制）完全未建立；（2）`k ≥ 2` 需 $C^k$ 微分同胚下的逐阶链式法则，
而本库 `CompositionLp`/`ChangeOfVariables` 只到 $k = 1$；（3）原陈述的
`∀ h : MemWkpOn p k Set.univ ū, ...` 量化形式不便使用。 -/
def extension_existsStrongStatementMoved : Unit := ()

/-- **`W^{1,∞}` 的刻画与范数等价**（`theorem:W1∞的刻画与范数等价`）。

全空间局部 Lipschitz 连续 ⟹ `u ∈ W^{1,∞}(U)`。`U` 有界时，`u` 与其一阶弱导数在
`U` 上的本质界都由 `closure U`（紧）上的 Lipschitz 常数控制。

`TODO(statement fixed)`：原陈述是 `↔`，其「⟹」方向为**假**。反例：取 `n ≥ 1`、
`x₀ ∈ U`、`u = 1_{x₀}`（单点指示函数）。则 `u =ᵐ[volume] 0`，故 `0` 是 `u` 各方向的
弱导数，`MemWkpOn ⊤ 1 U u` 成立；但 `u` 在 `x₀` 附近不连续，因而非局部 Lipschitz。
反向（弱导数本质有界 ⟹ 存在 Lipschitz 代表元）需要 ACL/Rademacher 定理；Mathlib
只有正向的「局部 Lipschitz ⟹ a.e. 可微」（`LocallyLip.ae_differentiableAt`），
没有反向的 ACL 理论。故此处只证明真的方向。

证明：`u` 连续（`LocallyLip.continuous`）；`U` 有界故 `closure U` 紧，`u` 与
`fderiv u` 在 `closure U` 上一致有界，给出 `L^∞` 界；各方向弱导数由
`hasWeakDeriv_fderiv_of_lipschitzOn`（`DifferenceQuotient.lean`，**已证**）给出。

对应笔记 `\label{corollary:ch05-Lipschitz-W1infty}`（`Lipschitz ⟹ W^{1,\infty}`
方向）与 `\label{theorem:ch05-W1infty刻画}` 的 (⟸) 方向。 -/
theorem W1infty_iff_lipschitz_norm [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (_hC1 : IsC1Boundary U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (_hu : LocallyIntegrable u volume)
    (hlip : ∀ x : EuclideanSpace ℝ (Fin n), ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ Metric.ball x ε, ∀ z ∈ Metric.ball x ε, |u y - u z| ≤ C * ‖y - z‖) :
    MemWkpOn ⊤ 1 U u := by
  have hlip' : LocallyLip u := hlip
  have hcont : Continuous u := hlip'.continuous
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hUb.measure_lt_top⟩
  -- `u` 在 `closure U` 上有界
  obtain ⟨M, hM⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
  have huLp : MemLp u ⊤ (volume.restrict U) := by
    refine MemLp.of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    exact hM x ((subset_closure : U ⊆ closure U) hx)
  -- `fderiv u` 在 `closure U` 上一致有界
  obtain ⟨C, hC0, del, hdel, hb⟩ :=
    hlip'.exists_lipschitz_const_of_compact hUb.isCompact_closure
  have hgl : ∀ x ∈ closure U, ‖fderiv ℝ u x‖ ≤ C := by
    intro x hx
    refine norm_fderiv_le_of_lip' ℝ hC0 ?_
    filter_upwards [Metric.ball_mem_nhds x hdel] with y hy
    exact hb x hx y hy
  intro is his
  match is, his with
  | [], _ => exact ⟨u, rfl, huLp⟩
  | [i], _ =>
      refine ⟨fun x => (fderiv ℝ u x) (EuclideanSpace.single i 1),
        ⟨u, rfl, hasWeakDeriv_fderiv_of_lipschitzOn hlip i⟩, ?_⟩
      refine MemLp.of_bound (measurable_fderiv_apply_const ℝ u _).aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
      calc ‖(fderiv ℝ u x) (EuclideanSpace.single i 1)‖
          ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ u x‖ := by rw [PiLp.norm_single, norm_one, mul_one]
        _ ≤ C := hgl x ((subset_closure : U ⊆ closure U) hx)
  | _ :: _ :: _, hh => exact absurd hh (by simp)

/-! ## 几乎处处相等的传递 -/

/-- `HasWeakDerivMulti` 对函数的 a.e. 相等不变（见证只差 a.e. 相等）。 -/
theorem hasWeakDerivMulti_exists_congr_ae {u u' : EuclideanSpace ℝ (Fin n) → ℝ}
    {is : MultiIndex n} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasWeakDerivMulti u is g) (hu : u =ᵐ[volume] u') :
    ∃ g', HasWeakDerivMulti u' is g' ∧ g' =ᵐ[volume] g := by
  induction is generalizing g with
  | nil =>
      exact ⟨u', rfl, by rw [show g = u from h]; exact hu.symm⟩
  | cons i is ih =>
      obtain ⟨h₀, hh₀, hg₀⟩ := h
      obtain ⟨h₁, hh₁, hh₁eq⟩ := ih hh₀
      exact ⟨g, ⟨h₁, hh₁, hg₀.congr hh₁eq.symm Filter.EventuallyEq.rfl⟩,
        Filter.EventuallyEq.rfl⟩

/-- `MemWkpOn` 对函数的 a.e. 相等不变。

注意 `u =ᵐ[volume] u'` 必须是**全空间**的 a.e. 相等：`HasWeakDeriv` 是全空间概念。 -/
theorem memWkpOn_congr_ae {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u u' : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u =ᵐ[volume] u')
    (h : MemWkpOn p k U u) : MemWkpOn p k U u' := by
  intro is his
  obtain ⟨g, hg, hlp⟩ := h is his
  obtain ⟨g', hg', hge⟩ := hasWeakDerivMulti_exists_congr_ae hg hu
  exact ⟨g', hg', MemLp.ae_eq (ae_restrict_of_ae hge.symm) hlp⟩

/-! ## `W^{k,∞}` 的 `C^{k-1,1}` 刻画 -/

/-- **`W^{k,∞}` 的 `C^{k-1,1}` 刻画**（`corollary:Wk∞的Ck-1,1刻画`）。

`u ∈ W^{k,∞}(U)` ⟸ `u` 几乎处处（**全空间**）等于一个 `C^{k-1,1}` 函数 `v`：
`v` 的直到 `k-1` 阶迭代导数都在全空间局部 Lipschitz。

「`∀ α, |α| ≤ k-1 → LocallyLip (iterDeriv v α)`」是 `C^{k-1,1}` 的一种**逐阶**表述：
若 `v ∈ C^{k-1}` 且 `D^{k-1}v` 全空间局部 Lipschitz，则 `|α| ≤ k-2` 时
`iterDeriv v α` 是 `C^1` 的（作为 `C^{k-1}` 的导数），因而局部 Lipschitz，
故上述假设成立。反之该假设直接提供了证明所需的全部正则性（每个 `|α| ≤ k-1`
的迭代导数连续、最高阶局部 Lipschitz），且无需 `ContDiff` 的阶数运算。

`TODO(statement fixed)`：原陈述是 `↔`，右端有三处问题。

* **(⟸) 的 a.e. 相等必须是全空间的**。原写 `=ᵐ[volume.restrict U]`，只约束 `U`
  上的值；而 `HasWeakDeriv` 是全空间概念（试验函数可取支集在 `U` 之外），故 `u` 在
  `U` 外的病态行为（例如不可局部可积）会使 `MemWkpOn ⊤ k U u` 直接为假，而右端仍
  成立。
* **`ContDiffOn` 与 `iterDeriv` 的局部 Lipschitz 性必须是全空间的**。`iterDeriv v α`
  由 `fderiv` 定义、在不可微点取 `0`，故「`iterDeriv v α` 局部 Lipschitz」几乎不限制
  `v`：取 `k = 2`、`v = 1_S`（`S` 为正测度的胖 Cantor 集）、`U = Sᶜ`，则
  `iterDeriv v [i] ≡ 0` 局部 Lipschitz、`v` 在 `U` 上 `C^∞`，但 `v` 不是弱可微的，
  即 `MemWkpOn ⊤ 2 U v` 不成立。
* **(⟹) 方向本身为假**：`MemWkpOn ⊤ k U u` 只控制 `U` 上的 `L^∞` 范数。取 `n = 1`、
  `U = (0,1)`、`u ≡ 0` 于 `U`、`u(t) = t²` 于 `(2,3)`，则 `MemWkpOn ⊤ k U u` 成立
  （弱导数在 `U` 上为 `0`），但不存在全空间 `C^{k-1,1}` 的 `v` 使 `v =ᵐ[volume] u`
  （`v` 须在 `t = 1` 处跳跃）。即便把 `a.e.` 相等加强为全空间，`(⟹)` 仍是
  ACL/Rademacher 定理（弱导数本质有界 ⟹ 存在 `C^{k-1,1}` 代表元），Mathlib 无。
  故此处只保留真的方向。

证明（(⟸)）：对 `|is| ≤ k-1` 用 `hasWeakDeriv_fderiv_of_lipschitzOn`（**已证**）
归纳得 `HasWeakDerivMulti v is (iterDeriv v is)`；最高阶 `|is| = k` 由同一引理给出
`fderiv` 形式的弱导数。`L^∞` 界：低阶由局部 Lipschitz ⟹ 连续，在紧闭包
`closure U` 上取一致界；最高阶用闭包上的 Lipschitz 常数控制 `‖fderiv‖`。最后由
全空间 `v =ᵐ u` 把结论搬到 `u`。

对应笔记 `\label{corollary:ch05-Wkinfty代表元}`、`\label{corollary:ch05-Wkinfty刻画}`
的 (⟸) 方向（`C^{k-1,1}` 代表元 ⟹ `W^{k,\infty}`）。 -/
theorem Wkinfty_iff_ck_lipschitz [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (_hC1 : IsC1Boundary U) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∃ v, v =ᵐ[volume] u ∧
      ∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLip (iterDeriv v α)) :
    MemWkpOn ⊤ k U u := by
  obtain ⟨v, hvae, hlip⟩ := hv
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hUb.measure_lt_top⟩
  -- 连续函数在紧闭包上的 `L^∞` 界
  have hbdd_cont : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Continuous f →
      MemLp f ⊤ (volume.restrict U) := by
    intro f hf
    obtain ⟨M, hM⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    exact hM x ((subset_closure : U ⊆ closure U) hx)
  -- (A) `|is| ≤ k-1`：迭代经典导数就是弱导数
  have hA : ∀ is : MultiIndex n, is.length ≤ k - 1 →
      HasWeakDerivMulti v is (iterDeriv v is) := by
    intro is
    induction is with
    | nil => intro _; exact rfl
    | cons i is ih =>
        intro hlen
        have hlen' : is.length ≤ k - 1 := by
          rw [List.length_cons] at hlen; omega
        exact ⟨iterDeriv v is, ih hlen', by
          rw [iterDeriv_cons]
          exact hasWeakDeriv_fderiv_of_lipschitzOn (hlip is hlen') i⟩
  -- (B) `|is| ≤ k`：每个多重指标都有 `L^∞` 弱导数
  have hB : ∀ is : MultiIndex n, is.length ≤ k →
      ∃ g, HasWeakDerivMulti v is g ∧ MemLp g ⊤ (volume.restrict U) := by
    intro is his
    rcases Nat.lt_or_ge is.length k with hlt | hge
    · have hlen : is.length ≤ k - 1 := by omega
      exact ⟨iterDeriv v is, hA is hlen, hbdd_cont _ (hlip is hlen).continuous⟩
    · have hEq : is.length = k := le_antisymm his hge
      rcases is with _ | ⟨i, is'⟩
      · -- `is = []`，故 `k = 0`：见证就是 `v` 本身
        exact ⟨v, rfl, hbdd_cont v (hlip [] (by rw [List.length_nil]; omega)).continuous⟩
      · have hl : LocallyLip (iterDeriv v is') := hlip is' (by
          rw [List.length_cons] at hEq; omega)
        obtain ⟨C, hC0, del, hdel, hb⟩ :=
          hl.exists_lipschitz_const_of_compact hUb.isCompact_closure
        have hnorm : ∀ x ∈ closure U, ‖fderiv ℝ (iterDeriv v is') x‖ ≤ C := by
          intro x hx
          refine norm_fderiv_le_of_lip' ℝ hC0 ?_
          filter_upwards [Metric.ball_mem_nhds x hdel] with y hy
          exact hb x hx y hy
        refine ⟨fun x => (fderiv ℝ (iterDeriv v is') x) (EuclideanSpace.single i 1),
          ⟨iterDeriv v is', hA is' (by rw [List.length_cons] at hEq; omega),
            hasWeakDeriv_fderiv_of_lipschitzOn hl i⟩, ?_⟩
        refine MemLp.of_bound
          (measurable_fderiv_apply_const ℝ (iterDeriv v is') _).aestronglyMeasurable C ?_
        filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
        calc ‖(fderiv ℝ (iterDeriv v is') x) (EuclideanSpace.single i 1)‖
            ≤ ‖fderiv ℝ (iterDeriv v is') x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (iterDeriv v is') x‖ := by rw [PiLp.norm_single, norm_one, mul_one]
          _ ≤ C := hnorm x ((subset_closure : U ⊆ closure U) hx)
  exact memWkpOn_congr_ae hvae (fun is his => hB is his)


/-! ## 半空间分部积分与剪切换元（一般 `u` 的反射所需的两条解析引理）

本节给出 `exists_reflectHalfSpace_memWkp` 所需的解析引理：

* `ext_integral_halfspace_eq_neg`：**半空间分部积分（边界项消失版）**
* `ext_memLp_comp_extShear` / `ext_integral_comp_extShear`：**剪切下的 `L^p` 换元**（`|det A_a| = a`）
* `extReflFamily`：由相容导数族拼出的反射候选导数族及其 `L^p`、局部可积性
-/



variable {n : ℕ}

section DerivSmoothTransition

/-- `Real.smoothTransition` 的导数在 `(-∞,0)` 上为零。 -/
theorem ext_deriv_smoothTransition_eq_zero_of_neg {s : ℝ} (hs : s < 0) :
    deriv Real.smoothTransition s = 0 := by
  have hev : Real.smoothTransition =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isOpen_Iio (a := (0 : ℝ))).mem_nhds (Set.mem_Iio.mpr hs)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt (Set.mem_Iio.mp hy))
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
  exact (h0.congr_of_eventuallyEq hev).deriv

/-- `Real.smoothTransition` 的导数在 `(1,∞)` 上为零。 -/
theorem ext_deriv_smoothTransition_eq_zero_of_gt_one {s : ℝ} (hs : 1 < s) :
    deriv Real.smoothTransition s = 0 := by
  have hev : Real.smoothTransition =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
    filter_upwards [(isOpen_Ioi (a := (1 : ℝ))).mem_nhds (Set.mem_Ioi.mpr hs)] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt (Set.mem_Ioi.mp hy))
  have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := hasDerivAt_const s 1
  exact (h0.congr_of_eventuallyEq hev).deriv

/-- `deriv Real.smoothTransition` 有界。 -/
theorem ext_exists_bound_deriv_smoothTransition :
    ∃ S : ℝ, ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ S := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max S 0, fun s => ?_⟩
  rcases lt_or_ge s 0 with h | h
  · rw [ext_deriv_smoothTransition_eq_zero_of_neg h, abs_zero]
    exact le_max_right _ _
  rcases le_or_gt s 1 with h1 | h1
  · exact (hS s ⟨h, h1⟩).trans (le_max_left _ _)
  · rw [ext_deriv_smoothTransition_eq_zero_of_gt_one h1, abs_zero]
    exact le_max_right _ _

end DerivSmoothTransition

/-- 紧支撑 `C¹` 函数若在坐标超平面 `{x_t = 0}` 上为零，则被 `M |x_t|` 控制。 -/
theorem ext_abs_le_coord_of_eq_zero_on_hyperplane [NeZero n]
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hcψ : HasCompactSupport ψ) (hψb : ∀ x, x (lastCoord (n := n)) = 0 → ψ x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      |ψ x| ≤ M * |x (lastCoord (n := n))| := by
  have hdf : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨M₀, hM₀⟩ := hcψ.isCompact.exists_bound_of_continuousOn
    (f := fderiv ℝ ψ) hdf.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun x => ?_⟩
  have hbdd : ∀ y : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ ψ y‖ ≤ max M₀ 0 := by
    intro y
    by_cases hy : y ∈ tsupport ψ
    · exact (hM₀ y hy).trans (le_max_left _ _)
    · have hzero : fderiv ℝ ψ y = 0 := by
        have hnb : (tsupport ψ)ᶜ ∈ 𝓝 y := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hy
        have heq : ψ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [hnb] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        rw [heq.fderiv_eq]
        simp
      rw [hzero, norm_zero]
      exact le_max_right _ _
  have hlip : ∀ a b : EuclideanSpace ℝ (Fin n), |ψ a - ψ b| ≤ max M₀ 0 * ‖a - b‖ := by
    intro a b
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ψ) (s := Set.univ)
      (C := max M₀ 0) (fun y _ => hψ.differentiable (by simp) y) (fun y _ => hbdd y)
      convex_univ (Set.mem_univ a) (Set.mem_univ b)
    rw [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] at h
    exact h
  have hx0 : ψ (coordProj (lastCoord (n := n)) x) = 0 :=
    hψb _ (coordProj_coord (lastCoord (n := n)) x)
  have h := hlip x (coordProj (lastCoord (n := n)) x)
  rw [hx0, sub_zero, norm_sub_coordProj] at h
  exact h

/-- **截断截面的极限**：对可积的 `Φ`，`∫ Φ · η(k x_t) → ∫_{x_t ≥ 0} Φ`。 -/
theorem ext_tendsto_integral_smoothTransition_mul [NeZero n]
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : Integrable Φ) :
    Filter.Tendsto
      (fun k : ℕ => ∫ x, Φ x * Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n))))
      Filter.atTop
      (𝓝 (∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}, Φ x)) := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x (lastCoord (n := n))} with hH
  have hHmeas : MeasurableSet H := by
    rw [hH]
    exact measurableSet_le measurable_const (by fun_prop)
  have hnull : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x (lastCoord (n := n)) ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simpa using volume_coordHyperplane_eq_zero (lastCoord (n := n))
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) =>
        Φ x * Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)))) volume := by
    intro k
    exact hΦ.aestronglyMeasurable.mul
      ((Real.smoothTransition.continuous.comp (by fun_prop)).aestronglyMeasurable)
  have hbdd : ∀ k : ℕ, ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      ‖Φ x * Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)))‖ ≤ ‖Φ x‖ := by
    intro k
    filter_upwards with x
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc ‖Φ x‖ * Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n)))
        ≤ ‖Φ x‖ * 1 := by
          gcongr
          exact Real.smoothTransition.le_one _
      _ = ‖Φ x‖ := by ring
  have hlim : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      Filter.Tendsto
        (fun k : ℕ => Φ x * Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n))))
        Filter.atTop (𝓝 (H.indicator Φ x)) := by
    filter_upwards [hnull] with x hx
    have hη : Filter.Tendsto
        (fun k : ℕ => Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n))))
        Filter.atTop (𝓝 (if 0 < x (lastCoord (n := n)) then 1 else 0)) := by
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · have hzero : ∀ k : ℕ,
            Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n))) = 0 := by
          intro k
          exact Real.smoothTransition.zero_of_nonpos (by
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith)
        rw [if_neg (not_lt.mpr hneg.le)]
        exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k => (hzero k).symm)
      · have hev : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ (k : ℝ) * x (lastCoord (n := n)) := by
          have hmul : Filter.Tendsto (fun k : ℕ => (k : ℝ) * x (lastCoord (n := n)))
              Filter.atTop Filter.atTop := by
            simpa [mul_comm] using
              (Filter.Tendsto.const_mul_atTop (f := fun k : ℕ => (k : ℝ)) hpos
                tendsto_natCast_atTop_atTop)
          exact hmul.eventually (Filter.eventually_atTop.2 ⟨1, fun b hb => hb⟩)
        rw [if_pos hpos]
        exact tendsto_const_nhds.congr'
          (hev.mono fun k hk => (Real.smoothTransition.one_of_one_le hk).symm)
    by_cases hpos : 0 < x (lastCoord (n := n))
    · rw [Set.indicator_of_mem (show x ∈ H from by rw [hH]; exact hpos.le)]
      rw [if_pos hpos] at hη
      have h1 : Filter.Tendsto
          (fun k : ℕ => Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n))) * Φ x)
          Filter.atTop (𝓝 (1 * Φ x)) := hη.mul_const (Φ x)
      rw [one_mul] at h1
      refine h1.congr' (Filter.Eventually.of_forall fun k => ?_)
      ring
    · have hneg : x (lastCoord (n := n)) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hx
      rw [Set.indicator_of_notMem (show x ∉ H from by rw [hH]; exact not_le.mpr hneg)]
      rw [if_neg hpos] at hη
      have h1 : Filter.Tendsto
          (fun k : ℕ => Real.smoothTransition ((k : ℝ) * x (lastCoord (n := n))) * Φ x)
          Filter.atTop (𝓝 (0 * Φ x)) := hη.mul_const (Φ x)
      rw [zero_mul] at h1
      refine h1.congr' (Filter.Eventually.of_forall fun k => ?_)
      ring
  have := tendsto_integral_of_dominated_convergence (fun x : EuclideanSpace ℝ (Fin n) => ‖Φ x‖)
    hmeas hΦ.norm hbdd hlim
  rwa [integral_indicator hHmeas] at this

/-- **半空间分部积分（边界项消失版）**。

设 `h : HasWeakDeriv u g i`（全空间弱导数）。对光滑紧支撑的 `ψ`，若

* `i ≠ t`（`t` 为法向坐标），或
* `i = t` 且 `ψ` 在界面 `{x_t = 0}` 上逐点为零，

则 `∫_H u ∂ᵢψ = -∫_H g ψ`，其中 `H = {x | 0 ≤ x_t}`。

证明：令 `η_k(x) = Real.smoothTransition (k x_t)`（`η_k = 0` 于 `t ≤ 0`，`= 1` 于 `t ≥ 1/k`），
对全局光滑紧支撑的 `η_k ψ` 用全空间分部积分；`k → ∞` 时主项由控制收敛取极限，
而边界项 `∫ u ψ ∂_tη_k` 因 `ψ = O(t)` 与 `|t ∂_t η_k|` 有界而由控制收敛趋于零。
（`i ≠ t` 时 `∂_iη_k ≡ 0`，边界项直接消失，是证明中的单独分支。） -/
theorem ext_integral_halfspace_eq_neg [NeZero n]
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hcψ : HasCompactSupport ψ)
    (hψb : i = lastCoord (n := n) → ∀ x, x (lastCoord (n := n)) = 0 → ψ x = 0) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))},
        u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
      = -∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}, g x * ψ x := by
  classical
  set t : Fin n := lastCoord (n := n) with ht
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x t} with hH
  have hHmem : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ H ↔ 0 ≤ x t := by
    intro x; rw [hH]; exact Iff.rfl
  -- 截断函数族
  set F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x => Real.smoothTransition ((k : ℝ) * x t)
    with hF
  have hFcont : ∀ k : ℕ, ContDiff ℝ (↑(⊤ : ℕ∞)) (F k) := by
    intro k
    exact (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.mul (by fun_prop))
  have hFsupp : ∀ k : ℕ, HasCompactSupport (fun x => F k x * ψ x) :=
    fun k => hcψ.mul_left (f := F k)
  have hFderiv : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      (fderiv ℝ (F k) x) (EuclideanSpace.single i 1) =
        if i = t then (k : ℝ) * deriv Real.smoothTransition ((k : ℝ) * x t) else 0 := by
    intro k x
    have hP : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y t)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) t) x := by
      have h1 := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) t) (x := x)
      simpa [PiLp.proj_apply] using h1
    have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => (k : ℝ) * y t)
        ((k : ℝ) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) t)) x := by
      have h2 := hP.const_mul (k : ℝ)
      simpa using h2
    have hηd : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((k : ℝ) * x t)) ((k : ℝ) * x t) :=
      ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt
    have hcomp : HasFDerivAt (F k)
        ((deriv Real.smoothTransition ((k : ℝ) * x t)) •
          ((k : ℝ) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) t))) x := by
      have h3 := hηd.comp_hasFDerivAt x hL
      simpa [hF, Function.comp_def] using h3
    rw [hcomp.fderiv]
    have hsingle : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)).ofLp t
        = if i = t then 1 else 0 := by
      rw [show (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)).ofLp t
          = (if t = i then (1 : ℝ) else 0) by simp]
      by_cases hi : i = t
      · rw [if_pos hi.symm, if_pos hi]
      · rw [if_neg (Ne.symm hi), if_neg hi]
    simp only [ContinuousLinearMap.smul_apply, PiLp.proj_apply, hsingle, smul_eq_mul]
    by_cases hi : i = t
    · rw [if_pos hi, if_pos hi]; ring
    · rw [if_neg hi, if_neg hi]; ring
  have hFprod : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      (fderiv ℝ (fun y => F k y * ψ y) x) (EuclideanSpace.single i 1) =
        F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) +
          ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1) := by
    intro k x
    have h1 : DifferentiableAt ℝ (F k) x := (hFcont k).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ ψ x := hψ.differentiable (by simp) x
    have hmul : HasFDerivAt (fun y => F k y * ψ y)
        (F k x • fderiv ℝ ψ x + ψ x • fderiv ℝ (F k) x) x :=
      h1.hasFDerivAt.mul h2.hasFDerivAt
    rw [hmul.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  -- 逐 `k` 的恒等式
  have hmain : ∀ k : ℕ,
      (∫ x, u x * (F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)))
        + (∫ x, u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)))
      = -(∫ x, g x * (F k x * ψ x)) := by
    intro k
    have h1 := h.integral_eq_neg (φ := fun x => F k x * ψ x) ((hFcont k).mul hψ) (hFsupp k)
    have h2 : (fun x => u x * (fderiv ℝ (fun y => F k y * ψ y) x)
          (EuclideanSpace.single i 1))
        = fun x => u x * (F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))
          + u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)) := by
      funext x
      rw [hFprod k x]
      ring
    have h3 : (fun x => g x * ((fun y => F k y * ψ y) x))
        = fun x => g x * (F k x * ψ x) := rfl
    rw [h2, h3] at h1
    have hInt1 : Integrable
        (fun x => u x * (F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))) :=
      h.1.integrable_smul_right_of_hasCompactSupport
        ((hFcont k).continuous.mul (continuous_fderiv_apply hψ _))
        ((hasCompactSupport_fderiv_apply hcψ _).mul_left (f := F k))
    have hInt2 : Integrable
        (fun x => u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1))) :=
      h.1.integrable_smul_right_of_hasCompactSupport
        (hψ.continuous.mul (continuous_fderiv_apply (hFcont k) _))
        (hcψ.mul_right (f' := fun x => (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)))
    rw [integral_add hInt1 hInt2] at h1
    linarith
  -- 边界项的极限
  have hB : Filter.Tendsto
      (fun k : ℕ => ∫ x, u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)))
      Filter.atTop (𝓝 0) := by
    by_cases hi : i = t
    · -- 边界项：`ψ = O(t)`、`t ∂_tη_k` 有界，故由控制收敛趋于零
      obtain ⟨R, hR⟩ := hcψ.isCompact.isBounded.subset_closedBall
        (0 : EuclideanSpace ℝ (Fin n))
      set R' : ℝ := max R 1 with hR'def
      have hR'1 : (1 : ℝ) ≤ R' := le_max_right _ _
      have hR'pos : (0 : ℝ) < R' + 1 := by linarith
      set b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
        ContDiffBump.mk (R' + 1) (R' + 2) hR'pos (by linarith) with hb
      set χ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => b x with hχ
      have hχsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) χ := by
        simpa [hχ] using b.contDiff (n := ⊤)
      have hχsupp : HasCompactSupport χ := by
        simpa [hχ] using b.hasCompactSupport
      have hχone : ∀ x ∈ tsupport ψ, χ x = 1 := by
        intro x hx
        have hxb : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R' + 1) := by
          have h1 := hR hx
          rw [Metric.mem_closedBall] at h1 ⊢
          have h2 : R ≤ R' := le_max_left _ _
          linarith
        have := b.one_of_mem_closedBall hxb
        simpa [hχ] using this
      obtain ⟨M, hM0, hM⟩ :=
        ext_abs_le_coord_of_eq_zero_on_hyperplane hψ hcψ (fun x hx => hψb hi x hx)
      obtain ⟨S, hS⟩ := ext_exists_bound_deriv_smoothTransition
      have hS0 : 0 ≤ S := le_trans (abs_nonneg _) (hS 0)
      have hInt : Integrable (fun x => u x * χ x) :=
        h.1.integrable_smul_right_of_hasCompactSupport hχsmooth.continuous hχsupp
      have hmeas : ∀ k : ℕ, AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (Fin n) =>
            u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1))) volume := by
        intro k
        exact h.1.aestronglyMeasurable.mul
          (hψ.continuous.mul (continuous_fderiv_apply (hFcont k) _)).aestronglyMeasurable
      have hbdd : ∀ k : ℕ, ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
          ‖u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1))‖
            ≤ (M * S) * ‖u x * χ x‖ := by
        intro k
        filter_upwards with x
        rw [hFderiv k x, if_pos hi]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        by_cases hx : x ∈ tsupport ψ
        · have hχ1 : χ x = 1 := hχone x hx
          have hkey : |ψ x| * ((k : ℝ) * |deriv Real.smoothTransition ((k : ℝ) * x t)|)
              ≤ M * S := by
            set s : ℝ := (k : ℝ) * x t with hs
            rcases lt_or_ge s 0 with hneg | hnonneg
            · rw [ext_deriv_smoothTransition_eq_zero_of_neg hneg, abs_zero, mul_zero, mul_zero]
              exact mul_nonneg hM0 hS0
            rcases le_or_gt s 1 with hle | hgt
            · have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith, hle⟩
              have hkabs : (k : ℝ) * |x t| = |s| := by
                rw [hs, abs_mul, abs_of_nonneg hk0]
              calc |ψ x| * ((k : ℝ) * |deriv Real.smoothTransition s|)
                  ≤ (M * |x t|) * ((k : ℝ) * S) := by
                    have h1 := hM x
                    have h2 := hS s
                    gcongr
                _ = M * S * ((k : ℝ) * |x t|) := by ring
                _ = M * S * |s| := by rw [hkabs]
                _ ≤ M * S * 1 := by
                    have : 0 ≤ M * S := mul_nonneg hM0 hS0
                    gcongr
                _ = M * S := by ring
            · rw [ext_deriv_smoothTransition_eq_zero_of_gt_one hgt, abs_zero, mul_zero, mul_zero]
              exact mul_nonneg hM0 hS0
          rw [hχ1, mul_one]
          calc ‖u x * (ψ x * ((k : ℝ) * deriv Real.smoothTransition ((k : ℝ) * x t)))‖
              = ‖u x‖ * (|ψ x| * ((k : ℝ) * |deriv Real.smoothTransition ((k : ℝ) * x t)|)) := by
                rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
                rw [abs_mul, abs_of_nonneg hk0]
            _ ≤ ‖u x‖ * (M * S) :=
                mul_le_mul_of_nonneg_left hkey (norm_nonneg _)
            _ = M * S * ‖u x‖ := by ring
        · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
          rw [hψ0]
          simp only [zero_mul, mul_zero, norm_zero]
          positivity
      have hlim : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
          Filter.Tendsto
            (fun k : ℕ => u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1)))
            Filter.atTop (𝓝 0) := by
        filter_upwards with x
        by_cases hx0 : x t = 0
        · have hψ0 : ψ x = 0 := hψb hi x hx0
          simp [hψ0]
        · have hev : ∀ᶠ k : ℕ in Filter.atTop,
              (fderiv ℝ (F k) x) (EuclideanSpace.single i 1) = 0 := by
            rcases lt_or_gt_of_ne hx0 with hneg | hpos
            · filter_upwards [Filter.eventually_atTop.2 ⟨1, fun b hb => hb⟩] with k hk
              rw [hFderiv k x, if_pos hi, ext_deriv_smoothTransition_eq_zero_of_neg]
              · ring
              · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                nlinarith
            · have hmul : Filter.Tendsto (fun k : ℕ => (k : ℝ) * x t) Filter.atTop
                  Filter.atTop := by
                simpa [mul_comm] using
                  (Filter.Tendsto.const_mul_atTop (f := fun k : ℕ => (k : ℝ)) hpos
                    tendsto_natCast_atTop_atTop)
              filter_upwards [hmul.eventually_gt_atTop 1] with k hk
              rw [hFderiv k x, if_pos hi, ext_deriv_smoothTransition_eq_zero_of_gt_one]
              · ring
              · exact hk
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with k hk
          rw [hk]
          ring
      have := tendsto_integral_of_dominated_convergence
        (fun x : EuclideanSpace ℝ (Fin n) => (M * S) * ‖u x * χ x‖) hmeas
        (hInt.norm.const_mul (M * S)) hbdd hlim
      simpa using this
    · -- `i ≠ t`：边界项恒为零
      have hzero : ∀ k : ℕ,
          (fun x : EuclideanSpace ℝ (Fin n) =>
            u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1))) = 0 := by
        intro k
        funext x
        rw [hFderiv k x, if_neg hi]
        simp
      have hfun : (fun k : ℕ => ∫ x,
          u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1))) = fun _ => 0 := by
        funext k
        rw [hzero k]
        simp
      rw [hfun]
      exact tendsto_const_nhds
  have hIntA : Integrable
      (fun x => u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
    h.1.integrable_smul_right_of_hasCompactSupport (continuous_fderiv_apply hψ _)
      (hasCompactSupport_fderiv_apply hcψ _)
  have hIntC : Integrable (fun x => g x * ψ x) :=
    h.2.1.integrable_smul_right_of_hasCompactSupport hψ.continuous hcψ
  have hA := ext_tendsto_integral_smoothTransition_mul (n := n) (Φ := fun x =>
    u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) hIntA
  have hC := ext_tendsto_integral_smoothTransition_mul (n := n) (Φ := fun x => g x * ψ x) hIntC
  have hA' : Filter.Tendsto
      (fun k : ℕ => ∫ x, u x * (F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)))
      Filter.atTop (𝓝 (∫ x in H, u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1))) := by
    refine hA.congr' (Filter.Eventually.of_forall fun k => ?_)
    congr 1
    funext x
    ring
  have hC' : Filter.Tendsto (fun k : ℕ => -(∫ x, g x * (F k x * ψ x)))
      Filter.atTop (𝓝 (-(∫ x in H, g x * ψ x))) := by
    have hC0 : Filter.Tendsto (fun k : ℕ => ∫ x, g x * (F k x * ψ x))
        Filter.atTop (𝓝 (∫ x in H, g x * ψ x)) := by
      refine hC.congr' (Filter.Eventually.of_forall fun k => ?_)
      congr 1
      funext x
      ring
    exact hC0.neg
  have hAB : Filter.Tendsto
      (fun k : ℕ => (∫ x, u x * (F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)))
        + (∫ x, u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1))))
      Filter.atTop
      (𝓝 ((∫ x in H, u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) + 0)) :=
    hA'.add hB
  have hAB2 : Filter.Tendsto
      (fun k : ℕ => (∫ x, u x * (F k x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)))
        + (∫ x, u x * (ψ x * (fderiv ℝ (F k) x) (EuclideanSpace.single i 1))))
      Filter.atTop (𝓝 (-(∫ x in H, g x * ψ x))) := by
    refine hC'.congr' (Filter.Eventually.of_forall fun k => ?_)
    exact (hmain k).symm
  have := tendsto_nhds_unique hAB hAB2
  linarith




variable {n : ℕ}


variable {n : ℕ}

/-- 剪切线性映射作为线性等价（`a ≠ 0`）。 -/
noncomputable def extShearEquiv [NeZero n] {a : ℝ} (ha : a ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := extShear a
  invFun := extShear a⁻¹
  map_add' := (extShear a).map_add
  map_smul' := (extShear a).map_smul
  left_inv := extShear_inv_extShear ha
  right_inv := extShear_extShear_inv ha

/-- `{x | 0 ≤ x_t}` 与 `{x | 0 < x_t}` 上的限制测度相同（差一个零测集）。 -/
theorem ext_restrict_le_lt [NeZero n] :
    (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))})
      = volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} := by
  refine Measure.restrict_congr_set ?_
  have hnull : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x (lastCoord (n := n)) ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simpa using volume_coordHyperplane_eq_zero (lastCoord (n := n))
  filter_upwards [hnull] with x hx
  constructor
  · intro h
    rcases lt_or_eq_of_le h with h' | h'
    · exact h'
    · exact absurd h'.symm hx
  · intro h; exact h.le

/-- 剪切下 `L^p` 换元（半空间版）：`w ∈ L^p({t > 0})` 时 `w ∘ A_a ∈ L^p({t < 0})`。

`A_a` 作用为 `x ↦ x - (1+a) x_t e_t`（法向坐标乘 `-a`），它把上半空间双射到下半空间；
换元的测度缩放因子 `|det A_a|⁻¹` 有限且非零，故 `L^p` 可积性不变。 -/
theorem ext_memLp_comp_extShear [NeZero n] {p : ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : MemLp w p (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))})) :
    MemLp (fun x => w (extShear a x)) p
      (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0}) := by
  have ha0 : a ≠ 0 := ha.ne'
  set A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := extShearEquiv ha0 with hAdef
  have hAfun : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = extShear a := rfl
  have hAemb : MeasurableEmbedding (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hAmeas : Measurable (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := hAemb.measurable
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    (LinearEquiv.isUnit_det' A).ne_zero
  have hmap : Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) volume
      = ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hH : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hpre : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}
      = {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} := by
    ext x
    have hx : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x
        = extShear a x := rfl
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hx, extShear_self_coord]
    constructor
    · intro h
      by_contra hc
      have hc' : 0 ≤ x (lastCoord (n := n)) := le_of_not_gt hc
      have h2 : -a * x (lastCoord (n := n)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hc'
      linarith
    · intro h
      exact mul_pos_of_neg_of_neg (by linarith) h
  have hkey : Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
      = ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)))⁻¹| •
          volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} := by
    rw [← hpre, ← Measure.restrict_map hAmeas hH, hmap, Measure.restrict_smul]
  have hctop : ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)))⁻¹| ≠ ∞ := ENNReal.ofReal_ne_top
  change MemLp (w ∘ (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) p
    (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
  rw [← MeasurableEmbedding.memLp_map_measure_iff hAemb, hkey]
  exact MemLp.smul_measure hw hctop



variable {n : ℕ}


/-- 剪切的雅可比行列式：`det A_a = -a`。

在标准正交基 `e₀,…,e_{n-1}` 下 `A_a` 是对角的：`A_a e_i = e_i`（`i ≠ t`）、
`A_a e_t = -a e_t`，故行列式为 `-a`。 -/
theorem extShear_det [NeZero n] (a : ℝ) :
    LinearMap.det (extShear (n := n) a).toLinearMap = -a := by
  classical
  set b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := PiLp.basisFun 2 ℝ (Fin n) with hb
  rw [← LinearMap.det_toMatrix b]
  have hrepr : ∀ (k i : Fin n),
      b.repr (EuclideanSpace.single k (1 : ℝ)) i = if i = k then 1 else 0 := by
    intro k i
    rw [hb, PiLp.basisFun_repr, PiLp.single_apply]
  have hmat : LinearMap.toMatrix b b (extShear a).toLinearMap
      = Matrix.diagonal (fun i => if i = lastCoord (n := n) then -a else 1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hbj : b j = EuclideanSpace.single j 1 := by
      rw [hb]
      exact PiLp.basisFun_apply 2 ℝ (Fin n) j
    have hval : (extShear a).toLinearMap (EuclideanSpace.single j (1 : ℝ))
        = if j = lastCoord (n := n) then (-a) • EuclideanSpace.single j (1 : ℝ)
          else EuclideanSpace.single j (1 : ℝ) := by
      by_cases hj : j = lastCoord (n := n)
      · rw [if_pos hj, hj]
        exact extShear_single_self a
      · rw [if_neg hj]
        exact extShear_single_of_ne a hj
    rw [hbj, hval]
    by_cases hj : j = lastCoord (n := n)
    · rw [if_pos hj, map_smul, Finsupp.smul_apply, hrepr j i]
      by_cases hi : i = j
      · simp only [if_pos hi, if_pos (hi.trans hj), smul_eq_mul, mul_one]
      · simp only [if_neg hi, smul_zero]
    · rw [if_neg hj, hrepr j i]
      by_cases hi : i = j
      · simp only [if_pos hi, if_neg (by rintro h; exact hj (hi.symm.trans h))]
      · simp only [if_neg hi]
  rw [hmat, Matrix.det_diagonal]
  rw [Finset.prod_eq_single (lastCoord (n := n))]
  · simp
  · intro j _ hj
    rw [if_neg hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- 剪切下积分换元（半空间版）：`∫_{x_t<0} F(A_a x) dx = a⁻¹ ∫_{x_t>0} F`。

`A_a` 把 `{x_t > 0}` 双射到 `{x_t < 0}`，`|det A_a| = a`（`extShear_det`），
故换元的雅可比因子为 `a⁻¹`。 -/
theorem ext_integral_comp_extShear [NeZero n] {a : ℝ} (ha : 0 < a)
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IntegrableOn F {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0}, F (extShear a x)
      = a⁻¹ * ∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}, F x := by
  classical
  have ha0 : a ≠ 0 := ha.ne'
  set A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := extShearEquiv ha0 with hAdef
  have hAfun : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = extShear a := rfl
  have hAemb : MeasurableEmbedding (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hAmeas : Measurable (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := hAemb.measurable
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    (LinearEquiv.isUnit_det' A).ne_zero
  have hdetval : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = -a := by
    rw [hAdef]
    exact extShear_det (n := n) a
  have hmap : Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) volume
      = ENNReal.ofReal a⁻¹ • volume := by
    have h0 := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hdet
    rw [hdetval] at h0
    rw [show (⇑(A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = ⇑A from rfl] at h0
    rw [h0]
    congr 1
    rw [abs_inv, abs_neg, abs_of_pos ha]
  have hH : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hpre : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}
      = {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} := by
    ext x
    have hx : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = extShear a x := rfl
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hx, extShear_self_coord]
    constructor
    · intro h
      by_contra hc
      have hc' : 0 ≤ x (lastCoord (n := n)) := le_of_not_gt hc
      have h2 : -a * x (lastCoord (n := n)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hc'
      linarith
    · intro h
      exact mul_pos_of_neg_of_neg (by linarith) h
  have hkey : Measure.map (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})
      = ENNReal.ofReal a⁻¹ •
          volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} := by
    rw [← hpre, ← Measure.restrict_map hAmeas hH, hmap, Measure.restrict_smul]
  have hF' : AEStronglyMeasurable F (Measure.map
      (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (volume.restrict {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0})) := by
    rw [hkey]
    exact hF.aestronglyMeasurable.smul_measure _
  have hmain : ∫ x, F (A x) ∂(volume.restrict {x : EuclideanSpace ℝ (Fin n)
      | x (lastCoord (n := n)) < 0})
      = ∫ y, F y ∂(ENNReal.ofReal a⁻¹ • volume.restrict
        {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}) := by
    rw [← hkey]
    exact (integral_map hAmeas.aemeasurable hF').symm
  rw [show (∫ x in {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0},
      F (extShear a x))
      = ∫ x, F (A x) ∂(volume.restrict {x : EuclideanSpace ℝ (Fin n)
        | x (lastCoord (n := n)) < 0}) from rfl]
  rw [hmain, integral_smul_measure, ENNReal.toReal_ofReal (le_of_lt (inv_pos.mpr ha)),
    smul_eq_mul]



/-- 剪切复合保持局部可积性。 -/
theorem ext_locallyIntegrable_comp_extShear [NeZero n] {a : ℝ} (ha : a ≠ 0)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : LocallyIntegrable w volume) :
    LocallyIntegrable (fun x => w (extShear a x)) volume := by
  rw [locallyIntegrable_iff] at hw ⊢
  intro K hK
  set A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := extShearEquiv ha with hAdef
  have hAfun : (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = extShear a := rfl
  have hAmeas : Measurable (extShear (n := n) a) := (extShear (n := n) a).continuous.measurable
  have hAinj : Function.Injective (extShear (n := n) a) := by
    intro x y hxy
    have h := congrArg (extShear a⁻¹) hxy
    simpa [extShear_inv_extShear ha] using h
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    (LinearEquiv.isUnit_det' A).ne_zero
  have hdetval : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = -a := by
    rw [hAdef]
    exact extShear_det (n := n) a
  have hmap : Measure.map (extShear (n := n) a) volume = ENNReal.ofReal |a|⁻¹ • volume := by
    have h0 := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hdet
    rw [hdetval] at h0
    have habs : |(-a)⁻¹| = |a|⁻¹ := by rw [abs_inv, abs_neg]
    rw [habs] at h0
    exact h0
  have hK' : IsCompact (extShear a '' K) := hK.image (extShear a).continuous
  have hwK : IntegrableOn w (extShear a '' K) volume := hw _ hK'
  have hpre : (extShear (n := n) a) ⁻¹' (extShear (n := n) a '' K) = K :=
    Set.preimage_image_eq K hAinj
  have hres : Measure.map (extShear (n := n) a) (volume.restrict K)
      = ENNReal.ofReal |a|⁻¹ • volume.restrict (extShear (n := n) a '' K) := by
    rw [← hpre, ← Measure.restrict_map hAmeas (s := extShear (n := n) a '' K) hK'.measurableSet,
      hmap, Measure.restrict_smul, hpre]
  have hg : AEStronglyMeasurable w (Measure.map (extShear a) (volume.restrict K)) := by
    rw [hres]
    exact hwK.aestronglyMeasurable.smul_measure _
  change Integrable (w ∘ (extShear (n := n) a)) (volume.restrict K)
  rw [← integrable_map_measure hg hAmeas.aemeasurable]
  rw [hres]
  exact hwK.smul_measure ENNReal.ofReal_ne_top

/-- 反射的候选导数族（一般 `u`）：上支取相容导数 `g is`，下支取各镜像点的加权和。 -/
noncomputable def extReflFamily [NeZero n] (m : ℕ) (c : Fin (m + 1) → ℝ)
    (g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 ≤ x (lastCoord (n := n)) then g is x
  else ∑ j : Fin (m + 1),
    (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
      g is (extShear (((j : ℝ) + 1)⁻¹) x)

/-- 零阶候选导数就是反射函数本身。 -/
theorem ext_extReflFamily_nil [NeZero n] (m : ℕ) (c : Fin (m + 1) → ℝ)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hg0 : g [] = u) :
    extReflFamily m c g [] = reflectHalfSpace m c u := by
  funext x
  simp only [extReflFamily, reflectHalfSpace, List.count_nil, pow_zero, mul_one,
    extShear_apply]
  by_cases hx : 0 ≤ x (lastCoord (n := n))
  · rw [if_pos hx, if_pos hx]
    rw [hg0]
  · rw [if_neg hx, if_neg hx]
    rw [hg0]

/-- 候选导数族的 `L^p` 归属：上半空间用 `g is` 的可积性，下半空间用剪切换元。 -/
theorem ext_memLp_reflFamily [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ} {p : ℝ≥0∞}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n}
    (hg : MemLp (g is) p
      (volume.restrict {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))})) :
    MemLp (extReflFamily m c g is) p volume := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x (lastCoord (n := n))} with hH
  have hHmem : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ H ↔ 0 ≤ x (lastCoord (n := n)) := by
    intro x; rw [hH]; exact Iff.rfl
  have hHmeas : MeasurableSet H := by
    rw [hH]
    exact measurableSet_le measurable_const (by fun_prop)
  have hHc : Hᶜ = {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} := by
    rw [hH]
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hsplit : volume = volume.restrict H + volume.restrict Hᶜ :=
    (Measure.restrict_add_restrict_compl hHmeas).symm
  have hLR : MemLp (fun x : EuclideanSpace ℝ (Fin n) => ∑ j : Fin (m + 1),
      (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
        g is (extShear (((j : ℝ) + 1)⁻¹) x)) p (volume.restrict Hᶜ) := by
    rw [hHc]
    refine memLp_finsetSum _ (fun j _ => ?_)
    have hpos : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
    have hg' : MemLp (g is) p (volume.restrict
        {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}) := by
      rw [← ext_restrict_le_lt]
      exact hg
    exact (ext_memLp_comp_extShear hpos hg').const_mul _
  rw [hsplit, memLp_add_measure]
  constructor
  · refine MemLp.ae_eq ?_ hg
    filter_upwards [ae_restrict_mem hHmeas] with x hx
    simp only [extReflFamily, if_pos ((hHmem x).1 hx)]
  · refine MemLp.ae_eq ?_ hLR
    filter_upwards [ae_restrict_mem hHmeas.compl] with x hx
    simp only [extReflFamily]
    rw [if_neg (fun h => hx ((hHmem x).2 h))]




variable {n : ℕ}

/-- 反射候选族的局部可积性。 -/
theorem ext_locallyIntegrable_reflFamily [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n}
    (hg : LocallyIntegrable (g is) volume) :
    LocallyIntegrable (extReflFamily m c g is) volume := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x (lastCoord (n := n))} with hH
  have hHmem : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ H ↔ 0 ≤ x (lastCoord (n := n)) := by
    intro x; rw [hH]; exact Iff.rfl
  have hHmeas : MeasurableSet H := by
    rw [hH]
    exact measurableSet_le measurable_const (by fun_prop)
  have hF : ∀ j : Fin (m + 1), LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
        g is (extShear (((j : ℝ) + 1)⁻¹) x)) volume := by
    intro j
    have ha : (((j : ℝ) + 1)⁻¹) ≠ 0 := by positivity
    exact LocallyIntegrable.smul (𝕜 := ℝ) (ext_locallyIntegrable_comp_extShear ha hg) _
  have hL : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) => ∑ j : Fin (m + 1),
      (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
        g is (extShear (((j : ℝ) + 1)⁻¹) x)) volume := by
    have hsum : ∀ s : Finset (Fin (m + 1)), LocallyIntegrable
        (fun x : EuclideanSpace ℝ (Fin n) => ∑ j ∈ s,
          (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
            g is (extShear (((j : ℝ) + 1)⁻¹) x)) volume := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (locallyIntegrable_zero :
          LocallyIntegrable (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) volume)
      | insert a s ha ih =>
          have hstep : (fun x : EuclideanSpace ℝ (Fin n) => ∑ j ∈ insert a s,
              (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
                g is (extShear (((j : ℝ) + 1)⁻¹) x))
              = fun x => (c a * (-(((a : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
                  g is (extShear (((a : ℝ) + 1)⁻¹) x)
                + ∑ j ∈ s, (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
                    g is (extShear (((j : ℝ) + 1)⁻¹) x) := by
            funext x
            rw [Finset.sum_insert ha]
          rw [hstep]
          exact (hF a).add ih
    simpa using hsum Finset.univ
  have h1 : LocallyIntegrable (H.indicator (g is)) volume := hg.indicator hHmeas
  have h2 : LocallyIntegrable (Hᶜ.indicator (fun x : EuclideanSpace ℝ (Fin n) =>
      ∑ j : Fin (m + 1),
        (c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))) *
          g is (extShear (((j : ℝ) + 1)⁻¹) x))) volume := hL.indicator hHmeas.compl
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ H
  · rw [Pi.add_apply, Set.indicator_of_mem hx,
      Set.indicator_of_notMem (by simpa using hx), add_zero,
      extReflFamily, if_pos ((hHmem x).1 hx)]
  · rw [Pi.add_apply, Set.indicator_of_notMem hx,
      Set.indicator_of_mem (by simpa using hx), zero_add,
      extReflFamily, if_neg (fun h => hx ((hHmem x).2 h))]



/-! ## 反射步的辅助试验函数 -/

/-- 反射系数 `e_j = c_j · (-1/(j+1))^{a(is)}`，其中 `a(is)` 是 `is` 中法向方向的重数。 -/
noncomputable def extReflCoeff [NeZero n] {m : ℕ} (c : Fin (m + 1) → ℝ)
    (is : MultiIndex n) : Fin (m + 1) → ℝ :=
  fun j => c j * (-(((j : ℝ) + 1)⁻¹)) ^ is.count (lastCoord (n := n))

/-- 反射步的权 `κ_j`：`i` 为法向时取 `-1`，否则取 `j+1`。 -/
noncomputable def extReflKappa [NeZero n] {m : ℕ} (i : Fin n) (j : Fin (m + 1)) : ℝ :=
  if i = lastCoord (n := n) then -1 else ((j : ℝ) + 1)

/-- 反射步的辅助试验函数 `Ψ = φ + ∑_j e_j κ_j (φ ∘ A_j⁻¹)`，
其中 `A_j = extShear (1/(j+1))`、`A_j⁻¹ = extShear (j+1)`。 -/
noncomputable def extReflTest [NeZero n] {m : ℕ} (c : Fin (m + 1) → ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (is : MultiIndex n) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => φ x + ∑ j : Fin (m + 1),
    (extReflCoeff c is j * extReflKappa i j) * φ (extShear (((j : ℝ) + 1)) x)

/-- `extReflFamily` 的展开形式（把系数写成 `extReflCoeff`）。 -/
theorem ext_extReflFamily_apply [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n}
    (x : EuclideanSpace ℝ (Fin n)) :
    extReflFamily m c g is x = if 0 ≤ x (lastCoord (n := n)) then g is x
      else ∑ j : Fin (m + 1),
        extReflCoeff c is j * g is (extShear (((j : ℝ) + 1)⁻¹) x) := by
  simp only [extReflFamily, extReflCoeff]

/-- 反射系数的递推：`e_j(i::is) = e_j(is) · κ_j · (j+1)⁻¹`。

`i = t` 时法向重数增加 1（多乘 `-1/(j+1)`）；`i ≠ t` 时不变（多乘 `(j+1)·(j+1)⁻¹ = 1`）。 -/
theorem ext_reflCoeff_cons [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {is : MultiIndex n} {i : Fin n} (j : Fin (m + 1)) :
    extReflCoeff c (i :: is) j
      = extReflCoeff c is j * extReflKappa i j * (((j : ℝ) + 1)⁻¹) := by
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  by_cases hi : i = lastCoord (n := n)
  · have hc : List.count (lastCoord (n := n)) (i :: is)
        = List.count (lastCoord (n := n)) is + 1 := by
      rw [hi]
      exact List.count_cons_self
    simp only [extReflCoeff, extReflKappa, hc, if_pos hi]
    rw [pow_succ]
    field_simp
  · have hc : List.count (lastCoord (n := n)) (i :: is)
        = List.count (lastCoord (n := n)) is := List.count_cons_of_ne hi
    simp only [extReflCoeff, extReflKappa, hc, if_neg hi]
    field_simp

/-- `Ψ` 光滑。 -/
theorem ext_reflTest_contDiff [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {is : MultiIndex n} {i : Fin n} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (extReflTest c φ is i) := by
  have hterm : ∀ j : Fin (m + 1), ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x : EuclideanSpace ℝ (Fin n) => φ (extShear (((j : ℝ) + 1)) x)) :=
    fun j => hφ.comp (ContinuousLinearMap.contDiff _)
  change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin n) =>
    φ x + ∑ j : Fin (m + 1),
      (extReflCoeff c is j * extReflKappa i j) * φ (extShear (((j : ℝ) + 1)) x))
  refine ContDiff.add hφ (ContDiff.sum (fun j _ => ?_))
  simpa only [smul_eq_mul] using
    ContDiff.const_smul (extReflCoeff c is j * extReflKappa i j) (hterm j)

/-- `Ψ` 紧支撑。 -/
theorem ext_reflTest_hasCompactSupport [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {is : MultiIndex n} {i : Fin n} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcφ : HasCompactSupport φ) :
    HasCompactSupport (extReflTest c φ is i) := by
  have hterm : ∀ j : Fin (m + 1),
      HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) => φ (extShear (((j : ℝ) + 1)) x)) :=
    fun j => ext_hasCompactSupport_comp_shear hcφ (by positivity)
  change HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) =>
    φ x + ∑ j : Fin (m + 1),
      (extReflCoeff c is j * extReflKappa i j) * φ (extShear (((j : ℝ) + 1)) x))
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) =>
      φ x + ∑ j : Fin (m + 1),
        (extReflCoeff c is j * extReflKappa i j) * φ (extShear (((j : ℝ) + 1)) x))
      = (fun x => φ x) + ∑ j : Fin (m + 1), (fun x =>
          (extReflCoeff c is j * extReflKappa i j) * φ (extShear (((j : ℝ) + 1)) x)) := by
    funext x
    simp only [Finset.sum_apply, Pi.add_apply]
  rw [hfun]
  exact hcφ.add (ext_hasCompactSupport_finset_sum _ (fun j _ =>
    ext_hasCompactSupport_const_mul (hterm j) _))

/-- 界面 `{x_t = 0}` 上 `Ψ = 0`（`i = t` 时）：Vandermonde 条件 `∑_j e_j = 1`。 -/
theorem ext_reflTest_eq_zero_on_hyperplane [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {is : MultiIndex n} {i : Fin n} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    (hlen : is.length ≤ m) (hi : i = lastCoord (n := n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x (lastCoord (n := n)) = 0) :
    extReflTest c φ is i x = 0 := by
  have hfix : ∀ j : Fin (m + 1), extShear (((j : ℝ) + 1)) x = x :=
    fun j => extShear_eq_of_coord_zero _ hx
  have hkappa : ∀ j : Fin (m + 1), extReflKappa i j = -1 := by
    intro j
    simp only [extReflKappa, if_pos hi]
  have he1 : ∑ j : Fin (m + 1), extReflCoeff c is j = 1 :=
    hmatch _ (le_trans List.count_le_length hlen)
  have hsum : ∑ j : Fin (m + 1),
      (extReflCoeff c is j * extReflKappa i j) * φ (extShear (((j : ℝ) + 1)) x)
      = -(∑ j : Fin (m + 1), extReflCoeff c is j) * φ x := by
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => ?_),
      ← Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [hfix j, hkappa j]
    ring
  change φ x + ∑ j : Fin (m + 1),
      (extReflCoeff c is j * extReflKappa i j) * φ (extShear (((j : ℝ) + 1)) x) = 0
  rw [hsum, he1]
  ring

/-! ## Ψ 的方向导数 -/

/-- 剪切复合沿法向的 deriv：∂_t (φ ∘ A_b) = -b · (∂_t φ) ∘ A_b。 -/
theorem ext_fderiv_comp_extShear_self [NeZero n]
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun z => φ (extShear b z)) x) (EuclideanSpace.single (lastCoord (n := n)) 1)
      = -b * (fderiv ℝ φ (extShear b x)) (EuclideanSpace.single (lastCoord (n := n)) 1) := by
  have h := ext_fderiv_const_mul_comp_shear (n := n) hφ b 1 x
    (EuclideanSpace.single (lastCoord (n := n)) 1)
  simp only [one_mul] at h
  rw [h, extShear_single_self, ContinuousLinearMap.map_smul, smul_eq_mul]

/-- 剪切复合沿切向的 deriv：i ≠ t 时 ∂_i (φ ∘ A_b) = (∂_i φ) ∘ A_b。 -/
theorem ext_fderiv_comp_extShear_of_ne [NeZero n]
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (b : ℝ)
    {i : Fin n} (hi : i ≠ lastCoord (n := n)) (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (fun z => φ (extShear b z)) x) (EuclideanSpace.single i 1)
      = (fderiv ℝ φ (extShear b x)) (EuclideanSpace.single i 1) := by
  have h := ext_fderiv_const_mul_comp_shear (n := n) hφ b 1 x (EuclideanSpace.single i 1)
  simp only [one_mul] at h
  rw [h, extShear_single_of_ne b hi]

/-- **Ψ 的方向导数**：∂_i Ψ = ∂_i φ + ∑_j e_j (j+1) (∂_i φ) ∘ A_j⁻¹。

两种情形统一：i = t 时 κ_j = -1 抵消 ∂_t (φ ∘ A_j⁻¹) 的因子 -(j+1)；
i ≠ t 时 κ_j = j+1 与 (j+1)⁻¹ 抵消。 -/
theorem ext_fderiv_extReflTest [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {is : MultiIndex n} {i : Fin n} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (extReflTest c φ is i) x) (EuclideanSpace.single i 1)
      = (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        + ∑ j : Fin (m + 1), extReflCoeff c is j * ((j : ℝ) + 1) *
            (fderiv ℝ φ (extShear (((j : ℝ) + 1)) x)) (EuclideanSpace.single i 1) := by
  have hstep : ∀ j : Fin (m + 1), HasFDerivAt
      (fun z => (extReflCoeff c is j * extReflKappa i j) * φ (extShear (((j : ℝ) + 1)) z))
      ((extReflCoeff c is j * extReflKappa i j) •
        ((fderiv ℝ φ (extShear (((j : ℝ) + 1)) x)).comp (extShear (((j : ℝ) + 1))))) x := by
    intro j
    have hd : DifferentiableAt ℝ φ (extShear (((j : ℝ) + 1)) x) :=
      hφ.differentiable (by simp) _
    exact (hd.hasFDerivAt.comp x
      (ContinuousLinearMap.hasFDerivAt (extShear (((j : ℝ) + 1))))).const_mul _
  have hsum : HasFDerivAt (fun z => ∑ j : Fin (m + 1),
      (extReflCoeff c is j * extReflKappa i j) * φ (extShear (((j : ℝ) + 1)) z))
      (∑ j : Fin (m + 1), (extReflCoeff c is j * extReflKappa i j) •
        ((fderiv ℝ φ (extShear (((j : ℝ) + 1)) x)).comp (extShear (((j : ℝ) + 1))))) x := by
    have h := HasFDerivAt.sum (u := Finset.univ) (fun j _ => hstep j)
    convert h using 1
    funext z
    rw [Finset.sum_apply]
  have htotal : HasFDerivAt (extReflTest c φ is i)
      (fderiv ℝ φ x + ∑ j : Fin (m + 1), (extReflCoeff c is j * extReflKappa i j) •
        ((fderiv ℝ φ (extShear (((j : ℝ) + 1)) x)).comp (extShear (((j : ℝ) + 1))))) x :=
    (hφ.differentiable (by simp) x).hasFDerivAt.add hsum
  rw [htotal.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hb : ((j : ℝ) + 1) ≠ 0 := by positivity
  by_cases hi : i = lastCoord (n := n)
  · subst hi
    have hk : extReflKappa (lastCoord (n := n)) j = -1 := by simp [extReflKappa]
    rw [hk, extShear_single_self, ContinuousLinearMap.map_smul, smul_eq_mul]
    ring
  · have hk : extReflKappa i j = ((j : ℝ) + 1) := by simp [extReflKappa, hi]
    rw [hk, extShear_single_of_ne (((j : ℝ) + 1)) hi]

/-! ## 拼接：∫ G is · ∂_iφ = ∫_H (g is) · ∂_iΨ -/

/-- 上半支与下半支的积分拼接：把 extReflFamily 在 Hᶜ 上的剪切换元搬回 H。

这是 HasWeakDeriv 验证中「第一半」：左边对 G is 积分、右边对相容导数 g is 积分。 -/
theorem ext_integral_reflFamily [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n} {i : Fin n}
    (hchain : HasWeakDeriv (g is) (g (i :: is)) i) (_hlen : is.length ≤ m)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hcφ : HasCompactSupport φ) :
    ∫ x, extReflFamily m c g is x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = ∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))},
          g is x * (fderiv ℝ (extReflTest c φ is i) x) (EuclideanSpace.single i 1) := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x (lastCoord (n := n))} with hH
  have hHmem : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ H ↔ 0 ≤ x (lastCoord (n := n)) := by
    intro x; rw [hH]; exact Iff.rfl
  have hHmeas : MeasurableSet H := by
    rw [hH]
    exact measurableSet_le measurable_const (by fun_prop)
  have hHc : Hᶜ = {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} := by
    rw [hH]
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)
    with hF
  have hFcont : Continuous F := continuous_fderiv_apply hφ _
  have hFsupp : HasCompactSupport F := hasCompactSupport_fderiv_apply hcφ _
  have hΨderiv : ∀ x, (fderiv ℝ (extReflTest c φ is i) x) (EuclideanSpace.single i 1)
      = F x + ∑ j : Fin (m + 1), extReflCoeff c is j * ((j : ℝ) + 1) *
          F (extShear (((j : ℝ) + 1)) x) := by
    intro x
    rw [ext_fderiv_extReflTest hφ x]
  -- 全局可积性
  have hLI : LocallyIntegrable (extReflFamily m c g is) volume :=
    ext_locallyIntegrable_reflFamily hchain.1
  have hIntAll : Integrable (fun x => extReflFamily m c g is x * F x) volume :=
    hLI.integrable_smul_right_of_hasCompactSupport hFcont hFsupp
  -- 逐项：(g is) ∘ A_j 与 F 的乘积可积
  have hIntTerm : ∀ j : Fin (m + 1), IntegrableOn
      (fun x => extReflCoeff c is j * ((g is) (extShear (((j : ℝ) + 1)⁻¹) x) * F x))
      Hᶜ volume := by
    intro j
    have hLIj : LocallyIntegrable
        (fun x => (g is) (extShear (((j : ℝ) + 1)⁻¹) x)) volume :=
      ext_locallyIntegrable_comp_extShear (by positivity) hchain.1
    exact ((hLIj.integrable_smul_right_of_hasCompactSupport hFcont hFsupp).const_mul _).integrableOn
  -- 在 H 上 G is = g is
  have hHae : (fun x => extReflFamily m c g is x * F x) =ᵐ[volume.restrict H]
      (fun x => g is x * F x) := by
    filter_upwards [ae_restrict_mem hHmeas] with x hx
    rw [ext_extReflFamily_apply, if_pos ((hHmem x).1 hx)]
  -- 在 Hᶜ 上展开为有限和
  have hHcae : (fun x => extReflFamily m c g is x * F x) =ᵐ[volume.restrict Hᶜ]
      (fun x => ∑ j : Fin (m + 1),
        extReflCoeff c is j * ((g is) (extShear (((j : ℝ) + 1)⁻¹) x) * F x)) := by
    filter_upwards [ae_restrict_mem hHmeas.compl] with x hx
    have hx' : ¬ (0 ≤ x (lastCoord (n := n))) := fun h => hx ((hHmem x).2 h)
    rw [ext_extReflFamily_apply, if_neg hx']
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  -- 逐项换元
  have hsub : ∀ j : Fin (m + 1),
      ∫ x in Hᶜ, extReflCoeff c is j * ((g is) (extShear (((j : ℝ) + 1)⁻¹) x) * F x)
        = extReflCoeff c is j * ((j : ℝ) + 1) *
            (∫ x in H, g is x * F (extShear (((j : ℝ) + 1)) x)) := by
    intro j
    have hbj : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hcomp : Continuous (fun y : EuclideanSpace ℝ (Fin n) => F (extShear (((j : ℝ) + 1)) y)) :=
      hFcont.comp (extShear _).continuous
    have hsupp : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) =>
        F (extShear (((j : ℝ) + 1)) y)) :=
      ext_hasCompactSupport_comp_shear hFsupp hbj
    have hInt : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) =>
        g is y * F (extShear (((j : ℝ) + 1)) y))
        {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} volume :=
      (hchain.1.integrable_smul_right_of_hasCompactSupport hcomp hsupp).integrableOn
    rw [hHc, integral_const_mul]
    have hcongr : (fun x => (g is) (extShear (((j : ℝ) + 1)⁻¹) x) * F x)
        = (fun x => (fun y => g is y * F (extShear (((j : ℝ) + 1)) y))
            (extShear (((j : ℝ) + 1)⁻¹) x)) := by
      funext x
      simp only
      rw [extShear_extShear_inv hbj]
    rw [hcongr, ext_integral_comp_extShear (a := ((j : ℝ) + 1)⁻¹) (by positivity) hInt]
    rw [inv_inv, ← ext_restrict_le_lt]
    ring
  have hHcSum : ∫ x in Hᶜ, extReflFamily m c g is x * F x
      = ∑ j : Fin (m + 1), extReflCoeff c is j * ((j : ℝ) + 1) *
          ∫ x in H, g is x * F (extShear (((j : ℝ) + 1)) x) := by
    rw [integral_congr_ae hHcae, integral_finsetSum _ (fun j _ => hIntTerm j)]
    exact Finset.sum_congr rfl (fun j _ => hsub j)
  -- 线性性：∫_H (g is) ∂Ψ = ∫_H (g is) F + ∑ ...
  have hIntF : IntegrableOn (fun x => g is x * F x) H volume :=
    (hchain.1.integrable_smul_right_of_hasCompactSupport hFcont hFsupp).integrableOn
  have hIntD : ∀ j : Fin (m + 1), IntegrableOn
      (fun x => extReflCoeff c is j * ((j : ℝ) + 1) * (g is x * F (extShear (((j : ℝ) + 1)) x)))
      H volume := by
    intro j
    have hbj : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hcomp : Continuous (fun y : EuclideanSpace ℝ (Fin n) => F (extShear (((j : ℝ) + 1)) y)) :=
      hFcont.comp (extShear _).continuous
    have hsupp : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) =>
        F (extShear (((j : ℝ) + 1)) y)) :=
      ext_hasCompactSupport_comp_shear hFsupp hbj
    exact ((hchain.1.integrable_smul_right_of_hasCompactSupport hcomp hsupp).const_mul _).integrableOn
  have hfun : (fun x => g is x * (fderiv ℝ (extReflTest c φ is i) x)
        (EuclideanSpace.single i 1))
      = (fun x => g is x * F x + ∑ j : Fin (m + 1),
          extReflCoeff c is j * ((j : ℝ) + 1) * (g is x * F (extShear (((j : ℝ) + 1)) x))) := by
    funext x
    rw [hΨderiv x, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hlin : ∫ x in H, g is x * (fderiv ℝ (extReflTest c φ is i) x)
        (EuclideanSpace.single i 1)
      = (∫ x in H, g is x * F x)
        + ∑ j : Fin (m + 1), extReflCoeff c is j * ((j : ℝ) + 1) *
            (∫ x in H, g is x * F (extShear (((j : ℝ) + 1)) x)) := by
    rw [hfun, integral_add hIntF (integrable_finsetSum _ (fun j _ => hIntD j)),
      integral_finsetSum _ (fun j _ => hIntD j)]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [integral_const_mul])
  -- 综合
  have hsplit : ∫ x, extReflFamily m c g is x * F x
      = (∫ x in H, extReflFamily m c g is x * F x)
        + ∫ x in Hᶜ, extReflFamily m c g is x * F x := by
    have h := integral_add_measure (μ := volume.restrict H) (ν := volume.restrict Hᶜ)
      (f := fun x => extReflFamily m c g is x * F x)
      hIntAll.integrableOn hIntAll.integrableOn
    rw [Measure.restrict_add_restrict_compl (μ := volume) hHmeas] at h
    exact h
  rw [hsplit, integral_congr_ae hHae, hHcSum]
  rw [hlin]

/-- extReflTest 的展开形式。 -/
theorem ext_extReflTest_apply [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {is : MultiIndex n} {i : Fin n} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    extReflTest c φ is i x = φ x + ∑ j : Fin (m + 1),
      (extReflCoeff c is j * extReflKappa i j) * φ (extShear (((j : ℝ) + 1)) x) := rfl

/-- 下半支的积分拼接：∫ G (i::is) · φ = ∫_H (g (i::is)) · Ψ。 -/
theorem ext_integral_reflFamily_succ [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n} {i : Fin n}
    (hchain : HasWeakDeriv (g is) (g (i :: is)) i) (_hlen : is.length ≤ m)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hcφ : HasCompactSupport φ) :
    ∫ x, extReflFamily m c g (i :: is) x * φ x
      = ∫ x in {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))},
          g (i :: is) x * extReflTest c φ is i x := by
  classical
  set H : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x (lastCoord (n := n))} with hH
  have hHmem : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ H ↔ 0 ≤ x (lastCoord (n := n)) := by
    intro x; rw [hH]; exact Iff.rfl
  have hHmeas : MeasurableSet H := by
    rw [hH]
    exact measurableSet_le measurable_const (by fun_prop)
  have hHc : Hᶜ = {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < 0} := by
    rw [hH]
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hLI : LocallyIntegrable (extReflFamily m c g (i :: is)) volume :=
    ext_locallyIntegrable_reflFamily hchain.2.1
  have hIntAll : Integrable (fun x => extReflFamily m c g (i :: is) x * φ x) volume :=
    hLI.integrable_smul_right_of_hasCompactSupport hφ.continuous hcφ
  have hIntTerm : ∀ j : Fin (m + 1), IntegrableOn
      (fun x => extReflCoeff c (i :: is) j *
        ((g (i :: is)) (extShear (((j : ℝ) + 1)⁻¹) x) * φ x)) Hᶜ volume := by
    intro j
    have hLIj : LocallyIntegrable
        (fun x => (g (i :: is)) (extShear (((j : ℝ) + 1)⁻¹) x)) volume :=
      ext_locallyIntegrable_comp_extShear (by positivity) hchain.2.1
    exact ((hLIj.integrable_smul_right_of_hasCompactSupport hφ.continuous hcφ).const_mul _).integrableOn
  have hHae : (fun x => extReflFamily m c g (i :: is) x * φ x) =ᵐ[volume.restrict H]
      (fun x => g (i :: is) x * φ x) := by
    filter_upwards [ae_restrict_mem hHmeas] with x hx
    rw [ext_extReflFamily_apply, if_pos ((hHmem x).1 hx)]
  have hHcae : (fun x => extReflFamily m c g (i :: is) x * φ x) =ᵐ[volume.restrict Hᶜ]
      (fun x => ∑ j : Fin (m + 1), extReflCoeff c (i :: is) j *
        ((g (i :: is)) (extShear (((j : ℝ) + 1)⁻¹) x) * φ x)) := by
    filter_upwards [ae_restrict_mem hHmeas.compl] with x hx
    have hx' : ¬ (0 ≤ x (lastCoord (n := n))) := fun h => hx ((hHmem x).2 h)
    rw [ext_extReflFamily_apply, if_neg hx']
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hsub : ∀ j : Fin (m + 1),
      ∫ x in Hᶜ, extReflCoeff c (i :: is) j *
          ((g (i :: is)) (extShear (((j : ℝ) + 1)⁻¹) x) * φ x)
        = extReflCoeff c is j * extReflKappa i j *
            (∫ x in H, g (i :: is) x * φ (extShear (((j : ℝ) + 1)) x)) := by
    intro j
    have hbj : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hcomp : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        φ (extShear (((j : ℝ) + 1)) y)) :=
      hφ.continuous.comp (extShear _).continuous
    have hsupp : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) =>
        φ (extShear (((j : ℝ) + 1)) y)) :=
      ext_hasCompactSupport_comp_shear hcφ hbj
    have hInt : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) =>
        g (i :: is) y * φ (extShear (((j : ℝ) + 1)) y))
        {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} volume :=
      (hchain.2.1.integrable_smul_right_of_hasCompactSupport hcomp hsupp).integrableOn
    rw [hHc, integral_const_mul]
    have hcongr : (fun x => (g (i :: is)) (extShear (((j : ℝ) + 1)⁻¹) x) * φ x)
        = (fun x => (fun y => g (i :: is) y * φ (extShear (((j : ℝ) + 1)) y))
            (extShear (((j : ℝ) + 1)⁻¹) x)) := by
      funext x
      simp only
      rw [extShear_extShear_inv hbj]
    rw [hcongr, ext_integral_comp_extShear (a := ((j : ℝ) + 1)⁻¹) (by positivity) hInt]
    rw [inv_inv, ← ext_restrict_le_lt, ← hH, ext_reflCoeff_cons (c := c) (i := i) (is := is) j]
    field_simp
  have hHcSum : ∫ x in Hᶜ, extReflFamily m c g (i :: is) x * φ x
      = ∑ j : Fin (m + 1), extReflCoeff c is j * extReflKappa i j *
          (∫ x in H, g (i :: is) x * φ (extShear (((j : ℝ) + 1)) x)) := by
    rw [integral_congr_ae hHcae, integral_finsetSum _ (fun j _ => hIntTerm j)]
    exact Finset.sum_congr rfl (fun j _ => hsub j)
  have hIntF : IntegrableOn (fun x => g (i :: is) x * φ x) H volume :=
    (hchain.2.1.integrable_smul_right_of_hasCompactSupport hφ.continuous hcφ).integrableOn
  have hIntD : ∀ j : Fin (m + 1), IntegrableOn
      (fun x => extReflCoeff c is j * extReflKappa i j *
        (g (i :: is) x * φ (extShear (((j : ℝ) + 1)) x))) H volume := by
    intro j
    have hbj : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hcomp : Continuous (fun y : EuclideanSpace ℝ (Fin n) =>
        φ (extShear (((j : ℝ) + 1)) y)) :=
      hφ.continuous.comp (extShear _).continuous
    have hsupp : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) =>
        φ (extShear (((j : ℝ) + 1)) y)) :=
      ext_hasCompactSupport_comp_shear hcφ hbj
    exact ((hchain.2.1.integrable_smul_right_of_hasCompactSupport hcomp hsupp).const_mul _).integrableOn
  have hfun : (fun x => g (i :: is) x * extReflTest c φ is i x)
      = (fun x => g (i :: is) x * φ x + ∑ j : Fin (m + 1),
          extReflCoeff c is j * extReflKappa i j *
            (g (i :: is) x * φ (extShear (((j : ℝ) + 1)) x))) := by
    funext x
    rw [ext_extReflTest_apply, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hlin : ∫ x in H, g (i :: is) x * extReflTest c φ is i x
      = (∫ x in H, g (i :: is) x * φ x)
        + ∑ j : Fin (m + 1), extReflCoeff c is j * extReflKappa i j *
            (∫ x in H, g (i :: is) x * φ (extShear (((j : ℝ) + 1)) x)) := by
    rw [hfun, integral_add hIntF (integrable_finsetSum _ (fun j _ => hIntD j)),
      integral_finsetSum _ (fun j _ => hIntD j)]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [integral_const_mul])
  have hsplit : ∫ x, extReflFamily m c g (i :: is) x * φ x
      = (∫ x in H, extReflFamily m c g (i :: is) x * φ x)
        + ∫ x in Hᶜ, extReflFamily m c g (i :: is) x * φ x := by
    have h := integral_add_measure (μ := volume.restrict H) (ν := volume.restrict Hᶜ)
      (f := fun x => extReflFamily m c g (i :: is) x * φ x)
      hIntAll.integrableOn hIntAll.integrableOn
    rw [Measure.restrict_add_restrict_compl (μ := volume) hHmeas] at h
    exact h
  rw [hsplit, integral_congr_ae hHae, hHcSum]
  rw [hlin]

/-- **反射候选族逐方向的弱导数**。

这是 exists_reflectHalfSpace_memWkp 的最后一步：把两个半空间上的积分通过
Ψ 与剪切换元拼成 HasWeakDeriv 的验证。 -/
theorem ext_hasWeakDeriv_reflFamily [NeZero n] {m : ℕ} {c : Fin (m + 1) → ℝ}
    (hmatch : ∀ l : ℕ, l ≤ m → ∑ j : Fin (m + 1), c j * (-(((j : ℝ) + 1)⁻¹)) ^ l = 1)
    {g : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n} {i : Fin n}
    (hlen : is.length ≤ m) (hchain : HasWeakDeriv (g is) (g (i :: is)) i) :
    HasWeakDeriv (extReflFamily m c g is) (extReflFamily m c g (i :: is)) i := by
  refine ⟨ext_locallyIntegrable_reflFamily hchain.1,
    ext_locallyIntegrable_reflFamily hchain.2.1, ?_⟩
  intro φ hφ hcφ
  rw [ext_integral_reflFamily hchain hlen hφ hcφ,
    ext_integral_reflFamily_succ hchain hlen hφ hcφ]
  exact ext_integral_halfspace_eq_neg hchain (ext_reflTest_contDiff hφ)
    (ext_reflTest_hasCompactSupport hcφ) (ext_reflTest_eq_zero_on_hyperplane hmatch hlen)

/-! ## 半空间高阶反射：最终组装 -/

/-- **半空间上的高阶反射**（`lemma:ch05-高阶反射`）。

存在系数 `c_j`，使反射后的函数属于 `W^{m+1,p}(ℝⁿ)`，且在 `{t ≥ 0}` 上与 `u` 逐点相等。

证明：取 `ext_exists_reflectCoeff_neg` 给出的 Vandermonde 系数
（`∑_j c_j (-1/(j+1))^l = 1`，`l ≤ m`），候选导数族取
`G is = extReflFamily m c (msV hu) is`，即上支 `msV hu is`、下支
`∑_j c_j (-1/(j+1))^{a(is)} · (msV hu is) ∘ A_j`（`msV` 为 `u` 的相容弱导数族，
`a(is)` 为 `is` 中法向方向的重数）。由 `memWkpOn_of_hasWeakDeriv`，只需三条：

* `G [] = reflectHalfSpace m c u`：`ext_extReflFamily_nil` 与 `msV_spec_nil`；
* `HasWeakDeriv (G is) (G (i :: is)) i`（`is.length ≤ m`）：`ext_hasWeakDeriv_reflFamily`。
  其证明即 Evans 的「试验函数对称化」：取
  `Ψ = φ + ∑_j e_j κ_j (φ ∘ A_j⁻¹)`（`e_j = c_j(-1/(j+1))^{a(is)}`，
  `κ_j = -1`（`i = t`）或 `j+1`），两次剪切换元把 `∫ G is · ∂_iφ` 与
  `∫ G (i::is) · φ` 都搬到上半空间，化为 `∫_H (g is) ∂_iΨ = -∫_H (g (i::is)) Ψ`，
  即半空间分部积分 `ext_integral_halfspace_eq_neg`；`i = t` 时
  `Ψ|_{t=0} = φ(1 - ∑_j e_j) = 0` 由 Vandermonde 条件保证；
* `MemLp (G is) p`（`is.length ≤ m+1`）：`ext_memLp_reflFamily` 与 `msV_mem`。

半空间上的逐点等式由 `reflectHalfSpace` 的定义直接给出。 -/
theorem exists_reflectHalfSpace_memWkp [NeZero n] {m : ℕ} {p : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p (m + 1) {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} u) :
    ∃ c : Fin (m + 1) → ℝ,
      MemWkpOn p (m + 1) Set.univ (reflectHalfSpace m c u) ∧
      Set.EqOn (reflectHalfSpace m c u) u
        {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} := by
  obtain ⟨c, hmatch⟩ := ext_exists_reflectCoeff_neg m
  refine ⟨c, ?_, ?_⟩
  · refine memWkpOn_of_hasWeakDeriv (G := extReflFamily m c (msV hu))
      (ext_extReflFamily_nil m c (msV_spec_nil hu)) ?_ ?_
    · intro is i hlen
      refine ext_hasWeakDeriv_reflFamily hmatch (by omega) (msV_chain hu ?_)
      simp only [List.length_cons]
      omega
    · intro is hlen
      exact ext_memLp_reflFamily (msV_mem hu (by omega))
  · intro x hx
    exact if_pos hx

/-! ## 存在性形式的扩张（不带范数估计）

`extension_exists` 的完整结论含范数估计
`wkpNormReal p k Set.univ ū h ≤ C * wkpNormReal p k U u hu`，
其证明需要 `C^k` 微分同胚下 `W^{k,p}` 范数的双侧控制（本库只有 `k = 1` 的换元与
`CompositionLp` 的 `k = 1` 链式法则，`k ≥ 2` 尚缺）。但下游
（`CbarDensity.cbApprox_of_extension`、迹算子）只需要**存在性**：
`∃ ũ, MemWkpOn p k Set.univ ũ ∧ Set.EqOn ũ u U`。本节给出该弱形式在若干情形下的
完整证明（无 `sorry`）：

* `memWkpOn_of_null_diff`：`W^{k,p}` 可沿零测差集从 `U` 搬到更大的 `V`；
* `ext_extension_exists_zero`：`k = 0` 的**任意可测** `U`（零延拓）；
* `ext_extension_exists_halfSpace`：**闭半空间** `{0 ≤ x_t}`，任意 `k ≥ 1` 与任意
  `p`（含 `p = ⊤`），由已证的 `exists_reflectHalfSpace_memWkp` 直接给出；
* `ext_extension_exists_halfSpace_open`：**开半空间** `{0 < x_t}`，任意 `k ≥ 1`，
  由「开、闭半空间只差零测的坐标超平面」搬到开半空间。

一般有界 `C¹` 区域的 `k ≥ 1` 情形仍缺**拉平坐标卡下的弱导数链式法则**
（精确缺口与已验证的可行路线见 `extension_exists` 文档末尾的「2026-11-27 补充」）。 -/

/-- **`W^{k,p}` 沿零测差集搬到更大的集合**。

若 `U ⊆ V` 且 `V \ U` 为零测集，则 `MemWkpOn p k U u → MemWkpOn p k V u`。
理由：`HasWeakDerivMulti` 与集合无关（它是全空间的概念），只有
`MemLp g p (volume.restrict ·)` 依赖集合；而 `U ⊆ V` 加上 `volume (V \ U) = 0`
给出 `volume.restrict V = volume.restrict U`。 -/
theorem memWkpOn_of_null_diff {p : ℝ≥0∞} {k : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hUV : U ⊆ V)
    (hnull : volume (V \ U) = 0) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p k U u) : MemWkpOn p k V u := by
  have hUdiff : volume (U \ V) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hUV, measure_empty]
  have hset : volume.restrict V = volume.restrict U :=
    Measure.restrict_congr_set (ae_eq_set.mpr ⟨hnull, hUdiff⟩)
  intro is his
  obtain ⟨g, hg, hl⟩ := hu is his
  exact ⟨g, hg, by rw [hset]; exact hl⟩

/-- **`k = 0` 的扩张（存在性形式，任意可测 `U`）**。

`MemWkpOn p 0 U u` 只要求 `u ∈ Lᵖ(U)`；此时零延拓 `U.indicator u` 属于 `Lᵖ(ℝⁿ)`
且与 `u` 在 `U` 上逐点相等，故全局 `W^{0,p}` 扩张总存在
（`W^{0,p} = Lᵖ` 只看 `Lᵖ` 类，`u` 在 `U` 外的取值不影响结论）。 -/
theorem ext_extension_exists_zero {p : ℝ≥0∞} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p 0 U u) :
    ∃ ũ : EuclideanSpace ℝ (Fin n) → ℝ,
      MemWkpOn p 0 Set.univ ũ ∧ Set.EqOn ũ u U := by
  obtain ⟨g0, hg0, hl0⟩ := hu [] (Nat.zero_le 0)
  have hg0' : g0 = u := hg0
  rw [hg0'] at hl0
  refine ⟨U.indicator u, ?_, fun x hx => Set.indicator_of_mem hx u⟩
  intro is his
  cases is with
  | nil =>
      refine ⟨U.indicator u, rfl, ?_⟩
      rw [memLp_iff, Measure.restrict_univ,
        eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet]
      exact hl0
  | cons i is => simp at his

/-- **半空间情形的扩张（存在性形式，任意 `k ≥ 1`）**。

`H = {x | 0 ≤ x_t}`（`t = lastCoord` 为法向坐标）。`u ∈ W^{m+1,p}(H)` 时，已证的
半空间高阶反射 `exists_reflectHalfSpace_memWkp` 给出 `ũ ∈ W^{m+1,p}(ℝⁿ)` 且
`ũ = u` 于 `H`。这是 Evans §5.4 扩张定理的平直模型，对任意 `p`（含 `p = ⊤`）与
任意阶数 `m + 1 ≥ 1` 成立，且不需要 `H` 有界。 -/
theorem ext_extension_exists_halfSpace [NeZero n] {m : ℕ} {p : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p (m + 1) {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} u) :
    ∃ ũ : EuclideanSpace ℝ (Fin n) → ℝ,
      MemWkpOn p (m + 1) Set.univ ũ ∧
      Set.EqOn ũ u {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} := by
  obtain ⟨c, hc, heq⟩ := exists_reflectHalfSpace_memWkp (n := n) (m := m) (p := p) hu
  exact ⟨reflectHalfSpace m c u, hc, heq⟩

/-- **开半空间情形的扩张（存在性形式，任意 `k ≥ 1`）**。

开半空间 `H° = {x | 0 < x_t}` 与闭半空间 `H = {x | 0 ≤ x_t}` 只差坐标超平面
`{x_t = 0}`（`volume_coordHyperplane_eq_zero`，零测集），故由
`memWkpOn_of_null_diff` 把 `MemWkpOn p k H° u` 搬成 `MemWkpOn p k H u`，
再用 `ext_extension_exists_halfSpace` 即可。 -/
theorem ext_extension_exists_halfSpace_open [NeZero n] {m : ℕ} {p : ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn p (m + 1) {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} u) :
    ∃ ũ : EuclideanSpace ℝ (Fin n) → ℝ,
      MemWkpOn p (m + 1) Set.univ ũ ∧
      Set.EqOn ũ u {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))} := by
  have hsub : {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}
      ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith
  have hnull : volume ({x : EuclideanSpace ℝ (Fin n) | 0 ≤ x (lastCoord (n := n))}
      \ {x : EuclideanSpace ℝ (Fin n) | 0 < x (lastCoord (n := n))}) = 0 := by
    refine measure_mono_null ?_ (volume_coordHyperplane_eq_zero (lastCoord (n := n)))
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt] at hx
    simp only [Set.mem_ofPred_eq]
    linarith [hx.1, hx.2]
  obtain ⟨ũ, hũ, heq⟩ := ext_extension_exists_halfSpace (n := n)
    (memWkpOn_of_null_diff hsub hnull hu)
  exact ⟨ũ, hũ, heq.mono hsub⟩


/-! ## `v ∈ W^{1,p}` 局部恒等式的极限工具（`k = 1` 链式法则，步骤 5 的前置）

`extension_exists` 的 `k = 1` 情形只剩最后一步：把 `v ∈ W^{1,p}(W)` 用
`Approximation.exists_contDiffOn_approx_memWkp` 逼近为 `vₘ ∈ C^∞(W)`，对每个 `vₘ` 用
`ext_integral_comp_of_contDiffOn`，再对固定的试验函数取极限。本小节给出取极限所需的
全部**已证**工具：

* `ext_hasWeakDeriv_unique_ae`：**一阶弱导数唯一性**（相差零测集）。由 Mathlib 的
  `ae_eq_of_integral_contDiff_smul_eq`（光滑紧支撑检验函数的积分相等 ⟹ 几乎处处相等）
  得到。用途：逼近定理给出的弱导数与 `MemWkpOn` 提取出的弱导数只差一个零测集。
* `ext_lintegral_comp_pow_le`：`ChangeOfVariables.lintegral_comp_pow_le` 的**无需可测性**
  版本——被积函数 `u` 不必可测，只需逆映射 Jacobi 行列式的界 `C ≠ ⊤`（用
  `lintegral_const_mul'` 取代 `lintegral_const_mul`）。用途：把 `W` 上的 `Lᵖ` 范数拉回
  `x ∈ tsupport φ` 时，`u = vₘ - v` 只在 `W` 上可测，无法直接使用原版。
* `ext_lintegral_comp_mul_le`：`∫⁻ |F(Φ·)·Ψ| ≤ ‖Ψ‖_∞ · C · ∫⁻_B |F|`。
* `ext_lintegral_abs_ne_top_of_eLpNorm`：`∫⁻_B |F| < ⊤`（`Lᵖ` 范数有限 + `B` 有限测度
  + `Lᵖ ⊆ L¹` 插值）。
* `ext_integrable_comp_mul`：`x ↦ F(Φx)·Ψ(x)` **可积**。可测性由
  `QuasiMeasurePreserving Φ (volume.restrict Φ.source) (volume.restrict Φ.target)` 与
  `ContinuousOn.aemeasurable` 得到（`Φ` 在 `Φ.source` 上连续，故在
  `volume.restrict Φ.source` 下几乎处处可测）。

**仍未完成**：把这些工具用于 `extension_exists` 的主证明（`n` 个方向的求和、`∫` 的
线性拆分、以及 `k ≥ 2`）。精确阻塞见 `extension_exists` 文档末尾。 -/


/-- 一阶弱导数在相差零测集的意义下唯一。 -/
theorem ext_hasWeakDeriv_unique_ae {u g g' : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (h : HasWeakDeriv u g i) (h' : HasWeakDeriv u g' i) : g =ᵐ[volume] g' := by
  refine ae_eq_of_integral_contDiff_smul_eq h.2.1 h'.2.1 ?_
  intro ψ hψ hc
  have h1 := h.integral_eq_neg hψ hc
  have h2 := h'.integral_eq_neg hψ hc
  have hgg' : ∫ x, g x * ψ x = ∫ x, g' x * ψ x := neg_inj.mp (h1.symm.trans h2)
  calc ∫ x, ψ x • g x = ∫ x, g x * ψ x := by
        apply integral_congr_ae
        filter_upwards with x
        rw [smul_eq_mul, mul_comm]
    _ = ∫ x, g' x * ψ x := hgg'
    _ = ∫ x, ψ x • g' x := by
        apply integral_congr_ae
        filter_upwards with x
        rw [smul_eq_mul, mul_comm]

/-- `Lᵖ` 换元估计（不需要被积函数可测，只需 Jacobi 行列式的界有限）。 -/
theorem ext_lintegral_comp_pow_le
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C)
    (hCtop : C ≠ ⊤) :
    ∫⁻ y in Φ.source, ENNReal.ofReal (|u (Φ y)| ^ p)
      ≤ C * ∫⁻ x in Φ.target, ENNReal.ofReal (|u x| ^ p) := by
  have hsrc : Φ.symm.source = Φ.target := Φ.symm_source
  have htgt : Φ.symm.target = Φ.source := Φ.symm_target
  have h := lintegral_target_eq_lintegral_abs_det_fderiv_mul Φ.symm hΨ
    (fun x => ENNReal.ofReal (|u (Φ x)| ^ p))
  simp only [hsrc, htgt] at h
  rw [h]
  calc ∫⁻ x in Φ.target, ENNReal.ofReal |(fderiv ℝ Φ.symm x).det| *
          ENNReal.ofReal (|u (Φ (Φ.symm x))| ^ p)
      = ∫⁻ x in Φ.target, ENNReal.ofReal |(fderiv ℝ Φ.symm x).det| *
          ENNReal.ofReal (|u x| ^ p) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem Φ.open_target.measurableSet] with x hx
        rw [Φ.right_inv hx]
    _ ≤ ∫⁻ x in Φ.target, C * ENNReal.ofReal (|u x| ^ p) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem Φ.open_target.measurableSet] with x hx
        gcongr
        exact hC x (by rw [hsrc]; exact hx)
    _ = C * ∫⁻ x in Φ.target, ENNReal.ofReal (|u x| ^ p) :=
        lintegral_const_mul' C _ hCtop

/-- **复合乘子的 `∫⁻` 估计**：`∫⁻ |F(Φx)·Ψ(x)| ≤ ‖Ψ‖_∞ · C · ∫⁻_B |F|`，
其中 `C` 是逆映射 Jacobi 行列式的界，`Ψ` 的支撑含于卡的定义域。 -/
theorem ext_lintegral_comp_mul_le
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C)
    (hCtop : C ≠ ⊤)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} {M₀ : ℝ}
    (hM₀0 : 0 ≤ M₀) (hM₀ : ∀ x, |Ψ x| ≤ M₀)
    (hΨs : tsupport Ψ ⊆ Φ.source) :
    ∫⁻ x, ENNReal.ofReal |F (Φ x) * Ψ x|
      ≤ ENNReal.ofReal M₀ * (C * ∫⁻ y in Φ.target, ENNReal.ofReal |F y|) := by
  have hzero : ∀ x ∉ Φ.source, ENNReal.ofReal |F (Φ x) * Ψ x| = 0 := by
    intro x hx
    have hΨ0 : Ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (hΨs h)
    simp [hΨ0]
  have hstep1 : ∫⁻ x, ENNReal.ofReal |F (Φ x) * Ψ x|
      = ∫⁻ x in Φ.source, ENNReal.ofReal |F (Φ x) * Ψ x| := by
    rw [← lintegral_indicator Φ.open_source.measurableSet]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Φ.source
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hzero x hx]
  have hstep2 : ∫⁻ x in Φ.source, ENNReal.ofReal |F (Φ x) * Ψ x|
      ≤ ∫⁻ x in Φ.source, ENNReal.ofReal M₀ * ENNReal.ofReal |F (Φ x)| := by
    apply lintegral_mono
    intro x
    show ENNReal.ofReal |F (Φ x) * Ψ x| ≤ ENNReal.ofReal M₀ * ENNReal.ofReal |F (Φ x)|
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    calc ENNReal.ofReal |F (Φ x)| * ENNReal.ofReal |Ψ x|
        ≤ ENNReal.ofReal |F (Φ x)| * ENNReal.ofReal M₀ := by
          gcongr
          exact hM₀ x
      _ = ENNReal.ofReal M₀ * ENNReal.ofReal |F (Φ x)| := mul_comm _ _
  have hstep3 : ∫⁻ x in Φ.source, ENNReal.ofReal M₀ * ENNReal.ofReal |F (Φ x)|
      = ENNReal.ofReal M₀ * ∫⁻ x in Φ.source, ENNReal.ofReal |F (Φ x)| :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hstep4 : ∫⁻ x in Φ.source, ENNReal.ofReal |F (Φ x)|
      ≤ C * ∫⁻ y in Φ.target, ENNReal.ofReal |F y| := by
    have h := ext_lintegral_comp_pow_le Φ hΨ F 1 hC hCtop
    simpa using h
  rw [hstep1]
  refine hstep2.trans (hstep3.trans_le ?_)
  gcongr

/-- `∫⁻_B |F|` 有限：`F ∈ Lᵖ(W)`、`p ≠ ⊤`、`B ⊆ W` 有限测度。 -/
theorem ext_lintegral_abs_ne_top_of_eLpNorm
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {W B : Set (EuclideanSpace ℝ (Fin n))} (hBW : B ⊆ W)
    (hF : AEStronglyMeasurable F (volume.restrict B))
    (hFp : eLpNorm F p (volume.restrict W) ≠ ⊤)
    (hBfin : volume B ≠ ⊤) :
    ∫⁻ y in B, ENNReal.ofReal |F y| ≠ ⊤ := by
  have h1 : ∫⁻ y in B, ENNReal.ofReal |F y| = eLpNorm F 1 (volume.restrict B) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hF]
    simp only [Real.eNorm_eq_ofReal_abs]
  rw [h1]
  have hp1' : (1 : ℝ) ≤ p.toReal := by
    have h := ENNReal.toReal_mono hp hp1
    simpa using h
  have hexp : (0 : ℝ) ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    have hpos : (0 : ℝ) < p.toReal := lt_of_lt_of_le one_pos hp1'
    have hle : 1 / p.toReal ≤ 1 := by
      rw [div_le_one hpos]
      exact hp1'
    simp only [ENNReal.toReal_one, div_one]
    linarith
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B) (f := F)
    (p := (1 : ℝ≥0∞)) (q := p) hp1 hF
  have h3 : eLpNorm F p (volume.restrict B) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt
      (eLpNorm_mono_measure F (Measure.restrict_mono hBW le_rfl)) ?_)
    exact lt_top_iff_ne_top.mpr hFp
  have h4 : ((volume.restrict B) Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ := by
    have hb : (volume.restrict B) Set.univ ≠ ⊤ := by simpa using hBfin
    exact ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hexp hb)
  have h5 : eLpNorm F p (volume.restrict B) *
      (volume.restrict B) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top h3 h4
  exact ne_of_lt (lt_of_le_of_lt h2 (lt_top_iff_ne_top.mpr h5))

/-- **复合乘子的可积性**：`F ∈ Lᵖ(W)`、`Ψ` 连续且 `tsupport Ψ ⊆ Φ.source` 时，
`x ↦ F(Φx)·Ψ(x)` 可积。 -/
theorem ext_integrable_comp_mul
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hΨd : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C)
    (hCtop : C ≠ ⊤) (hfinT : volume Φ.target ≠ ⊤)
    {W : Set (EuclideanSpace ℝ (Fin n))} (hΦW : Φ.target ⊆ W)
    {F Ψ : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hF : AEStronglyMeasurable F (volume.restrict Φ.target))
    (hFp : eLpNorm F p (volume.restrict W) ≠ ⊤)
    {M₀ : ℝ} (hM₀0 : 0 ≤ M₀) (hM₀ : ∀ x, |Ψ x| ≤ M₀)
    (hΨc : Continuous Ψ) (hΨs : tsupport Ψ ⊆ Φ.source) :
    Integrable (fun x => F (Φ x) * Ψ x) := by
  have hqmpK : QuasiMeasurePreserving (⇑Φ) (volume.restrict (tsupport Ψ))
      (volume.restrict Φ.target) :=
    hqmp.mono_left (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hΨs le_rfl))
  have hcomp : AEMeasurable (fun x => F (Φ x)) (volume.restrict (tsupport Ψ)) :=
    hF.aemeasurable.comp_quasiMeasurePreserving hqmpK
  have hmeas : AEStronglyMeasurable (fun x => F (Φ x) * Ψ x)
      (volume.restrict (tsupport Ψ)) :=
    hcomp.aestronglyMeasurable.mul hΨc.aestronglyMeasurable
  have hfinTgt : ∫⁻ y in Φ.target, ENNReal.ofReal |F y| ≠ ⊤ :=
    ext_lintegral_abs_ne_top_of_eLpNorm hp1 hp hΦW hF hFp hfinT
  have hfin : ∫⁻ x, ENNReal.ofReal |F (Φ x) * Ψ x| ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt
      (ext_lintegral_comp_mul_le Φ hΨd hC hCtop hM₀0 hM₀ hΨs) ?_)
    exact lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hCtop hfinTgt))
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero ⟨hmeas, ?_⟩ ?_
  · rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono_set (Set.subset_univ (tsupport Ψ))) ?_
    simpa only [Real.eNorm_eq_ofReal_abs, Measure.restrict_univ] using
      lt_top_iff_ne_top.mpr hfin
  · intro x hx
    have h0 : Ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h0]

/-! ## 坐标卡的推前测度绝对连续（`k = 1` 链式法则的步骤 5 之预备，块 A）

`MemWkpOn p 1 W v` 只给出 `v` 在 `W` 上的几乎处处可测性，而拉平坐标卡 `Φ` 的像是
`Φ.target ⊆ W`。要把 `v` 的可测性沿 `Φ` 拉回到 `Φ.source`（以及把 `x ↦ v (Φ x)` 的
`Lᵖ` 归属从 `W` 搬到 `Φ.source`），需要一条测度论事实：`C¹` 微分同胚把零测集拉回零测集，
即 `Φ` 在 `volume.restrict Φ.source` 与 `volume.restrict Φ.target` 之间是
**拟测度保持**（`QuasiMeasurePreserving`）的。

证明只用换元公式 `lintegral_target_eq_lintegral_abs_det_fderiv_mul`（作用于逆映射
`Φ.symm`），**不需要** Jacobi 行列式有界：设 `s` 可测、`volume (s ∩ Φ.target) = 0`，
取 `t = Φ ⁻¹' s ∩ Φ.source`，则换元公式给出

`volume t = ∫⁻ y in Φ.source, 1_t = ∫⁻ x in Φ.target, |det DΦ.symm x| · 1_t (Φ.symm x)`，

而右端在 `Φ.target` 上逐点等于 `(s ∩ Φ.target).indicator |det DΦ.symm|`（用
`Φ.right_inv`），故右端 `≤ ∫⁻ x in (s ∩ Φ.target), |det| = 0`，于是 `volume t = 0`。 -/

/-- **拉平坐标卡的推前测度绝对连续**：可微同胚 `Φ`（逆映射在 `Φ.target` 上逐点可微）
把 `volume.restrict Φ.target` 的零测集拉回为 `volume.restrict Φ.source` 的零测集。 -/
theorem ext_quasiMeasurePreserving_chart
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΨ : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y) :
    QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target) := by
  classical
  refine ⟨Φ.continuousOn_toFun.aemeasurable Φ.open_source.measurableSet, ?_⟩
  refine Measure.AbsolutelyContinuous.mk ?_
  intro s hs hzero
  have hzs : volume (s ∩ Φ.target) = 0 := by
    rw [Measure.restrict_apply hs] at hzero
    exact hzero
  have hpiece : Measurable (Φ.source.piecewise (⇑Φ) (fun _ => (0 : EuclideanSpace ℝ (Fin n)))) :=
    ContinuousOn.measurable_piecewise Φ.continuousOn_toFun continuous_const.continuousOn
      Φ.open_source.measurableSet
  have ht_meas : MeasurableSet (⇑Φ ⁻¹' s ∩ Φ.source) := by
    have h1 : ⇑Φ ⁻¹' s ∩ Φ.source
        = (Φ.source.piecewise (⇑Φ) (fun _ => (0 : EuclideanSpace ℝ (Fin n)))) ⁻¹' s ∩ Φ.source := by
      ext x
      by_cases hx : x ∈ Φ.source <;> simp [Set.piecewise, hx]
    rw [h1]
    exact (hpiece hs).inter Φ.open_source.measurableSet
  have hmap : (Measure.map (⇑Φ) (volume.restrict Φ.source)) s
      = (volume.restrict Φ.source) (⇑Φ ⁻¹' s) :=
    Measure.map_apply_of_aemeasurable (μ := volume.restrict Φ.source)
      (Φ.continuousOn_toFun.aemeasurable Φ.open_source.measurableSet) hs
  rw [hmap, Measure.restrict_apply' Φ.open_source.measurableSet]
  set t : Set (EuclideanSpace ℝ (Fin n)) := ⇑Φ ⁻¹' s ∩ Φ.source with ht
  have ht_sub : t ⊆ Φ.source := Set.inter_subset_right
  have hcoV := lintegral_target_eq_lintegral_abs_det_fderiv_mul Φ.symm hΨ
    (t.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞))
  simp only [OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.symm_source] at hcoV
  have hL : ∫⁻ y in Φ.source, t.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) y
      = volume t := by
    rw [lintegral_indicator_one (μ := volume.restrict Φ.source) ht_meas,
      Measure.restrict_apply' Φ.open_source.measurableSet, Set.inter_eq_left.mpr ht_sub]
  have hR : ∫⁻ x in Φ.target, ENNReal.ofReal |(fderiv ℝ Φ.symm x).det| *
      t.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (Φ.symm x) = 0 := by
    have hstep : ∫⁻ x in Φ.target, ENNReal.ofReal |(fderiv ℝ Φ.symm x).det| *
        t.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (Φ.symm x)
        = ∫⁻ x in Φ.target, (s ∩ Φ.target).indicator
            (fun x => ENNReal.ofReal |(fderiv ℝ Φ.symm x).det|) x := by
      apply setLIntegral_congr_fun Φ.open_target.measurableSet
      intro x hx
      show ENNReal.ofReal |(fderiv ℝ Φ.symm x).det| * t.indicator 1 (Φ.symm x)
        = (s ∩ Φ.target).indicator (fun x => ENNReal.ofReal |(fderiv ℝ Φ.symm x).det|) x
      have hsrc : Φ.symm x ∈ Φ.source := Φ.map_target hx
      have hiff : Φ.symm x ∈ ⇑Φ ⁻¹' s ↔ x ∈ s := by
        simp only [Set.mem_preimage]
        rw [Φ.right_inv hx]
      by_cases hxs : x ∈ s
      · rw [Set.indicator_of_mem (s := t) (Set.mem_inter (hiff.mpr hxs) hsrc),
          Set.indicator_of_mem (s := s ∩ Φ.target) (Set.mem_inter hxs hx)]
        simp
      · rw [Set.indicator_of_notMem (s := t) (fun h => hxs (hiff.mp h.1)),
          Set.indicator_of_notMem (s := s ∩ Φ.target) (fun h => hxs h.1), mul_zero]
    rw [hstep]
    have h2 : ∫⁻ x in Φ.target, (s ∩ Φ.target).indicator
        (fun x => ENNReal.ofReal |(fderiv ℝ Φ.symm x).det|) x
        = ∫⁻ x in (s ∩ Φ.target), ENNReal.ofReal |(fderiv ℝ Φ.symm x).det| := by
      rw [setLIntegral_indicator (s := s ∩ Φ.target) (t := Φ.target) (μ := volume)
        (hs.inter Φ.open_target.measurableSet)]
      congr 1
      rw [Set.inter_assoc, Set.inter_self]
    rw [h2, Measure.restrict_eq_zero.mpr hzs, lintegral_zero_measure]
  rw [hL, hR] at hcoV
  exact hcoV

/-! ## `k = 1` 链式法则的取极限工具（块 B 的前置）

`MemWkpOn p 1 W v` 的 `C^∞` 逼近（`Approximation.exists_contDiffOn_approx_memWkp`）把
`v` 换成 `v_m`，逐 `m` 用 `C¹` 情形的链式法则（`ext_integral_comp_of_contDiffOn`），
再对固定的试验函数取极限。取极限的技术核心是「把 `W` 上的 `Lᵖ` 收敛沿坐标卡 `Φ`
拉回到 `Φ.source` 的紧子集上」，本小节给出其全部工具：

* `ext_tendsto_const_mul_zero`：`K * x_m → 0`（`x_m → 0`、`K ≠ ⊤`）。本 Mathlib rev 下
  `Tendsto.mul_const` 需要 `SeparatelyContinuousMul ℝ≥0∞` 实例合成失败，故直接证；
* `ext_eLpNorm_comp_le`：换元的 `eLpNorm` 形式
  `‖F∘Φ‖_{Lᵖ(Φ.source)} ≤ C^{1/p} ‖F‖_{Lᵖ(Φ.target)}`（`C` 为逆映射 Jacobi 行列式的界），
  由 `ext_lintegral_comp_pow_le` 与 `eLpNorm_eq_lintegral_rpow_eNorm_toReal` 得到，
  被积函数只需在 `Φ.target` 上几乎处处强可测；
* `ext_clm_apply_eq_sum`：坐标展开 `f w = ∑ k, f (single k 1) * w k`
  （把 `v_m` 的单方向方向导数展开成 `n` 个偏导数之和）；
* `ext_tendsto_integral_comp_sub`：`F_m → F` 于 `Lᵖ(W)`、`Ψ` 紧支撑含于 `Φ.source` 时
  `∫ ((F_m - F)∘Φ)·Ψ → 0`。证明是四步夹逼：换元拉到 `Φ.source`、`Lᵖ → L¹` 降到
  紧集 `tsupport Ψ`、`∫⁻` 估计、最后经 `toReal` 转成实值。 -/

open Filter

/-- `K * x_m → 0`（`x_m → 0`、`K ≠ ⊤`），避开 `Tendsto.mul_const` 的实例问题。 -/
theorem ext_tendsto_const_mul_zero {K : ℝ≥0∞} (hK : K ≠ ⊤) {x : ℕ → ℝ≥0∞}
    (hx : Tendsto x atTop (nhds 0)) : Tendsto (fun m => K * x m) atTop (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero] at hx ⊢
  intro ε hε
  rcases eq_or_ne ε ⊤ with hεtop | hεtop
  · exact Eventually.of_forall (fun m => by simp [hεtop])
  · have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    have hKnn : 0 ≤ K.toReal := ENNReal.toReal_nonneg
    set δ : ℝ := ε.toReal / (K.toReal + 1) with hδ
    have hδpos : 0 < δ := by rw [hδ]; positivity
    have hδle : K.toReal * δ ≤ ε.toReal := by
      rw [hδ, mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    filter_upwards [hx (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδpos)] with m hm
    calc K * x m ≤ K * ENNReal.ofReal δ := by gcongr
      _ = ENNReal.ofReal K.toReal * ENNReal.ofReal δ := by rw [ENNReal.ofReal_toReal hK]
      _ = ENNReal.ofReal (K.toReal * δ) := (ENNReal.ofReal_mul hKnn).symm
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hδle
      _ = ε := ENNReal.ofReal_toReal hεtop

/-- **换元的 `eLpNorm` 形式**（把 `F ∘ Φ` 的 `Lᵖ` 范数拉回 `Φ.target` 上的 `F`）。 -/
theorem ext_eLpNorm_comp_le
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C) (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict Φ.target)) :
    eLpNorm (fun x => F (Φ x)) p (volume.restrict Φ.source)
      ≤ C ^ (1 / p.toReal) * eLpNorm F p (volume.restrict Φ.target) := by
  have hFc : AEStronglyMeasurable (fun x => F (Φ x)) (volume.restrict Φ.source) :=
    hF.comp_quasiMeasurePreserving hqmp
  have hpow : ∀ {s : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ},
      ∫⁻ x in s, ‖v x‖ₑ ^ p.toReal = ∫⁻ x in s, ENNReal.ofReal (|v x| ^ p.toReal) := by
    intro s v
    apply lintegral_congr
    intro x
    rw [Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hFc,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hF, hpow, hpow]
  have hineq := ext_lintegral_comp_pow_le Φ hdet F p.toReal hC hCtop
  calc (∫⁻ x in Φ.source, ENNReal.ofReal (|F (Φ x)| ^ p.toReal)) ^ (1 / p.toReal)
      ≤ (C * ∫⁻ x in Φ.target, ENNReal.ofReal (|F x| ^ p.toReal)) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hineq (by positivity)
    _ = C ^ (1 / p.toReal)
          * (∫⁻ x in Φ.target, ENNReal.ofReal (|F x| ^ p.toReal)) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg C _ (by positivity)

/-- 坐标展开：`f w = ∑ k, f (single k 1) * w k`。 -/
theorem ext_clm_apply_eq_sum (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    f w = ∑ k, f (EuclideanSpace.single k 1) * w k := by
  classical
  have hw : w = ∑ k, w k • EuclideanSpace.single k 1 := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have h1 : f w = ∑ k, w k • f (EuclideanSpace.single k 1) := by
    conv_lhs => rw [hw]
    rw [map_sum]
    simp
  calc f w = ∑ k, w k • f (EuclideanSpace.single k 1) := h1
    _ = ∑ k, f (EuclideanSpace.single k 1) * w k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [smul_eq_mul, mul_comm]

/-- **复合积分的极限**：`F_m → F` 于 `Lᵖ(W)`、`Ψ` 紧支撑含于 `Φ.source` 时，
`∫ ((F_m - F)∘Φ)·Ψ → 0`。 -/
theorem ext_tendsto_integral_comp_sub
    {W Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt Φ.symm (fderiv ℝ Φ.symm y) y)
    {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ Φ.symm y).det| ≤ C) (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {Flim : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFm : ∀ m, AEStronglyMeasurable (fun y => F m y - Flim y) (volume.restrict W))
    (hconv : Tendsto (fun m => eLpNorm (fun y => F m y - Flim y) p (volume.restrict W))
      atTop (nhds 0))
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨc : Continuous Ψ) (hΨK : HasCompactSupport Ψ)
    (hΨs : tsupport Ψ ⊆ Ω) (hΩs : Ω ⊆ Φ.source) (hWt : Φ.target ⊆ W) :
    Tendsto (fun m => ∫ x, (F m (Φ x) - Flim (Φ x)) * Ψ x) atTop (nhds 0) := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin n)) := tsupport Ψ with hK
  have hKc : IsCompact K := hΨK
  have hKfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hKsub : K ⊆ Φ.source := hΨs.trans hΩs
  obtain ⟨M₀, hM₀⟩ := hKc.exists_bound_of_continuousOn hΨc.continuousOn
  have hM : ∀ x, |Ψ x| ≤ max M₀ 0 := by
    intro x
    by_cases hx : x ∈ K
    · have h := hM₀ x hx
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    · have h0 : Ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]
  have hrint : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    have hp1' : (1 : ℝ) ≤ p.toReal := by
      have := ENNReal.toReal_mono hp hp1
      simpa using this
    have hpos : (0 : ℝ) < p.toReal := lt_of_lt_of_le one_pos hp1'
    have hle : 1 / p.toReal ≤ 1 := by
      rw [div_le_one hpos]; exact hp1'
    simp only [ENNReal.toReal_one, div_one]
    linarith
  -- 第一步：把 `Lᵖ` 范数拉到 `Φ.source` 上
  have hstep1 : ∀ m, eLpNorm (fun x => F m (Φ x) - Flim (Φ x)) p (volume.restrict Φ.source)
      ≤ C ^ (1 / p.toReal) * eLpNorm (fun y => F m y - Flim y) p (volume.restrict W) := by
    intro m
    have hmono : volume.restrict Φ.target ≤ volume.restrict W := Measure.restrict_mono hWt le_rfl
    have hcomp := ext_eLpNorm_comp_le Φ hqmp hdet hC hCtop (p := p)
      (zero_lt_one.trans_le hp1).ne' hp
      (F := fun y => F m y - Flim y) ((hFm m).mono_measure hmono)
    exact hcomp.trans (mul_le_mul' le_rfl (eLpNorm_mono_measure _ hmono))
  -- 第二步：`L¹(K)` 范数趋零
  have hstep2 : Tendsto (fun m => eLpNorm (fun x => F m (Φ x) - Flim (Φ x)) 1
      (volume.restrict K)) atTop (nhds 0) := by
    have hconst : (volume K) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) * C ^ (1 / p.toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hrint hKfin).ne
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop).ne
    have hbound : ∀ m, eLpNorm (fun x => F m (Φ x) - Flim (Φ x)) 1 (volume.restrict K)
        ≤ ((volume K) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) * C ^ (1 / p.toReal))
          * eLpNorm (fun y => F m y - Flim y) p (volume.restrict W) := by
      intro m
      have hmono1 : volume.restrict K ≤ volume.restrict Φ.source :=
        Measure.restrict_mono hKsub le_rfl
      have h1 : eLpNorm (fun x => F m (Φ x) - Flim (Φ x)) 1 (volume.restrict K)
          ≤ eLpNorm (fun x => F m (Φ x) - Flim (Φ x)) p (volume.restrict K)
            * (volume.restrict K) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1
          ((hFm m).comp_quasiMeasurePreserving
            ((hqmp.mono_left (Measure.absolutelyContinuous_of_le hmono1)).mono_right
              (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hWt le_rfl))))
      calc eLpNorm (fun x => F m (Φ x) - Flim (Φ x)) 1 (volume.restrict K)
          ≤ eLpNorm (fun x => F m (Φ x) - Flim (Φ x)) p (volume.restrict K)
            * (volume.restrict K) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) := h1
        _ = eLpNorm (fun x => F m (Φ x) - Flim (Φ x)) p (volume.restrict K)
            * (volume K) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) := by
            rw [Measure.restrict_apply_univ]
        _ ≤ eLpNorm (fun x => F m (Φ x) - Flim (Φ x)) p (volume.restrict Φ.source)
            * (volume K) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
            mul_le_mul' (eLpNorm_mono_measure _ hmono1) le_rfl
        _ ≤ (C ^ (1 / p.toReal) * eLpNorm (fun y => F m y - Flim y) p (volume.restrict W))
            * (volume K) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
            mul_le_mul' (hstep1 m) le_rfl
        _ = ((volume K) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) * C ^ (1 / p.toReal))
            * eLpNorm (fun y => F m y - Flim y) p (volume.restrict W) := by
            ac_rfl
    have hlim := ext_tendsto_const_mul_zero hconst hconv
    rw [ENNReal.tendsto_nhds_zero] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε] with m hm
    exact le_trans (hbound m) hm
  -- 第三步：`∫⁻ |f|` 趋零
  have hstep3 : Tendsto (fun m => ∫⁻ x, ENNReal.ofReal
      |(F m (Φ x) - Flim (Φ x)) * Ψ x|) atTop (nhds 0) := by
    have hbound : ∀ m, ∫⁻ x, ENNReal.ofReal |(F m (Φ x) - Flim (Φ x)) * Ψ x|
        ≤ ENNReal.ofReal (max M₀ 0)
          * eLpNorm (fun x => F m (Φ x) - Flim (Φ x)) 1 (volume.restrict K) := by
      intro m
      have hzero : ∀ x ∉ K, (F m (Φ x) - Flim (Φ x)) * Ψ x = 0 := by
        intro x hx
        have h0 : Ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [h0]
      have hsupp : ∫⁻ x, ENNReal.ofReal |(F m (Φ x) - Flim (Φ x)) * Ψ x|
          = ∫⁻ x in K, ENNReal.ofReal |(F m (Φ x) - Flim (Φ x)) * Ψ x| := by
        rw [← lintegral_indicator hKc.measurableSet]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hzero x hx]
          simp
      rw [hsupp]
      calc ∫⁻ x in K, ENNReal.ofReal |(F m (Φ x) - Flim (Φ x)) * Ψ x|
          ≤ ∫⁻ x in K, ENNReal.ofReal (max M₀ 0)
              * ENNReal.ofReal |F m (Φ x) - Flim (Φ x)| := by
            apply lintegral_mono
            intro x
            show ENNReal.ofReal |(F m (Φ x) - Flim (Φ x)) * Ψ x|
              ≤ ENNReal.ofReal (max M₀ 0) * ENNReal.ofReal |F m (Φ x) - Flim (Φ x)|
            calc ENNReal.ofReal |(F m (Φ x) - Flim (Φ x)) * Ψ x|
                = ENNReal.ofReal |F m (Φ x) - Flim (Φ x)| * ENNReal.ofReal |Ψ x| := by
                  rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
              _ ≤ ENNReal.ofReal |F m (Φ x) - Flim (Φ x)| * ENNReal.ofReal (max M₀ 0) :=
                  mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hM x))
              _ = ENNReal.ofReal (max M₀ 0) * ENNReal.ofReal |F m (Φ x) - Flim (Φ x)| := by
                  rw [mul_comm]
        _ = ENNReal.ofReal (max M₀ 0) * ∫⁻ x in K,
              ENNReal.ofReal |F m (Φ x) - Flim (Φ x)| :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (max M₀ 0) * eLpNorm (fun x => F m (Φ x) - Flim (Φ x)) 1
              (volume.restrict K) := by
            have hmono1 : volume.restrict K ≤ volume.restrict Φ.source :=
              Measure.restrict_mono hKsub le_rfl
            have hmeas : AEStronglyMeasurable (fun x => F m (Φ x) - Flim (Φ x))
                (volume.restrict K) :=
              (hFm m).comp_quasiMeasurePreserving
                ((hqmp.mono_left (Measure.absolutelyContinuous_of_le hmono1)).mono_right
                  (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hWt le_rfl)))
            rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
            exact congrArg (fun t => ENNReal.ofReal (max M₀ 0) * t)
              (lintegral_congr (fun x => by rw [Real.eNorm_eq_ofReal_abs]))
    have hlim := ext_tendsto_const_mul_zero (K := ENNReal.ofReal (max M₀ 0))
      ENNReal.ofReal_ne_top hstep2
    rw [ENNReal.tendsto_nhds_zero] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε] with m hm
    exact le_trans (hbound m) hm
  -- 第四步：实值化
  have hstep4 : Tendsto (fun m => (∫⁻ x, ENNReal.ofReal
      |(F m (Φ x) - Flim (Φ x)) * Ψ x|).toReal) atTop (nhds 0) := by
    rw [ENNReal.tendsto_nhds_zero] at hstep3
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hstep3 (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by linarith)))
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (∫⁻ x, ENNReal.ofReal |(F n (Φ x) - Flim (Φ x)) * Ψ x|).toReal ≤ ε / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by linarith) (hN n hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hstep4) (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h2 : (∫⁻ x, ENNReal.ofReal |(F n (Φ x) - Flim (Φ x)) * Ψ x|).toReal < ε := by
    have h3 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h3
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  calc ‖∫ x, (F n (Φ x) - Flim (Φ x)) * Ψ x‖
      ≤ (∫⁻ x, ENNReal.ofReal ‖(F n (Φ x) - Flim (Φ x)) * Ψ x‖).toReal :=
        norm_integral_le_lintegral_norm _
    _ = (∫⁻ x, ENNReal.ofReal |(F n (Φ x) - Flim (Φ x)) * Ψ x|).toReal :=
        congrArg ENNReal.toReal (lintegral_congr (fun x => by rw [Real.norm_eq_abs]))
    _ < ε := h2



/-- **复合积分的极限（实值形式）**：`F_m → F` 于 `Lᵖ(W)` 且 `Ψ` 紧支撑含于 `Φ.source`
时，`∫ F_m(Φx)·Ψ(x) → ∫ F(Φx)·Ψ(x)`。 -/
theorem ext_tendsto_integral_comp
    {W Ω : Set (EuclideanSpace ℝ (Fin n))}
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source) (volume.restrict Φ.target))
    (hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y)
    {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C) (hCtop : C ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {Flim : EuclideanSpace ℝ (Fin n) → ℝ}
    (hFm : ∀ m, AEStronglyMeasurable (fun y => F m y - Flim y) (volume.restrict W))
    (hconv : Tendsto (fun m => eLpNorm (fun y => F m y - Flim y) p (volume.restrict W))
      atTop (nhds 0))
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨc : Continuous Ψ) (hΨK : HasCompactSupport Ψ)
    (hΨs : tsupport Ψ ⊆ Ω) (hΩs : Ω ⊆ Φ.source) (hWt : Φ.target ⊆ W)
    (hInt : ∀ m, Integrable (fun x => F m (Φ x) * Ψ x))
    (hIntlim : Integrable (fun x => Flim (Φ x) * Ψ x)) :
    Tendsto (fun m => ∫ x, F m (Φ x) * Ψ x) atTop (nhds (∫ x, Flim (Φ x) * Ψ x)) := by
  have hdiff := ext_tendsto_integral_comp_sub Φ hqmp hdet hC hCtop hp1 hp hFm hconv
    hΨc hΨK hΨs hΩs hWt
  have hsub : ∀ m, (∫ x, F m (Φ x) * Ψ x) - (∫ x, Flim (Φ x) * Ψ x)
      = ∫ x, (F m (Φ x) - Flim (Φ x)) * Ψ x := by
    intro m
    rw [← integral_sub (hInt m) hIntlim]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
  have h2 : Tendsto (fun m => (∫ x, F m (Φ x) * Ψ x) - (∫ x, Flim (Φ x) * Ψ x))
      atTop (nhds 0) := by
    rw [show (fun m => (∫ x, F m (Φ x) * Ψ x) - (∫ x, Flim (Φ x) * Ψ x))
        = fun m => ∫ x, (F m (Φ x) - Flim (Φ x)) * Ψ x from funext hsub]
    exact hdiff
  have h3 : Tendsto (fun m => ((∫ x, F m (Φ x) * Ψ x) - (∫ x, Flim (Φ x) * Ψ x))
      + (∫ x, Flim (Φ x) * Ψ x)) atTop (nhds (0 + (∫ x, Flim (Φ x) * Ψ x))) :=
    h2.add tendsto_const_nhds
  have hfun : (fun m => ((∫ x, F m (Φ x) * Ψ x) - (∫ x, Flim (Φ x) * Ψ x))
      + (∫ x, Flim (Φ x) * Ψ x)) = fun m => ∫ x, F m (Φ x) * Ψ x := by
    funext m
    ring
  rw [hfun] at h3
  simpa using h3

/-- 连续紧支撑函数的绝对值有界。 -/
theorem ext_exists_abs_bound_of_continuous {Θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΘ : Continuous Θ) (hK : HasCompactSupport Θ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x, |Θ x| ≤ M₀ := by
  obtain ⟨M, hM⟩ := hK.isCompact.exists_bound_of_continuousOn hΘ.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport Θ
  · have h := hM x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · have h0 : Θ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h0]

set_option maxHeartbeats 2000000 in
/-- **一般 `v ∈ W^{1,p}` 的局部弱导数恒等式**（`k = 1` 链式法则的步骤 5）。

设 `Φ` 是开集 `Ω ⊆ Φ.source` 上的 `C¹` 坐标卡，`v ∈ W^{1,p}(W)`（`Φ '' Ω ⊆ W`），
其弱导数族为 `g k`。则对支撑含于 `Ω` 的光滑紧支撑试验函数 `φ`，
`∫ (v∘Φ)·∂ᵢφ = -∫ (∑_k g_k(Φ·)·∂ᵢΦ_k)·φ`。 -/
theorem ext_integral_comp_of_memWkp
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hW : IsOpen W)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΩs : Ω ⊆ Φ.source)
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Ω)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    (hΦΩ : Φ '' Ω ⊆ W) (hWt : Φ.target ⊆ W)
    {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C) (hCtop : C ≠ ⊤)
    (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hvLp : MemLp v p (volume.restrict W))
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ k, HasWeakDerivMulti v [k] (g k))
    (hgp : ∀ k, MemLp (g k) p (volume.restrict W))
    {i : Fin n} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    ∫ x, v (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
      = -∫ x, (∑ k, g k (Φ x) * (fderiv ℝ Φ x) (EuclideanSpace.single i 1) k) * φ x := by
  classical
  -- (a) 逆映射逐点可微与拟测度保持
  have hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y := by
    intro y hy
    have hy' : y ∈ Φ.target := by rwa [Φ.symm_source] at hy
    exact ((hΦsymm.contDiffAt (Φ.open_target.mem_nhds hy')).differentiableAt (by simp)).hasFDerivAt
  have hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source)
      (volume.restrict Φ.target) := ext_quasiMeasurePreserving_chart Φ hdet
  -- (b) `v` 的逐方向弱导数
  have hwk : ∀ k, HasWeakDeriv v (g k) k := by
    intro k
    obtain ⟨h, hh, hk⟩ := hg k
    rw [show h = v from hh] at hk
    exact hk
  -- (c) `MemWkpOn p 1 W v`
  have hvW : MemWkpOn p 1 W v := by
    intro is his
    rcases is with _ | ⟨k, is'⟩
    · exact ⟨v, rfl, hvLp⟩
    · cases is' with
      | nil => exact ⟨g k, hg k, hgp k⟩
      | cons j js => exact absurd his (by simp)
  -- (d) `C^∞` 逼近
  obtain ⟨vm, hvm_cd, hvm_mem, hvm_conv⟩ :=
    exists_contDiffOn_approx_memWkp (n := n) (p := p) (k := 1) (Ω := W) hp1 hp hW hvW
  have hvmLp : ∀ m, MemLp (vm m) p (volume.restrict W) := by
    intro m
    simpa using hvm_mem m [] (by simp)
  have hconv0 : Tendsto (fun m => eLpNorm (fun x => vm m x - v x) p (volume.restrict W))
      atTop (nhds 0) := by
    obtain ⟨g0, hg0, hlim⟩ := hvm_conv [] (by simp)
    rw [show g0 = v from hg0] at hlim
    simpa using hlim
  have hconvk : ∀ k : Fin n, Tendsto (fun m => eLpNorm
      (fun x => iterDeriv (vm m) [k] x - g k x) p (volume.restrict W)) atTop (nhds 0) := by
    intro k
    obtain ⟨gk, hgk, hlim⟩ := hvm_conv [k] (by simp)
    have hgk' : HasWeakDeriv v gk k := by
      obtain ⟨h, hh, hk⟩ := hgk
      rw [show h = v from hh] at hk
      exact hk
    have hae : gk =ᵐ[volume] g k := ext_hasWeakDeriv_unique_ae hgk' (hwk k)
    have heq : (fun m => eLpNorm (fun x => iterDeriv (vm m) [k] x - gk x) p
          (volume.restrict W))
        = fun m => eLpNorm (fun x => iterDeriv (vm m) [k] x - g k x) p (volume.restrict W) := by
      funext m
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hae] with x hx
      rw [hx]
    rw [heq] at hlim
    exact hlim
  -- (e) 候选试验函数 `Ψ k = ∂ᵢΦ_k · φ`
  set Ψk : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x => (fderiv ℝ Φ x) (EuclideanSpace.single i 1) k * φ x with hΨk
  have hΨk_cont : ∀ k, Continuous (Ψk k) := by
    intro k
    have h1 : ContinuousOn (fun x => fderiv ℝ Φ x) Ω :=
      hΦ.continuousOn_fderiv_of_isOpen hΩ (by simp)
    have h2 : ContinuousOn (fun x => (fderiv ℝ Φ x) (EuclideanSpace.single i 1)) Ω :=
      h1.clm_apply continuousOn_const
    have h3 : ContinuousOn
        (fun x => (fderiv ℝ Φ x) (EuclideanSpace.single i 1) k) Ω := by
      have hcoord : Continuous (fun w : EuclideanSpace ℝ (Fin n) => w k) := by continuity
      exact hcoord.comp_continuousOn h2
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hxΩ : x ∈ Ω := hsub hx
      exact (h3.continuousAt (hΩ.mem_nhds hxΩ)).mul hφ.continuous.continuousAt
    · have hev : ∀ᶠ y in 𝓝 x, φ y = 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have hzero : Ψk k =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hev] with y hy
        simp only [hΨk, Pi.zero_apply]
        rw [hy, mul_zero]
      exact continuousAt_const.congr_of_eventuallyEq hzero
  have hΨk_supp : ∀ k, Function.support (Ψk k) ⊆ Function.support φ := by
    intro k x hx
    simp only [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by simp only [hΨk, h0, mul_zero])
  have hΨk_tsupp : ∀ k, tsupport (Ψk k) ⊆ tsupport φ := fun k => by
    simpa only [tsupport] using closure_mono (hΨk_supp k)
  have hΨk_cpt : ∀ k, HasCompactSupport (Ψk k) := fun k =>
    hc.isCompact.of_isClosed_subset (isClosed_tsupport (Ψk k)) (hΨk_tsupp k)
  have hΨk_subΩ : ∀ k, tsupport (Ψk k) ⊆ Ω := fun k => (hΨk_tsupp k).trans hsub
  have hΨk_sub : ∀ k, tsupport (Ψk k) ⊆ Φ.source := fun k => (hΨk_subΩ k).trans hΩs
  have hΨk_bound : ∀ k, ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x, |Ψk k x| ≤ M₀ :=
    fun k => ext_exists_abs_bound_of_continuous (hΨk_cont k) (hΨk_cpt k)
  -- (f) 试验函数 `∂ᵢφ`
  have hdφ_cont : Continuous (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    continuous_fderiv_apply hφ _
  have hdφ_cpt : HasCompactSupport (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) :=
    hasCompactSupport_fderiv_apply hc _
  have hdφ_sub : tsupport (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hsub
  -- (g) 可积性
  have hIntL : ∀ m, Integrable (fun x => vm m (Φ x)
      * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
    intro m
    have hF : AEStronglyMeasurable (vm m) (volume.restrict Φ.target) :=
      (hvmLp m).aestronglyMeasurable.mono_measure (Measure.restrict_mono hWt le_rfl)
    obtain ⟨M₀, hM₀0, hM₀⟩ := ext_exists_abs_bound_of_continuous hdφ_cont hdφ_cpt
    exact ext_integrable_comp_mul Φ hqmp hdet hC hCtop hfinT hWt hp1 hp hF (hvmLp m).ne
      hM₀0 hM₀ hdφ_cont (hdφ_sub.trans hΩs)
  have hIntLlim : Integrable (fun x => v (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) := by
    have hF : AEStronglyMeasurable v (volume.restrict Φ.target) :=
      hvLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hWt le_rfl)
    obtain ⟨M₀, hM₀0, hM₀⟩ := ext_exists_abs_bound_of_continuous hdφ_cont hdφ_cpt
    exact ext_integrable_comp_mul Φ hqmp hdet hC hCtop hfinT hWt hp1 hp hF hvLp.ne
      hM₀0 hM₀ hdφ_cont (hdφ_sub.trans hΩs)
  have hIntR : ∀ k m, Integrable (fun x => iterDeriv (vm m) [k] (Φ x) * Ψk k x) := by
    intro k m
    have hmem : MemLp (iterDeriv (vm m) [k]) p (volume.restrict W) := hvm_mem m [k] (by simp)
    have hF : AEStronglyMeasurable (iterDeriv (vm m) [k]) (volume.restrict Φ.target) :=
      hmem.aestronglyMeasurable.mono_measure (Measure.restrict_mono hWt le_rfl)
    obtain ⟨M₀, hM₀0, hM₀⟩ := hΨk_bound k
    exact ext_integrable_comp_mul Φ hqmp hdet hC hCtop hfinT hWt hp1 hp hF hmem.ne
      hM₀0 hM₀ (hΨk_cont k) (hΨk_sub k)
  have hIntRlim : ∀ k, Integrable (fun x => g k (Φ x) * Ψk k x) := by
    intro k
    have hF : AEStronglyMeasurable (g k) (volume.restrict Φ.target) :=
      (hgp k).aestronglyMeasurable.mono_measure (Measure.restrict_mono hWt le_rfl)
    obtain ⟨M₀, hM₀0, hM₀⟩ := hΨk_bound k
    exact ext_integrable_comp_mul Φ hqmp hdet hC hCtop hfinT hWt hp1 hp hF (hgp k).ne
      hM₀0 hM₀ (hΨk_cont k) (hΨk_sub k)
  -- (h) 逐 `m` 的恒等式与右端展开
  have hbase : ∀ m, (∫ x, vm m (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      = -∫ x, ((fderiv ℝ (vm m) (Φ x))
          ((fderiv ℝ Φ x) (EuclideanSpace.single i 1))) * φ x := by
    intro m
    exact ext_integral_comp_of_contDiffOn hΩ hW hΦ ((hvm_cd m).of_le (by simp))
      (fun x hx => hΦΩ (Set.mem_image_of_mem Φ hx)) hφ hc hsub
  have hexp : ∀ m, (∫ x, ((fderiv ℝ (vm m) (Φ x))
        ((fderiv ℝ Φ x) (EuclideanSpace.single i 1))) * φ x)
      = ∑ k : Fin n, ∫ x, iterDeriv (vm m) [k] (Φ x) * Ψk k x := by
    intro m
    have hpt : ∀ x, ((fderiv ℝ (vm m) (Φ x))
          ((fderiv ℝ Φ x) (EuclideanSpace.single i 1))) * φ x
        = ∑ k : Fin n, iterDeriv (vm m) [k] (Φ x) * Ψk k x := by
      intro x
      rw [ext_clm_apply_eq_sum (fderiv ℝ (vm m) (Φ x))
        ((fderiv ℝ Φ x) (EuclideanSpace.single i 1)), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hΨk, iterDeriv_cons, iterDeriv_nil]
      ring
    rw [show (∫ x, ((fderiv ℝ (vm m) (Φ x))
          ((fderiv ℝ Φ x) (EuclideanSpace.single i 1))) * φ x)
        = ∫ x, ∑ k : Fin n, iterDeriv (vm m) [k] (Φ x) * Ψk k x from by
      rw [funext hpt]]
    exact integral_finsetSum _ (fun k _ => hIntR k m)
  -- (i) 取极限
  have hL : Tendsto (fun m => ∫ x, vm m (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      atTop (nhds (∫ x, v (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
    refine ext_tendsto_integral_comp (Ω := Ω) Φ hqmp hdet hC hCtop hp1 hp ?_ hconv0
      hdφ_cont hdφ_cpt hdφ_sub hΩs hWt hIntL hIntLlim
    intro m
    exact ((hvmLp m).aestronglyMeasurable.sub hvLp.aestronglyMeasurable)
  have hRk : ∀ k : Fin n, Tendsto (fun m => ∫ x, iterDeriv (vm m) [k] (Φ x) * Ψk k x)
      atTop (nhds (∫ x, g k (Φ x) * Ψk k x)) := by
    intro k
    refine ext_tendsto_integral_comp (Ω := Ω) (Ψ := Ψk k) Φ hqmp hdet hC hCtop hp1 hp ?_
      (hconvk k) (hΨk_cont k) (hΨk_cpt k) (hΨk_subΩ k) hΩs hWt (hIntR k) (hIntRlim k)
    intro m
    exact ((hvm_mem m [k] (by simp)).aestronglyMeasurable.sub (hgp k).aestronglyMeasurable)
  have hsum : ∀ s : Finset (Fin n), Tendsto (fun m => s.sum
      (fun k => ∫ x, iterDeriv (vm m) [k] (Φ x) * Ψk k x)) atTop
      (nhds (s.sum (fun k => ∫ x, g k (Φ x) * Ψk k x))) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hRk a).add ih
  have hR := hsum Finset.univ
  -- (j) 组装
  have hEqm : ∀ m, (∫ x, vm m (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      = -∑ k : Fin n, ∫ x, iterDeriv (vm m) [k] (Φ x) * Ψk k x := by
    intro m
    rw [hbase m, hexp m]
  have hneg : Tendsto (fun m => -∑ k : Fin n, ∫ x, iterDeriv (vm m) [k] (Φ x) * Ψk k x)
      atTop (nhds (-∑ k : Fin n, ∫ x, g k (Φ x) * Ψk k x)) := hR.neg
  have hL' : Tendsto (fun m => -∑ k : Fin n, ∫ x, iterDeriv (vm m) [k] (Φ x) * Ψk k x)
      atTop (nhds (∫ x, v (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1))) := by
    rw [show (fun m => -∑ k : Fin n, ∫ x, iterDeriv (vm m) [k] (Φ x) * Ψk k x)
        = fun m => ∫ x, vm m (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1) from
      funext (fun m => (hEqm m).symm)]
    exact hL
  have hkey : (∫ x, v (Φ x) * (fderiv ℝ φ x) (EuclideanSpace.single i 1))
      = -∑ k : Fin n, ∫ x, g k (Φ x) * Ψk k x := tendsto_nhds_unique hL' hneg
  rw [hkey, neg_inj]
  rw [show (fun x => (∑ k : Fin n, g k (Φ x) * (fderiv ℝ Φ x) (EuclideanSpace.single i 1) k)
        * φ x) = fun x => ∑ k : Fin n, g k (Φ x) * Ψk k x from by
    funext x
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [hΨk]
    ring]
  exact (integral_finsetSum _ (fun k _ => hIntRlim k)).symm




/-- `C¹` 函数的偏导数分量在开集上连续。 -/
theorem ext_continuousOn_fderiv_coord {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (i k : Fin n) :
    ContinuousOn (fun x => (fderiv ℝ Φ x) (EuclideanSpace.single i 1) k) Ω := by
  have h1 : ContinuousOn (fun x => fderiv ℝ Φ x) Ω :=
    hΦ.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have h2 : ContinuousOn (fun x => (fderiv ℝ Φ x) (EuclideanSpace.single i 1)) Ω :=
    h1.clm_apply continuousOn_const
  have hcoord : Continuous (fun w : EuclideanSpace ℝ (Fin n) => w k) := by continuity
  exact hcoord.comp_continuousOn h2

/-- 在开集 `Ω` 上连续、且支撑闭包含于 `Ω` 的函数在全空间连续。 -/
theorem ext_continuous_of_continuousOn_of_tsupport_subset
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω)
    (hsub : tsupport f ⊆ Ω) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.continuousAt (hΩ.mem_nhds (hsub hx))
  · have hev : ∀ᶠ y in 𝓝 x, f y = 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    exact continuousAt_const.congr_of_eventuallyEq hev

/-- `tsupport (A · ψ) ⊆ tsupport ψ`（逐点形式，避免 `Pi.mul` 的实例差异）。 -/
theorem ext_tsupport_mul_subset_right {A ψ : EuclideanSpace ℝ (Fin n) → ℝ} :
    tsupport (fun x => A x * ψ x) ⊆ tsupport ψ := by
  have hsupp : Function.support (fun x => A x * ψ x) ⊆ Function.support ψ := by
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by simp [h0])
  simpa only [tsupport] using closure_mono hsupp

/-- 右因子紧支撑时 `A · ψ` 紧支撑（逐点形式）。 -/
theorem ext_hasCompactSupport_mul_right {A ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : HasCompactSupport ψ) : HasCompactSupport (fun x => A x * ψ x) :=
  hψ.isCompact.of_isClosed_subset (isClosed_tsupport _) ext_tsupport_mul_subset_right

set_option maxHeartbeats 2000000 in
/-- **一般 `v ∈ W^{1,p}` 的截断链式法则（全空间弱导数形式）**（`k = 1` 链式法则的步骤 6）。

`v ∈ W^{1,p}(W)`、`Φ` 为把 `Ω` 映入 `W` 的 `C¹` 坐标卡、`θ` 为光滑紧支撑且
`tsupport θ ⊆ Ω`。则 `θ·(v∘Φ)` 在全空间有弱导数
`θ·(∑_k g_k(Φ·)·∂ᵢΦ_k) + (∂ᵢθ)·(v∘Φ)`。

证明：局部恒等式用 `ext_integral_comp_of_memWkp`，截断升级用
`ext_hasWeakDeriv_mul_of_local`；可积性与局部可积性由换元估计
`ext_integrable_comp_mul` 提供。 -/
theorem ext_hasWeakDeriv_mul_comp_of_memWkp
    {Ω W : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hW : IsOpen W)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΩs : Ω ⊆ Φ.source)
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Ω)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    (hΦΩ : Φ '' Ω ⊆ W) (hWt : Φ.target ⊆ W)
    {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C) (hCtop : C ≠ ⊤)
    (hfinT : volume Φ.target ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hvLp : MemLp v p (volume.restrict W))
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ k, HasWeakDerivMulti v [k] (g k))
    (hgp : ∀ k, MemLp (g k) p (volume.restrict W))
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ω) (i : Fin n) :
    HasWeakDeriv (fun x => θ x * v (Φ x))
      (fun x => θ x * (∑ k, g k (Φ x) * (fderiv ℝ Φ x) (EuclideanSpace.single i 1) k)
        + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * v (Φ x)) i := by
  classical
  -- 候选导数缩写
  set G : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => ∑ k, g k (Φ x) * (fderiv ℝ Φ x) (EuclideanSpace.single i 1) k with hG
  -- 坐标卡数据
  have hdet : ∀ y ∈ Φ.symm.source, HasFDerivAt (⇑Φ.symm) (fderiv ℝ (⇑Φ.symm) y) y := by
    intro y hy
    have hy' : y ∈ Φ.target := by rwa [Φ.symm_source] at hy
    exact ((hΦsymm.contDiffAt (Φ.open_target.mem_nhds hy')).differentiableAt (by simp)).hasFDerivAt
  have hqmp : QuasiMeasurePreserving (⇑Φ) (volume.restrict Φ.source)
      (volume.restrict Φ.target) := ext_quasiMeasurePreserving_chart Φ hdet
  -- 局部恒等式
  have hid : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, (fun y => v (Φ y)) x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)
        = -∫ x, G x * φ x := by
    intro φ hφ hc hsub
    have h := ext_integral_comp_of_memWkp (n := n) (i := i) hΩ hW Φ hΩs hΦ hΦsymm hΦΩ hWt
      hC hCtop hfinT hp1 hp hvLp hg hgp hφ hc hsub
    simpa only [hG] using h
  -- 辅助：`v∘Φ` 与 `G` 分别与紧支撑于 `Ω` 的连续函数之积可积
  have hIv : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Ω → Integrable (fun x => v (Φ x) * ψ x) := by
    intro ψ hψ hψc hψs
    have hF : AEStronglyMeasurable v (volume.restrict Φ.target) :=
      hvLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hWt le_rfl)
    obtain ⟨M₀, hM₀0, hM₀⟩ := ext_exists_abs_bound_of_continuous hψ.continuous hψc
    exact ext_integrable_comp_mul Φ hqmp hdet hC hCtop hfinT hWt hp1 hp hF hvLp.ne
      hM₀0 hM₀ hψ.continuous (hψs.trans hΩs)
  have hIgk : ∀ (k : Fin n) (ψ : EuclideanSpace ℝ (Fin n) → ℝ), Continuous ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Ω → Integrable (fun x => g k (Φ x)
        * ((fderiv ℝ Φ x) (EuclideanSpace.single i 1) k * ψ x)) := by
    intro k ψ hψ hψc hψs
    have hcont : Continuous (fun x =>
        (fderiv ℝ Φ x) (EuclideanSpace.single i 1) k * ψ x) :=
      ext_continuous_of_continuousOn_of_tsupport_subset hΩ
        ((ext_continuousOn_fderiv_coord hΩ hΦ i k).mul hψ.continuousOn)
        (ext_tsupport_mul_subset_right.trans hψs)
    have hcpt : HasCompactSupport (fun x =>
        (fderiv ℝ Φ x) (EuclideanSpace.single i 1) k * ψ x) :=
      ext_hasCompactSupport_mul_right hψc
    obtain ⟨M₀, hM₀0, hM₀⟩ := ext_exists_abs_bound_of_continuous hcont hcpt
    have hF : AEStronglyMeasurable (g k) (volume.restrict Φ.target) :=
      (hgp k).aestronglyMeasurable.mono_measure (Measure.restrict_mono hWt le_rfl)
    exact ext_integrable_comp_mul Φ hqmp hdet hC hCtop hfinT hWt hp1 hp hF (hgp k).ne
      hM₀0 hM₀ hcont (ext_tsupport_mul_subset_right.trans (hψs.trans hΩs))
  have hIg : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Ω → Integrable (fun x => G x * ψ x) := by
    intro ψ hψ hψc hψs
    have hsum : Integrable (fun x => ∑ k, g k (Φ x)
        * ((fderiv ℝ Φ x) (EuclideanSpace.single i 1) k * ψ x)) :=
      integrable_finsetSum _ (fun k _ => hIgk k ψ hψ.continuous hψc hψs)
    have h2 : Integrable (fun x => (∑ k, g k (Φ x)
        * (fderiv ℝ Φ x) (EuclideanSpace.single i 1) k) * ψ x) := by
      refine hsum.congr (Filter.Eventually.of_forall (fun x => ?_))
      show ∑ k, g k (Φ x) * ((fderiv ℝ Φ x) (EuclideanSpace.single i 1) k * ψ x)
        = (∑ k, g k (Φ x) * (fderiv ℝ Φ x) (EuclideanSpace.single i 1) k) * ψ x
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    simpa only [hG] using h2
  have hLIw : LocallyIntegrable (fun x => θ x * v (Φ x)) volume := by
    have hInt : Integrable (fun x => v (Φ x) * θ x) := hIv θ hθ hθc hθs
    exact (hInt.congr (Filter.Eventually.of_forall (fun x => by ring))).locallyIntegrable
  have hLIg : LocallyIntegrable (fun x => θ x * G x
      + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * v (Φ x)) volume := by
    have hIntG : Integrable (fun x => θ x * G x) := by
      have h := hIg θ hθ hθc hθs
      exact h.congr (Filter.Eventually.of_forall (fun x => by ring))
    have hIntD : Integrable (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)
        * v (Φ x)) := by
      have hcont : Continuous (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
        continuous_fderiv_apply hθ _
      have hcpt : HasCompactSupport (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
        hasCompactSupport_fderiv_apply hθc _
      have hsub : tsupport (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) ⊆ Ω :=
        (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hθs
      have hdθ : ContDiff ℝ (↑(⊤ : ℕ∞))
          (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
        (hθ.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const
      have hD := hIv (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) hdθ hcpt hsub
      exact hD.congr (Filter.Eventually.of_forall (fun x => by ring))
    exact (hIntG.add hIntD).locallyIntegrable
  have hmain := ext_hasWeakDeriv_mul_of_local hΩ hid hθ hθs hLIw hLIg hIv hIg
  simpa only [hG] using hmain





/-- **带拉平数据的边界覆盖**（组装第 1 步）。

加强 `exists_boundaryFlatteningCover`：除 `V i ⊆ (Ψ i).source` 外，还带上
拉平等式 `Ψ i '' (U ∩ V i) = (Ψ i).target ∩ {0 < y_t}` 与 `Ψ i`、`Ψ i.symm` 的 `C¹` 性。
这些额外分量本来就在 `IsC1Boundary` 的定义里，只是原引理的结论把它们丢掉了。 -/
theorem ext_exists_boundaryFlatteningCover_data [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (_hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsC1Boundary U) :
    ∃ (m : ℕ) (Ψ : Fin m → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))) (V : Fin m → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, IsOpen (V i)) ∧ frontier U ⊆ ⋃ i, V i ∧
      (∀ i, V i ⊆ (Ψ i).source) ∧
      (∀ i, ContDiffOn ℝ 1 (Ψ i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (Ψ i).source) ∧
      (∀ i, ContDiffOn ℝ 1 (Ψ i).symm (Ψ i).target) ∧
      (∀ i, Ψ i '' (U ∩ V i) = {y | y ∈ (Ψ i).target ∧ 0 < y (lastCoord (n := n))}) := by
  classical
  have hbdd : Bornology.IsBounded (frontier U) := hUb.closure.subset frontier_subset_closure
  have hcomp : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier hbdd
  have hsel : ∀ x : frontier U,
      ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
        (Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
        IsOpen V ∧ (x : EuclideanSpace ℝ (Fin n)) ∈ V ∧ V ⊆ Ψ.source ∧
        ContDiffOn ℝ 1 (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) Ψ.source ∧
        ContDiffOn ℝ 1 (Ψ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          Ψ.target ∧
        Ψ '' (U ∩ V) = {y | y ∈ Ψ.target ∧ 0 < y (lastCoord (n := n))} := by
    intro x
    obtain ⟨V, hVo, hxV, Ψ, hsub, hΨ, hΨs, hflat⟩ := hC1 x x.2
    exact ⟨V, Ψ, hVo, hxV, hsub, hΨ, hΨs, hflat⟩
  choose Vf Ψf hVfo hxV hVsub hΨcd hΨscd hflat using hsel
  have hcov : frontier U ⊆ ⋃ x : frontier U, Vf x :=
    fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun x : frontier U => Vf x) (fun x => hVfo x) hcov
  refine ⟨Fintype.card ↥t, fun i => Ψf ↑((Fintype.equivFin ↥t).symm i),
    fun i => Vf ↑((Fintype.equivFin ↥t).symm i), fun i => hVfo _, ?_, fun i => hVsub _,
    fun i => hΨcd _, fun i => hΨscd _, fun i => hflat _⟩
  intro x hx
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
  refine Set.mem_iUnion.2 ⟨(Fintype.equivFin ↥t) ⟨y, hyt⟩, ?_⟩
  show x ∈ Vf ↑((Fintype.equivFin ↥t).symm ((Fintype.equivFin ↥t) ⟨y, hyt⟩))
  simpa using hxy

/-! ## 零延拓工具（组装第 4 步的前置）

`θ·u` 的支撑含于开集 `U`，故它在全空间上的 `Lᵖ` 归属、可积性、局部可积性都只依赖
它在 `U` 上的对应性质。下面几条把 `volume.restrict U` 上的结论搬到 `volume` 上。 -/

/-- 支撑含于 `U` 时 `Lᵖ` 半范数只看 `U`。 -/
theorem ext_eLpNorm_eq_restrict_of_tsupport_subset {p : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : tsupport f ⊆ U) :
    eLpNorm f p volume = eLpNorm f p (volume.restrict U) := by
  have hsupp : f = U.indicator f := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
    · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hc => hx (hf hc))
      rw [Set.indicator_of_notMem hx, h0]
  conv_lhs => rw [hsupp]
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet]

/-- 支撑含于 `U` 时 `MemLp` 从 `U` 上的限制升到全空间。 -/
theorem ext_memLp_of_memLp_restrict_of_tsupport_subset {p : ℝ≥0∞}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : tsupport f ⊆ U)
    (h : MemLp f p (volume.restrict U)) : MemLp f p volume := by
  rw [memLp_iff] at h ⊢
  rwa [ext_eLpNorm_eq_restrict_of_tsupport_subset hU hf]

/-- 支撑含于 `U` 时 `Integrable` 从 `U` 上的限制升到全空间。 -/
theorem ext_integrable_of_integrable_restrict_of_tsupport_subset
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : tsupport f ⊆ U)
    (h : Integrable f (volume.restrict U)) : Integrable f volume := by
  rw [← memLp_one_iff_integrable] at h ⊢
  exact ext_memLp_of_memLp_restrict_of_tsupport_subset hU hf h

/-- 乘以有界可测因子不改变 `Lᵖ` 归属。 -/
theorem ext_memLp_mul_of_abs_le {p : ℝ≥0∞} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f ψ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : MemLp f p μ) (hψ : AEStronglyMeasurable ψ μ)
    (h : ∀ᵐ x ∂μ, |ψ x| ≤ M) :
    MemLp (fun x => ψ x * f x) p μ := by
  have hg : MemLp (fun x => M * f x) p μ :=
    MeasureTheory.MemLp.const_mul (𝕜 := ℝ) (f := f) hf M
  refine hg.of_le (hψ.mul hf.aestronglyMeasurable) ?_
  filter_upwards [h] with x hx
  have h1 : ‖ψ x * f x‖ = ‖ψ x‖ * ‖f x‖ := norm_mul _ _
  have h2 : ‖M * f x‖ = M * ‖f x‖ := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hM]
  rw [h1, h2, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg (f x))

/-- `tsupport (ψ · A) ⊆ tsupport ψ`（逐点形式，与 `ext_tsupport_mul_subset_right` 对称）。 -/
theorem ext_tsupport_mul_subset_left {A ψ : EuclideanSpace ℝ (Fin n) → ℝ} :
    tsupport (fun x => ψ x * A x) ⊆ tsupport ψ := by
  have hsupp : Function.support (fun x => ψ x * A x) ⊆ Function.support ψ := by
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by simp [h0])
  simpa only [tsupport] using closure_mono hsupp

/-- `tsupport (f + g) ⊆ tsupport f ∪ tsupport g`（逐点形式）。 -/
theorem ext_tsupport_add_subset {f g : EuclideanSpace ℝ (Fin n) → ℝ} :
    tsupport (fun x => f x + g x) ⊆ tsupport f ∪ tsupport g := by
  have hsupp : Function.support (fun x => f x + g x) ⊆
      Function.support f ∪ Function.support g := by
    intro x hx
    simp only [Function.mem_support] at hx
    by_cases hf : f x = 0
    · refine Or.inr ?_
      intro hg
      exact hx (by simp [hf, hg])
    · exact Or.inl hf
  have h := closure_mono hsupp
  rw [closure_union] at h
  simpa only [tsupport] using h

set_option maxHeartbeats 2000000 in
/-- **内部片**（组装第 4 步）。

`u ∈ W^{1,p}(U)`、`θ` 光滑紧支撑、`tsupport θ ⊆ U` 时 `θ·u ∈ W^{1,p}(ℝⁿ)`，
弱导数为 `θ·∂ᵢu + (∂ᵢθ)·u`。

这就是「零延拓」：`θ·u` 在 `U` 外为零；局部恒等式
`∫ u ∂ᵢφ = -∫ ∂ᵢu · φ`（`φ` 支撑含于 `U`）来自 `u` 的弱导数定义，截断升级用
`ext_hasWeakDeriv_mul_of_local`，可积性由 `Lᵖ(U)` 与 `ext_*_of_tsupport_subset` 提供。 -/
theorem ext_memWkpOn_truncation {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 U u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ U) :
    MemWkpOn p 1 Set.univ (fun x => θ x * u x) := by
  classical
  have hUmeas : MeasurableSet U := hUo.measurableSet
  -- `u` 在 `U` 上的 `Lᵖ` 归属与各方向的弱导数
  have huLp : MemLp u p (volume.restrict U) := by
    obtain ⟨g0, hg0, h0⟩ := hu [] (by simp)
    rwa [show g0 = u from hg0] at h0
  have hder : ∀ i : Fin n, ∃ g, HasWeakDeriv u g i ∧ MemLp g p (volume.restrict U) := by
    intro i
    obtain ⟨g, hg, hgp⟩ := hu [i] (by simp)
    obtain ⟨h, hh, hk⟩ := hg
    rw [show h = u from hh] at hk
    exact ⟨g, hk, hgp⟩
  choose g hg hgp using hder
  -- `θ` 与其方向导数的界
  obtain ⟨M, hM0, hM⟩ := ext_exists_abs_bound_of_continuous hθ.continuous hθc
  have hdθ : ∀ i : Fin n, ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
    fun i => (hθ.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const
  have hdθc : ∀ i : Fin n, HasCompactSupport
      (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
    fun i => hasCompactSupport_fderiv_apply hθc _
  have hdθs : ∀ i : Fin n, tsupport
      (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) ⊆ U :=
    fun i => (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hθs
  have hbd : ∀ i : Fin n, ∃ Md : ℝ, 0 ≤ Md ∧
      ∀ x, |(fderiv ℝ θ x) (EuclideanSpace.single i 1)| ≤ Md :=
    fun i => ext_exists_abs_bound_of_continuous (hdθ i).continuous (hdθc i)
  choose Md hMd0 hMd using hbd
  -- 有界因子乘 `Lᵖ` 元仍是 `Lᵖ` 元
  have hmul : ∀ (f ψ : EuclideanSpace ℝ (Fin n) → ℝ) (M' : ℝ), 0 ≤ M' →
      MemLp f p (volume.restrict U) → (∀ x, |ψ x| ≤ M') → Continuous ψ →
      MemLp (fun x => ψ x * f x) p (volume.restrict U) := by
    intro f ψ M' hM' hf hψb hψc
    exact ext_memLp_mul_of_abs_le hM' hf hψc.aestronglyMeasurable
      (Filter.Eventually.of_forall hψb)
  have hmul' : ∀ (f ψ : EuclideanSpace ℝ (Fin n) → ℝ) (M' : ℝ), 0 ≤ M' →
      MemLp f p (volume.restrict U) → (∀ x, |ψ x| ≤ M') → Continuous ψ →
      MemLp (fun x => f x * ψ x) p (volume.restrict U) := by
    intro f ψ M' hM' hf hψb hψc
    exact MeasureTheory.MemLp.ae_eq
      (Filter.Eventually.of_forall (fun x => by ring))
      (hmul f ψ M' hM' hf hψb hψc)
  -- 光滑试验函数版本的 `Integrable`（`u` 与各 `g i`）
  have hIw : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ U → Integrable (fun x => u x * ψ x) volume := by
    intro ψ hψ hψc hψs
    obtain ⟨Mψ, hMψ0, hMψ⟩ := ext_exists_abs_bound_of_continuous hψ.continuous hψc
    have h1 : MemLp (fun x => u x * ψ x) p (volume.restrict U) :=
      hmul' u ψ Mψ hMψ0 huLp hMψ hψ.continuous
    have hK : IsCompact (tsupport ψ) := hψc.isCompact
    haveI : IsFiniteMeasure (volume.restrict (tsupport ψ)) :=
      ⟨by simpa using hK.measure_lt_top⟩
    have h2 : MemLp (fun x => u x * ψ x) p (volume.restrict (tsupport ψ)) :=
      h1.mono_measure (Measure.restrict_mono hψs le_rfl)
    have h3 : MemLp (fun x => u x * ψ x) 1 (volume.restrict (tsupport ψ)) :=
      h2.mono_exponent hp1
    have h4 : Integrable (fun x => u x * ψ x) (volume.restrict (tsupport ψ)) := by
      rwa [memLp_one_iff_integrable] at h3
    exact ext_integrable_of_integrable_restrict_of_tsupport_subset hK.measurableSet
      (ext_tsupport_mul_subset_right (A := u) (ψ := ψ)) h4
  have hIg : ∀ (i : Fin n) (ψ : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞)) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      Integrable (fun x => g i x * ψ x) volume := by
    intro i ψ hψ hψc hψs
    obtain ⟨Mψ, hMψ0, hMψ⟩ := ext_exists_abs_bound_of_continuous hψ.continuous hψc
    have h1 : MemLp (fun x => g i x * ψ x) p (volume.restrict U) :=
      hmul' (g i) ψ Mψ hMψ0 (hgp i) hMψ hψ.continuous
    have hK : IsCompact (tsupport ψ) := hψc.isCompact
    haveI : IsFiniteMeasure (volume.restrict (tsupport ψ)) :=
      ⟨by simpa using hK.measure_lt_top⟩
    have h2 : MemLp (fun x => g i x * ψ x) p (volume.restrict (tsupport ψ)) :=
      h1.mono_measure (Measure.restrict_mono hψs le_rfl)
    have h3 : MemLp (fun x => g i x * ψ x) 1 (volume.restrict (tsupport ψ)) :=
      h2.mono_exponent hp1
    have h4 : Integrable (fun x => g i x * ψ x) (volume.restrict (tsupport ψ)) := by
      rwa [memLp_one_iff_integrable] at h3
    exact ext_integrable_of_integrable_restrict_of_tsupport_subset hK.measurableSet
      (ext_tsupport_mul_subset_right (A := g i) (ψ := ψ)) h4
  -- 主归纳：多指标长度为 0 或 1
  intro is his
  rcases is with _ | ⟨i, is'⟩
  · -- 零阶：`θ·u` 本身
    refine ⟨fun x => θ x * u x, rfl, ?_⟩
    have h2 : MemLp (fun x => θ x * u x) p (volume.restrict U) :=
      hmul u θ M hM0 huLp hM hθ.continuous
    have h3 : tsupport (fun x => θ x * u x) ⊆ U :=
      (ext_tsupport_mul_subset_left (A := u) (ψ := θ)).trans hθs
    simpa only [Measure.restrict_univ] using
      ext_memLp_of_memLp_restrict_of_tsupport_subset hUmeas h3 h2
  · cases is' with
    | nil =>
        -- 一阶：候选导数与弱导数
        have hcandLp : MemLp
            (fun x => θ x * g i x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x)
            p volume := by
          have h1' : MemLp (fun x => θ x * g i x) p (volume.restrict U) :=
            hmul (g i) θ M hM0 (hgp i) hM hθ.continuous
          have h2' : MemLp
              (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x)
              p (volume.restrict U) :=
            hmul u (fun y => (fderiv ℝ θ y) (EuclideanSpace.single i 1)) (Md i) (hMd0 i)
              huLp (hMd i) (hdθ i).continuous
          have h3 : MemLp
              (fun x => θ x * g i x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x)
              p (volume.restrict U) := h1'.add h2'
          have h4 : tsupport
              (fun x => θ x * g i x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x) ⊆ U := by
            refine (ext_tsupport_add_subset (f := fun x => θ x * g i x)
              (g := fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x)).trans ?_
            refine Set.union_subset ?_ ?_
            · exact (ext_tsupport_mul_subset_left (A := g i) (ψ := θ)).trans hθs
            · exact ((ext_tsupport_mul_subset_left (A := u)
                (ψ := fun y => (fderiv ℝ θ y) (EuclideanSpace.single i 1))).trans (hdθs i))
          exact ext_memLp_of_memLp_restrict_of_tsupport_subset hUmeas h4 h3
        have hweak : HasWeakDeriv (fun x => θ x * u x)
            (fun x => θ x * g i x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x) i := by
          have hid : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
              HasCompactSupport φ → tsupport φ ⊆ U →
              ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = -∫ x, g i x * φ x :=
            fun φ hφ hφc _ => (hg i).integral_eq_neg hφ hφc
          have hLIw : LocallyIntegrable (fun x => θ x * u x) volume := by
            have h := hIw θ hθ hθc hθs
            exact (h.congr (Filter.Eventually.of_forall (fun x => by ring))).locallyIntegrable
          have hLIg : LocallyIntegrable
              (fun x => θ x * g i x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x)
              volume := by
            have h1 : Integrable (fun x => g i x * θ x) volume := hIg i θ hθ hθc hθs
            have h1' : Integrable (fun x => θ x * g i x) volume :=
              h1.congr (Filter.Eventually.of_forall (fun x => by ring))
            have h2 : Integrable
                (fun x => u x * (fun y => (fderiv ℝ θ y) (EuclideanSpace.single i 1)) x) volume :=
              hIw (fun y => (fderiv ℝ θ y) (EuclideanSpace.single i 1)) (hdθ i) (hdθc i) (hdθs i)
            have h2' : Integrable
                (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x) volume :=
              h2.congr (Filter.Eventually.of_forall (fun x => by ring))
            exact (h1'.add h2').locallyIntegrable
          exact ext_hasWeakDeriv_mul_of_local hUo hid hθ hθs hLIw hLIg hIw
            (fun ψ hψ hψc hψs => hIg i ψ hψ hψc hψs)
        exact ⟨fun x => θ x * g i x + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u x,
          ⟨fun x => θ x * u x, rfl, hweak⟩,
          by simpa only [Measure.restrict_univ] using hcandLp⟩
    | cons j js => exact absurd his (by simp)


/-- **`W^{k,p}(Ω)` 对有限和封闭**（组装第 5 步的拼接工具）。

由 `MemWkpOn.add` 与零函数的 `memWkpOn_zero` 对 `Finset` 归纳。 -/
theorem ext_memWkpOn_sum {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ι : Type*}
    (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ∀ i ∈ s, MemWkpOn p k Ω (f i)) :
    MemWkpOn p k Ω (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [show (fun x => ∑ i ∈ (∅ : Finset ι), f i x) = 0 from by funext x; simp]
      exact memWkpOn_zero p k Ω
  | insert a s ha ih =>
      have h1 : MemWkpOn p k Ω (f a) := h a (Finset.mem_insert_self a s)
      have h2 : MemWkpOn p k Ω (fun x => ∑ i ∈ s, f i x) :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      rw [show (fun x => ∑ i ∈ insert a s, f i x) = (f a + fun x => ∑ i ∈ s, f i x) from by
        funext x; simp [Finset.sum_insert ha]]
      exact h1.add h2

/-- **全空间 `W^{1,p}` 乘光滑紧支撑截断**（组装第 5 步用）：
`u ∈ W^{1,p}(ℝⁿ)`、`θ ∈ C_c^∞` ⟹ `θ·u ∈ W^{1,p}(ℝⁿ)`。
它是 `ext_memWkpOn_truncation` 在 `U = univ` 时的特例。 -/
theorem ext_memWkpOn_mul_of_global {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 Set.univ u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) :
    MemWkpOn p 1 Set.univ (fun x => θ x * u x) :=
  ext_memWkpOn_truncation hp1 isOpen_univ hu hθ hθc (Set.subset_univ _)

/-- **`C¹` 微分同胚下 `W^{1,p}` 的局部不变性（源侧 → 目标侧）**（`k = 1`）。

设 `Ω` 是目标侧开集、`u ∈ W^{1,p}(Ω)`、`Φ` 是双向 `C¹` 的坐标卡、`θ` 是光滑紧支撑函数且
`tsupport θ ⊆ Φ.source ∩ Φ ⁻¹' Ω`（即 `θ` 落在卡的源侧，且 `Φ` 把 `θ` 的支撑映进 `Ω`）。
则复合 `θ·(u∘Φ)` 属于 `W^{1,p}(ℝⁿ)`，其弱导数为
`θ·(∑_k (∂_k u)(Φ·)·∂ᵢΦ_k) + (∂ᵢθ)·(u∘Φ)`。

这是 Evans §5.4 扩张定理所需要的「拉平坐标卡下 `W^{1,p}` 不变性」的 `k = 1` 情形。

## 证明

关键在于 `MemWkpOn` 用的是**全空间**弱导数：`OpenPartialHomeomorph` 的强制转型在
`source` 外取任意值（无用数据），故不能直接对未截断的 `u∘Φ` 陈述结论，必须带截断 `θ`。
证明分三步：

1. 把卡限制到 `s := Φ.source ∩ Φ⁻¹' Ω`（`Φ.restr s`）。由 `PartialEquiv.restr_target`，
   限制卡的 target 恰为 `Φ.target ∩ Ω ⊆ Ω`，于是已证的
   `ext_hasWeakDeriv_mul_comp_of_memWkp`（其假设含 `Φ.target ⊆ W`）在 `W := Ω` 下可用；
   而 `Φ.restr s` 的强制转型与 `Φ` **定义上相同**（`PartialEquiv.restr_coe` 为 `rfl`），
   故得到的弱导数正是 `θ·(u∘Φ)` 的。
2. 复合 `u∘Φ` 与各 `(∂_k u)∘Φ` 在 `s` 上的 `Lᵖ` 归属由换元估计 `ext_eLpNorm_comp_le`
   给出（`Φ.target ∩ Ω ⊆ Ω` 上的 `Lᵖ` 界由 `eLpNorm_mono_measure` 拉回）。
3. 候选导数的 `Lᵖ` 归属：逐 `k` 把乘子 `∂ᵢΦ_k` 用支撑 `tsupport θ` 上的界截断
   （`IsCompact.exists_bound_of_continuousOn`），再乘上 `θ·(g_k∘Φ)`；最后对有限和用
   `eLpNorm_sum_le`，并由 `tsupport θ` 把 `Lᵖ(restrict s)` 升为全空间 `Lᵖ`。

注意 `p = ⊤` 不在此引理范围内（`ext_eLpNorm_comp_le` 要求 `p ≠ ⊤`）。 -/
theorem ext_memWkpOn_comp_of_memWkp [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΦ : ContDiffOn ℝ 1 (⇑Φ) Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 (⇑Φ.symm) Φ.target)
    {C : ℝ≥0∞}
    (hC : ∀ y ∈ Φ.target ∩ Ω, ENNReal.ofReal |(fderiv ℝ (⇑Φ.symm) y).det| ≤ C) (hCtop : C ≠ ⊤)
    (hfinT : volume (Φ.target ∩ Ω) ≠ ⊤)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p 1 Ω u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Φ.source ∩ Φ ⁻¹' Ω) :
    MemWkpOn p 1 Set.univ (fun x => θ x * u (Φ x)) := by
  classical
  -- ## 1. 记号与限制后的坐标卡
  set s : Set (EuclideanSpace ℝ (Fin n)) := Φ.source ∩ Φ ⁻¹' Ω with hsdef
  have hs : IsOpen s := hΦ.continuousOn.isOpen_inter_preimage Φ.open_source hΩ
  have hsub : s ⊆ Φ.source := Set.inter_subset_left
  set Φ₁ := Φ.restr s with hΦ₁def
  have hsrc₁ : Φ₁.source = s := by
    rw [hΦ₁def, OpenPartialHomeomorph.restr_source, hs.interior_eq]
    exact Set.inter_eq_right.mpr hsub
  have htgt₁ : Φ₁.target = Φ.target ∩ Ω := by
    rw [hΦ₁def, OpenPartialHomeomorph.restr_target, hs.interior_eq]
    ext y
    constructor
    · rintro ⟨hyt, hy⟩
      refine ⟨hyt, ?_⟩
      have h2 : Φ (Φ.symm y) ∈ Ω := hy.2
      rwa [Φ.right_inv hyt] at h2
    · rintro ⟨hyt, hy⟩
      refine ⟨hyt, ?_, ?_⟩
      · have h1 : Φ.symm y ∈ Φ.symm '' Φ.target := Set.mem_image_of_mem _ hyt
        rwa [← Φ.symm_source, OpenPartialHomeomorph.image_source_eq_target, Φ.symm_target] at h1
      · show Φ (Φ.symm y) ∈ Ω
        rwa [Φ.right_inv hyt]
  -- ## 2. `u ∈ W^{1,p}(Ω)` 的数据
  have huLp : MemLp u p (volume.restrict Ω) := by
    obtain ⟨g0, hg0, h0⟩ := hu [] (by simp)
    rwa [show g0 = u from hg0] at h0
  have hder : ∀ i : Fin n, ∃ g, HasWeakDeriv u g i ∧ MemLp g p (volume.restrict Ω) := by
    intro i
    obtain ⟨g, hg, hgp⟩ := hu [i] (by simp)
    obtain ⟨h, hh, hk⟩ := hg
    rw [show h = u from hh] at hk
    exact ⟨g, hk, hgp⟩
  choose g hg hgp using hder
  have hLIu : LocallyIntegrable u volume := (hg (lastCoord (n := n))).1
  have huMeas : AEStronglyMeasurable u (volume.restrict Φ₁.target) :=
    hLIu.aestronglyMeasurable.restrict
  -- ## 3. 限制卡上的换元数据
  have hdet₁ : ∀ y ∈ Φ₁.symm.source, HasFDerivAt (⇑Φ₁.symm) (fderiv ℝ (⇑Φ₁.symm) y) y := by
    intro y hy
    have hyT : y ∈ Φ₁.target := by rwa [Φ₁.symm_source] at hy
    have hyT' : y ∈ Φ.target := by rw [htgt₁] at hyT; exact hyT.1
    exact ((hΦsymm.contDiffAt (Φ.open_target.mem_nhds hyT')).differentiableAt (by simp)).hasFDerivAt
  have hqmp₁ : QuasiMeasurePreserving (⇑Φ₁) (volume.restrict Φ₁.source)
      (volume.restrict Φ₁.target) := ext_quasiMeasurePreserving_chart Φ₁ hdet₁
  have hC₁ : ∀ y ∈ Φ₁.symm.source, ENNReal.ofReal |(fderiv ℝ (⇑Φ₁.symm) y).det| ≤ C := by
    intro y hy
    have hyT : y ∈ Φ₁.target := by rwa [Φ₁.symm_source] at hy
    rw [htgt₁] at hyT
    exact hC y hyT
  have hfin₁ : volume Φ₁.target ≠ ⊤ := by rw [htgt₁]; exact hfinT
  have hTsub : Φ₁.target ⊆ Ω := by rw [htgt₁]; exact Set.inter_subset_right
  -- ## 4. 复合的 `Lᵖ` 归属
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1
  have hCpow : C ^ (1 / p.toReal) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hCtop
  have hcompLp : MemLp (fun x => u (Φ₁ x)) p (volume.restrict Φ₁.source) := by
    have h1 : eLpNorm (fun x => u (Φ₁ x)) p (volume.restrict Φ₁.source)
        ≤ C ^ (1 / p.toReal) * eLpNorm u p (volume.restrict Φ₁.target) :=
      ext_eLpNorm_comp_le Φ₁ hqmp₁ hdet₁ hC₁ hCtop hp0 hp huMeas
    have h2 : eLpNorm u p (volume.restrict Φ₁.target) ≤ eLpNorm u p (volume.restrict Ω) :=
      eLpNorm_mono_measure u (Measure.restrict_mono hTsub le_rfl)
    calc eLpNorm (fun x => u (Φ₁ x)) p (volume.restrict Φ₁.source)
        ≤ C ^ (1 / p.toReal) * eLpNorm u p (volume.restrict Φ₁.target) := h1
      _ ≤ C ^ (1 / p.toReal) * eLpNorm u p (volume.restrict Ω) := by gcongr
      _ < ⊤ := ENNReal.mul_lt_top hCpow huLp
  obtain ⟨Mθ, hMθ0, hMθ⟩ := ext_exists_abs_bound_of_continuous hθ.continuous hθc
  have hθcompLp : MemLp (fun x => θ x * u (Φ₁ x)) p (volume.restrict Φ₁.source) :=
    ext_memLp_mul_of_abs_le hMθ0 hcompLp hθ.continuous.aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall hMθ)
  have hglob : MemLp (fun x => θ x * u (Φ₁ x)) p volume := by
    refine ext_memLp_of_memLp_restrict_of_tsupport_subset (U := Φ₁.source)
      (hsrc₁ ▸ hs.measurableSet) ?_ hθcompLp
    exact (ext_tsupport_mul_subset_left (A := fun x => u (Φ₁ x)) (ψ := θ)).trans
      (by rw [hsrc₁]; exact hθs)
  -- ## 5. 弱导数（由已证的截断链式法则）
  have hΦs : ContDiffOn ℝ 1 (⇑Φ) s := hΦ.mono hsub
  have hΦsymms : ContDiffOn ℝ 1 (⇑Φ₁.symm) Φ₁.target :=
    hΦsymm.mono (by rw [htgt₁]; exact Set.inter_subset_left)
  have hΦΩ : Φ₁ '' s ⊆ Ω := by
    rw [← hsrc₁, OpenPartialHomeomorph.image_source_eq_target]
    exact hTsub
  have hweak : ∀ i : Fin n, HasWeakDeriv (fun x => θ x * u (Φ₁ x))
      (fun x => θ x * (∑ k, g k (Φ₁ x) * (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k)
        + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u (Φ₁ x)) i := by
    intro i
    exact ext_hasWeakDeriv_mul_comp_of_memWkp (Ω := s) (W := Ω) hs hΩ Φ₁
      (by rw [hsrc₁]) hΦs hΦsymms hΦΩ hTsub hC₁ hCtop hfin₁ hp1 hp huLp
      (fun k => ⟨u, rfl, hg k⟩) hgp hθ hθc hθs i
  -- ## 6. 候选导数的 `Lᵖ` 归属
  have hgcompLp : ∀ k : Fin n, MemLp (fun x => g k (Φ₁ x)) p (volume.restrict Φ₁.source) := by
    intro k
    have hF : AEStronglyMeasurable (g k) (volume.restrict Φ₁.target) :=
      (hg k).2.1.aestronglyMeasurable.restrict
    have h1 : eLpNorm (fun x => g k (Φ₁ x)) p (volume.restrict Φ₁.source)
        ≤ C ^ (1 / p.toReal) * eLpNorm (g k) p (volume.restrict Φ₁.target) :=
      ext_eLpNorm_comp_le Φ₁ hqmp₁ hdet₁ hC₁ hCtop hp0 hp hF
    have h2 : eLpNorm (g k) p (volume.restrict Φ₁.target)
        ≤ eLpNorm (g k) p (volume.restrict Ω) :=
      eLpNorm_mono_measure (g k) (Measure.restrict_mono hTsub le_rfl)
    calc eLpNorm (fun x => g k (Φ₁ x)) p (volume.restrict Φ₁.source)
        ≤ C ^ (1 / p.toReal) * eLpNorm (g k) p (volume.restrict Φ₁.target) := h1
      _ ≤ C ^ (1 / p.toReal) * eLpNorm (g k) p (volume.restrict Ω) := by gcongr
      _ < ⊤ := ENNReal.mul_lt_top hCpow (hgp k)
  -- 每个 `k` 的乘积项
  have hfderivCont : ∀ (i k : Fin n),
      ContinuousOn (fun x => (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k) s := by
    intro i k
    exact ext_continuousOn_fderiv_coord hs hΦs i k
  have htermLp : ∀ i : Fin n, MemLp
      (fun x => ∑ k, θ x * (g k (Φ₁ x) * (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k))
      p (volume.restrict Φ₁.source) := by
    intro i
    have hsingle : ∀ k : Fin n, MemLp
        (fun x => θ x * (g k (Φ₁ x) * (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k))
        p (volume.restrict Φ₁.source) := by
      intro k
      obtain ⟨Mk, hMk⟩ := IsCompact.exists_bound_of_continuousOn hθc.isCompact
        ((hfderivCont i k).mono hθs)
      set Mk' : ℝ := max Mk 0 with hMk'
      have hMk'0 : 0 ≤ Mk' := le_max_right _ _
      set ψ : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x => (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k with hψ
      have hψmeas : AEStronglyMeasurable ((tsupport θ).indicator ψ)
          (volume.restrict Φ₁.source) := by
        have h1 : AEStronglyMeasurable ((tsupport θ).indicator ψ) (volume.restrict s) := by
          refine AEStronglyMeasurable.indicator ?_ hθc.isClosed.measurableSet
          exact (hfderivCont i k).aestronglyMeasurable (μ := volume) hs.measurableSet
        rwa [← hsrc₁] at h1
      have hψbdd : ∀ x, |(tsupport θ).indicator ψ x| ≤ Mk' := by
        intro x
        by_cases hx : x ∈ tsupport θ
        · rw [Set.indicator_of_mem hx]
          exact (hMk x hx).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem hx, abs_zero]
          exact hMk'0
      have hgk : MemLp (fun x => θ x * g k (Φ₁ x)) p (volume.restrict Φ₁.source) :=
        ext_memLp_mul_of_abs_le hMθ0 (hgcompLp k)
          hθ.continuous.aestronglyMeasurable.restrict (Filter.Eventually.of_forall hMθ)
      refine MemLp.ae_eq (Filter.Eventually.of_forall (fun x => ?_))
        (ext_memLp_mul_of_abs_le hMk'0 hgk hψmeas (Filter.Eventually.of_forall hψbdd))
      show (tsupport θ).indicator ψ x * (θ x * g k (Φ₁ x))
        = θ x * (g k (Φ₁ x) * (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k)
      by_cases hx : x ∈ tsupport θ
      · rw [Set.indicator_of_mem hx]
        simp only [hψ]
        ring_nf
      · have hθ0 : θ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [Set.indicator_of_notMem hx, hθ0]
        ring
    have hsum := eLpNorm_sum_le (p := p) (μ := volume.restrict Φ₁.source)
      (f := fun k : Fin n => fun x => θ x * (g k (Φ₁ x)
        * (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k)) (s := Finset.univ) hp1
    have hfun : (fun x => ∑ k, θ x * (g k (Φ₁ x)
        * (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k))
        = ∑ k : Fin n, fun x => θ x * (g k (Φ₁ x)
          * (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k) := by
      funext x
      rw [Finset.sum_apply]
    rw [hfun]
    refine lt_of_le_of_lt hsum ?_
    rw [ENNReal.sum_lt_top]
    intro k _
    exact hsingle k
  -- 第二项
  have hdθBdd : ∀ i : Fin n, ∃ Md : ℝ, 0 ≤ Md ∧
      ∀ x, |(fderiv ℝ θ x) (EuclideanSpace.single i 1)| ≤ Md := by
    intro i
    have hdθ : ContDiff ℝ (↑(⊤ : ℕ∞))
        (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
      (hθ.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const
    have hdθc : HasCompactSupport
        (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1)) :=
      hasCompactSupport_fderiv_apply hθc _
    exact ext_exists_abs_bound_of_continuous hdθ.continuous hdθc
  have hcandLp : ∀ i : Fin n, MemLp
      (fun x => θ x * (∑ k, g k (Φ₁ x) * (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k)
        + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u (Φ₁ x)) p volume := by
    intro i
    obtain ⟨Md, hMd0, hMd⟩ := hdθBdd i
    have h2 : MemLp (fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u (Φ₁ x))
        p (volume.restrict Φ₁.source) :=
      ext_memLp_mul_of_abs_le hMd0 hcompLp
        (continuous_fderiv_apply hθ _).aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall hMd)
    have hsum2 : MemLp (fun x => θ x * (∑ k, g k (Φ₁ x)
        * (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k)
        + (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u (Φ₁ x))
        p (volume.restrict Φ₁.source) := by
      have h1 : MemLp (fun x => θ x * (∑ k, g k (Φ₁ x)
          * (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k))
          p (volume.restrict Φ₁.source) :=
        MemLp.ae_eq (Filter.Eventually.of_forall (fun x => by
          simp only [Finset.mul_sum])) (htermLp i)
      exact h1.add h2
    refine ext_memLp_of_memLp_restrict_of_tsupport_subset (U := Φ₁.source)
      (hsrc₁ ▸ hs.measurableSet) ?_ hsum2
    refine (ext_tsupport_add_subset (f := fun x => θ x * (∑ k, g k (Φ₁ x)
      * (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k))
      (g := fun x => (fderiv ℝ θ x) (EuclideanSpace.single i 1) * u (Φ₁ x))).trans ?_
    refine Set.union_subset ?_ ?_
    · exact (ext_tsupport_mul_subset_left (A := fun x => ∑ k, g k (Φ₁ x)
        * (fderiv ℝ Φ₁ x) (EuclideanSpace.single i 1) k) (ψ := θ)).trans
        (by rw [hsrc₁]; exact hθs)
    · refine (ext_tsupport_mul_subset_left (A := fun x => u (Φ₁ x)) (ψ := fun y =>
        (fderiv ℝ θ y) (EuclideanSpace.single i 1))).trans ?_
      exact ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans
        (by rw [hsrc₁]; exact hθs))
  -- ## 7. 组装 `MemWkpOn`
  intro is his
  rcases is with _ | ⟨i, is'⟩
  · exact ⟨fun x => θ x * u (Φ₁ x), rfl, by simpa only [Measure.restrict_univ] using hglob⟩
  · cases is' with
    | nil => exact ⟨_, ⟨fun x => θ x * u (Φ₁ x), rfl, hweak i⟩,
        by simpa only [Measure.restrict_univ] using hcandLp i⟩
    | cons j js => exact absurd his (by simp)

/-- **从属于有限开覆盖的单位分解**（组装第 2 步）。

设 `K` 紧、`{W i}` 是 `K` 的有限开覆盖（指标 `ι` 任意）。则存在 `N : ℕ`、
`j : Fin N → ι` 与光滑紧支撑函数族 `θ : Fin N → ℝⁿ → ℝ`，使
`tsupport (θ k) ⊆ W (j k)` 且 `∑ k, θ k = 1` 在 `K` 上逐点成立。

注意 `exists_smoothPartitionOfUnity_compact`（`Approximation.lean`）只给出**单个**
截断函数（`K ⊆ V`、`ζ = 1` 于 `V`、`tsupport ζ ⊆ U`），并非单位分解，
故此处需要显式构造。

## 构造

1. 每个 `x ∈ K` 取一个闭球 `closedBall x r_x ⊆ W (j x)`（`W (j x)` 开）；半开球
   `ball x (r_x/2)` 覆盖 `K`，由紧性抽出有限子覆盖，球心集记为 `t : Finset K`。
2. 对每个球心（用 `Finset.equivFin` 把 `t` 重排为 `Fin t.card`）用
   `exists_smoothPartitionOfUnity_compact` 取 `ζ k`：`ζ k = 1` 于
   `closedBall (c k) (r k / 2)` 的某邻域、`tsupport (ζ k) ⊆ W (J k)`、`0 ≤ ζ k`。
3. `S := ∑ k, ζ k` 光滑且 `S ≥ 1` 于 `K`（每点落在某个球内，对应 `ζ = 1`）。
4. 取 `φ` 光滑、`φ = 1` 于 `K` 的某邻域、`tsupport φ ⊆ {S > 0}`；令
   `σ := φ / S`（在 `{S ≠ 0}` 上光滑；在 `tsupport φ` 外 `σ = 0`，故由
   `contDiffOn_of_locally_contDiffOn` 全局光滑）。
5. `θ k := σ · ζ k`：`tsupport (θ k) ⊆ tsupport (ζ k) ⊆ W (J k)`，且
   `∑ k, θ k x = σ x · S x = φ x = 1`（`x ∈ K`）。

归一化用「除以 `S`」而非「除以 `∑χ` 后再截断」，因为 `S` 在 `K` 上有正下界、
且 `tsupport φ` 含于 `{S > 0}`，这样 `σ` 的全局光滑性只需局部判别。 -/
theorem ext_exists_partitionOfUnity_compact {ι : Type*}
    {W : ι → Set (EuclideanSpace ℝ (Fin n))} (hW : ∀ i, IsOpen (W i))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hcov : K ⊆ ⋃ i, W i) :
    ∃ (N : ℕ) (j : Fin N → ι) (θ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ k, ContDiff ℝ (↑(⊤ : ℕ∞)) (θ k)) ∧ (∀ k, HasCompactSupport (θ k)) ∧
      (∀ k, tsupport (θ k) ⊆ W (j k)) ∧ ∀ x ∈ K, ∑ k, θ k x = 1 := by
  classical
  -- ## 1. 每点附近有闭球含于覆盖集
  have hloc : ∀ x : K, ∃ (j : ι) (r : ℝ), 0 < r ∧
      Metric.closedBall (x : EuclideanSpace ℝ (Fin n)) r ⊆ W j := by
    intro x
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.1
      (show (x : EuclideanSpace ℝ (Fin n)) ∈ ⋃ i, W i from hcov x.2)
    obtain ⟨ε, hε0, hε⟩ := Metric.isOpen_iff.1 (hW j) (x : EuclideanSpace ℝ (Fin n)) hxj
    exact ⟨j, ε / 2, by positivity,
      fun y hy => hε (Metric.closedBall_subset_ball (by linarith) hy)⟩
  choose jf rf hrf0 hrfs using hloc
  -- ## 2. 半开球覆盖中抽有限子覆盖
  have hcov2 : K ⊆ ⋃ x : K, Metric.ball (x : EuclideanSpace ℝ (Fin n)) (rf x / 2) := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith [hrf0 ⟨x, hx⟩])⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x : K => Metric.ball (x : EuclideanSpace ℝ (Fin n)) (rf x / 2))
    (fun x => Metric.isOpen_ball) hcov2
  -- ## 3. 以 `t.card` 为指标重排
  set c : Fin t.card → EuclideanSpace ℝ (Fin n) :=
    fun k => ((Finset.equivFin t).symm k : K) with hc
  set J : Fin t.card → ι := fun k => jf ((Finset.equivFin t).symm k : K) with hJ
  set rg : Fin t.card → ℝ := fun k => rf ((Finset.equivFin t).symm k : K) with hrg
  have hrg0 : ∀ k, 0 < rg k := fun k => hrf0 _
  have hcov3 : ∀ x ∈ K, ∃ k : Fin t.card, x ∈ Metric.closedBall (c k) (rg k / 2) := by
    intro x hx
    have h := ht hx
    simp only [Set.mem_iUnion, exists_prop] at h
    obtain ⟨y, hyt, hxy⟩ := h
    refine ⟨Finset.equivFin t ⟨y, hyt⟩, ?_⟩
    have h1 : c (Finset.equivFin t ⟨y, hyt⟩) = (y : EuclideanSpace ℝ (Fin n)) := by
      simp only [hc, Equiv.symm_apply_apply]
    have h2 : rg (Finset.equivFin t ⟨y, hyt⟩) = rf y := by
      simp only [hrg, Equiv.symm_apply_apply]
    rw [h1, h2]
    exact Metric.ball_subset_closedBall hxy
  -- ## 4. 每个球心处的截断函数
  have hball : ∀ k : Fin t.card, ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
      (ζ : EuclideanSpace ℝ (Fin n) → ℝ), IsOpen V ∧
      Metric.closedBall (c k) (rg k / 2) ⊆ V ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ W (J k) ∧
      (∀ x, 0 ≤ ζ x) ∧ (∀ x ∈ V, ζ x = 1) := by
    intro k
    have h2 : rg k / 2 ≤ rg k :=
      div_le_self (le_of_lt (hrg0 k)) (by norm_num : (1 : ℝ) ≤ 2)
    have hsub : Metric.closedBall (c k) (rg k / 2) ⊆ W (J k) :=
      Set.Subset.trans (Metric.closedBall_subset_closedBall (x := c k) (ε₁ := rg k / 2)
        (ε₂ := rg k) h2) (by simpa only [hc, J, rg] using hrfs ((Finset.equivFin t).symm k : K))
    obtain ⟨V, hV, hKV, -, ζ, hζ, hζc, hζs, hζ0, -, hζeq⟩ :=
      exists_smoothPartitionOfUnity_compact (hW (J k)) (isCompact_closedBall _ _) hsub
    exact ⟨V, ζ, hV, hKV, hζ, hζc, hζs, hζ0, hζeq⟩
  choose V ζ hV hKV hζ hζc hζs hζ0 hζeq using hball
  -- ## 5. 求和与下界
  set S : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ k, ζ k x with hSdef
  have hScd : ContDiff ℝ (↑(⊤ : ℕ∞)) S := by
    rw [hSdef]
    exact ContDiff.sum (fun k _ => hζ k)
  have hS1 : ∀ x ∈ K, 1 ≤ S x := by
    intro x hx
    obtain ⟨k, hk⟩ := hcov3 x hx
    have hxV : x ∈ V k := hKV k hk
    have hζ1 : ζ k x = 1 := hζeq k x hxV
    rw [hSdef]
    exact hζ1 ▸ Finset.single_le_sum (f := fun k => ζ k x) (fun k _ => hζ0 k x)
      (Finset.mem_univ k)
  -- ## 6. 归一的乘子 `σ = φ / S`
  have hSopen : IsOpen {x : EuclideanSpace ℝ (Fin n) | 0 < S x} :=
    isOpen_lt continuous_const hScd.continuous
  have hKsubS : K ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 < S x} := by
    intro x hx
    exact lt_of_lt_of_le one_pos (hS1 x hx)
  obtain ⟨Wφ, -, hKWφ, -, φ, hφ, -, hφs, -, -, hφeq⟩ :=
    exists_smoothPartitionOfUnity_compact hSopen hK hKsubS
  have hσcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : EuclideanSpace ℝ (Fin n) => φ x * (S x)⁻¹) := by
    rw [← contDiffOn_univ]
    refine contDiffOn_of_locally_contDiffOn (s := Set.univ) ?_
    intro x _
    by_cases hx : S x = 0
    · have hxout : x ∉ tsupport φ := by
        intro hxin
        have hpos : 0 < S x := hφs hxin
        rw [hx] at hpos
        exact lt_irrefl 0 hpos
      refine ⟨(tsupport φ)ᶜ, isClosed_tsupport φ |>.isOpen_compl, hxout, ?_⟩
      refine ContDiffOn.congr (contDiffOn_const (c := (0 : ℝ)) (s := Set.univ ∩ (tsupport φ)ᶜ)) ?_
      intro y hy
      have hy0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy.2
      simp only [hy0, zero_mul]
    · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | S y ≠ 0} :=
        isOpen_ne_fun hScd.continuous continuous_const
      refine ⟨{y : EuclideanSpace ℝ (Fin n) | S y ≠ 0}, hopen, hx, ?_⟩
      have h1 : ContDiffOn ℝ (↑(⊤ : ℕ∞))
          (fun y : EuclideanSpace ℝ (Fin n) => (S y)⁻¹)
          (Set.univ ∩ {y : EuclideanSpace ℝ (Fin n) | S y ≠ 0}) :=
        ContDiffOn.inv (s := Set.univ ∩ {y : EuclideanSpace ℝ (Fin n) | S y ≠ 0})
          (hScd.contDiffOn.mono (Set.inter_subset_left)) (fun y hy => hy.2)
      exact ContDiffOn.mul (hφ.contDiffOn.mono (Set.inter_subset_left)) h1
  -- ## 7. 组装
  refine ⟨t.card, J, fun k x => φ x * (S x)⁻¹ * ζ k x, ?_, ?_, ?_, ?_⟩
  · intro k; exact hσcd.mul (hζ k)
  · intro k; exact ext_hasCompactSupport_mul_right (A := fun x => φ x * (S x)⁻¹) (hζc k)
  · intro k
    exact (ext_tsupport_mul_subset_right (A := fun x => φ x * (S x)⁻¹) (ψ := ζ k)).trans
      (hζs k)
  · intro x hx
    have hxS : S x ≠ 0 := by
      have := hS1 x hx
      linarith
    have hxφ : φ x = 1 := hφeq x (hKWφ hx)
    have h1 : ∑ k, φ x * (S x)⁻¹ * ζ k x = φ x * (S x)⁻¹ * ∑ k, ζ k x := by
      rw [Finset.mul_sum]
    rw [h1, hxφ, hSdef, one_mul, inv_mul_cancel₀ hxS]

/-! ## 开集上的局部弱导数（`k = 1` 反射步骤所需的新一层）

`MemWkpOn` 用的是**全空间**弱导数（`HasWeakDeriv` 要求对**一切**光滑紧支撑试验函数
分部积分），因此它无法表达「拉平后的半空间片」：拉平坐标卡的强制转型在卡外取无用值，
而零延拓型函数在界面上的分布导数含测度（例如 `1_{0 < y_t}` 的 `∂_t` 含 `-δ_{y_t=0}`）。
本节引入**开集上的局部弱导数** `extHasWeakDerivOn u g Ω i`：只对支撑落在开集 `Ω` 内的
试验函数要求分部积分。它严格弱于 `HasWeakDeriv`（`extHasWeakDerivOn.of_hasWeakDeriv`），
且当 `Ω = univ` 时与弱导数定义等价（`extHasWeakDerivOn_univ_iff`）。

这一层是 `k = 1` 扩张定理的**局部反射**（块 (ii)）所必需的：拉平后只知 `u∘Ψ⁻¹` 在
开半空间 `Ψ.target ∩ {0 < y_t}` 上满足弱导数恒等式，半空间分部积分与偶反射
（`exists_reflectHalfSpace_memWkp`）都应在该谓词下叙述。 -/

def extHasWeakDerivOn (u g : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω →
    ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = -∫ x, g x * φ x

theorem extHasWeakDerivOn.of_hasWeakDeriv {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {i : Fin n} (h : HasWeakDeriv u g i) :
    extHasWeakDerivOn u g Ω i :=
  fun φ hφ hc _ => h.integral_eq_neg hφ hc

theorem extHasWeakDerivOn_univ_iff {u g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} :
    extHasWeakDerivOn u g Set.univ i ↔
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ →
        HasCompactSupport φ →
        ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = -∫ x, g x * φ x := by
  constructor
  · intro h φ hφ hc
    exact h φ hφ hc (Set.subset_univ _)
  · intro h φ hφ hc _
    exact h φ hφ hc

end LeanProject.PDE
