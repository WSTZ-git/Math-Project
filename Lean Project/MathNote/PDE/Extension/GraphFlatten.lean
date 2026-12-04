import MathNote.PDE.Extension.Extension
import MathNote.PDE.Extension.ExtensionBricks

/-!
# 图像拉直：`|det DΦ| = 1` 与半空间/界面像的显式构造

对应 LaTeX `Chapter-05/section-04.tex` 的 `lemma:ch05-边界拉直覆盖`（L2144）条 (2)：

`|det DΦ_i(x)| = 1`、`|det DΦ_i⁻¹(y)| = 1`、
`Φ_i(W_i ∩ U) = B^+(0,r_i)`、`Φ_i(W_i ∩ ∂U) = B^0(0,r_i)`。

## 为什么 `|det| = 1` 是**可证**的（更正上一轮的判断）

上一轮我曾判断「逐点 `|det DΦ_i| = 1` 需要预定 Jacobi 行列式（Moser）定理」。
那个判断只覆盖了「在抽象拉平卡上后复合线性映射」这一条路——而线性后复合只能把
`det` 乘一个常数，至多在一点归一。**LaTeX 的 `|det| = 1` 来自另一条路**：当
`∂U` 局部是图像 `{x_t = γ(x')}` 时，拉直映射可以取成**显式剪切**

`Φ(x) = x - γ(x) · e_t`，即 `(x', x_t) ↦ (x', x_t - γ(x'))`，

其 Jacobi 矩阵在标准基下是「单位阵减去一个只占第 `t` 行的秩一扰动」，
即**幺幂下三角**（对角元全为 `1`），故 `det DΦ ≡ 1`。这不需要任何 Moser 型定理。
本文件把这套显式构造完整形式化。

## 内容

* `extNormalVec`：法向基向量 `e_t`（`t = lastCoord`）；
* `extGraphFlatten γ`：剪切 `x ↦ x - γ(x) • e_t`；`extGraphUnflatten γ`：`y ↦ y + γ(y) • e_t`；
* `extGraphFlatten_unflatten` / `extGraphUnflatten_flatten`：两者互逆（只需
  `γ` 沿法向不变，即 `γ` 只依赖 `x'`）；
* `extGraphFlatten_image_epigraph` / `_image_graph` / `_image_hypograph`：
  上图像 ↦ 上半空间、图像 ↦ 界面、下图像 ↦ 下半空间；
* `ext_fderiv_extGraphFlatten`：`DΦ = id - (Dγ) ⊗ e_t`；
* `ext_det_fderiv_extGraphFlatten`：**`det DΦ x = 1`**（幺幂下三角）；
* `ext_det_fderiv_extGraphUnflatten`：**`det DΦ⁻¹ y = 1`**。

## 仍未做的一步（精确）

`IsCkBoundary U k`（`Extension.lean:86`）给的是**抽象** `C^k` 微分同胚 `Ψ`，本身
不带图像表示。要把它接到本文件的剪切上，需要先从 `Ψ` 抽出 `∂U` 的局部图像表示
`x_t = γ(x')`（`γ ∈ C^k`），即对 `ψ := (Ψ)_t`（满足 `∇ψ ≠ 0`）用隐函数定理：
先取正交 `Q` 使 `Q (∇ψ x₀) = ‖∇ψ x₀‖ e_t`（于是 `∂_t(ψ∘Qᵀ) ≠ 0`），再由
`HasStrictFDerivAt.implicitFunction` 得 `γ`，最后用本文件的构造。该步的 Lean 障碍见
本文件末尾注释。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 法向基向量与两个剪切 -/

/-- 法向基向量 `e_t`（`t = lastCoord`），即 `EuclideanSpace.single t 1`。 -/
noncomputable def extNormalVec [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (lastCoord (n := n)) 1

/-- 法向基向量的第 `t` 个坐标为 `1`。 -/
theorem extNormalVec_self [NeZero n] :
    extNormalVec (n := n) (lastCoord (n := n)) = 1 := by
  simp [extNormalVec]

/-- 法向基向量的其他坐标为 `0`。 -/
theorem extNormalVec_of_ne [NeZero n] {i : Fin n} (hi : i ≠ lastCoord (n := n)) :
    extNormalVec (n := n) i = 0 := by
  simp [extNormalVec, hi]

/-- **图像拉直映射**：`Φ(x) = x - γ(x) • e_t`，即 `(x', x_t) ↦ (x', x_t - γ(x'))`。 -/
noncomputable def extGraphFlatten [NeZero n] (γ : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun x => x - γ x • extNormalVec (n := n)

/-- **图像拉直映射的逆**：`Ψ(y) = y + γ(y) • e_t`。 -/
noncomputable def extGraphUnflatten [NeZero n] (γ : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun y => y + γ y • extNormalVec (n := n)

/-- 拉直映射的法向坐标：`(Φ x)_t = x_t - γ(x)`。 -/
theorem extGraphFlatten_coord [NeZero n] (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    extGraphFlatten γ x (lastCoord (n := n)) = x (lastCoord (n := n)) - γ x := by
  simp [extGraphFlatten, extNormalVec_self]

/-- 逆映射的法向坐标：`(Ψ y)_t = y_t + γ(y)`。 -/
theorem extGraphUnflatten_coord [NeZero n] (γ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    extGraphUnflatten γ y (lastCoord (n := n)) = y (lastCoord (n := n)) + γ y := by
  simp [extGraphUnflatten, extNormalVec_self]

/-! ## 2. 剪切沿法向的等变性 -/

/-- `γ` 只依赖切向坐标（沿法向平移不变）。 -/
def ExtTangentialInvariant [NeZero n] (γ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (s : ℝ), γ (x + s • extNormalVec (n := n)) = γ x

/-- 剪切在沿法向平移下等变：`Φ(x + s e_t) = Φ x + s e_t`。 -/
theorem extGraphFlatten_add_normal [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    extGraphFlatten γ (x + s • extNormalVec (n := n))
      = extGraphFlatten γ x + s • extNormalVec (n := n) := by
  simp only [extGraphFlatten, hγ x s]
  abel

/-- 逆剪切在沿法向平移下等变：`Ψ(y + s e_t) = Ψ y + s e_t`。 -/
theorem extGraphUnflatten_add_normal [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    extGraphUnflatten γ (y + s • extNormalVec (n := n))
      = extGraphUnflatten γ y + s • extNormalVec (n := n) := by
  simp only [extGraphUnflatten, hγ y s]
  abel

/-- 剪切保持 `γ` 的值：`γ(Φ x) = γ x`。 -/
theorem extGraphFlatten_tangential [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) (x : EuclideanSpace ℝ (Fin n)) :
    γ (extGraphFlatten γ x) = γ x := by
  have hx : extGraphFlatten γ x = x + (-γ x) • extNormalVec (n := n) := by
    simp only [extGraphFlatten]
    module
  rw [hx, hγ x (-γ x)]

/-- 逆剪切保持 `γ` 的值：`γ(Ψ y) = γ y`。 -/
theorem extGraphUnflatten_tangential [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) (y : EuclideanSpace ℝ (Fin n)) :
    γ (extGraphUnflatten γ y) = γ y := by
  have hy : extGraphUnflatten γ y = y + (γ y) • extNormalVec (n := n) := rfl
  rw [hy, hγ y (γ y)]

/-! ## 3. 互逆 -/

/-- `Ψ ∘ Φ = id`。 -/
theorem extGraphUnflatten_flatten [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) (x : EuclideanSpace ℝ (Fin n)) :
    extGraphUnflatten γ (extGraphFlatten γ x) = x := by
  show extGraphFlatten γ x + γ (extGraphFlatten γ x) • extNormalVec (n := n) = x
  rw [extGraphFlatten_tangential hγ x]
  show x - γ x • extNormalVec (n := n) + γ x • extNormalVec (n := n) = x
  abel

/-- `Φ ∘ Ψ = id`。 -/
theorem extGraphFlatten_unflatten [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) (y : EuclideanSpace ℝ (Fin n)) :
    extGraphFlatten γ (extGraphUnflatten γ y) = y := by
  show extGraphUnflatten γ y - γ (extGraphUnflatten γ y) • extNormalVec (n := n) = y
  rw [extGraphUnflatten_tangential hγ y]
  show y + γ y • extNormalVec (n := n) - γ y • extNormalVec (n := n) = y
  abel

/-- 拉直映射是单射。 -/
theorem extGraphFlatten_injective [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) : Function.Injective (extGraphFlatten γ) := by
  intro x y hxy
  have h := congrArg (extGraphUnflatten γ) hxy
  simpa only [extGraphUnflatten_flatten hγ] using h

/-! ## 4. 三个像集：上图像 ↦ 上半空间、图像 ↦ 界面、下图像 ↦ 下半空间 -/

/-- **上图像 ↦ 上半空间**：`Φ {x_t > γ(x)} = {y_t > 0}`。 -/
theorem extGraphFlatten_image_epigraph [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) :
    extGraphFlatten γ '' {x : EuclideanSpace ℝ (Fin n) | γ x < x (lastCoord (n := n))}
      = {y : EuclideanSpace ℝ (Fin n) | 0 < y (lastCoord (n := n))} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [extGraphFlatten_coord]
    linarith
  · intro hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    refine ⟨extGraphUnflatten γ y, ?_, extGraphFlatten_unflatten hγ y⟩
    simp only [Set.mem_ofPred_eq]
    rw [extGraphUnflatten_coord]
    show γ (extGraphUnflatten γ y) < y (lastCoord (n := n)) + γ y
    rw [extGraphUnflatten_tangential hγ y]
    linarith

/-- **图像 ↦ 界面**：`Φ {x_t = γ(x)} = {y_t = 0}`。 -/
theorem extGraphFlatten_image_graph [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) :
    extGraphFlatten γ '' {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) = γ x}
      = {y : EuclideanSpace ℝ (Fin n) | y (lastCoord (n := n)) = 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [extGraphFlatten_coord, hx, sub_self]
  · intro hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    refine ⟨extGraphUnflatten γ y, ?_, extGraphFlatten_unflatten hγ y⟩
    simp only [Set.mem_ofPred_eq]
    rw [extGraphUnflatten_coord, hy, zero_add, extGraphUnflatten_tangential hγ y]

/-- **下图像 ↦ 下半空间**：`Φ {x_t < γ(x)} = {y_t < 0}`。 -/
theorem extGraphFlatten_image_hypograph [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) :
    extGraphFlatten γ '' {x : EuclideanSpace ℝ (Fin n) | x (lastCoord (n := n)) < γ x}
      = {y : EuclideanSpace ℝ (Fin n) | y (lastCoord (n := n)) < 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [extGraphFlatten_coord]
    linarith
  · intro hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    refine ⟨extGraphUnflatten γ y, ?_, extGraphFlatten_unflatten hγ y⟩
    simp only [Set.mem_ofPred_eq]
    rw [extGraphUnflatten_coord]
    show y (lastCoord (n := n)) + γ y < γ (extGraphUnflatten γ y)
    rw [extGraphUnflatten_tangential hγ y]
    linarith

/-! ## 5. 导数与行列式 -/

/-- 剪切沿法向的方向导数为零（`γ` 沿法向不变）。 -/
theorem ext_fderiv_apply_normal_eq_zero [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) (hγd : Differentiable ℝ γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ γ x) (extNormalVec (n := n)) = 0 := by
  have hconst : (fun s : ℝ => γ (x + s • extNormalVec (n := n))) = fun _ => γ x := by
    funext s
    exact hγ x s
  have h1 : HasDerivAt (fun s : ℝ => γ (x + s • extNormalVec (n := n))) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const (0 : ℝ) (γ x)
  have h2 : HasDerivAt (fun s : ℝ => γ (x + s • extNormalVec (n := n)))
      ((fderiv ℝ γ x) (extNormalVec (n := n))) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => x + s • extNormalVec (n := n))
        (extNormalVec (n := n)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (extNormalVec (n := n)) |>.const_add x
    have hF : HasFDerivAt γ (fderiv ℝ γ x)
        ((fun s : ℝ => x + s • extNormalVec (n := n)) 0) := by
      simpa using (hγd x).hasFDerivAt
    exact hF.comp_hasDerivAt 0 hlin
  exact h2.unique h1

/-- **剪切映射的导数**：`DΦ = id - (Dγ) ⊗ e_t`，即
`(DΦ x) v = v - ((Dγ x) v) • e_t`。 -/
theorem ext_fderiv_extGraphFlatten [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγd : DifferentiableAt ℝ γ x) :
    fderiv ℝ (extGraphFlatten γ) x
      = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
        - (fderiv ℝ γ x).smulRight (extNormalVec (n := n)) := by
  have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => γ y • extNormalVec (n := n)) x
      = (fderiv ℝ γ x).smulRight (extNormalVec (n := n)) := by
    rw [fderiv_smul_const hγd]
  rw [show extGraphFlatten γ
      = fun y : EuclideanSpace ℝ (Fin n) => y - γ y • extNormalVec (n := n) from rfl]
  have hsub : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) =>
        y - γ y • extNormalVec (n := n)) x
      = fderiv ℝ (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x
        - fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => γ y • extNormalVec (n := n)) x :=
    fderiv_fun_sub differentiableAt_id (hγd.smul_const (extNormalVec (n := n)))
  rw [hsub, h1, fderiv_id]

/-! ## 6. 行列式：`det DΦ = 1` 与 `det DΦ⁻¹ = 1`

`DΦ x = id - (Dγ x) ⊗ e_t`。在标准基 `b = PiLp.basisFun 2 ℝ (Fin n)` 下，矩阵元素为
`M i j = δ_{ij} - (Dγ x)(b_j) · δ_{i,t}`。因为 `t = lastCoord` 是**最大**指标，
`i < j ⟹ i ≠ t`，故 `M i j = 0`（`M.IsLowerTriangular`）；对角元
`M i i = 1 - (Dγ x)(e_t) · δ_{i,t} = 1`（`i = t` 时用 `(Dγ x) e_t = 0`，见
`ext_fderiv_apply_normal_eq_zero`）。于是
`det DΦ = det M = ∏ i, M i i = 1`（`Matrix.det_of_isLowerTriangular`）。

这正是 LaTeX `|det DΦ_i| = 1` 的**来源**：图像拉直的 Jacobi 矩阵是幺幂下三角。

**实现说明（README 陷阱族）**：剪切被**直接定义成 `LinearMap`**（`extShearLin`），
而不是写成 `(ContinuousLinearMap.id - …).toLinearMap`。原因是本 rev 中
`(f - g).toLinearMap` 在值层既不由 `rfl` 也不由 `simp only [ContinuousLinearMap.sub_apply]`
归约，必须先 `ContinuousLinearMap.toLinearMap_sub` 再 `LinearMap.sub_apply`
（`ContinuousLinearMap.sub_apply` 已 deprecated，新名在根命名空间 `sub_apply`）。 -/

/-- 剪切作为**线性映射**：`v ↦ v - f v • e_t`。 -/
noncomputable def extShearLin [NeZero n] (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := v - f v • extNormalVec (n := n)
  map_add' a b := by
    simp only [map_add, add_smul]
    module
  map_smul' c a := by
    have key : (c • f a) • extNormalVec (n := n) = c • (f a • extNormalVec (n := n)) := by
      rw [smul_eq_mul, smul_smul]
    show c • a - f (c • a) • extNormalVec (n := n)
      = c • (a - f a • extNormalVec (n := n))
    rw [map_smul, smul_sub, key]

/-- `extShearLin` 的逐点值：`extShearLin f v = v - f v • e_t`（定义性等式）。 -/
theorem extShearLin_apply [NeZero n] (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    extShearLin f v = v - f v • extNormalVec (n := n) := rfl

/-- **幺幂剪切的线性映射行列式为 `1`**：`f e_t = 0 ⟹ det (extShearLin f) = 1`。

标准基下矩阵 `M i j = δ_{ij} - f(b_j)·δ_{i,t}` 下三角、对角元全 `1`。 -/
theorem ext_det_extShearLin [NeZero n] (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hf : f (extNormalVec (n := n)) = 0) :
    LinearMap.det (extShearLin f) = 1 := by
  classical
  set b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := PiLp.basisFun 2 ℝ (Fin n)
    with hb
  have hbrepr : ∀ (z : EuclideanSpace ℝ (Fin n)) (k : Fin n), (b.repr z) k = z k := by
    intro z k
    rw [hb]
    exact PiLp.basisFun_repr 2 ℝ (Fin n) z k
  -- 矩阵元素
  have hentry : ∀ i j : Fin n, LinearMap.toMatrix b b (extShearLin f) i j
      = (if i = j then (1 : ℝ) else 0)
        - f (b j) * (if i = lastCoord (n := n) then 1 else 0) := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    have h1 : (b.repr (extShearLin f (b j))) i
        = (b.repr (b j)) i - f (b j) * ((b.repr (extNormalVec (n := n))) i) := by
      rw [extShearLin_apply, map_sub, map_smul]
      first
        | rfl
        | simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        | simp
    rw [h1, hbrepr (b j) i, hbrepr (extNormalVec (n := n)) i]
    have hbj : (b j) i = (if i = j then (1 : ℝ) else 0) := by
      rw [hb, PiLp.basisFun_apply]
      simp [PiLp.single_apply, eq_comm]
    have hei : extNormalVec (n := n) i = (if i = lastCoord (n := n) then 1 else 0) := by
      simp [extNormalVec, PiLp.single_apply, eq_comm]
    rw [hbj, hei]
  -- 下三角
  have htri : (LinearMap.toMatrix b b (extShearLin f)).IsLowerTriangular := by
    intro i j hij
    rw [hentry i j]
    have hne : i ≠ j := ne_of_lt hij
    have hnt : i ≠ lastCoord (n := n) := by
      intro h
      have h1 : (i : ℕ) = n - 1 := by rw [h]; rfl
      have h2 : (j : ℕ) < n := j.isLt
      have h3 : (i : ℕ) < (j : ℕ) := hij
      have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      omega
    rw [if_neg hne, if_neg hnt, mul_zero, sub_zero]
  -- 对角元
  have hdiag : ∀ i : Fin n, LinearMap.toMatrix b b (extShearLin f) i i = 1 := by
    intro i
    rw [hentry i i]
    have h1 : (if i = i then (1 : ℝ) else 0) = 1 := if_pos rfl
    have h2 : f (b i) * (if i = lastCoord (n := n) then 1 else 0) = 0 := by
      by_cases hi : i = lastCoord (n := n)
      · rw [if_pos hi]
        have hbt : b i = extNormalVec (n := n) := by
          rw [hi, hb, PiLp.basisFun_apply]
          rfl
        rw [hbt, hf, zero_mul]
      · rw [if_neg hi, mul_zero]
    rw [h1, h2, sub_zero]
  rw [← LinearMap.det_toMatrix b (extShearLin f)]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  exact Finset.prod_eq_one (fun i _ => hdiag i)

/-- **`extShearLin (Dγ x)` 就是 `DΦ x`（作为线性映射）**。 -/
theorem ext_extShearLin_fderiv_eq [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγd : DifferentiableAt ℝ γ x) :
    extShearLin (fderiv ℝ γ x) = (fderiv ℝ (extGraphFlatten γ) x).toLinearMap := by
  ext v
  rw [extShearLin_apply, ext_fderiv_extGraphFlatten hγd,
    ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply]
  simp

/-- **剪切映射的 Jacobi 行列式恒为 `1`**：`det DΦ(x) = 1`，故 `|det DΦ(x)| = 1`。 -/
theorem ext_det_fderiv_extGraphFlatten [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) (hγd : Differentiable ℝ γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.det (fderiv ℝ (extGraphFlatten γ) x).toLinearMap = 1 := by
  rw [← ext_extShearLin_fderiv_eq (hγd x)]
  exact ext_det_extShearLin (fderiv ℝ γ x) (ext_fderiv_apply_normal_eq_zero hγ hγd x)

/-- **`det DΦ = 1`（`ContinuousLinearMap.det` 形式）**。 -/
theorem ext_det_fderiv_extGraphFlatten_clm [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) (hγd : Differentiable ℝ γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (extGraphFlatten γ) x).det = 1 :=
  ext_det_fderiv_extGraphFlatten hγ hγd x

/-! ## 7. 逆剪切的行列式（`|det DΦ⁻¹| = 1`） -/

/-- 逆剪切就是 `-γ` 的剪切：`Ψ = Φ_{-γ}`。 -/
theorem extGraphUnflatten_eq_flatten_neg [NeZero n]
    (γ : EuclideanSpace ℝ (Fin n) → ℝ) :
    extGraphUnflatten γ = extGraphFlatten (fun y => -γ y) := by
  funext y
  simp only [extGraphUnflatten, extGraphFlatten, Pi.neg_apply, neg_smul, sub_neg_eq_add]

/-- `γ` 切向不变 ⟹ `-γ` 切向不变。 -/
theorem ExtTangentialInvariant.neg [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) : ExtTangentialInvariant (fun y => -γ y) := by
  intro x s
  simp only [Pi.neg_apply, hγ x s]

/-- **逆剪切的行列式恒为 `1`**：`det DΦ⁻¹(y) = 1`，于是 `|det DΦ⁻¹| = 1`
（LaTeX 的 `|det DΦ_i⁻¹(y)| = 1`）。 -/
theorem ext_det_fderiv_extGraphUnflatten [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) (hγd : Differentiable ℝ γ)
    (y : EuclideanSpace ℝ (Fin n)) :
    LinearMap.det (fderiv ℝ (extGraphUnflatten γ) y).toLinearMap = 1 := by
  rw [extGraphUnflatten_eq_flatten_neg]
  exact ext_det_fderiv_extGraphFlatten (γ := fun z => -γ z) hγ.neg hγd.neg y

/-- **`det DΦ⁻¹ = 1`（`ContinuousLinearMap.det` 形式）**。 -/
theorem ext_det_fderiv_extGraphUnflatten_clm [NeZero n] {γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ExtTangentialInvariant γ) (hγd : Differentiable ℝ γ)
    (y : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (extGraphUnflatten γ) y).det = 1 :=
  ext_det_fderiv_extGraphUnflatten hγ hγd y

end LeanProject.PDE
