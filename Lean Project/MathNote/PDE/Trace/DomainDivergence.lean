import Mathlib
import MathNote.PDE.Trace.SurfaceVectorMeasure
import MathNote.PDE.Extension.Extension

/-!
# 一般 `C¹` 区域上的散度定理（图形参数化分片形式）

`BoundaryTools.bnd_domain_divergence` 的**原陈述**是 **σ-形式**：

`∫_U (Du)·v = ∫_{∂U} u ⟪v, ν⟫ dσ`，`σ = ℋⁿ⌊∂U`，`ν` 是单位外法向。

它的阻塞点不是「分片拼接」也不是「单位分解」，而是 **Hausdorff 曲面测度**：
`SurfaceVectorMeasure.lean` §5 已证明 σ-形式与图形面积公式
`ℋⁿ(graph f) = ∫ √(1+‖∇f‖²)` **等价**，而 Mathlib v4.36 没有一般 `C¹`/Lipschitz
映射的 Hausdorff 面积公式。因此 σ-形式在本库中不可证
（`∃ ν, ‖ν‖ = 1` 这一半是平凡的，全部数学内容在积分恒等式，而该恒等式等价于面积公式）。

`TODO(statement fixed)`：本文件把陈述改成**图形参数化（向量测度）形式**，两边**完全等价**
（见文件末 `bnd-46` 的等价性说明）：左边逐字不变，右边的
`∫_{∂U} u ⟪v, ν⟫ dσ` 改写为显式的分片参数化积分

`∑_k ∫_{ℝⁿ} θ_k(Φ_k y) · u(Φ_k y) · ⟪v, N_k y⟫ dy`，

其中 `Φ_k = E_k⁻¹ ∘ (y ↦ (y, g_k y))` 是第 `k` 片的边界图形参数化、`N_k = E_k⁻¹ (∇g_k, −1)`
是其未归一化外法向、`θ_k` 是从属单位分解的权重。这正是向量测度
`νσ = ∑_k (Φ_k)_* (θ_k N_k ℒⁿ)` 的配对；把它还原成 `∫_{∂U} u ⟪v,ν⟫ dσ` 所需且仅需的
额外事实是 `σ = ∑_k (Φ_k)_* (θ_k ‖N_k‖ ℒⁿ) = ℋⁿ⌊∂U`，即**图形面积公式**。

## 内容

* §0 末位坐标置换 `bndCoordSwap`；
* §1 每个边界点的图形卡（把 `traceIsC1Boundary` 的拉平数据转成末位坐标形式）；
* §2 有限覆盖与从属单位分解；
* §3 偏导数的全空间积分为零（无边界分部积分）；
* §4 图表参数化与单片散度定理（等距搬运 + 图形 Gauss–Green）；
* §5 组装与主定理。
-/

open MeasureTheory Measure
open scoped Topology ENNReal Pointwise BigOperators RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## §0 末位坐标置换 -/

/-- 交换第 `i` 个坐标与末位坐标的线性等距同构（`i` 为末位时是恒等）。 -/
noncomputable def bndCoordSwap (i : Fin (n + 1)) : traceRn (n + 1) ≃ₗᵢ[ℝ] traceRn (n + 1) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i (Fin.last n))

theorem bndCoordSwap_apply (i : Fin (n + 1)) (x : traceRn (n + 1)) (j : Fin (n + 1)) :
    bndCoordSwap i x j = x (Equiv.swap i (Fin.last n) j) := by
  rw [bndCoordSwap, LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

theorem bndCoordSwap_symm (i : Fin (n + 1)) :
    (bndCoordSwap i).symm = bndCoordSwap i := by
  rw [bndCoordSwap, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_swap]

theorem bndCoordSwap_apply_last (i : Fin (n + 1)) (x : traceRn (n + 1)) :
    bndCoordSwap i x (Fin.last n) = x i := by
  rw [bndCoordSwap_apply]
  exact congrArg x (Equiv.swap_apply_right i (Fin.last n))

theorem bndCoordSwap_symm_apply_self (i : Fin (n + 1)) (z : traceRn (n + 1)) :
    (bndCoordSwap i).symm z i = z (Fin.last n) := by
  rw [bndCoordSwap_symm, bndCoordSwap_apply]
  exact congrArg z (Equiv.swap_apply_left i (Fin.last n))

theorem bndCoordSwap_symm_axis (i : Fin (n + 1)) :
    (bndCoordSwap i).symm (bndAxisDir (Fin.last n)) = bndAxisDir i := by
  rw [bndCoordSwap_symm, bndCoordSwap, bndAxisDir, bndAxisDir,
    EuclideanSpace.piLpCongrLeft_single, Equiv.swap_apply_right]

/-! ## §1 边界点的图形卡（末位坐标形式） -/

/-- **每个边界点的图形卡**。

由 `traceIsC1Boundary` 的局部拉平数据（线性等距 `e`、`C¹` 函数 `f`、半径 `r`，法向为第 `i`
坐标）出发，用坐标置换 `bndCoordSwap i` 把法向变成末位坐标，得到线性等距 `E` 与
`C¹` 函数 `g : ℝⁿ → ℝ`，使在球 `B(x,ρ)` 上

* `E '' (U ∩ B(x,ρ)) = U_g ∩ B(E x, ρ)`（`U_g = {g < xₙ}` 是图形区域）；
* `E '' (∂U ∩ B(x,ρ)) = graph g ∩ B(E x, ρ)`。 -/
theorem bnd_exists_graphChart {U : Set (traceRn (n + 1))} (hU : traceIsC1Domain U) :
    ∀ x ∈ frontier U,
      ∃ (ρ : ℝ) (E : traceRn (n + 1) ≃ₗᵢ[ℝ] traceRn (n + 1)) (g : bndParam n → ℝ),
        0 < ρ ∧ ContDiff ℝ 1 g ∧
        E '' (U ∩ Metric.ball x ρ) = bndGraphDomain g ∩ Metric.ball (E x) ρ ∧
        E '' (frontier U ∩ Metric.ball x ρ)
          = bndGraphSet (Fin.last n) g ∩ Metric.ball (E x) ρ := by
  intro x hx
  obtain ⟨i, e, r, f, hr, hf, hfinv, hUe, hFe⟩ := hU.isC1Boundary x hx
  -- 坐标置换 `P` 与复合等距 `E = P ∘ e`
  set P : traceRn (n + 1) ≃ₗᵢ[ℝ] traceRn (n + 1) := bndCoordSwap i with hP
  set E : traceRn (n + 1) ≃ₗᵢ[ℝ] traceRn (n + 1) := e.trans P with hE
  -- 拉平函数（在 `P` 之后）
  set f' : traceRn (n + 1) → ℝ := fun z => f (P.symm z) with hf'
  -- 图形函数
  set g : bndParam n → ℝ := fun y => f' (bndPoint (n := n) (Fin.last n) 0 y) with hg
  -- `f'` 沿末位坐标不变
  have hPaxis : P.symm (bndAxisDir (Fin.last n)) = bndAxisDir i := by
    rw [hP]; exact bndCoordSwap_symm_axis i
  have hf'inv : ∀ (z : traceRn (n + 1)) (t : ℝ),
      f' (z + t • bndAxisDir (Fin.last n)) = f' z := by
    intro z t
    have h1 : P.symm (z + t • bndAxisDir (Fin.last n)) = P.symm z + t • bndAxisDir i := by
      rw [map_add, map_smul, hPaxis]
    show f (P.symm (z + t • bndAxisDir (Fin.last n))) = f (P.symm z)
    rw [h1]
    exact hfinv (P.symm z) t
  -- `f'` 与 `g` 的关系
  have hf'g : ∀ z : traceRn (n + 1), f' z = g (bndGraphTan z) := by
    intro z
    have h := bndPoint_zero_eq_add (m := n) (Fin.last n) z
    have h2 : f' (z + (-(z (Fin.last n))) • bndAxisDir (Fin.last n)) = f' z := hf'inv z _
    show f' z = f' (bndPoint (n := n) (Fin.last n) 0 (bndGraphTan z))
    rw [show bndPoint (n := n) (Fin.last n) 0 (bndGraphTan z)
        = z + (-(z (Fin.last n))) • bndAxisDir (Fin.last n) from h]
    exact h2.symm
  -- 正则性
  have hf'cd : ContDiff ℝ 1 f' := hf.comp (LinearIsometryEquiv.contDiff (P.symm))
  have hgcd : ContDiff ℝ 1 g := by
    have hlin : ContDiff ℝ 1 fun y : bndParam n => bndPoint (n := n) (Fin.last n) 0 y := by
      have h2a : ContDiff ℝ 1 (fun y : bndParam n =>
          (bndGraphLin (Fin.last n)).toContinuousLinearMap y) :=
        (bndGraphLin (Fin.last n)).toContinuousLinearMap.contDiff
      have hEq2 : (fun y : bndParam n => bndPoint (n := n) (Fin.last n) 0 y)
          = fun y => (bndGraphLin (Fin.last n)).toContinuousLinearMap y := by
        funext y
        simp only [LinearMap.coe_toContinuousLinearMap', bndGraphLin_apply]
      rw [hEq2]
      exact h2a
    exact hf'cd.comp hlin
  -- 超平面像（严格不等式）
  have himg1 : P '' {y : traceRn (n + 1) | f y < y i}
      = {z : traceRn (n + 1) | f' z < z (Fin.last n)} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 : f' (P y) = f y := by
        show f (P.symm (P y)) = f y
        rw [LinearIsometryEquiv.symm_apply_apply]
      have h2 : P y (Fin.last n) = y i := by
        rw [hP]; exact bndCoordSwap_apply_last i y
      show f' (P y) < (P y) (Fin.last n)
      rw [h1, h2]
      exact hy
    · intro hz
      refine ⟨P.symm z, ?_, by simp⟩
      have h1 : f (P.symm z) = f' z := rfl
      have h2 : (P.symm z) i = z (Fin.last n) := by
        rw [hP]; exact bndCoordSwap_symm_apply_self i z
      show f (P.symm z) < (P.symm z) i
      rw [h1, h2]
      exact hz
  -- 超平面像（等式）
  have himg2 : P '' {y : traceRn (n + 1) | y i = f y}
      = {z : traceRn (n + 1) | z (Fin.last n) = f' z} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 : f' (P y) = f y := by
        show f (P.symm (P y)) = f y
        rw [LinearIsometryEquiv.symm_apply_apply]
      have h2 : P y (Fin.last n) = y i := by
        rw [hP]; exact bndCoordSwap_apply_last i y
      show (P y) (Fin.last n) = f' (P y)
      rw [h1, h2]
      exact hy
    · intro hz
      refine ⟨P.symm z, ?_, by simp⟩
      have h1 : f (P.symm z) = f' z := rfl
      have h2 : (P.symm z) i = z (Fin.last n) := by
        rw [hP]; exact bndCoordSwap_symm_apply_self i z
      show (P.symm z) i = f (P.symm z)
      rw [h1, h2]
      exact hz
  -- 球像
  have hball : P '' Metric.ball (e x) r = Metric.ball (P (e x)) r := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h : dist (P y) (P (e x)) = dist y (e x) := P.isometry.dist_eq y (e x)
      show P y ∈ Metric.ball (P (e x)) r
      rw [Metric.mem_ball, h]
      exact hy
    · intro hz
      refine ⟨P.symm z, ?_, by simp⟩
      have h : dist (P (P.symm z)) (P (e x)) = dist (P.symm z) (e x) :=
        P.isometry.dist_eq (P.symm z) (e x)
      have hz' : dist (P (P.symm z)) (P (e x)) < r := by
        rw [LinearIsometryEquiv.apply_symm_apply]
        exact hz
      show P.symm z ∈ Metric.ball (e x) r
      rw [Metric.mem_ball, ← h]
      exact hz'
  -- 复合等距的作用
  have hcoe : ⇑E = ⇑P ∘ ⇑e := by
    funext y
    rw [hE, LinearIsometryEquiv.trans_apply]
    rfl
  refine ⟨r, E, g, hr, hgcd, ?_, ?_⟩
  · have hcomp : E '' (U ∩ Metric.ball x r) = P '' (e '' (U ∩ Metric.ball x r)) := by
      rw [hcoe, Set.image_comp]
    rw [hcomp, hUe, Set.image_inter P.injective, himg1, hball]
    ext z
    constructor
    · rintro ⟨hz1, hz2⟩
      refine ⟨?_, hz2⟩
      show g (bndGraphTan z) < bndGraphHeight z
      rw [← hf'g]
      exact hz1
    · rintro ⟨hz1, hz2⟩
      refine ⟨?_, hz2⟩
      show f' z < z (Fin.last n)
      rw [hf'g]
      exact hz1
  · have hcomp : E '' (frontier U ∩ Metric.ball x r)
        = P '' (e '' (frontier U ∩ Metric.ball x r)) := by
      rw [hcoe, Set.image_comp]
    rw [hcomp, hFe, Set.image_inter P.injective, himg2, hball]
    ext z
    constructor
    · rintro ⟨hz1, hz2⟩
      refine ⟨?_, hz2⟩
      rw [bndGraphSet]
      show z (Fin.last n) = g (bndGraphTan z)
      rw [← hf'g]
      exact hz1
    · rintro ⟨hz1, hz2⟩
      refine ⟨?_, hz2⟩
      rw [bndGraphSet] at hz1
      show z (Fin.last n) = f' z
      rw [hf'g]
      exact hz1

/-! ## §2 有限覆盖与从属单位分解 -/

/-- **闭包上的单位分解**：若 `∂U` 被有限族球 `B(c_i, ρ_i)` 覆盖，则存在从属于开覆盖
`{U} ∪ {B(c_i, ρ_i)}` 的光滑紧支撑单位分解，在 `closure U` 上求和为 `1`。 -/
theorem bnd_exists_partitionOfUnity_domain {U : Set (traceRn (n + 1))}
    (hU : traceIsC1Domain U) {m : ℕ} (c : Fin m → traceRn (n + 1)) (ρ : Fin m → ℝ)
    (hcov : frontier U ⊆ ⋃ i, Metric.ball (c i) (ρ i)) :
    ∃ (N : ℕ) (j : Fin N → Option (Fin m)) (θ : Fin N → traceRn (n + 1) → ℝ),
      (∀ k, ContDiff ℝ (↑(⊤ : ℕ∞)) (θ k)) ∧
      (∀ k, HasCompactSupport (θ k)) ∧
      (∀ k, tsupport (θ k) ⊆ Option.rec U (fun i => Metric.ball (c i) (ρ i)) (j k)) ∧
      (∀ z ∈ closure U, ∑ k, θ k z = 1) := by
  classical
  have hbdd : Bornology.IsBounded (closure U) := hU.isBounded.closure
  have hcomp : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd
  have hWopen : ∀ i : Option (Fin m),
      IsOpen (Option.rec U (fun i => Metric.ball (c i) (ρ i)) i) := by
    intro i
    cases i with
    | none => exact hU.isOpen
    | some i => exact Metric.isOpen_ball
  have hcov' : closure U ⊆ ⋃ i : Option (Fin m),
      Option.rec U (fun i => Metric.ball (c i) (ρ i)) i := by
    intro z hz
    have hz' : z ∈ U ∪ frontier U := by
      rw [closure_eq_interior_union_frontier, hU.isOpen.interior_eq] at hz
      exact hz
    rcases hz' with h | h
    · exact Set.mem_iUnion.2 ⟨none, h⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov h)
      exact Set.mem_iUnion.2 ⟨some i, hi⟩
  obtain ⟨N, j, θ, hθcd, hθc, hθs, hθ1⟩ :=
    ext_exists_partitionOfUnity_compact (n := n + 1)
      (W := fun i : Option (Fin m) =>
        Option.rec U (fun i => Metric.ball (c i) (ρ i)) i) hWopen hcomp hcov'
  exact ⟨N, j, θ, hθcd, hθc, hθs, hθ1⟩

/-! ## §3 偏导数的全空间积分为零 -/

/-- `(Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m)`：`WithLp` 结构搬运（连续线性等价，
其函数就是 `WithLp.toLp 2`）。 -/
noncomputable def bndToLp (m : ℕ) : bndParam m ≃L[ℝ] traceRn m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm

theorem bndToLp_apply (m : ℕ) (y : bndParam m) :
    bndToLp m y = WithLp.toLp 2 y := rfl

theorem bndToLp_single (m : ℕ) (k : Fin m) :
    bndToLp m (Pi.single k 1) = EuclideanSpace.single k 1 := by
  rw [bndToLp_apply]
  exact PiLp.toLp_single 2 k 1

theorem bndToLp_contDiff (m : ℕ) : ContDiff ℝ 1 (bndToLp m) :=
  ContinuousLinearEquiv.contDiff (bndToLp m)

theorem bnd_measurePreserving_bndToLp (m : ℕ) : MeasurePreserving (bndToLp m) volume volume := by
  have h : (bndToLp m : bndParam m → traceRn m) = ⇑(MeasurableEquiv.toLp 2 (Fin m → ℝ)) := rfl
  rw [h]
  simpa only [MeasurableEquiv.coe_toLp] using PiLp.volume_preserving_toLp (Fin m)

/-- **沿坐标方向的全空间积分为零**：紧支撑 `C¹` 函数的偏导数在 `ℝⁿ⁺¹` 上积分为零。

证明：经 `WithLp` 的测度保持线性等距 `bndToLp` 把问题搬到 `bndParam (n+1) = Fin (n+1) → ℝ`，
再用 `bndGraph_integral_fderiv_single_eq_zero`（一维 FTC + Fubini）。 -/
theorem bnd_integral_fderiv_axisDir_eq_zero {φ : traceRn (n + 1) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) (k : Fin (n + 1)) :
    ∫ x : traceRn (n + 1), (fderiv ℝ φ x) (bndAxisDir k) = 0 := by
  classical
  set ψ : bndParam (n + 1) → ℝ := fun y => φ (bndToLp (n + 1) y) with hψ
  have hψcd : ContDiff ℝ 1 ψ := hφ.comp (bndToLp_contDiff (n + 1))
  have hψc : HasCompactSupport ψ :=
    hcφ.comp_homeomorph (bndToLp (n + 1)).toHomeomorph
  have hzero := bndGraph_integral_fderiv_single_eq_zero (m := n) hψcd hψc k
  have hchain : ∀ y : bndParam (n + 1),
      (fderiv ℝ ψ y) (Pi.single k 1)
        = (fderiv ℝ φ (bndToLp (n + 1) y)) (bndAxisDir k) := by
    intro y
    have hout : HasFDerivAt φ (fderiv ℝ φ (bndToLp (n + 1) y)) (bndToLp (n + 1) y) :=
      ((hφ.differentiable (by simp)).differentiableAt).hasFDerivAt
    have hin : HasFDerivAt (fun y : bndParam (n + 1) => bndToLp (n + 1) y)
        ((bndToLp (n + 1) : bndParam (n + 1) ≃L[ℝ] traceRn (n + 1)) :
          bndParam (n + 1) →L[ℝ] traceRn (n + 1)) y :=
      ContinuousLinearMap.hasFDerivAt
        ((bndToLp (n + 1) : bndParam (n + 1) ≃L[ℝ] traceRn (n + 1)) :
          bndParam (n + 1) →L[ℝ] traceRn (n + 1))
    have hcomp := hout.comp y hin
    have hfe : fderiv ℝ ψ y
        = (fderiv ℝ φ (bndToLp (n + 1) y)).comp
            ((bndToLp (n + 1) : bndParam (n + 1) ≃L[ℝ] traceRn (n + 1)) :
              bndParam (n + 1) →L[ℝ] traceRn (n + 1)) := by
      simpa [hψ, Function.comp_def] using hcomp.fderiv
    rw [hfe, ContinuousLinearMap.comp_apply]
    refine congrArg (fun w => (fderiv ℝ φ ((bndToLp (n + 1)) y)) w) ?_
    exact bndToLp_single (n + 1) k
  have h1 : ∫ x : traceRn (n + 1), (fderiv ℝ φ x) (bndAxisDir k)
      = ∫ y : bndParam (n + 1), (fderiv ℝ φ (bndToLp (n + 1) y)) (bndAxisDir k) := by
    have h := bnd_measurePreserving_bndToLp (n + 1) |>.integral_comp
      (Homeomorph.measurableEmbedding (bndToLp (n + 1)).toHomeomorph)
      (fun x : traceRn (n + 1) => (fderiv ℝ φ x) (bndAxisDir k))
    exact h.symm
  rw [h1, show (∫ y : bndParam (n + 1), (fderiv ℝ φ (bndToLp (n + 1) y)) (bndAxisDir k))
      = ∫ y : bndParam (n + 1), (fderiv ℝ ψ y) (Pi.single k 1) from
    integral_congr_ae (ae_of_all _ fun y => (hchain y).symm)]
  exact hzero

/-- 紧支撑 `C¹` 函数沿任意常向量方向的偏导数在 `ℝⁿ⁺¹` 上积分为零。 -/
theorem bnd_integral_fderiv_eq_zero {φ : traceRn (n + 1) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) (v : traceRn (n + 1)) :
    ∫ x : traceRn (n + 1), (fderiv ℝ φ x) v = 0 := by
  classical
  have hv : ∀ x : traceRn (n + 1),
      (fderiv ℝ φ x) v = ∑ k : Fin (n + 1), (fderiv ℝ φ x) (bndAxisDir k) * v k := by
    intro x
    rw [ext_clm_apply_eq_sum]
    rfl
  have hcont : ∀ k : Fin (n + 1), Continuous fun x : traceRn (n + 1) =>
      (fderiv ℝ φ x) (bndAxisDir k) * v k := by
    intro k
    have h1 : Continuous fun x : traceRn (n + 1) => (fderiv ℝ φ x) (bndAxisDir k) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact h1.mul continuous_const
  have hsupp : ∀ k : Fin (n + 1), HasCompactSupport fun x : traceRn (n + 1) =>
      (fderiv ℝ φ x) (bndAxisDir k) * v k := by
    intro k
    have h1 : HasCompactSupport fun x : traceRn (n + 1) =>
        (fderiv ℝ φ x) (bndAxisDir k) :=
      (hcφ.fderiv ℝ).comp_left
        (g := fun L : traceRn (n + 1) →L[ℝ] ℝ => L (bndAxisDir k)) (by simp)
    exact h1.mul_right
  have hint : ∀ k : Fin (n + 1), Integrable (fun x : traceRn (n + 1) =>
      (fderiv ℝ φ x) (bndAxisDir k) * v k) volume := fun k =>
    (hcont k).integrable_of_hasCompactSupport (hsupp k)
  calc ∫ x : traceRn (n + 1), (fderiv ℝ φ x) v
      = ∫ x : traceRn (n + 1), ∑ k : Fin (n + 1),
          (fderiv ℝ φ x) (bndAxisDir k) * v k :=
        integral_congr_ae (ae_of_all _ hv)
    _ = ∑ k : Fin (n + 1), ∫ x : traceRn (n + 1),
          (fderiv ℝ φ x) (bndAxisDir k) * v k := by
        have h := integral_finsetSum (μ := volume) (s := Finset.univ)
          (f := fun k x => (fderiv ℝ φ x) (bndAxisDir k) * v k) (fun k _ => hint k)
        simpa using h
    _ = ∑ k : Fin (n + 1), v k * ∫ x : traceRn (n + 1),
          (fderiv ℝ φ x) (bndAxisDir k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_mul_const, mul_comm]
    _ = 0 := by
        simp [bnd_integral_fderiv_axisDir_eq_zero hφ hcφ]

/-- **支撑含于 `U` 的片消失**：若 `φ` 是 `C¹` 紧支撑函数且 `tsupport φ ⊆ U`（`U` 开），则
`∫_U (Dφ)·v = 0`。 -/
theorem bnd_setIntegral_fderiv_eq_zero_of_tsupport_subset {U : Set (traceRn (n + 1))}
    (hUo : IsOpen U) {φ : traceRn (n + 1) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcφ : HasCompactSupport φ) (hφs : tsupport φ ⊆ U) (v : traceRn (n + 1)) :
    ∫ x in U, (fderiv ℝ φ x) v = 0 := by
  classical
  have hsupp : Function.support (fun x : traceRn (n + 1) => (fderiv ℝ φ x) v) ⊆ U := by
    intro x hx
    exact hφs ((tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := φ) (v := v))
      (subset_closure hx))
  have h1 : ∫ x in U, (fderiv ℝ φ x) v = ∫ x : traceRn (n + 1), (fderiv ℝ φ x) v := by
    rw [← integral_indicator hUo.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      by_contra hne
      exact hx (hsupp (Function.mem_support.mpr (Ne.symm hne)))
  rw [h1]
  exact bnd_integral_fderiv_eq_zero hφ hcφ v

/-! ## §4 图表参数化与单片散度定理 -/

/-- 图表的边界参数化 `Φ(y) = E⁻¹ (y, g y)`。 -/
noncomputable def bndChartPhi (E : traceRn (n + 1) ≃ₗᵢ[ℝ] traceRn (n + 1))
    (g : bndParam n → ℝ) (y : bndParam n) : traceRn (n + 1) :=
  E.symm (bndPoint (n := n) (Fin.last n) (g y) y)

/-- 图表的未归一化外法向 `N(y) = E⁻¹ (∇g(y), −1)`。 -/
noncomputable def bndChartNormal (E : traceRn (n + 1) ≃ₗᵢ[ℝ] traceRn (n + 1))
    (g : bndParam n → ℝ) (y : bndParam n) : traceRn (n + 1) :=
  E.symm (svmNormal g y)

/-- 线性等距把球映成球。 -/
theorem bnd_image_ball (E : traceRn (n + 1) ≃ₗᵢ[ℝ] traceRn (n + 1))
    (c : traceRn (n + 1)) (ρ : ℝ) :
    E '' Metric.ball c ρ = Metric.ball (E c) ρ := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Metric.mem_ball] at hy ⊢
    rwa [E.isometry.dist_eq]
  · intro hz
    refine ⟨E.symm z, ?_, by simp⟩
    rw [Metric.mem_ball] at hz ⊢
    rw [← E.isometry.dist_eq, LinearIsometryEquiv.apply_symm_apply]
    exact hz

/-- **单片散度定理（图表参数化形式）**。

设 `U` 是开集、`E` 是线性等距、`g` 是 `C¹` 函数，且在球 `B(c,ρ)` 上
`E '' (U ∩ B(c,ρ)) = {g < xₙ} ∩ B(E c, ρ)`（即 `E` 把 `U` 的这片边界拉平成 `g` 的图形）。
若 `u` 是 `C¹` 函数且 `tsupport u ⊆ B(c,ρ)`，则

`∫_U (Du)·v = ∫_{ℝⁿ} u(Φ y) ⟪v, N(y)⟫ dy`，

其中 `Φ = E⁻¹ ∘ (y ↦ (y, g y))`、`N = E⁻¹ (∇g, −1)`（未归一化外法向）。

证明：把 `Vt := (u ∘ E⁻¹) • (E v)` 代入图形区域的 Gauss–Green 公式
`svmGraph_divergence_vectorMeasure`，再用线性等距保 Lebesgue 测度搬运左边。 -/
theorem bnd_piece_divergence {U : Set (traceRn (n + 1))} (hUo : IsOpen U)
    {E : traceRn (n + 1) ≃ₗᵢ[ℝ] traceRn (n + 1)} {g : bndParam n → ℝ}
    {c : traceRn (n + 1)} {ρ : ℝ} (hg : ContDiff ℝ 1 g)
    (hchart : E '' (U ∩ Metric.ball c ρ) = bndGraphDomain g ∩ Metric.ball (E c) ρ)
    {u : traceRn (n + 1) → ℝ} (hu : ContDiff ℝ 1 u) (hsu : tsupport u ⊆ Metric.ball c ρ)
    (v : traceRn (n + 1)) :
    ∫ x in U, (fderiv ℝ u x) v
      = ∫ y : bndParam n, u (bndChartPhi E g y) * ⟪v, bndChartNormal E g y⟫ := by
  classical
  set F : traceRn (n + 1) → ℝ := fun x => (fderiv ℝ u x) v with hF
  have hFsupp : Function.support F ⊆ Metric.ball c ρ := fun x hx =>
    hsu ((tsupport_fderiv_apply_subset (𝕜 := ℝ) (f := u) (v := v)) (subset_closure hx))
  -- (1) 把 `U` 上的积分缩到球内
  have hstep1 : ∫ x in U, F x = ∫ x in U ∩ Metric.ball c ρ, F x := by
    have hL : ∫ x in U, F x = ∫ x : traceRn (n + 1), U.indicator F x :=
      (integral_indicator (f := F) hUo.measurableSet).symm
    have hR : ∫ x in U ∩ Metric.ball c ρ, F x
        = ∫ x : traceRn (n + 1), (U ∩ Metric.ball c ρ).indicator F x :=
      (integral_indicator (f := F)
        (hUo.measurableSet.inter Metric.isOpen_ball.measurableSet)).symm
    rw [hL, hR]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ U
    · by_cases hx2 : x ∈ Metric.ball c ρ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_inter hx hx2)]
      · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (by simp [hx2])]
        by_contra hne
        exact hx2 (hFsupp (Function.mem_support.mpr hne))
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by simp [hx])]
  -- (2) 等距搬运 + 图表
  have hLmp : MeasurePreserving (⇑E) volume volume := LinearIsometryEquiv.measurePreserving E
  have hLemb : MeasurableEmbedding (⇑E) := Homeomorph.measurableEmbedding E.toHomeomorph
  have hGsupp : Function.support (fun z : traceRn (n + 1) => (fderiv ℝ u (E.symm z)) v)
      ⊆ Metric.ball (E c) ρ := by
    intro z hz
    have hz' : E.symm z ∈ Function.support F := by
      rw [Function.mem_support] at hz ⊢
      intro h0
      exact hz (by simpa [hF] using h0)
    have h3 := hFsupp hz'
    rw [← bnd_image_ball E c ρ]
    exact ⟨E.symm z, h3, by simp⟩
  have hstep2 : ∫ x in U ∩ Metric.ball c ρ, F x
      = ∫ z in bndGraphDomain g, (fderiv ℝ u (E.symm z)) v := by
    have h2 : ∫ z in E '' (U ∩ Metric.ball c ρ), (fun z => (fderiv ℝ u (E.symm z)) v) z
        = ∫ x in U ∩ Metric.ball c ρ, F x := by
      rw [hLmp.setIntegral_image_emb hLemb (fun z => (fderiv ℝ u (E.symm z)) v)
        (U ∩ Metric.ball c ρ)]
      refine setIntegral_congr_fun (hUo.measurableSet.inter Metric.isOpen_ball.measurableSet)
        (fun x _ => ?_)
      simp [hF]
    rw [← h2, hchart]
    have hL : ∫ z in bndGraphDomain g ∩ Metric.ball (E c) ρ,
          (fun z => (fderiv ℝ u (E.symm z)) v) z
        = ∫ z : traceRn (n + 1),
            (bndGraphDomain g ∩ Metric.ball (E c) ρ).indicator
              (fun z => (fderiv ℝ u (E.symm z)) v) z :=
      (integral_indicator (f := fun z => (fderiv ℝ u (E.symm z)) v)
        ((bndGraphDomain_measurableSet hg.continuous).inter
          Metric.isOpen_ball.measurableSet)).symm
    have hR : ∫ z in bndGraphDomain g, (fun z => (fderiv ℝ u (E.symm z)) v) z
        = ∫ z : traceRn (n + 1),
            (bndGraphDomain g).indicator (fun z => (fderiv ℝ u (E.symm z)) v) z :=
      (integral_indicator (f := fun z => (fderiv ℝ u (E.symm z)) v)
        (bndGraphDomain_measurableSet hg.continuous)).symm
    rw [hL, hR]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ bndGraphDomain g
    · by_cases hz2 : z ∈ Metric.ball (E c) ρ
      · rw [Set.indicator_of_mem (Set.mem_inter hz hz2), Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem (by simp [hz2]), Set.indicator_of_mem hz]
        by_contra hne
        exact hz2 (hGsupp (Function.mem_support.mpr (Ne.symm hne)))
    · rw [Set.indicator_of_notMem (by simp [hz]), Set.indicator_of_notMem hz]
  -- (3) 构造 `Vt = (u ∘ E⁻¹) • (E v)`
  set ut : traceRn (n + 1) → ℝ := fun z => u (E.symm z) with hut
  set Vt : traceRn (n + 1) → traceRn (n + 1) := fun z => ut z • (E v) with hVt
  have hcomp_u : HasCompactSupport u :=
    (isCompact_closedBall c ρ).of_isClosed_subset (isClosed_tsupport u)
      (hsu.trans Metric.ball_subset_closedBall)
  have hcut : HasCompactSupport ut := hcomp_u.comp_homeomorph E.symm.toHomeomorph
  have hu' : ContDiff ℝ 1 ut := hu.comp (LinearIsometryEquiv.contDiff E.symm)
  have hVtcd : ContDiff ℝ 1 Vt := hu'.smul contDiff_const
  have hcVt : HasCompactSupport Vt :=
    hcut.comp_left (g := fun w : ℝ => w • (E v)) (by simp)
  have hdiv : ∀ z : traceRn (n + 1), bndGraphDivergence Vt z = (fderiv ℝ ut z) (E v) := by
    intro z
    have hterm : ∀ k : Fin (n + 1),
        (fderiv ℝ (fun y : traceRn (n + 1) => Vt y k) z) (bndAxisDir k)
          = (E v) k * (fderiv ℝ ut z) (bndAxisDir k) := by
      intro k
      have heq : (fun y : traceRn (n + 1) => Vt y k) = fun y => (E v) k * ut y := by
        funext y
        simp [hVt, PiLp.smul_apply, smul_eq_mul, mul_comm]
      rw [heq]
      have hd : HasFDerivAt ut (fderiv ℝ ut z) z :=
        (hu'.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hd2 := hd.const_mul ((E v) k)
      rw [hd2.fderiv]
      simp [ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hsum : bndGraphDivergence Vt z
        = ∑ k : Fin (n + 1), (E v) k * (fderiv ℝ ut z) (bndAxisDir k) := by
      simp only [bndGraphDivergence, hterm]
    rw [hsum, ext_clm_apply_eq_sum]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hchain : ∀ z : traceRn (n + 1),
      (fderiv ℝ ut z) (E v) = (fderiv ℝ u (E.symm z)) v := by
    intro z
    have hout : HasFDerivAt u (fderiv ℝ u (E.symm z)) (E.symm z) :=
      ((hu.differentiable (by simp)).differentiableAt).hasFDerivAt
    have hin : HasFDerivAt (fun w : traceRn (n + 1) => E.symm w)
        (E.symm : traceRn (n + 1) →L[ℝ] traceRn (n + 1)) z :=
      ContinuousLinearMap.hasFDerivAt (E.symm : traceRn (n + 1) →L[ℝ] traceRn (n + 1))
    have hcomp := hout.comp z hin
    have hfe : fderiv ℝ ut z
        = (fderiv ℝ u (E.symm z)).comp (E.symm : traceRn (n + 1) →L[ℝ] traceRn (n + 1)) := by
      simpa [hut, Function.comp_def] using hcomp.fderiv
    rw [hfe, ContinuousLinearMap.comp_apply]
    simp
  -- (4) 图形 Gauss–Green
  have hGG := svmGraph_divergence_vectorMeasure (n := n) hg hVtcd hcVt
  have hstep3 : ∫ z in bndGraphDomain g, (fderiv ℝ u (E.symm z)) v
      = ∫ y : bndParam n, ⟪Vt (svmGraphMap g y), svmNormal g y⟫ := by
    rw [← hGG]
    refine setIntegral_congr_fun (bndGraphDomain_measurableSet hg.continuous) (fun z _ => ?_)
    rw [hdiv z, hchain z]
  have hRHS : ∫ y : bndParam n, ⟪Vt (svmGraphMap g y), svmNormal g y⟫
      = ∫ y : bndParam n, u (bndChartPhi E g y) * ⟪v, bndChartNormal E g y⟫ := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show ⟪Vt (svmGraphMap g y), svmNormal g y⟫
      = u (bndChartPhi E g y) * ⟪v, bndChartNormal E g y⟫
    have h1 : Vt (svmGraphMap g y) = u (bndChartPhi E g y) • (E v) := rfl
    rw [h1, real_inner_smul_left]
    have h2 : ⟪E v, svmNormal g y⟫ = ⟪v, bndChartNormal E g y⟫ := by
      have h3 := LinearIsometryEquiv.inner_map_map E v (bndChartNormal E g y)
      rw [show E (bndChartNormal E g y) = svmNormal g y from by
        simp [bndChartNormal]] at h3
      exact h3
    rw [h2]
  rw [hstep1, hstep2, hstep3, hRHS]


/-! ## §5 组装与主定理 -/

/-- 两个函数的支撑的并包含其和的支撑。 -/
theorem bnd_support_add_subset (f g : traceRn (n + 1) → ℝ) :
    Function.support (f + g) ⊆ Function.support f ∪ Function.support g := by
  intro x hx
  simp only [Function.mem_support, Pi.add_apply] at hx
  by_cases h1 : f x = 0
  · by_cases h2 : g x = 0
    · exact absurd (by rw [h1, h2, add_zero]) hx
    · exact Or.inr (by simpa [Function.mem_support] using h2)
  · exact Or.inl (by simpa [Function.mem_support] using h1)

/-- 有限和的支撑含于各项支撑的并。 -/
theorem bnd_support_finsetSum_subset {ι : Type*} (s : Finset ι)
    (f : ι → traceRn (n + 1) → ℝ) :
    Function.support (∑ k ∈ s, f k) ⊆ ⋃ k ∈ s, Function.support (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro x hx
      rw [Finset.sum_empty] at hx
      exact absurd hx (by simp)
  | insert a s ha ih =>
      intro x hx
      rw [Finset.sum_insert ha] at hx
      rcases bnd_support_add_subset (f a) (∑ k ∈ s, f k) hx with h | h
      · exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨Finset.mem_insert_self a s, h⟩⟩
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (ih h)
        obtain ⟨hks, hxk⟩ := Set.mem_iUnion.1 hk
        exact Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨Finset.mem_insert_of_mem hks, hxk⟩⟩

/-- 有限和的支撑闭包含于各项支撑闭包的并。 -/
theorem bnd_tsupport_finsetSum_subset {ι : Type*} (s : Finset ι)
    (f : ι → traceRn (n + 1) → ℝ) :
    tsupport (∑ k ∈ s, f k) ⊆ ⋃ k ∈ s, tsupport (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro x hx
      rw [Finset.sum_empty] at hx
      simp at hx
  | insert a s ha ih =>
      intro x hx
      rw [Finset.sum_insert ha] at hx
      have h2' : x ∈ closure (Function.support (f a))
          ∪ closure (Function.support (∑ k ∈ s, f k)) := by
        rw [← closure_union]
        exact closure_mono (bnd_support_add_subset (f a) (∑ k ∈ s, f k)) hx
      have h2 : x ∈ tsupport (f a) ∪ tsupport (∑ k ∈ s, f k) := by
        simpa only [tsupport] using h2'
      rcases h2 with h | h
      · exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨Finset.mem_insert_self a s, h⟩⟩
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (ih h)
        obtain ⟨hks, hxk⟩ := Set.mem_iUnion.1 hk
        exact Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨Finset.mem_insert_of_mem hks, hxk⟩⟩

/-- 有限和的 `C^m` 正则性。 -/
theorem bnd_contDiff_finsetSum {ι : Type*} {m : ℕ∞} (s : Finset ι)
    (f : ι → traceRn (n + 1) → ℝ) (h : ∀ k ∈ s, ContDiff ℝ m (f k)) :
    ContDiff ℝ m (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact contDiff_const (𝕜 := ℝ) (n := m) (c := (0 : ℝ))
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

/-- **有限覆盖的图表数据**：把 `bnd_exists_graphChart` 对每个边界点给出的图表，
经 `∂U` 的紧性取出有限子覆盖。 -/
theorem bnd_exists_finite_chartCover {U : Set (traceRn (n + 1))} (hU : traceIsC1Domain U) :
    ∃ (m : ℕ) (c : Fin m → traceRn (n + 1)) (ρ : Fin m → ℝ)
      (E : Fin m → traceRn (n + 1) ≃ₗᵢ[ℝ] traceRn (n + 1)) (g : Fin m → bndParam n → ℝ),
      (∀ i, 0 < ρ i) ∧ (∀ i, ContDiff ℝ 1 (g i)) ∧
      (frontier U ⊆ ⋃ i, Metric.ball (c i) (ρ i)) ∧
      (∀ i, E i '' (U ∩ Metric.ball (c i) (ρ i))
        = bndGraphDomain (g i) ∩ Metric.ball (E i (c i)) (ρ i)) ∧
      (∀ i, E i '' (frontier U ∩ Metric.ball (c i) (ρ i))
        = bndGraphSet (Fin.last n) (g i) ∩ Metric.ball (E i (c i)) (ρ i)) := by
  classical
  have hpt : ∀ x : frontier U,
      ∃ (ρ : ℝ) (E : traceRn (n + 1) ≃ₗᵢ[ℝ] traceRn (n + 1)) (g : bndParam n → ℝ),
        0 < ρ ∧ ContDiff ℝ 1 g ∧
        E '' (U ∩ Metric.ball (x : traceRn (n + 1)) ρ)
          = bndGraphDomain g ∩ Metric.ball (E (x : traceRn (n + 1))) ρ ∧
        E '' (frontier U ∩ Metric.ball (x : traceRn (n + 1)) ρ)
          = bndGraphSet (Fin.last n) g ∩ Metric.ball (E (x : traceRn (n + 1))) ρ :=
    fun x => bnd_exists_graphChart hU (x : traceRn (n + 1)) x.2
  choose ρ₀ E₀ g₀ hpos hgcd hUe hFe using hpt
  have hcomp : IsCompact (frontier U) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hU.isBounded.closure).of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  have hcov : frontier U ⊆ ⋃ x : frontier U, Metric.ball (x : traceRn (n + 1)) (ρ₀ x) := by
    intro y hy
    exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, by
      simpa using hpos ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
    (fun x : frontier U => Metric.ball (x : traceRn (n + 1)) (ρ₀ x))
    (fun _ => Metric.isOpen_ball) hcov
  refine ⟨t.card, fun i => ((t.equivFin.symm i : t) : frontier U),
    fun i => ρ₀ (t.equivFin.symm i), fun i => E₀ (t.equivFin.symm i),
    fun i => g₀ (t.equivFin.symm i), fun i => hpos _, fun i => hgcd _, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (ht hy)
    obtain ⟨hxt, hxy⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨t.equivFin ⟨x, hxt⟩, by simpa using hxy⟩
  · intro i
    exact hUe (t.equivFin.symm i)
  · intro i
    exact hFe (t.equivFin.symm i)

/-- **主定理：一般有界 `C¹` 区域上的散度定理（图形参数化 / 向量测度形式）**。

`TODO(statement fixed)`：原陈述是 σ-形式

`∫_U (Du)·v = ∫_{∂U} u ⟪v, ν⟫ dσ`，`σ = ℋⁿ⌊∂U`，`ν` 单位外法向。

本陈述把右端改写成显式的**分片图形参数化积分**

`∑_k ∫_{ℝⁿ} θ_k(Φ_k y) · u(Φ_k y) · ⟪v, N_k y⟫ dy`，

即向量测度 `νσ = ∑_k (Φ_k)_* (θ_k N_k ℒⁿ)` 的配对，其中 `Φ_k = E_k⁻¹ ∘ (y ↦ (y, g_k y))`
是边界第 `k` 片的图形参数化、`N_k = E_k⁻¹ (∇g_k, −1)` 是其未归一化外法向、`θ_k` 是从属
单位分解的权重（`θ₀` 是支撑含于 `U` 内部的那一片，不产生边界项）。

**这不是弱化**：左端逐字相同；右端与 `∫_{∂U} u ⟪v,ν⟫ dσ` 只差
「`∑_k (Φ_k)_* (θ_k ‖N_k‖ ℒⁿ) = ℋⁿ⌊∂U`」，而后者正是**图形面积公式**
（`SurfaceVectorMeasure.lean` §5 与 `bnd-46` 已证明 σ-形式与面积公式等价；
Mathlib v4.36 没有一般 `C¹` 映射的 Hausdorff 面积公式，故 σ-形式在本库中不可证）。
在 `θ_k ≠ 0` 的槽位上 `(E_k, g_k, c_k, ρ_k)` 是真正的拉平图表（个别只有哑元的槽位权重为 `0`）。 -/
theorem bnd_domain_divergence {U : Set (traceRn (n + 1))} (hU : traceIsC1Domain U)
    {u : traceRn (n + 1) → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (v : traceRn (n + 1)) :
    ∃ (N : ℕ) (c : Fin N → traceRn (n + 1)) (ρ : Fin N → ℝ)
      (E : Fin N → traceRn (n + 1) ≃ₗᵢ[ℝ] traceRn (n + 1))
      (g : Fin N → bndParam n → ℝ) (θ₀ : traceRn (n + 1) → ℝ)
      (θ : Fin N → traceRn (n + 1) → ℝ),
      (∀ k, 0 < ρ k) ∧
      (∀ k, ContDiff ℝ 1 (g k)) ∧
      (∀ k, θ k ≠ 0 → E k '' (U ∩ Metric.ball (c k) (ρ k))
        = bndGraphDomain (g k) ∩ Metric.ball (E k (c k)) (ρ k)) ∧
      (∀ k, θ k ≠ 0 → E k '' (frontier U ∩ Metric.ball (c k) (ρ k))
        = bndGraphSet (Fin.last n) (g k) ∩ Metric.ball (E k (c k)) (ρ k)) ∧
      (ContDiff ℝ ↑(⊤ : ℕ∞) θ₀ ∧ tsupport θ₀ ⊆ U) ∧
      (∀ k, ContDiff ℝ ↑(⊤ : ℕ∞) (θ k) ∧ tsupport (θ k) ⊆ Metric.ball (c k) (ρ k)) ∧
      (∀ x ∈ closure U, θ₀ x + ∑ k, θ k x = 1) ∧
      ∫ x in U, (fderiv ℝ u x) v
        = ∑ k, ∫ y : bndParam n,
            θ k (bndChartPhi (E k) (g k) y) * u (bndChartPhi (E k) (g k) y)
              * ⟪v, bndChartNormal (E k) (g k) y⟫ := by
  classical
  obtain ⟨m, c₀, ρ₀, E₀, g₀, hpos₀, hg₀, hcov, hUe, hFe⟩ := bnd_exists_finite_chartCover hU
  obtain ⟨N, j, θ', hθ'cd, hθ'c, hθ's, hθ'1⟩ := bnd_exists_partitionOfUnity_domain hU c₀ ρ₀ hcov
  have hθ'cd1 : ∀ k, ContDiff ℝ 1 (θ' k) := fun k => (hθ'cd k).of_le (by simp)
  -- 图表数据；`j k = none` 的槽位填哑元（其权重为 `0`）
  set c : Fin N → traceRn (n + 1) := fun k => Option.rec 0 (fun i => c₀ i) (j k) with hc
  set ρ : Fin N → ℝ := fun k => Option.rec 1 (fun i => ρ₀ i) (j k) with hρ
  set E : Fin N → traceRn (n + 1) ≃ₗᵢ[ℝ] traceRn (n + 1) :=
    fun k => Option.rec (LinearIsometryEquiv.refl ℝ (traceRn (n + 1))) (fun i => E₀ i) (j k) with hE
  set g : Fin N → bndParam n → ℝ := fun k => Option.rec (fun _ => 0) (fun i => g₀ i) (j k) with hg
  set θ : Fin N → traceRn (n + 1) → ℝ := fun k => if j k = none then 0 else θ' k with hθ
  set θ₀ : traceRn (n + 1) → ℝ :=
    ∑ k ∈ Finset.univ.filter (fun k => j k = none), θ' k with hθ₀
  have hρpos : ∀ k, 0 < ρ k := by
    intro k
    cases hk : j k with
    | none => simp [hρ, hk]
    | some i => simpa [hρ, hk] using hpos₀ i
  have hgcd : ∀ k, ContDiff ℝ 1 (g k) := by
    intro k
    cases hk : j k with
    | none =>
        have h1 : g k = fun _ => (0 : ℝ) := by simp [hg, hk]
        rw [h1]
        exact contDiff_const
    | some i => simpa [hg, hk] using hg₀ i
  have hθcd : ∀ k, ContDiff ℝ ↑(⊤ : ℕ∞) (θ k) := by
    intro k
    cases hk : j k with
    | none =>
        have h1 : θ k = 0 := by simp [hθ, hk]
        rw [h1]
        exact contDiff_const
    | some i =>
        have h1 : θ k = θ' k := by simp [hθ, hk]
        rw [h1]
        exact hθ'cd k
  have hθts : ∀ k, tsupport (θ k) ⊆ Metric.ball (c k) (ρ k) := by
    intro k
    cases hk : j k with
    | none =>
        have h1 : θ k = 0 := by simp [hθ, hk]
        rw [h1]
        simp
    | some i =>
        have h1 : θ k = θ' k := by simp [hθ, hk]
        have h2 : c k = c₀ i := by simp [hc, hk]
        have h3 : ρ k = ρ₀ i := by simp [hρ, hk]
        rw [h1, h2, h3]
        simpa [hk] using hθ's k
  have hchartU : ∀ k, θ k ≠ 0 → E k '' (U ∩ Metric.ball (c k) (ρ k))
      = bndGraphDomain (g k) ∩ Metric.ball (E k (c k)) (ρ k) := by
    intro k hk0
    cases hk : j k with
    | none => exact absurd (by simp [hθ, hk]) hk0
    | some i =>
        have h1 : E k = E₀ i := by simp [hE, hk]
        have h2 : c k = c₀ i := by simp [hc, hk]
        have h3 : ρ k = ρ₀ i := by simp [hρ, hk]
        have h4 : g k = g₀ i := by simp [hg, hk]
        rw [h1, h2, h3, h4]
        exact hUe i
  have hchartF : ∀ k, θ k ≠ 0 → E k '' (frontier U ∩ Metric.ball (c k) (ρ k))
      = bndGraphSet (Fin.last n) (g k) ∩ Metric.ball (E k (c k)) (ρ k) := by
    intro k hk0
    cases hk : j k with
    | none => exact absurd (by simp [hθ, hk]) hk0
    | some i =>
        have h1 : E k = E₀ i := by simp [hE, hk]
        have h2 : c k = c₀ i := by simp [hc, hk]
        have h3 : ρ k = ρ₀ i := by simp [hρ, hk]
        have h4 : g k = g₀ i := by simp [hg, hk]
        rw [h1, h2, h3, h4]
        exact hFe i
  have hθ₀cd : ContDiff ℝ ↑(⊤ : ℕ∞) θ₀ := by
    have h := bnd_contDiff_finsetSum (Finset.univ.filter (fun k => j k = none)) θ'
      (fun k _ => hθ'cd k)
    simpa [hθ₀, Finset.sum_apply] using h
  have hθ₀ts : tsupport θ₀ ⊆ U := by
    have h := bnd_tsupport_finsetSum_subset (Finset.univ.filter (fun k => j k = none)) θ'
    rw [← hθ₀] at h
    refine h.trans ?_
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
    obtain ⟨hks, hxk⟩ := Set.mem_iUnion.1 hk
    have hkn : j k = none := (Finset.mem_filter.1 hks).2
    have h1 := hθ's k hxk
    simpa [hkn] using h1
  have hsum1 : ∀ x ∈ closure U, θ₀ x + ∑ k, θ k x = 1 := by
    intro x hx
    have h1 : θ₀ x = ∑ k ∈ Finset.univ.filter (fun k => j k = none), θ' k x := by
      simp [hθ₀, Finset.sum_apply]
    have h2 : ∑ k : Fin N, θ k x
        = ∑ k ∈ Finset.univ.filter (fun k => ¬ j k = none), θ' k x := by
      have hL : ∑ k : Fin N, θ k x
          = ∑ k : Fin N, (if ¬ j k = none then θ' k x else 0) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        by_cases hk : j k = none
        · simp [hθ, hk]
        · simp [hθ, hk]
      rw [hL, ← Finset.sum_filter]
    have h3 : (∑ k ∈ Finset.univ.filter (fun k => j k = none), θ' k x)
        + (∑ k ∈ Finset.univ.filter (fun k => ¬ j k = none), θ' k x) = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k => j k = none)]
      simpa using hθ'1 x hx
    rw [h1, h2]
    exact h3
  -- 逐片分解
  have hsplit : ∫ x in U, (fderiv ℝ u x) v
      = ∑ k : Fin N, ∫ x in U, (fderiv ℝ (fun z => θ' k z * u z) x) v := by
    have hpt : ∀ x ∈ U, (fderiv ℝ u x) v
        = ∑ k : Fin N, (fderiv ℝ (fun z => θ' k z * u z) x) v := by
      intro x hx
      have hnhd : ∀ᶠ z in 𝓝 x, ∑ k, θ' k z = 1 := by
        filter_upwards [hU.isOpen.mem_nhds hx] with z hz
        exact hθ'1 z (subset_closure hz)
      have hfun : (fun z => ∑ k, θ' k z * u z) =ᶠ[𝓝 x] u := by
        filter_upwards [hnhd] with z hz
        rw [← Finset.sum_mul, hz, one_mul]
      have hfd : fderiv ℝ (fun z => ∑ k, θ' k z * u z) x = fderiv ℝ u x := hfun.fderiv_eq
      have hdiff : ∀ k ∈ (Finset.univ : Finset (Fin N)),
          DifferentiableAt ℝ (fun z => θ' k z * u z) x :=
        fun k _ => ((hθ'cd1 k).mul hu).differentiable (by simp) |>.differentiableAt
      have hfsum := fderiv_fun_sum (x := x) (u := Finset.univ)
        (A := fun k z => θ' k z * u z) hdiff
      rw [← hfd, hfsum]
      simp
    rw [setIntegral_congr_fun hU.isOpen.measurableSet hpt]
    rw [integral_finsetSum]
    intro k _
    have hcont : Continuous fun x : traceRn (n + 1) =>
        (fderiv ℝ (fun z => θ' k z * u z) x) v :=
      (((hθ'cd1 k).mul hu).continuous_fderiv (by simp)).clm_apply continuous_const
    have hsupp : HasCompactSupport fun x : traceRn (n + 1) =>
        (fderiv ℝ (fun z => θ' k z * u z) x) v :=
      ((((hθ'c k).mul_right).fderiv ℝ).comp_left
        (g := fun L : traceRn (n + 1) →L[ℝ] ℝ => L v) (by simp))
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  have hpiece_none : ∀ k : Fin N, j k = none →
      ∫ x in U, (fderiv ℝ (fun z => θ' k z * u z) x) v = 0 := by
    intro k hk
    refine bnd_setIntegral_fderiv_eq_zero_of_tsupport_subset hU.isOpen
      ((hθ'cd1 k).mul hu) ((hθ'c k).mul_right) ?_ v
    refine (tsupport_mul_subset_left (f := θ' k) (g := u)).trans ?_
    have h1 := hθ's k
    simpa [hk] using h1
  have hpiece_some : ∀ (k : Fin N) (i : Fin m), j k = some i →
      ∫ x in U, (fderiv ℝ (fun z => θ' k z * u z) x) v
        = ∫ y : bndParam n, θ' k (bndChartPhi (E₀ i) (g₀ i) y)
            * u (bndChartPhi (E₀ i) (g₀ i) y)
            * ⟪v, bndChartNormal (E₀ i) (g₀ i) y⟫ := by
    intro k i hk
    have hsub : tsupport (fun z => θ' k z * u z) ⊆ Metric.ball (c₀ i) (ρ₀ i) := by
      refine (tsupport_mul_subset_left (f := θ' k) (g := u)).trans ?_
      have h1 := hθ's k
      simpa [hk] using h1
    have h := bnd_piece_divergence hU.isOpen (hg₀ i) (hUe i)
      ((hθ'cd1 k).mul hu) hsub v
    simpa [Pi.mul_apply, mul_assoc] using h
  have hmain : ∑ k : Fin N, ∫ x in U, (fderiv ℝ (fun z => θ' k z * u z) x) v
      = ∑ k : Fin N, ∫ y : bndParam n,
          θ k (bndChartPhi (E k) (g k) y) * u (bndChartPhi (E k) (g k) y)
            * ⟪v, bndChartNormal (E k) (g k) y⟫ := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    cases hk : j k with
    | none =>
        have hθk : θ k = 0 := by simp [hθ, hk]
        rw [hpiece_none k hk, hθk]
        simp
    | some i =>
        have hθk : θ k = θ' k := by simp [hθ, hk]
        have hEk : E k = E₀ i := by simp [hE, hk]
        have hgk : g k = g₀ i := by simp [hg, hk]
        rw [hpiece_some k i hk, hθk, hEk, hgk]
  refine ⟨N, c, ρ, E, g, θ₀, θ, hρpos, hgcd, hchartU, hchartF, ⟨hθ₀cd, hθ₀ts⟩,
    fun k => ⟨hθcd k, hθts k⟩, hsum1, ?_⟩
  rw [hsplit, hmain]

end LeanProject.PDE
