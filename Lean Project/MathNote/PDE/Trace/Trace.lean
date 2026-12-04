import Mathlib
import MathNote.PDE.WeakDeriv.WeakDeriv
import MathNote.PDE.WeakDeriv.Sobolev
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.WeakDeriv.MultiIndex
import MathNote.PDE.WeakDeriv.WkpNorm
import MathNote.PDE.Trace.TraceBase
import MathNote.PDE.Trace.BoundaryTools
import MathNote.PDE.DifferenceQuotient.DifferenceQuotient
import MathNote.PDE.Extension.ExtensionExists
import MathNote.PDE.Approximation.CbarDensity

/-!
# 迹（Trace）：Evans §5.5

对应 LaTeX：`Chapter-05/section-05.tex`（`\section{迹}`，标签 `section:ch08-变分法`）。

`W^{k,p}(U)` 的元素只是 `ℒⁿ` 等价类，而 `ℒⁿ(∂U) = 0`，所以"限制在 `∂U` 上"一般没有
逐点意义。迹算子把"边值"重新定义为各阶弱导数在边界上留下的 `L^p(∂U; σ)` 函数
（`σ = ℋ^{n-1}⌊∂U`）。本节形式化：`theorem:ch05-零迹函数`（一般 `k` 的迹定理）

* 存在有界线性算子 `T_k : W^{k,p}(U) → ∏_{|α|≤k-1} L^p(∂U;σ)`；
* 在 `u ∈ C^k(Ū)` 上 `T_k u = (D^α u|∂U)_{|α|≤k-1}`；
* `1 ≤ p < ∞` 时 `ker T_k = W^{k,p}_0(U)`；
* `p = ∞` 时最后一条失效（`remark:ch05-pinfty零迹反例`）。

## 形式化策略

* **迹算子**：`theorem:ch05-零迹函数` 的完整证明需要大量本项目中尚未形式化的工具
  （边界拉直的有限覆盖、曲面测度的变量替换公式、`C^∞(Ū)` 在 `W^{k,p}(U)` 中的稠密性、
  Gauss–Green 公式）。因此把该定理的结论 (1)(2)(3) 打包成一个**结构**
  `traceOperatorData`，并把它拆成两块互相独立的公理：

  * `traceOperatorCore_nonempty`：(1)(2)（线性、有界、`C^k(Ū)` 上取经典边值），
    剩余缺口 = **一般 `C¹` 微分同胚下的 Hausdorff 面积公式** + 稠密性；
  * `traceOperatorCore_kernel`：(3)（核刻画）。**2026-11-29 进展**：`⇒` 方向
    （`W^{k,p}_0(U) ⊆ ker T_k`）已由 `traceOperatorCore_kernel_forward` **无条件证明**，
    只用 (1)(2)（不需要 Gauss–Green，也不需要面积公式）；剩余缺口只有 `⇐` 方向，
    精确内容是**边界层估计**（见 `traceOperatorCore_kernel` 的 docstring）。

  拼接定理 `traceOperatorData_nonempty` 本轮**已证**（由上述两条推出）；随后用 `Classical.choice`
  取出 `traceOperator`，其余所有性质（`traceBounded`、`trace_eq_of_contDiff`、
  `memWkp0On_iff_zeroTrace` 等）都是**已证明**的推论。拆分不引入任何 `axiom`，也不弱化命题。

  **2026-11-28 进展**（本文件末尾 `section TraceBoundaryBridge`）：

  * `cbApprox_of_isC1Boundary_one`（`CbarDensity.lean`）：`k = 1`、`1 ≤ p < ∞` 时一般有界
    `C¹` 区域上的 `C^∞(Ū)` 稠密性**无条件**成立（用 `ExtensionExists.extension_exists`
    消去 `cbApprox_of_isC1Boundary` 的扩张假设）；
  * `traceIsC1Boundary.to_isC1Boundary`：把迹理论的边界编码换成 `Extension.IsCkBoundary U 1`
    （构造拉平微分同胚 `T ∘ P ∘ e`），从而扩张定理可用于 `traceIsC1Boundary` 区域；
  * `cbApprox_of_traceIsC1Boundary_one`：上两条的合成，即迹理论语言下的稠密性（下一步构造
    迹算子的唯一缺失前置输入）。

* **值域空间**：LaTeX 的值域是乘积空间 `∏_{|α|≤k-1} L^p(∂U;σ)`（`L^p` 等价类）。
  这里用"函数元组" `MultiIndex n → (traceRn n → ℝ)` 表示，等价关系取 `σ`-a.e. 相等；
  相应的范数用 `traceTupleENorm`（各分量的 `eLpNorm` 之和）表示。这与 `L^p` 商空间
  只差一个 `a.e.` 等价，且完全避免了商空间的技术负担。

* **`C^1` 边界**（`traceIsC1Boundary`）：逐点地，经过一次**旋转**（线性等距同构）之后
  `U` 局部是某个 `C^1` 函数（只依赖切向坐标）的造形（epigraph），`∂U` 局部是该函数的图像。

* **`C^k(Ū)`**（`traceMemCkUpTo`）：`u` 在 `closure U` 的一个**开邻域**上 `C^k`。
  这样各阶导数在边界点上由 `iterDeriv` 给出通常意义下的值（避免 `fderiv` 的 junk 值）。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option linter.unusedVariables false

/-! ## 迹元组、乘积范数与"零迹" -/

/-- 迹元组 `(f_α)_{|α| ≤ k-1}` 的乘积范数
（`theorem:ch05-零迹函数-一般` 中的 `‖(f_α)_{|α|≤k-1}‖`）。

用各分量 `L^p(∂U;σ)` 半范数之和表示：与 LaTeX 的 `ℓ^p` 范数（`p < ∞`）或
`ℓ^∞` 范数（`p = ∞`）等价。 -/
noncomputable def traceTupleENorm (p : ℝ≥0∞) (k : ℕ) (U : Set (traceRn n))
    (f : MultiIndex n → traceRn n → ℝ) : ℝ≥0∞ :=
  ∑ is ∈ (listsUpTo (n := n) (k - 1)).attach, eLpNorm (f is.1) p (traceSurfaceMeasure U)

/-- 迹元组在边界上 `σ`-a.e. 为零（即 `T_k u = 0`）。 -/
def traceVanishesOnBoundary (U : Set (traceRn n)) (f : MultiIndex n → traceRn n → ℝ) : Prop :=
  ∀ is : MultiIndex n, f is =ᵐ[traceSurfaceMeasure U] 0

/-- 零迹元组的乘积范数为零。 -/
theorem traceTupleENorm_zero (p : ℝ≥0∞) (k : ℕ) (U : Set (traceRn n)) :
    traceTupleENorm p k U (0 : MultiIndex n → traceRn n → ℝ) = 0 := by
  simp [traceTupleENorm]

/-- 零迹元组在边界上零迹。 -/
theorem traceVanishesOnBoundary_zero (U : Set (traceRn n)) :
    traceVanishesOnBoundary U (0 : MultiIndex n → traceRn n → ℝ) := by
  intro is
  simp

/-- 若迹元组在边界上为零，则乘积范数为零（这是 `eq:ch05-一般零迹-核` 中
`T_k u = 0` 与范数表述之间的桥梁）。 -/
theorem traceTupleENorm_eq_zero_of_vanishes {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    {f : MultiIndex n → traceRn n → ℝ} (h : traceVanishesOnBoundary U f) :
    traceTupleENorm p k U f = 0 := by
  rw [traceTupleENorm]
  refine Finset.sum_eq_zero fun is _ => ?_
  rw [eLpNorm_congr_ae (h is.1)]
  simp

/-! ## 迹定理的假设组 -/

/-- 迹定理 `theorem:ch05-零迹函数` 的假设组：`1 ≤ k`、`1 ≤ p`、`U` 有界开、`∂U` 是 `C¹` 的。

结论 (3)（核刻画）还需要 `p ≠ ⊤`，这一条单独作为 `traceOperatorData.kernel` 的假设。 -/
structure traceHyp (p : ℝ≥0∞) (k : ℕ) (U : Set (traceRn n)) : Prop where
  /-- `k ≥ 1`。 -/
  one_le_k : 1 ≤ k
  /-- `U` 是开集。 -/
  isOpen : IsOpen U
  /-- `U` 有界。 -/
  isBounded : Bornology.IsBounded U
  /-- `∂U` 是 `C¹` 的。 -/
  isC1Boundary : traceIsC1Boundary U
  /-- `1 ≤ p`。 -/
  one_le_p : 1 ≤ p

/-- 假设组蕴含 `U` 是 `C¹` 有界区域。 -/
theorem traceHyp.isC1Domain {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)} (h : traceHyp p k U) :
    traceIsC1Domain U :=
  ⟨h.isOpen, h.isBounded, h.isC1Boundary⟩

/-! ## 迹算子：公理组与主定理 -/

/-- 迹算子 `T_k` 及其公理组：`theorem:ch05-零迹函数-一般`（= `theorem:ch05-零迹函数`）
的结论 (1)(2)(3)。

* `toFun`：`T_k`。定义在**所有**函数 `traceRn n → ℝ` 上，但只在 `W^{k,p}(U)` 上受公理约束；
* `congr_ae`：`T_k` 只依赖 `u` 在 `U` 上的 `ℒⁿ` 等价类（因此确实是 `W^{k,p}(U)` 上的算子）；
* `map_add`, `map_smul`：线性性；
* `bound`：(2)，即 `eq:ch05-一般零迹-迹估计`，`‖T_k u‖ ≤ C‖u‖_{W^{k,p}(U)}`；
* `eq_of_memCkUpTo`：(1)，`u ∈ C^k(Ū)` 时 `T_k u = (D^α u|_{∂U})_{|α|≤k-1}`
  （两边都理解为 `σ`-a.e. 相等）；
* `kernel`：(3)，即 `eq:ch05-一般零迹-核`，`1 ≤ p < ∞` 时 `W^{k,p}_0(U) = ker T_k`。

前六个字段恰好是 `traceOperatorCore`，本结构的存在性由
`traceOperatorDataOfCore`（拼接 `traceOperatorCore_nonempty` 与 `traceOperatorCore_kernel`）
给出，见 `traceOperatorData_nonempty`。 -/
structure traceOperatorData (p : ℝ≥0∞) (k : ℕ) (U : Set (traceRn n)) where
  /-- 迹算子 `T_k`，输出各阶迹组成的元组。 -/
  toFun : (traceRn n → ℝ) → MultiIndex n → traceRn n → ℝ
  /-- `T_k` 只依赖 `u` 在 `U` 上的 `a.e.` 等价类。 -/
  congr_ae : ∀ {u v : traceRn n → ℝ}, u =ᵐ[volume.restrict U] v → toFun u = toFun v
  /-- 线性性（加法）。 -/
  map_add : ∀ {u v : traceRn n → ℝ}, MemWkpOn p k U u → MemWkpOn p k U v →
    toFun (u + v) = toFun u + toFun v
  /-- 线性性（数乘）。 -/
  map_smul : ∀ (c : ℝ) {u : traceRn n → ℝ}, MemWkpOn p k U u →
    toFun (c • u) = c • toFun u
  /-- (2) 迹估计（`eq:ch05-一般零迹-迹估计`）。 -/
  bound : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u : traceRn n → ℝ) (hu : MemWkpOn p k U u),
    traceTupleENorm p k U (toFun u) ≤ C * wkpENorm p k U u hu
  /-- (1) `C^k(Ū)` 上的迹就是经典边值（`eq:ch05-证明-Ck一致`）。 -/
  eq_of_memCkUpTo : ∀ (u : traceRn n → ℝ), traceMemCkUpTo k U u →
    ∀ is : MultiIndex n, is.length ≤ k - 1 →
      toFun u is =ᵐ[traceSurfaceMeasure U] iterDeriv u is
  /-- (3) 核刻画（`eq:ch05-一般零迹-核`），只对 `p < ∞`。 -/
  kernel : p ≠ ⊤ → ∀ (u : traceRn n → ℝ), MemWkpOn p k U u →
    (MemWkp0On p k U u ↔
      ∀ is : MultiIndex n, is.length ≤ k - 1 → toFun u is =ᵐ[traceSurfaceMeasure U] 0)

/-! ### 拆分：把 (1)(2) 与 (3) 隔离开

`traceOperatorData` 的七个字段按两条**互相独立**的缺口拆分：

* `traceOperatorCore`：`toFun`/`congr_ae`/`map_add`/`map_smul`/`bound`/`eq_of_memCkUpTo`，
  即 Evans 的 (1)(2)（线性、有界、在 `C^k(Ū)` 上取经典边值）；其存在性
  `traceOperatorCore_nonempty` 已在 `k = 1`、`p ≠ ⊤` 下证明；一般 `k` 的剩余缺口精确地是
  **一般 `C¹` 微分同胚下的 Hausdorff 面积公式**（`AreaFormula.bndAreaFormulaHolds`）
  与有限 `k` 时的稠密性；
* `traceOperatorCore_kernel`：(3) 核刻画，即 `eq:ch05-一般零迹-核`。其 `⇒` 方向
  已无条件证明（`traceOperatorCore_kernel_forward`）；剩余缺口是 `⇐` 方向的
  **边界层估计**（不是 Gauss–Green：见该公理的 docstring 中对三条替代路线的评估）。

两条公理都带 `TODO(statement fixed)` 标记。拼接定理 `traceOperatorData_nonempty`
**已证**（由上述两条推出），因此 `traceOperatorDataOf`、`traceOperator`、
`traceBounded`、`trace_eq_of_contDiff`、`memWkp0On_iff_zeroTrace` 等全部保持可证。 -/

/-- **迹算子的「线性 + 有界 + `C^k` 上取经典边值」部分**：`theorem:ch05-零迹函数` 的 (1)(2)
（即 `traceOperatorData` 去掉 `kernel` 字段）。

这是 Evans §5.5 中「存在迹算子 `T_k`，`‖T_k u‖ ≤ C‖u‖_{W^{k,p}(U)}`，且 `u ∈ C^k(Ū)` 时
`T_k u = (D^α u|_{∂U})_{|α|≤k-1}`」这一半。 -/
structure traceOperatorCore (p : ℝ≥0∞) (k : ℕ) (U : Set (traceRn n)) where
  /-- 迹算子 `T_k`，输出各阶迹组成的元组。 -/
  toFun : (traceRn n → ℝ) → MultiIndex n → traceRn n → ℝ
  /-- `T_k` 只依赖 `u` 在 `U` 上的 `a.e.` 等价类。 -/
  congr_ae : ∀ {u v : traceRn n → ℝ}, u =ᵐ[volume.restrict U] v → toFun u = toFun v
  /-- 线性性（加法）。 -/
  map_add : ∀ {u v : traceRn n → ℝ}, MemWkpOn p k U u → MemWkpOn p k U v →
    toFun (u + v) = toFun u + toFun v
  /-- 线性性（数乘）。 -/
  map_smul : ∀ (c : ℝ) {u : traceRn n → ℝ}, MemWkpOn p k U u →
    toFun (c • u) = c • toFun u
  /-- (2) 迹估计（`eq:ch05-一般零迹-迹估计`）。 -/
  bound : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u : traceRn n → ℝ) (hu : MemWkpOn p k U u),
    traceTupleENorm p k U (toFun u) ≤ C * wkpENorm p k U u hu
  /-- (1) `C^k(Ū)` 上的迹就是经典边值（`eq:ch05-证明-Ck一致`）。 -/
  eq_of_memCkUpTo : ∀ (u : traceRn n → ℝ), traceMemCkUpTo k U u →
    ∀ is : MultiIndex n, is.length ≤ k - 1 →
      toFun u is =ᵐ[traceSurfaceMeasure U] iterDeriv u is


/-! ## Step 1：半空间上的基本迹估计 -/

/-- **Step 1**（`eq:ch05-证明-半空间估计`）：半空间上的基本迹估计。

设 `1 ≤ p`，`i` 是坐标方向。存在常数 `C`，使得对一切紧支撑光滑函数 `g`，

`‖g‖_{L^p({xᵢ=0}; ℋ^{n-1})} ≤ C‖g‖_{W^{1,p}({xᵢ>0})}`。

LaTeX 中假设 `g ∈ C_c^1(ℝⁿ₊)`；这里取 `g ∈ C_c^∞`（充分，且不改变证明思路，
因为证明需要接上现成的 `memWkpOn_of_contDiff_of_hasCompactSupport`）。

证明：桥接到 `BoundaryTools.bnd_trace_inequality_halfSpace`（`n` 换成 `n-1`，
半空间版本的超平面迹不等式），再用
* `bndSurfMeasure_eq_smul_hausdorffMeasure`：`bndSurfMeasure = a • traceHyperplaneMeasure`，
  其中 `a = addHaarScalarFactor volume μH[n-1] ≠ 0`，两边只差常数 `a⁻¹`；
* `wkpENorm` 的桥接（弱导数代表 `Classical.choose` 与 `iterDeriv` 全局 `a.e.` 相等，
  `HasWeakDerivMulti.ae_eq`）：`wkpENorm p 1` 控制半空间上的 `L^p` 范数与各方向导数。

`p = ⊤` 情形单独处理：用 `bnd_enorm_le_eLpNorm_top_of_isOpen`（开集上的连续函数的逐点值
被 `L^∞` 半范数控制）与一维微积分基本定理 `|g(0)| ≤ |g(1)| + ∫_0^1 |g'|`。 -/
theorem traceHalfSpaceEstimate {p : ℝ≥0∞} (hp : 1 ≤ p) (i : Fin n) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (g : traceRn n → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hc : HasCompactSupport g),
        eLpNorm g p (traceHyperplaneMeasure i) ≤
          C * wkpENorm p 1 (traceHalfSpaceAt i) g
            (memWkpOn_of_contDiff_of_hasCompactSupport hg hc p 1 (traceHalfSpaceAt i)) := by
  have hlt : i.val < n := i.isLt
  have hi : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hi)
  -- Haar 归一化常数
  set a : ℝ≥0∞ := ((Measure.addHaarScalarFactor
      (volume : Measure (EuclideanSpace ℝ (Fin m))) (Measure.hausdorffMeasure (m : ℝ)) : NNReal)
        : ℝ≥0∞) with ha_def
  have ha0 : a ≠ 0 := by
    rw [ha_def]
    simp only [ne_eq, ENNReal.coe_eq_zero]
    exact Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero m
  have hatop : a ≠ ⊤ := by
    rw [ha_def]
    exact ENNReal.coe_ne_top
  -- `traceHyperplaneMeasure` 与 `bndSurfMeasure` 只差常数 `a`
  have hsurf : traceHyperplaneMeasure i = a⁻¹ • bndSurfMeasure i 0 := by
    have hbase : traceHyperplaneMeasure i
        = (Measure.hausdorffMeasure (m : ℝ)).restrict (bndHyperplane i 0) := by
      have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      simp only [traceHyperplaneMeasure, traceHyperplaneAt, bndHyperplane, hcast]
    rw [hbase, bndSurfMeasure_eq_smul_hausdorffMeasure i 0, ENNReal.smul_def, ← smul_assoc]
    rw [← ha_def, smul_eq_mul, ENNReal.inv_mul_cancel ha0 hatop, one_smul]
  -- `wkpENorm` 桥：半空间上的 `L^p` 项被 `wkpENorm` 控制
  have hbridge : ∀ (g : traceRn (m + 1) → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
      (hc : HasCompactSupport g),
      eLpNorm g p (volume.restrict (bndHalfSpace i))
        + ∑ j : Fin (m + 1),
            eLpNorm (fun x => (fderiv ℝ g x) (bndAxisDir j)) p
              (volume.restrict (bndHalfSpace i))
        ≤ (1 + ((m + 1 : ℕ) : ℝ≥0∞)) * wkpENorm p 1 (traceHalfSpaceAt i) g
            (memWkpOn_of_contDiff_of_hasCompactSupport hg hc p 1 (traceHalfSpaceAt i)) := by
    intro g hg hc
    have hW : MemWkpOn p 1 (traceHalfSpaceAt i) g :=
      memWkpOn_of_contDiff_of_hasCompactSupport hg hc p 1 (traceHalfSpaceAt i)
    set S : ℝ≥0∞ := ∑ is ∈ (listsUpTo (n := m + 1) 1).attach,
      eLpNorm (iterDeriv g is.1) p (volume.restrict (traceHalfSpaceAt i)) with hS
    have hwkp_eq : wkpENorm p 1 (traceHalfSpaceAt i) g hW = S := by
      rw [wkpENorm, hS]
      refine Finset.sum_congr rfl (fun is _ => ?_)
      exact eLpNorm_congr_ae (ae_restrict_of_ae
        ((Classical.choose_spec (hW is.1 (mem_listsUpTo.mp is.2))).1.ae_eq
          (hasWeakDerivMulti_iterDeriv hg is.1)))
    have hterm : ∀ is ∈ (listsUpTo (n := m + 1) 1).attach,
        eLpNorm (iterDeriv g is.1) p (volume.restrict (traceHalfSpaceAt i)) ≤ S :=
      fun is _ => Finset.single_le_sum
        (f := fun is : {l : MultiIndex (m + 1) // l ∈ listsUpTo (n := m + 1) 1} =>
          eLpNorm (iterDeriv g is.1) p (volume.restrict (traceHalfSpaceAt i)))
        (fun _ _ => by positivity) (Finset.mem_attach _ _)
    have hnil : eLpNorm g p (volume.restrict (bndHalfSpace i)) ≤ S :=
      hterm ⟨[], mem_listsUpTo.mpr (by simp)⟩ (Finset.mem_attach _ _)
    have hsingle : ∀ j : Fin (m + 1),
        eLpNorm (fun x => (fderiv ℝ g x) (bndAxisDir j)) p
          (volume.restrict (bndHalfSpace i)) ≤ S := fun j =>
      hterm ⟨[j], mem_listsUpTo.mpr (by simp)⟩ (Finset.mem_attach _ _)
    have hWval : wkpENorm p 1 (traceHalfSpaceAt i) g
        (memWkpOn_of_contDiff_of_hasCompactSupport hg hc p 1 (traceHalfSpaceAt i)) = S := by
      rw [wkpENorm_congr
        (memWkpOn_of_contDiff_of_hasCompactSupport hg hc p 1 (traceHalfSpaceAt i)) hW]
      exact hwkp_eq
    rw [hWval]
    calc eLpNorm g p (volume.restrict (bndHalfSpace i))
          + ∑ j : Fin (m + 1),
              eLpNorm (fun x => (fderiv ℝ g x) (bndAxisDir j)) p
                (volume.restrict (bndHalfSpace i))
        ≤ S + ∑ j : Fin (m + 1), S :=
          add_le_add hnil (Finset.sum_le_sum fun j _ => hsingle j)
      _ = S + ((m + 1 : ℕ) : ℝ≥0∞) * S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (1 + ((m + 1 : ℕ) : ℝ≥0∞)) * S := by ring
  rcases eq_or_ne p ⊤ with rfl | hptop
  · -- `p = ⊤` 情形：用 `L^∞` 半范数与点态微积分基本定理
    refine ⟨1 + ((m + 1 : ℕ) : ℝ≥0∞), ?_, ?_⟩
    · exact ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.natCast_lt_top (m + 1)⟩
    · intro g hg hc
      have hW : MemWkpOn ⊤ 1 (traceHalfSpaceAt i) g :=
        memWkpOn_of_contDiff_of_hasCompactSupport hg hc ⊤ 1 (traceHalfSpaceAt i)
      have hWle := hbridge g hg hc
      have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
      have hu_cont : Continuous g := hg.continuous
      have hD_cont : Continuous fun x : traceRn (m + 1) => (fderiv ℝ g x) (bndAxisDir i) :=
        (hg1.continuous_fderiv (by simp)).clm_apply continuous_const
      have hisOpen : IsOpen (bndHalfSpace i) := isOpen_bndHalfSpace i
      have hpt : ∀ y : bndParam m,
          ‖g (bndPoint i 0 y)‖ₑ
            ≤ (1 + ((m + 1 : ℕ) : ℝ≥0∞)) * wkpENorm ⊤ 1 (traceHalfSpaceAt i) g hW := by
        intro y
        set h : ℝ → ℝ := fun t => g (bndPoint i t y) with hh
        have hcd : ContDiff ℝ 1 h := contDiff_line i hg1 y
        have hderiv_cont : Continuous (deriv h) := hcd.continuous_deriv_one
        -- 微积分基本定理：`h 0 = h 1 - ∫_0^1 h'`
        have hFTC : ∫ s in (0:ℝ)..1, deriv h s = h 1 - h 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ => ((hcd.differentiable (by simp)).differentiableAt).hasDerivAt)
            (hderiv_cont.intervalIntegrable 0 1)
        have h0eq : h 0 = h 1 - ∫ s in (0:ℝ)..1, deriv h s := by rw [hFTC]; ring
        have hchain : |h 0| ≤ |h 1| + ∫ s in (0:ℝ)..1, |deriv h s| := by
          have htri : |h 1 - ∫ s in (0:ℝ)..1, deriv h s|
              ≤ |h 1| + |∫ s in (0:ℝ)..1, deriv h s| := by
            have h2 := neg_abs_le (h 1)
            have h3 := neg_abs_le (∫ s in (0:ℝ)..1, deriv h s)
            have h4 := le_abs_self (h 1)
            have h5 := le_abs_self (∫ s in (0:ℝ)..1, deriv h s)
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hmono : |∫ s in (0:ℝ)..1, deriv h s| ≤ ∫ s in (0:ℝ)..1, |deriv h s| := by
            rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc]
            refine abs_integral_le_integral_abs.trans ?_
            rw [show Set.uIoc (0:ℝ) 1 = Set.Ioc (min 0 1) (max 0 1) from rfl,
              ← intervalIntegral.integral_of_le (min_le_max)]
            exact le_refl _
          rw [h0eq]
          linarith [htri, hmono]
        have hof : ‖g (bndPoint i 0 y)‖ₑ
            ≤ ‖g (bndPoint i 1 y)‖ₑ
              + ENNReal.ofReal (∫ s in (0:ℝ)..1, |deriv h s|) := by
          rw [Real.eNorm_eq_ofReal_abs]
          calc ENNReal.ofReal |h 0|
              ≤ ENNReal.ofReal (|h 1| + ∫ s in (0:ℝ)..1, |deriv h s|) :=
                ENNReal.ofReal_le_ofReal hchain
            _ = ENNReal.ofReal |h 1| + ENNReal.ofReal (∫ s in (0:ℝ)..1, |deriv h s|) :=
                ENNReal.ofReal_add (abs_nonneg _)
                  (intervalIntegral.integral_nonneg (by norm_num) (fun s _ => abs_nonneg _))
            _ = ‖g (bndPoint i 1 y)‖ₑ
                  + ENNReal.ofReal (∫ s in (0:ℝ)..1, |deriv h s|) := by
                rw [Real.eNorm_eq_ofReal_abs]
        have hEg : ‖g (bndPoint i 1 y)‖ₑ
            ≤ eLpNorm g ⊤ (volume.restrict (bndHalfSpace i)) :=
          bnd_enorm_le_eLpNorm_top_of_isOpen hisOpen hu_cont (by
            show bndPoint i 1 y ∈ bndHalfSpace i
            rw [bndHalfSpace, Set.mem_ofPred_eq, bndPoint_apply_same]
            norm_num)
        have hEi : ENNReal.ofReal (∫ s in (0:ℝ)..1, |deriv h s|)
            ≤ eLpNorm (fun x => (fderiv ℝ g x) (bndAxisDir i)) ⊤
                (volume.restrict (bndHalfSpace i)) := by
          have hInt : IntegrableOn (fun s : ℝ => |deriv h s|) (Set.Ioc (0:ℝ) 1) volume :=
            hderiv_cont.abs.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
              Set.Ioc_subset_Icc_self
          rw [intervalIntegral.integral_of_le (by norm_num)]
          rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun s => abs_nonneg _)]
          rw [← bnd_lintegral_Ioo_eq_Ioc (a := (0:ℝ)) (b := 1) (by norm_num)
            (fun s => ENNReal.ofReal |deriv h s|)]
          calc ∫⁻ s in Set.Ioo (0:ℝ) 1, ENNReal.ofReal |deriv h s|
              = ∫⁻ s in Set.Ioo (0:ℝ) 1,
                  ENNReal.ofReal |(fderiv ℝ g (bndPoint i s y)) (bndAxisDir i)| := by
                refine lintegral_congr fun s => ?_
                rw [deriv_line i hg1 y s]
            _ ≤ ∫⁻ _s in Set.Ioo (0:ℝ) 1,
                  eLpNorm (fun x => (fderiv ℝ g x) (bndAxisDir i)) ⊤
                    (volume.restrict (bndHalfSpace i)) := by
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                have hmem : bndPoint i s y ∈ bndHalfSpace i := by
                  rw [bndHalfSpace, Set.mem_ofPred_eq, bndPoint_apply_same]
                  exact hs.1
                simpa only [Real.eNorm_eq_ofReal_abs] using
                  bnd_enorm_le_eLpNorm_top_of_isOpen hisOpen hD_cont hmem
            _ = eLpNorm (fun x => (fderiv ℝ g x) (bndAxisDir i)) ⊤
                  (volume.restrict (bndHalfSpace i)) := by
                rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
                norm_num
        calc ‖g (bndPoint i 0 y)‖ₑ
            ≤ eLpNorm g ⊤ (volume.restrict (bndHalfSpace i))
                + eLpNorm (fun x => (fderiv ℝ g x) (bndAxisDir i)) ⊤
                    (volume.restrict (bndHalfSpace i)) :=
              hof.trans (add_le_add hEg hEi)
          _ ≤ eLpNorm g ⊤ (volume.restrict (bndHalfSpace i))
                + ∑ j : Fin (m + 1),
                    eLpNorm (fun x => (fderiv ℝ g x) (bndAxisDir j)) ⊤
                      (volume.restrict (bndHalfSpace i)) := by
              refine add_le_add (le_refl _) ?_
              exact Finset.single_le_sum
                (f := fun j : Fin (m + 1) =>
                  eLpNorm (fun x => (fderiv ℝ g x) (bndAxisDir j)) ⊤
                    (volume.restrict (bndHalfSpace i)))
                (fun j _ => by positivity) (Finset.mem_univ i)
          _ ≤ (1 + ((m + 1 : ℕ) : ℝ≥0∞)) * wkpENorm ⊤ 1 (traceHalfSpaceAt i) g hW := by
              rw [wkpENorm_congr hW
                (memWkpOn_of_contDiff_of_hasCompactSupport hg hc ⊤ 1 (traceHalfSpaceAt i))]
              exact hWle
      have hae : ∀ᵐ x ∂(traceHyperplaneMeasure i),
          ‖g x‖ₑ ≤ (1 + ((m + 1 : ℕ) : ℝ≥0∞)) * wkpENorm ⊤ 1 (traceHalfSpaceAt i) g hW := by
        filter_upwards [ae_restrict_mem (measurableSet_bndHyperplane (n := m) i 0)] with x hx
        have hx' : x.ofLp i = 0 := hx
        obtain ⟨y, hy⟩ : ∃ y, bndPoint i 0 y = x :=
          ⟨i.removeNth x.ofLp, by rw [bndPoint, ← hx', Fin.insertNth_self_removeNth]⟩
        rw [← hy]
        exact hpt y
      rw [eLpNorm_exponent_top hu_cont.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_eNorm_bound hae
  · -- `p ≠ ⊤` 情形
    obtain ⟨Cb, hCbtop, hCb⟩ := bnd_trace_inequality_halfSpace i hp hptop
    refine ⟨a⁻¹ ^ (1 / p).toReal * (Cb * (1 + ((m + 1 : ℕ) : ℝ≥0∞))), ?_, ?_⟩
    · refine ENNReal.mul_lt_top ?_ ?_
      · exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.mpr ha0)
      · exact ENNReal.mul_lt_top hCbtop
          (ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.natCast_lt_top (m + 1)⟩)
    · intro g hg hc
      have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
      have hsm : eLpNorm g p (traceHyperplaneMeasure i)
          = a⁻¹ ^ (1 / p).toReal * eLpNorm g p (bndSurfMeasure i 0) := by
        rw [hsurf, eLpNorm_smul_measure_of_ne_zero (c := a⁻¹) (ENNReal.inv_ne_zero.mpr hatop),
          smul_eq_mul]
      rw [hsm]
      have hW : MemWkpOn p 1 (traceHalfSpaceAt i) g :=
        memWkpOn_of_contDiff_of_hasCompactSupport hg hc p 1 (traceHalfSpaceAt i)
      calc a⁻¹ ^ (1 / p).toReal * eLpNorm g p (bndSurfMeasure i 0)
          ≤ a⁻¹ ^ (1 / p).toReal * (Cb * (eLpNorm g p (volume.restrict (bndHalfSpace i))
              + ∑ j : Fin (m + 1),
                  eLpNorm (fun x => (fderiv ℝ g x) (bndAxisDir j)) p
                    (volume.restrict (bndHalfSpace i)))) :=
            mul_le_mul_right (hCb g hg1 hc) _
        _ ≤ a⁻¹ ^ (1 / p).toReal * (Cb * ((1 + ((m + 1 : ℕ) : ℝ≥0∞))
              * wkpENorm p 1 (traceHalfSpaceAt i) g hW)) := by
            refine mul_le_mul_right ?_ _
            refine mul_le_mul_right ?_ Cb
            exact hbridge g hg hc
        _ = (a⁻¹ ^ (1 / p).toReal * (Cb * (1 + ((m + 1 : ℕ) : ℝ≥0∞))))
              * wkpENorm p 1 (traceHalfSpaceAt i) g hW := by ring
        _ = (a⁻¹ ^ (1 / p).toReal * (Cb * (1 + ((m + 1 : ℕ) : ℝ≥0∞))))
              * wkpENorm p 1 (traceHalfSpaceAt i) g
                (memWkpOn_of_contDiff_of_hasCompactSupport hg hc p 1 (traceHalfSpaceAt i)) := by
            rw [wkpENorm_congr hW
              (memWkpOn_of_contDiff_of_hasCompactSupport hg hc p 1 (traceHalfSpaceAt i))]

/-! ## `p = ∞`：零迹刻画失效（`remark:ch05-pinfty零迹反例`） -/

/-- 一维单位区间 `(0,1) ⊂ ℝ¹`（`remark:ch05-pinfty零迹反例` 中的 `U = (0,1)`）。 -/
def traceUnitInterval : Set (traceRn 1) := {x | 0 < x 0 ∧ x 0 < 1}

/-- `remark:ch05-pinfty零迹反例` 中的函数 `u(x) = x^k (1-x)^k`（`n = 1`，`U = (0,1)`）。 -/
noncomputable def tracePowerBump (k : ℕ) : traceRn 1 → ℝ := fun x => (x 0) ^ k * (1 - x 0) ^ k

/-! ## `p = ∞` 反例的证明工具 -/

/-- **开集上的零函数各阶迭代导数为零**：若 `u` 在开集 `s` 上恒为零，则 `iterDeriv u is`
在 `s` 上恒为零。 -/
theorem iterDeriv_eq_zero_of_eq_zero_on_open {u : traceRn n → ℝ} {s : Set (traceRn n)}
    (hs : IsOpen s) (hu : ∀ x ∈ s, u x = 0) :
    ∀ (is : MultiIndex n) (x : traceRn n), x ∈ s → iterDeriv u is x = 0 := by
  intro is
  induction is with
  | nil => intro x hx; exact hu x hx
  | cons i is ih =>
      intro x hx
      rw [iterDeriv_cons]
      change (fderiv ℝ (iterDeriv u is) x) (EuclideanSpace.single i 1) = 0
      have hev : iterDeriv u is =ᶠ[𝓝 x] (0 : traceRn n → ℝ) := by
        filter_upwards [hs.mem_nhds hx] with y hy
        exact ih y hy
      rw [hev.fderiv_eq]
      simp

/-- `tracePowerBump k` 的一元版本：`P(t) = t^k (1-t)^k`。 -/
def bumpPoly (k : ℕ) : ℝ → ℝ := fun t => t ^ k * (1 - t) ^ k

/-- `P` 是 `C^∞` 的。 -/
theorem contDiff_bumpPoly (k : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (bumpPoly k) := by
  unfold bumpPoly
  fun_prop

/-- `tracePowerBump k = P ∘ (x ↦ x₀)`。 -/
theorem tracePowerBump_eq (k : ℕ) :
    tracePowerBump k = fun x : traceRn 1 => bumpPoly k (x 0) := rfl

/-- `t ↦ (1-t)^k` 在 `t = 1` 处的低于 `k` 阶导数都为零。 -/
theorem iteratedDeriv_one_sub_pow {i k : ℕ} (hik : i < k) :
    iteratedDeriv i (fun t : ℝ => (1 - t) ^ k) 1 = 0 := by
  have h := iteratedDeriv_comp_const_sub (n := i) (f := fun t : ℝ => t ^ k) (s := (1 : ℝ))
  have h1 := congrFun h 1
  simp only [smul_eq_mul] at h1
  rw [h1]
  rw [show (1 : ℝ) - 1 = 0 from by norm_num]
  rw [iteratedDeriv_pow]
  rw [show (0 : ℝ) ^ (k - i) = 0 from zero_pow (by omega), mul_zero, mul_zero]

/-- `P` 的低阶导数在 `0` 处为零。 -/
theorem iteratedDeriv_bumpPoly_zero_of_lt {j k : ℕ} (hjk : j < k) :
    iteratedDeriv j (bumpPoly k) 0 = 0 := by
  have hmul : bumpPoly k = (fun t : ℝ => t ^ k) * (fun t : ℝ => (1 - t) ^ k) := rfl
  rw [hmul, iteratedDeriv_mul (f := fun t : ℝ => t ^ k) (g := fun t : ℝ => (1 - t) ^ k)
    (by fun_prop) (by fun_prop)]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have hik : i < k := by omega
  have h1 : iteratedDeriv i (fun t : ℝ => t ^ k) 0 = 0 := by
    rw [iteratedDeriv_pow]
    rw [show (0 : ℝ) ^ (k - i) = 0 from zero_pow (by omega), mul_zero]
  rw [h1, mul_zero, zero_mul]

/-- `P` 的低阶导数在 `1` 处为零。 -/
theorem iteratedDeriv_bumpPoly_one_of_lt {j k : ℕ} (hjk : j < k) :
    iteratedDeriv j (bumpPoly k) 1 = 0 := by
  have hmul : bumpPoly k = (fun t : ℝ => (1 - t) ^ k) * (fun t : ℝ => t ^ k) := by
    funext t; simp [bumpPoly, mul_comm]
  rw [hmul, iteratedDeriv_mul (f := fun t : ℝ => (1 - t) ^ k) (g := fun t : ℝ => t ^ k)
    (by fun_prop) (by fun_prop)]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have hik : i < k := by omega
  rw [iteratedDeriv_one_sub_pow hik, mul_zero, zero_mul]

/-- `P` 的 `k` 阶导数在 `0` 处等于 `k!`。 -/
theorem iteratedDeriv_bumpPoly_zero (k : ℕ) :
    iteratedDeriv k (bumpPoly k) 0 = (k.factorial : ℝ) := by
  have hmul : bumpPoly k = (fun t : ℝ => t ^ k) * (fun t : ℝ => (1 - t) ^ k) := rfl
  rw [hmul, iteratedDeriv_mul (f := fun t : ℝ => t ^ k) (g := fun t : ℝ => (1 - t) ^ k)
    (by fun_prop) (by fun_prop)]
  rw [Finset.sum_eq_single k]
  · rw [iteratedDeriv_pow, Nat.descFactorial_self]
    simp
  · intro i hi hik
    rw [Finset.mem_range] at hi
    have h1 : iteratedDeriv i (fun t : ℝ => t ^ k) 0 = 0 := by
      rw [iteratedDeriv_pow]
      rw [show (0 : ℝ) ^ (k - i) = 0 from zero_pow (by omega), mul_zero]
    rw [h1, mul_zero, zero_mul]
  · intro hcon
    exact absurd (Finset.mem_range.mpr (by omega)) hcon

/-- 单个方向的导数：对 `h : ℝ → ℝ`，`fderiv (h ∘ (·₀))` 沿 `e_i` 的值是 `deriv h (x₀)`。 -/
theorem fderiv_comp_coord_apply {h : ℝ → ℝ} (hh : Differentiable ℝ h) (x : traceRn 1)
    (i : Fin 1) :
    fderiv ℝ (fun y : traceRn 1 => h (y 0)) x (EuclideanSpace.single i 1) = deriv h (x 0) := by
  rw [show (fun y : traceRn 1 => h (y 0)) = (h ∘ fun y : traceRn 1 => y 0) from rfl]
  have hfd : HasFDerivAt h (fderiv ℝ h (x 0)) ((fun y : traceRn 1 => y 0) x) :=
    hh.differentiableAt.hasFDerivAt
  have hin : HasFDerivAt (fun y : traceRn 1 => y 0)
      (EuclideanSpace.proj (0 : Fin 1) : traceRn 1 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (0 : Fin 1) : traceRn 1 →L[ℝ] ℝ).hasFDerivAt
  have hcomp := hfd.comp x hin
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have h1 : (EuclideanSpace.proj (0 : Fin 1) : traceRn 1 →L[ℝ] ℝ)
      (EuclideanSpace.single i 1) = 1 := by
    show (EuclideanSpace.single i (1 : ℝ) : traceRn 1) 0 = 1
    rw [show i = 0 from Subsingleton.elim i 0]
    simp
  rw [h1]
  show (fderiv ℝ h (x 0)) 1 = deriv h (x 0)
  rfl

/-- **方向迭代导数与一元迭代导数的桥接**：若 `g : ℝ → ℝ` 光滑，则
`iterDeriv (fun x : traceRn 1 => g (x₀)) is = fun x => iteratedDeriv is.length g (x₀)`。 -/
theorem iterDeriv_comp_coord (g : ℝ → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ∀ is : MultiIndex 1,
      iterDeriv (fun x : traceRn 1 => g (x 0)) is
        = fun x => iteratedDeriv is.length g (x 0) := by
  intro is
  induction is with
  | nil => simp
  | cons i is ih =>
      rw [iterDeriv_cons, ih]
      funext x
      have hdiff : Differentiable ℝ (iteratedDeriv is.length g) := by
        have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv is.length g) := by
          rw [iteratedDeriv_eq_iterate]
          exact ContDiff.iterate_deriv is.length hg
        exact hc.differentiable (by simp)
      rw [fderiv_comp_coord_apply hdiff x i]
      show deriv (iteratedDeriv is.length g) (x 0) = iteratedDeriv (i :: is).length g (x 0)
      rw [List.length_cons, ← iteratedDeriv_succ]

/-! ## 单位区间的显式几何 -/

/-- `traceUnitInterval = (0,1)` 是开集。 -/
theorem isOpen_traceUnitInterval : IsOpen traceUnitInterval := by
  have h : traceUnitInterval = {x : traceRn 1 | 0 < x 0} ∩ {x : traceRn 1 | x 0 < 1} := rfl
  rw [h]
  exact IsOpen.inter (isOpen_lt continuous_const (by fun_prop))
    (isOpen_lt (by fun_prop) continuous_const)

/-- `0 ∉ (0,1)`。 -/
theorem zero_notMem_traceUnitInterval : (0 : traceRn 1) ∉ traceUnitInterval := by
  simp [traceUnitInterval]

/-- `traceRn 1` 上的范数就是坐标的绝对值。 -/
theorem norm_traceRn_one (x : traceRn 1) : ‖x‖ = |x 0| := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 => ℝ) x
  rw [Fin.sum_univ_one, Real.norm_eq_abs] at h
  have h1 : 0 ≤ ‖x‖ := norm_nonneg x
  have h2 : 0 ≤ |x 0| := abs_nonneg _
  nlinarith [h, h1, h2]

/-- `(0,1)` 有界。 -/
theorem isBounded_traceUnitInterval : Bornology.IsBounded traceUnitInterval := by
  have hsub : traceUnitInterval ⊆ Metric.ball (0 : traceRn 1) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, norm_traceRn_one, abs_lt]
    exact ⟨by linarith [hx.1], hx.2⟩
  exact Metric.isBounded_ball.subset hsub

/-- `(0,1)` 上 Lebesgue 测度有限。 -/
instance isFiniteMeasure_traceUnitInterval :
    IsFiniteMeasure (volume.restrict traceUnitInterval) := by
  have h : volume traceUnitInterval < ⊤ := isBounded_traceUnitInterval.measure_lt_top
  exact ⟨by simpa using h⟩

/-- `∂(0,1) ⊆ {0, 1}`。 -/
theorem frontier_traceUnitInterval_subset :
    frontier traceUnitInterval ⊆ {x : traceRn 1 | x 0 = 0 ∨ x 0 = 1} := by
  intro x hx
  rw [frontier_eq_closure_inter_closure] at hx
  obtain ⟨hx1, hx2⟩ := hx
  by_contra h
  rw [Set.mem_ofPred_eq] at h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  rcases lt_or_gt_of_ne h0 with hlt | hgt
  · -- `x₀ < 0`：`x` 落在与 `U` 不交的开集中，故不在 `closure U` 内
    have hopen : IsOpen {y : traceRn 1 | y 0 < 0} := isOpen_lt (by fun_prop) continuous_const
    have hsub : {y : traceRn 1 | y 0 < 0} ⊆ traceUnitIntervalᶜ := by
      intro y hy
      simp only [traceUnitInterval, Set.mem_ofPred_eq, Set.mem_compl_iff, not_and]
      intro hy1
      exact absurd hy1 (not_lt.mpr (le_of_lt hy))
    have hmem : x ∈ interior traceUnitIntervalᶜ := interior_maximal hsub hopen hlt
    rw [interior_compl] at hmem
    exact hmem hx1
  · rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
    · -- `0 < x₀ < 1`：`x ∈ U`，故不在 `closure Uᶜ` 内
      have hopen : IsOpen traceUnitInterval := isOpen_traceUnitInterval
      have hxU : x ∈ traceUnitInterval := ⟨hgt, hlt1⟩
      have hmem : x ∈ interior traceUnitInterval := by
        rw [hopen.interior_eq]; exact hxU
      have h1' : interior traceUnitInterval = (closure (traceUnitIntervalᶜ))ᶜ := by
        rw [← interior_compl (s := traceUnitIntervalᶜ), compl_compl]
      exact (h1' ▸ hmem) hx2
    · -- `1 < x₀`
      have hopen : IsOpen {y : traceRn 1 | 1 < y 0} := isOpen_lt continuous_const (by fun_prop)
      have hsub : {y : traceRn 1 | 1 < y 0} ⊆ traceUnitIntervalᶜ := by
        intro y hy
        simp only [traceUnitInterval, Set.mem_ofPred_eq, Set.mem_compl_iff, not_and]
        intro _ hy2
        exact absurd hy2 (not_lt.mpr (le_of_lt hy))
      have hmem : x ∈ interior traceUnitIntervalᶜ := interior_maximal hsub hopen hgt1
      rw [interior_compl] at hmem
      exact hmem hx1

/-- **`remark:ch05-pinfty零迹反例`**：`p = ∞` 时 `eq:ch05-一般零迹-核` 失效。

取 `n = 1`、`U = (0,1)`、`u(x) = x^k(1-x)^k`。则 `u ∈ C^∞([0,1]) ⊆ W^{k,∞}(0,1)`，
且 `u^{(j)}(0) = u^{(j)}(1) = 0`（`j ≤ k-1`），所以用连续代表元定义的迹 `T_k u = 0`；
但 `u ∉ W^{k,∞}_0(0,1)`：若 `u_m ∈ C_c^∞(0,1)` 在 `W^{k,∞}` 中逼近 `u`，则
`u_m^{(k)}` 在 `0` 的某个邻域 `ball 0 d_m` 上为零；取
`x_m = (min(d_m, δ, 1)/2) • e₀`（`δ` 为 `|P^{(k)}| ≥ k!/2` 的邻域半径），则
`k!/2 ≤ |u^{(k)}(x_m)| = |u_m^{(k)}(x_m) - u^{(k)}(x_m)| ≤ ‖·‖_{L^∞} → 0`，矛盾。

因此 `p = ∞` 时迹算子的核**严格大于** `W^{k,∞}_0(U)`。

## 证明

三步，全部在本文件中完成：

* **(a) 端点处的高阶导数为零。** 令 `P(t) = t^k (1-t)^k`（`bumpPoly k`）。由 Mathlib 的
  Leibniz 公式 `iteratedDeriv_mul` 与 `iteratedDeriv_pow`
  （`iteratedDeriv i (·^k) x = k.descFactorial i * x^(k-i)`），`P` 的低阶导数在 `0` 与 `1`
  处为零（`iteratedDeriv_bumpPoly_zero_of_lt`、`iteratedDeriv_bumpPoly_one_of_lt`），
  而 `P^(k)(0) = k!`（`iteratedDeriv_bumpPoly_zero`）。`n = 1` 时方向迭代导数与一元
  迭代导数的桥接由 `iterDeriv_comp_coord` 给出（`tracePowerBump k = P ∘ (x ↦ x₀)`）。
* **(b) 迹为零。** `σ = ℋ⁰ ↾ ∂U` 只落在 `∂U = {x | x₀ = 0 ∨ x₀ = 1}` 上
  （`frontier_traceUnitInterval_subset`），而低阶导数在 `0`、`1` 处为零，故 `σ`-a.e. 为零。
* **(c) `u ∉ W^{k,∞}_0`。** 设 `uₘ ∈ C_c^∞(U)` 在 `W^{k,∞}` 中逼近 `u`。由
  `exists_dist_pos_of_isCompact_subset_open`（紧支撑 `tsupport (uₘ m) ⊆ U` 到 `Uᶜ` 的正距离）
  得 `d_m > 0` 使 `uₘ m` 在 `ball 0 d_m` 上为零，从而 `iterDeriv (uₘ m) idx` 在其上为零
  （`iterDeriv_eq_zero_of_eq_zero_on_open`）。另一方面 `P^(k)` 在 `0` 附近被 `k!/2`
  从下方控制。取 `η_m = min(d_m, δ, 1)/2`，则 `x_m = η_m • e₀ ∈ U`，于是
  `k!/2 ≤ |D^k u (x_m)| = |D^k uₘ m (x_m) - D^k u (x_m)| ≤ ‖·‖_{L^∞(U)} → 0`，矛盾。
  这里 `‖f‖_{L^∞(U)}` 控制开集上的逐点值（`bnd_enorm_le_eLpNorm_top_of_isOpen`），
  弱导数的唯一性用 `HasWeakDerivMulti.ae_eq`。 -/

theorem trace_linfty_kernel_strict (k : ℕ) (hk : 1 ≤ k) :
    MemWkpOn ⊤ k traceUnitInterval (tracePowerBump k) ∧
      (∀ is : MultiIndex 1, is.length ≤ k - 1 →
        iterDeriv (tracePowerBump k) is =ᵐ[traceSurfaceMeasure traceUnitInterval] 0) ∧
      ¬ MemWkp0On ⊤ k traceUnitInterval (tracePowerBump k) := by
  have hUo : IsOpen traceUnitInterval := isOpen_traceUnitInterval
  have hu : ContDiff ℝ (↑(⊤ : ℕ∞)) (tracePowerBump k) := by
    unfold tracePowerBump; fun_prop
  have hbridge0 : ∀ is : MultiIndex 1,
      iterDeriv (fun x : traceRn 1 => bumpPoly k (x 0)) is
        = fun x => iteratedDeriv is.length (bumpPoly k) (x 0) := by
    intro is
    exact iterDeriv_comp_coord (bumpPoly k) (contDiff_bumpPoly k) is
  have hbridge : ∀ is : MultiIndex 1, iterDeriv (tracePowerBump k) is
      = fun x => iteratedDeriv is.length (bumpPoly k) (x 0) := hbridge0
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `MemWkpOn ⊤ k U u`
    intro is his
    refine ⟨iterDeriv (tracePowerBump k) is, hasWeakDerivMulti_iterDeriv hu is, ?_⟩
    rw [hbridge is]
    have hcφ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ => iteratedDeriv is.length (bumpPoly k) t) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv is.length (contDiff_bumpPoly k)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hcφ.continuous.continuousOn
    refine MemLp.of_bound ?_ M ?_
    · exact (hcφ.continuous.comp (by fun_prop : Continuous fun x : traceRn 1 => x 0)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
      exact hM (x 0) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · -- (2) 各阶低阶导数在边界上 `σ`-a.e. 为零
    intro is his
    rw [hbridge is]
    have hzero : ∀ x ∈ frontier traceUnitInterval,
        iteratedDeriv is.length (bumpPoly k) (x 0) = 0 := by
      intro x hx
      have hj : is.length < k := by omega
      rcases frontier_traceUnitInterval_subset hx with h | h
      · rw [h]; exact iteratedDeriv_bumpPoly_zero_of_lt hj
      · rw [h]; exact iteratedDeriv_bumpPoly_one_of_lt hj
    show ∀ᵐ x ∂(traceSurfaceMeasure traceUnitInterval),
        (fun x => iteratedDeriv is.length (bumpPoly k) (x 0)) x = 0
    rw [show traceSurfaceMeasure traceUnitInterval
        = Measure.restrict (Measure.hausdorffMeasure ((1 : ℝ) - 1)) (frontier traceUnitInterval)
        from rfl]
    rw [MeasureTheory.ae_restrict_iff' measurableSet_frontier]
    filter_upwards with x hx using hzero x hx
  · -- (3) 不属于 `W^{k,∞}_0`
    intro h0
    obtain ⟨-, uₘ, hTF, hconv⟩ := h0
    set idx : MultiIndex 1 := List.replicate k (0 : Fin 1) with hidx
    have hidx_len : idx.length = k := by simp [hidx]
    obtain ⟨g, hg, htend⟩ := hconv idx (by rw [hidx_len])
    have huα : HasWeakDerivMulti (tracePowerBump k) idx (iterDeriv (tracePowerBump k) idx) :=
      hasWeakDerivMulti_iterDeriv hu idx
    have hgae : g =ᵐ[volume] iterDeriv (tracePowerBump k) idx :=
      HasWeakDerivMulti.ae_eq hg huα
    have hUcont : Continuous (iterDeriv (tracePowerBump k) idx) := by
      rw [hbridge idx]
      have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ => iteratedDeriv idx.length (bumpPoly k) t) := by
        rw [iteratedDeriv_eq_iterate]
        exact ContDiff.iterate_deriv idx.length (contDiff_bumpPoly k)
      exact hc.continuous.comp (by fun_prop : Continuous fun x : traceRn 1 => x 0)
    have hFcont : ∀ m, Continuous
        (fun x : traceRn 1 => iterDeriv (uₘ m) idx x - iterDeriv (tracePowerBump k) idx x) :=
      fun m => ((contDiff_iterDeriv (hTF m).contDiff idx).continuous).sub hUcont
    -- 把 `g` 换成 `iterDeriv u idx`
    have heq : ∀ m, eLpNorm (fun x => iterDeriv (uₘ m) idx x - g x) ⊤
          (volume.restrict traceUnitInterval)
        = eLpNorm (fun x => iterDeriv (uₘ m) idx x - iterDeriv (tracePowerBump k) idx x) ⊤
          (volume.restrict traceUnitInterval) := by
      intro m
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hgae] with x hx
      rw [hx]
    have htend' : Filter.Tendsto
        (fun m => eLpNorm (fun x => iterDeriv (uₘ m) idx x - iterDeriv (tracePowerBump k) idx x)
          ⊤ (volume.restrict traceUnitInterval)) Filter.atTop (nhds 0) := by
      rw [show (fun m => eLpNorm (fun x => iterDeriv (uₘ m) idx x - g x) ⊤
            (volume.restrict traceUnitInterval))
          = (fun m => eLpNorm (fun x => iterDeriv (uₘ m) idx x - iterDeriv (tracePowerBump k) idx x)
              ⊤ (volume.restrict traceUnitInterval)) from funext heq] at htend
      exact htend
    -- 常数 `c = k!/2 > 0`
    set c : ℝ := (k.factorial : ℝ) / 2 with hc_def
    have hkfact : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hcpos : 0 < c := by rw [hc_def]; linarith
    -- `k` 阶导数在 `0` 附近有下界 `c`
    have hφcont : Continuous (fun t : ℝ => iteratedDeriv k (bumpPoly k) t) := by
      have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ => iteratedDeriv k (bumpPoly k) t) := by
        rw [iteratedDeriv_eq_iterate]
        exact ContDiff.iterate_deriv k (contDiff_bumpPoly k)
      exact hc.continuous
    have hopen : IsOpen {t : ℝ | c < |iteratedDeriv k (bumpPoly k) t|} :=
      isOpen_lt continuous_const hφcont.abs
    have h0mem : (0 : ℝ) ∈ {t : ℝ | c < |iteratedDeriv k (bumpPoly k) t|} := by
      rw [Set.mem_ofPred_eq, iteratedDeriv_bumpPoly_zero k, abs_of_pos hkfact]
      rw [hc_def]; linarith
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
    -- 每个试验函数在 `0` 的某邻域内消失
    have hnear : ∀ m, ∃ d > 0, ∀ y : traceRn 1, ‖y‖ < d → iterDeriv (uₘ m) idx y = 0 := by
      intro m
      obtain ⟨d, hd, hdK⟩ := exists_dist_pos_of_isCompact_subset_open hUo
        (hTF m).hasCompactSupport (hTF m).tsupport_subset
      refine ⟨d, hd, fun y hy => ?_⟩
      have hball : ∀ z ∈ Metric.ball (0 : traceRn 1) d, uₘ m z = 0 := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        refine image_eq_zero_of_notMem_tsupport (fun hmem => ?_)
        have h1 := hdK z hmem 0 zero_notMem_traceUnitInterval
        rw [dist_zero_right] at h1
        linarith
      exact iterDeriv_eq_zero_of_eq_zero_on_open Metric.isOpen_ball hball idx y (by
        rw [Metric.mem_ball, dist_zero_right]; exact hy)
    -- 逐点下界 ⟹ 范数下界
    have hbound : ∀ m, ENNReal.ofReal c ≤ eLpNorm
        (fun x => iterDeriv (uₘ m) idx x - iterDeriv (tracePowerBump k) idx x) ⊤
        (volume.restrict traceUnitInterval) := by
      intro m
      obtain ⟨d, hd, hd0⟩ := hnear m
      set η : ℝ := min (min d δ) 1 / 2 with hη
      have hinner : 0 < min (min d δ) 1 := lt_min (lt_min hd hδ) one_pos
      have hηpos : 0 < η := by rw [hη]; linarith
      have hηd : η < d := by
        have h1 : min (min d δ) 1 ≤ d := le_trans (min_le_left _ _) (min_le_left _ _)
        rw [hη]; linarith
      have hηδ : η < δ := by
        have h1 : min (min d δ) 1 ≤ δ := le_trans (min_le_left _ _) (min_le_right _ _)
        rw [hη]; linarith
      have hη1 : η < 1 := by
        have h1 : min (min d δ) 1 ≤ 1 := min_le_right _ _
        rw [hη]; linarith
      set xv : traceRn 1 := EuclideanSpace.single (0 : Fin 1) η with hxv
      have hxv0 : xv 0 = η := by simp [hxv]
      have hxvnorm : ‖xv‖ = |η| := by rw [norm_traceRn_one, hxv0]
      have hxvU : xv ∈ traceUnitInterval := by
        exact ⟨by rw [hxv0]; exact hηpos, by rw [hxv0]; exact hη1⟩
      have hvanish : iterDeriv (uₘ m) idx xv = 0 := by
        refine hd0 xv ?_
        rw [hxvnorm, abs_of_pos hηpos]; exact hηd
      have hupper : ‖(fun x => iterDeriv (uₘ m) idx x - iterDeriv (tracePowerBump k) idx x) xv‖ₑ
          ≤ eLpNorm (fun x => iterDeriv (uₘ m) idx x - iterDeriv (tracePowerBump k) idx x) ⊤
            (volume.restrict traceUnitInterval) :=
        bnd_enorm_le_eLpNorm_top_of_isOpen (n := 0) hUo (hFcont m) hxvU
      have hval : (fun x => iterDeriv (uₘ m) idx x - iterDeriv (tracePowerBump k) idx x) xv
          = - iteratedDeriv k (bumpPoly k) η := by
        simp only [hvanish, hbridge idx, hidx_len, hxv0]
        ring
      rw [hval] at hupper
      have hge : c ≤ |iteratedDeriv k (bumpPoly k) η| := by
        have hmem : η ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hηpos]; exact hηδ
        exact le_of_lt (hδsub hmem)
      calc ENNReal.ofReal c ≤ ENNReal.ofReal |iteratedDeriv k (bumpPoly k) η| :=
            ENNReal.ofReal_le_ofReal hge
        _ = ‖- iteratedDeriv k (bumpPoly k) η‖ₑ := by
            rw [Real.eNorm_eq_ofReal_abs, abs_neg]
        _ ≤ _ := hupper
    -- 取极限得 `c ≤ 0`
    have hle : ENNReal.ofReal c ≤ 0 :=
      ge_of_tendsto htend' (Filter.Eventually.of_forall hbound)
    rw [le_zero_iff, ENNReal.ofReal_eq_zero] at hle
    exact absurd hle (not_le.mpr hcpos)

/-- **`remark:ch05-pinfty零迹反例`** 的推论形式：`p = ∞` 时 `ker T_k ⊆ W^{k,∞}_0`
这一包含不成立，因此 `eq:ch05-一般零迹-核` 不能原样推广到 `p = ∞`。 -/
theorem trace_linfty_kernel_not_subset (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∀ (u : traceRn 1 → ℝ), MemWkpOn ⊤ k traceUnitInterval u →
      (∀ is : MultiIndex 1, is.length ≤ k - 1 →
        iterDeriv u is =ᵐ[traceSurfaceMeasure traceUnitInterval] 0) →
      MemWkp0On ⊤ k traceUnitInterval u := by
  intro H
  obtain ⟨hmem, hvanish, hnot⟩ := trace_linfty_kernel_strict k hk
  exact hnot (H _ hmem hvanish)

/-! ## 声明汇总（✓ = 已证明，✗ = `sorry`）

**定义与结构**

| 声明 | 内容 | 状态 |
|---|---|---|
| `traceRn` | 环境空间 `EuclideanSpace ℝ (Fin n)` 的缩写 | ✓ |
| `traceHalfSpaceAt` | 坐标半空间 `{x \| 0 < x i}` | ✓ |
| `traceHyperplaneAt` | 坐标超平面 `{x \| x i = 0}` | ✓ |
| `traceIsC1Boundary` | `∂U` 是 `C¹` 的（局部 epigraph，精确到旋转） | ✓ |
| `traceIsC1Domain` | `U` 开、有界、`∂U` 是 `C¹` 的 | ✓ |
| `traceMemCkUpTo` | `u ∈ C^k(Ū)`（在闭包的开邻域上 `C^k`） | ✓ |
| `traceSurfaceMeasure` | `σ = ℋ^{n-1}⌊∂U` | ✓ |
| `traceHyperplaneMeasure` | `ℋ^{n-1}⌊{x i = 0}` | ✓ |
| `traceTupleENorm` | 迹元组的乘积（半）范数 | ✓ |
| `traceVanishesOnBoundary` | 迹元组 `σ`-a.e. 为零 | ✓ |
| `traceHyp` | 迹定理的假设组（`1≤k`, `1≤p`, 有界开, `C¹` 边界） | ✓ |
| `traceOperatorData` | 迹算子 + 公理 (1)(2)(3) 的结构（由 `traceOperatorCore` 与核刻画拼成） | ✓ |
| `traceOperatorCore` | 迹算子的 (1)(2)：线性、有界、`C^k(Ū)` 上取经典边值 | ✓ |
| `traceOperatorCore_kernel_forward` | 核刻画的 `⇒` 方向：`W^{k,p}_0(U) ⊆ ker T_k`（零 `sorry`） | ✓ |
| `trace_eLpNorm_le_tupleENorm`、`trace_iterDeriv_testFunction_ae_eq_zero`、`trace_tendsto_sum_zero`、`trace_tendsto_const_mul_zero`、`trace_eq_zero_of_forall_le_tendsto_zero`、`trace_wkpENorm_tendsto_zero` | 核刻画正向证明的六条辅助引理（分量估计 / 试验函数迹为零 / `wkpENorm → 0` / 极限引理） | ✓ |
| `traceOperatorDataOfCore` | 由 `traceOperatorCore` + 核刻画拼出 `traceOperatorData` | ✓ |
| `traceOperatorCoreOf` | 由核心公理取出的迹算子核心数据（`traceOperator` 的唯一依赖） | ✓ |
| `traceOperatorDataOf` | 由主定理取出的数据 | ✓ |
| `traceOperator` | 迹算子 `T_k` | ✓ |
| `traceUnitInterval` | `(0,1) ⊂ ℝ¹` | ✓ |
| `tracePowerBump` | `x ↦ x^k(1-x)^k` | ✓ |
| `bumpPoly` | `tracePowerBump k` 的一元版本 `P(t) = t^k(1-t)^k` | ✓ |
| `isFiniteMeasure_traceUnitInterval` | `(0,1)` 上 Lebesgue 测度有限（instance） | ✓ |

**定理与引理**

| 声明 | 对应 LaTeX | 状态 |
|---|---|---|
| `traceIsC1Domain.isOpen/.isBounded/.isC1Boundary` | 定义展开 | ✓ |
| `traceMemCkUpTo.mono` | `C^k(Ū) ⊆ C^{k'}(Ū)` | ✓ |
| `traceMemCkUpTo_of_contDiff` | `C^k(ℝⁿ) ⊆ C^k(Ū)` | ✓ |
| `traceTupleENorm_zero` | 零元组的范数为零 | ✓ |
| `traceVanishesOnBoundary_zero` | 零元组零迹 | ✓ |
| `traceTupleENorm_eq_zero_of_vanishes` | 零迹 ⟹ 范数为零 | ✓ |
| `traceHyp.isC1Domain` | 假设组展开 | ✓ |
| `traceOperatorData_nonempty` | `theorem:ch05-零迹函数` 的 (1)(2)(3)（**由两条公理拼出**） | ✓ |
| `traceOperatorCore_nonempty` | (1)(2)：线性 + 迹估计 + `C^k` 上经典边值 | ✓（`k = 1`、`p ≠ ⊤`） |
| `traceOperatorCore_kernel` | (3)：`W^{k,p}_0(U) = ker T_k`（`p < ∞`） | ✗（`TODO(statement fixed)`） |
| `traceOperator_congr_ae` | `T_k` 只依赖 `a.e.` 类 | ✓ |
| `traceOperator_congr_ae_apply` | 同上，逐分量 | ✓ |
| `traceOperator_add` | 线性性（加法） | ✓ |
| `traceOperator_smul` | 线性性（数乘） | ✓ |
| `traceOperator_zero` | `T_k 0 = 0` | ✓ |
| `traceBounded` | (2)，`eq:ch05-一般零迹-迹估计` | ✓ |
| `trace_eq_of_contDiff` | (1)，`eq:ch05-证明-Ck一致` | ✓ |
| `memWkp0On_iff_zeroTrace` | (3)，`eq:ch05-一般零迹-核` | ✓ |
| `traceOperator_eq_zero_of_memWkp0On` | `eq:ch05-证明-包含1`（Step 6） | ✓ |
| `trace_memWkp0On_of_zeroTrace` | `eq:ch05-证明-包含2`（Step 7） | ✓ |
| `traceHalfSpaceEstimate` | `eq:ch05-证明-半空间估计`（Step 1） | ✓（由 `BoundaryTools.bnd_trace_inequality_halfSpace` 桥接） |
| `trace_linfty_kernel_strict` | `remark:ch05-pinfty零迹反例` | ✓（本轮闭合） |
| `trace_linfty_kernel_not_subset` | `remark:ch05-pinfty零迹反例` 的推论 | ✓ |
| `iterDeriv_eq_zero_of_eq_zero_on_open` | 开集上的零函数各阶迭代导数为零 | ✓ |
| `contDiff_bumpPoly` / `tracePowerBump_eq` | `P` 光滑、`tracePowerBump k = P ∘ (x ↦ x₀)` | ✓ |
| `iteratedDeriv_one_sub_pow` | `t ↦ (1-t)^k` 在 `1` 处的低于 `k` 阶导数为零 | ✓ |
| `iteratedDeriv_bumpPoly_zero_of_lt` / `_one_of_lt` | `P` 的低阶导数在 `0` / `1` 处为零 | ✓ |
| `iteratedDeriv_bumpPoly_zero` | `P^(k)(0) = k!` | ✓ |
| `fderiv_comp_coord_apply` | `fderiv (h ∘ (·₀)) x e_i = deriv h (x₀)` | ✓ |
| `iterDeriv_comp_coord` | **方向迭代导数 = 一元迭代导数**（桥接） | ✓ |
| `isOpen_traceUnitInterval` / `zero_notMem_traceUnitInterval` | `(0,1)` 开、`0 ∉ (0,1)` | ✓ |
| `norm_traceRn_one` | `ℝ¹` 上 `‖x‖ = |x₀|` | ✓ |
| `isBounded_traceUnitInterval` | `(0,1)` 有界 | ✓ |
| `frontier_traceUnitInterval_subset` | `∂(0,1) ⊆ {0, 1}` | ✓ |

合计 1 个 `sorry`（`traceOperatorCore_kernel`，带 `TODO(statement fixed)`），其余全部已证明。

**本轮新增（`section TraceBoundaryBridge`，2026-11-28）**

| 声明 | 内容 | 状态 |
|---|---|---|
| `traceSwapCoord` | 交换坐标 `i` 与 `lastCoord` 的线性等距同构 `P` | ✓ |
| `traceSwapCoord_apply` / `_lastCoord` / `_at_i` / `_symm` / `_self` | `P` 的坐标公式、`P` 是自逆对合 | ✓ |
| `traceSwapCoord_single` / `_single_lastCoord` | `P (eᵢ) = e_last`、`P (e_last) = eᵢ` | ✓ |
| `traceNormalVec` | 法向单位向量 `e_last` | ✓ |
| `traceShearT` / `traceShearS` | 法向剪切 `w ↦ w - g w • e_last` 及其逆 `z ↦ z + g z • e_last` | ✓ |
| `traceShearS_traceShearT` / `traceShearT_traceShearS` | 两者互逆（需 `g` 沿法向不变） | ✓ |
| `traceShearT_injective` / `traceShearT_image` | 剪切单射，且 `{g < ·_last} ↦ {0 < ·_last}` | ✓ |
| `contDiff_traceShearT` / `contDiff_traceShearS` | 剪切是 `C¹` | ✓ |
| `traceGraphFun` / `traceGraphFun_inv` / `traceGraphFun_image` | 图形函数 `w ↦ f (P w)`；沿法向不变；`P '' {f < ·ᵢ} = {g < ·_last}` | ✓ |
| `traceFlattenMap` / `traceFlattenMapInv` | 拉平映射 `T ∘ P ∘ e` 与其逆 `e⁻¹ ∘ P ∘ S` | ✓ |
| `traceFlattenMap_image` | `(T ∘ P ∘ e) '' s = T '' (P '' (e '' s))` | ✓ |
| `traceFlattenMapInv_traceFlattenMap` / `traceFlattenMap_traceFlattenMapInv` | 两者互逆 | ✓ |
| `contDiff_traceFlattenMap` / `contDiff_traceFlattenMapInv` | 拉平映射与其逆都是 `C¹` | ✓ |
| `traceIsC1Boundary.to_isC1Boundary` | **`traceIsC1Boundary U → IsC1Boundary U`**（两种 `C¹` 边界编码的桥） | ✓ |
| `cbApprox_of_traceIsC1Boundary_one` | **`C^∞(Ω̄)` 在 `W^{1,p}(Ω)` 中稠密**（`1 ≤ p < ∞`，无条件） | ✓ |
| `traceHyp.to_isC1Boundary` | 假设组给出 `Extension.IsCkBoundary U 1` | ✓ |

另在 `CbarDensity.lean`：`cbApprox_of_isC1Boundary_one`——**一般有界 `C¹` 区域上 `k = 1`、
`1 ≤ p < ∞` 的「直到边界光滑」逼近，无条件**（`extension_exists` 消去了 `hext` 假设）。


**`p = ∞` 反例（`trace_linfty_kernel_strict`）的证明结构**：见该定理的文档
（(a) 端点处导数的显式计算；(b) `σ = ℋ⁰ ↾ ∂U` 只落在 `{0,1}` 上，故迹为零；
(c) 用 `C_c^∞` 逼近序列的紧支撑性 + `L^∞` 半范数控制逐点值导出矛盾）。

**Step 1 的证明路线**（`traceHalfSpaceEstimate`）：本文件的 `Fin n` 约定与
`BoundaryTools.lean` 的 `Fin (n+1)` 约定通过把 `n` 写成 `m + 1` 对接（`i : Fin n` 给出 `n > 0`）。
在此对应下：
* `BoundaryTools.bnd_trace_inequality_halfSpace` 给出半空间版本的超平面迹不等式；
* `bndSurfMeasure_eq_smul_hausdorffMeasure` 把 `bndSurfMeasure` 与
  `traceHyperplaneMeasure` 的差别归结为常数 `a = addHaarScalarFactor volume μH[m] ≠ 0`；
* `wkpENorm` 与"半空间上的 `L^p` 范数 + 各方向导数 `L^p` 范数"通过弱导数代表的
  `a.e.` 唯一性 `HasWeakDerivMulti.ae_eq` 比较（`Classical.choose` 的取法无关）；
* `p = ⊤` 情形单独用 `bnd_enorm_le_eLpNorm_top_of_isOpen` 与一元 FTC 处理。
-/

section TraceBoundaryBridge

variable [NeZero n]

/-! ### 坐标置换（把 `traceIsC1Boundary` 的任意法向坐标 `i` 换成 `lastCoord`） -/

/-- 交换坐标 `i` 与 `lastCoord` 的线性等距同构。 -/
noncomputable def traceSwapCoord (i : Fin n) : traceRn n ≃ₗᵢ[ℝ] traceRn n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i (lastCoord (n := n)))

theorem traceSwapCoord_apply (i : Fin n) (z : traceRn n) (j : Fin n) :
    traceSwapCoord i z j = z (Equiv.swap i (lastCoord (n := n)) j) := by
  have h1 : (traceSwapCoord i z).ofLp
      = (Equiv.piCongrLeft' (fun _ : Fin n => ℝ) (Equiv.swap i (lastCoord (n := n))))
        z.ofLp :=
    LinearIsometryEquiv.piLpCongrLeft_apply _ z
  have h2 := congrFun h1 j
  rw [Equiv.piCongrLeft'_apply] at h2
  rw [Equiv.symm_swap] at h2
  simpa using h2

theorem traceSwapCoord_lastCoord (i : Fin n) (z : traceRn n) :
    traceSwapCoord i z (lastCoord (n := n)) = z i := by
  rw [traceSwapCoord_apply, Equiv.swap_apply_right]

theorem traceSwapCoord_at_i (i : Fin n) (z : traceRn n) :
    traceSwapCoord i z i = z (lastCoord (n := n)) := by
  rw [traceSwapCoord_apply, Equiv.swap_apply_left]

theorem traceSwapCoord_symm (i : Fin n) :
    (traceSwapCoord i).symm = traceSwapCoord i := by
  rw [traceSwapCoord, LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_swap]

theorem traceSwapCoord_self (i : Fin n) (z : traceRn n) :
    traceSwapCoord i (traceSwapCoord i z) = z := by
  have h2 : (traceSwapCoord i).symm (traceSwapCoord i z) = z :=
    (traceSwapCoord i).symm_apply_apply z
  rw [traceSwapCoord_symm i] at h2
  exact h2

theorem traceSwapCoord_single (i : Fin n) :
    traceSwapCoord i (EuclideanSpace.single i 1)
      = EuclideanSpace.single (lastCoord (n := n)) 1 := by
  refine PiLp.ext (fun j => ?_)
  rw [traceSwapCoord_apply, PiLp.single_apply, PiLp.single_apply]
  by_cases hj : j = lastCoord (n := n)
  · subst hj
    rw [Equiv.swap_apply_right]
    simp
  · by_cases hji : j = i
    · subst hji
      rw [Equiv.swap_apply_left]
      simp [hj, Ne.symm hj]
    · rw [Equiv.swap_apply_of_ne_of_ne hji hj]
      simp [hji, hj]

theorem traceSwapCoord_single_lastCoord (i : Fin n) :
    traceSwapCoord i (EuclideanSpace.single (lastCoord (n := n)) 1)
      = EuclideanSpace.single i 1 := by
  have h := traceSwapCoord_self i (EuclideanSpace.single i 1)
  rw [traceSwapCoord_single] at h
  exact h

/-! ### 法向剪切 `w ↦ w - g w • e_last` -/

/-- 法向单位向量 `e_{lastCoord}`。 -/
noncomputable def traceNormalVec : traceRn n :=
  EuclideanSpace.single (lastCoord (n := n)) 1

theorem traceNormalVec_def : traceNormalVec (n := n)
    = EuclideanSpace.single (lastCoord (n := n)) 1 := rfl

theorem traceNormalVec_apply (j : Fin n) :
    traceNormalVec j = if j = lastCoord (n := n) then 1 else 0 := by
  simp [traceNormalVec, PiLp.single_apply]

theorem traceNormalVec_lastCoord : traceNormalVec (lastCoord (n := n)) = 1 := by
  simp [traceNormalVec_apply]

/-- 沿法向的剪切 `w ↦ w - g w • e_last`。 -/
noncomputable def traceShearT (g : traceRn n → ℝ) : traceRn n → traceRn n :=
  fun w => w - g w • traceNormalVec

/-- `traceShearT` 的逆 `z ↦ z + g z • e_last`。 -/
noncomputable def traceShearS (g : traceRn n → ℝ) : traceRn n → traceRn n :=
  fun z => z + g z • traceNormalVec

@[simp] theorem traceShearT_apply (g : traceRn n → ℝ) (w : traceRn n) :
    traceShearT g w = w - g w • traceNormalVec := rfl

@[simp] theorem traceShearS_apply (g : traceRn n → ℝ) (z : traceRn n) :
    traceShearS g z = z + g z • traceNormalVec := rfl

theorem traceShearS_traceShearT {g : traceRn n → ℝ}
    (hg : ∀ (w : traceRn n) (t : ℝ), g (w + t • traceNormalVec) = g w) (w : traceRn n) :
    traceShearS g (traceShearT g w) = w := by
  have h1 : g (traceShearT g w) = g w := by
    have h := hg w (-(g w))
    rw [traceShearT_apply, sub_eq_add_neg, ← neg_smul]
    exact h
  calc traceShearS g (traceShearT g w)
      = traceShearT g w + g (traceShearT g w) • traceNormalVec := rfl
    _ = (w - g w • traceNormalVec) + g w • traceNormalVec := by rw [h1, traceShearT_apply]
    _ = w := by abel

theorem traceShearT_traceShearS {g : traceRn n → ℝ}
    (hg : ∀ (w : traceRn n) (t : ℝ), g (w + t • traceNormalVec) = g w) (z : traceRn n) :
    traceShearT g (traceShearS g z) = z := by
  have h1 : g (traceShearS g z) = g z := by
    have h := hg z (g z)
    rw [traceShearS_apply]
    exact h
  calc traceShearT g (traceShearS g z)
      = traceShearS g z - g (traceShearS g z) • traceNormalVec := rfl
    _ = (z + g z • traceNormalVec) - g z • traceNormalVec := by rw [h1, traceShearS_apply]
    _ = z := by abel

theorem traceShearT_injective {g : traceRn n → ℝ}
    (hg : ∀ (w : traceRn n) (t : ℝ), g (w + t • traceNormalVec) = g w) :
    Function.Injective (traceShearT g) := by
  intro a b hab
  have h1 : traceShearS g (traceShearT g a) = traceShearS g (traceShearT g b) := by rw [hab]
  rwa [traceShearS_traceShearT hg, traceShearS_traceShearT hg] at h1

theorem traceShearT_lastCoord (g : traceRn n → ℝ) (w : traceRn n) :
    traceShearT g w (lastCoord (n := n)) = w (lastCoord (n := n)) - g w := by
  simp [traceShearT_apply, traceNormalVec_lastCoord]

theorem traceShearS_lastCoord (g : traceRn n → ℝ) (z : traceRn n) :
    traceShearS g z (lastCoord (n := n)) = z (lastCoord (n := n)) + g z := by
  simp [traceShearS_apply, traceNormalVec_lastCoord]

/-- 剪切把上造形 `{w | g w < w_last}` 送到半空间 `{0 < z_last}`。 -/
theorem traceShearT_image {g : traceRn n → ℝ}
    (hg : ∀ (w : traceRn n) (t : ℝ), g (w + t • traceNormalVec) = g w) :
    traceShearT g '' {w : traceRn n | g w < w (lastCoord (n := n))}
      = {z : traceRn n | 0 < z (lastCoord (n := n))} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp only [Set.mem_ofPred_eq] at hw
    show 0 < traceShearT g w (lastCoord (n := n))
    rw [traceShearT_lastCoord]
    linarith
  · intro hz
    refine ⟨traceShearS g z, ?_, traceShearT_traceShearS hg z⟩
    simp only [Set.mem_ofPred_eq] at hz
    show g (traceShearS g z) < traceShearS g z (lastCoord (n := n))
    have h1 : g (traceShearS g z) = g z := by
      have h := hg z (g z)
      rw [traceShearS_apply]
      exact h
    rw [h1, traceShearS_lastCoord]
    linarith

theorem contDiff_traceShearT {g : traceRn n → ℝ} (hg : ContDiff ℝ (1 : ℕ∞) g) :
    ContDiff ℝ (1 : ℕ∞) (traceShearT g) := by
  have h1 : ContDiff ℝ (1 : ℕ∞) (fun w : traceRn n => g w • traceNormalVec (n := n)) := by
    have hc : ContDiff ℝ (1 : ℕ∞) (fun _ : traceRn n => traceNormalVec (n := n)) :=
      contDiff_const
    exact hg.smul hc
  have h2 : ContDiff ℝ (1 : ℕ∞) (fun w : traceRn n => w - g w • traceNormalVec) :=
    contDiff_id.sub h1
  exact h2

theorem contDiff_traceShearS {g : traceRn n → ℝ} (hg : ContDiff ℝ (1 : ℕ∞) g) :
    ContDiff ℝ (1 : ℕ∞) (traceShearS g) := by
  have h1 : ContDiff ℝ (1 : ℕ∞) (fun z : traceRn n => g z • traceNormalVec (n := n)) := by
    have hc : ContDiff ℝ (1 : ℕ∞) (fun _ : traceRn n => traceNormalVec (n := n)) :=
      contDiff_const
    exact hg.smul hc
  have h2 : ContDiff ℝ (1 : ℕ∞) (fun z : traceRn n => z + g z • traceNormalVec) :=
    contDiff_id.add h1
  exact h2

/-! ### 图形函数 `w ↦ f (P w)` -/

/-- 拉平坐标下的图形函数 `w ↦ f (P w)`（`P = traceSwapCoord i`）。 -/
noncomputable def traceGraphFun (i : Fin n) (f : traceRn n → ℝ) : traceRn n → ℝ :=
  fun w => f (traceSwapCoord i w)

@[simp] theorem traceGraphFun_apply (i : Fin n) (f : traceRn n → ℝ) (w : traceRn n) :
    traceGraphFun i f w = f (traceSwapCoord i w) := rfl

theorem traceGraphFun_inv {i : Fin n} {f : traceRn n → ℝ}
    (hf : ∀ (y : traceRn n) (t : ℝ), f (y + t • EuclideanSpace.single i 1) = f y) :
    ∀ (w : traceRn n) (t : ℝ), traceGraphFun i f (w + t • traceNormalVec) = traceGraphFun i f w := by
  intro w t
  have h1 : traceSwapCoord i (w + t • traceNormalVec)
      = traceSwapCoord i w + t • EuclideanSpace.single i 1 := by
    rw [traceNormalVec_def, map_add, map_smul, traceSwapCoord_single_lastCoord]
  rw [traceGraphFun_apply, traceGraphFun_apply, h1]
  exact hf _ t

/-- 置换把造形 `{f < ·ᵢ}` 送到 `{G < ·_lastCoord}`。 -/
theorem traceGraphFun_image (i : Fin n) (f : traceRn n → ℝ) :
    traceSwapCoord i '' {y : traceRn n | f y < y i}
      = {w : traceRn n | traceGraphFun i f w < w (lastCoord (n := n))} := by
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [traceGraphFun_apply, traceSwapCoord_self, traceSwapCoord_lastCoord]
    exact hy
  · intro hw
    have hw' : f (traceSwapCoord i w) < w (lastCoord (n := n)) := by
      simpa only [traceGraphFun_apply] using hw
    refine ⟨traceSwapCoord i w, ?_, traceSwapCoord_self i w⟩
    show f (traceSwapCoord i w) < traceSwapCoord i w i
    rwa [traceSwapCoord_at_i]

theorem contDiff_traceGraphFun {i : Fin n} {f : traceRn n → ℝ}
    (hf : ContDiff ℝ (1 : ℕ∞) f) : ContDiff ℝ (1 : ℕ∞) (traceGraphFun i f) := by
  have h : ContDiff ℝ (1 : ℕ∞) (fun w : traceRn n => f (traceSwapCoord i w)) :=
    hf.comp (traceSwapCoord i).contDiff
  exact h

/-! ### 合成拉平映射 `Φ = traceShearT g ∘ P ∘ e` -/

/-- 拉平映射 `Φ = traceShearT g ∘ P ∘ e`（`P = traceSwapCoord i`）。 -/
noncomputable def traceFlattenMap (i : Fin n) (e : traceRn n ≃ₗᵢ[ℝ] traceRn n)
    (g : traceRn n → ℝ) : traceRn n → traceRn n :=
  fun y => traceShearT g (traceSwapCoord i (e y))

/-- `traceFlattenMap` 的逆。 -/
noncomputable def traceFlattenMapInv (i : Fin n) (e : traceRn n ≃ₗᵢ[ℝ] traceRn n)
    (g : traceRn n → ℝ) : traceRn n → traceRn n :=
  fun z => e.symm (traceSwapCoord i (traceShearS g z))

@[simp] theorem traceFlattenMap_apply (i : Fin n) (e : traceRn n ≃ₗᵢ[ℝ] traceRn n)
    (g : traceRn n → ℝ) (y : traceRn n) :
    traceFlattenMap i e g y = traceShearT g (traceSwapCoord i (e y)) := rfl

@[simp] theorem traceFlattenMapInv_apply (i : Fin n) (e : traceRn n ≃ₗᵢ[ℝ] traceRn n)
    (g : traceRn n → ℝ) (z : traceRn n) :
    traceFlattenMapInv i e g z = e.symm (traceSwapCoord i (traceShearS g z)) := rfl

theorem traceFlattenMap_image (i : Fin n) (e : traceRn n ≃ₗᵢ[ℝ] traceRn n)
    (g : traceRn n → ℝ) (s : Set (traceRn n)) :
    traceFlattenMap i e g '' s
      = traceShearT g '' (traceSwapCoord i '' (e '' s)) := by
  ext z
  simp only [Set.mem_image, traceFlattenMap_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨traceSwapCoord i (e y), ⟨e y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨w', ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

theorem traceFlattenMapInv_traceFlattenMap {i : Fin n} {e : traceRn n ≃ₗᵢ[ℝ] traceRn n}
    {g : traceRn n → ℝ}
    (hg : ∀ (w : traceRn n) (t : ℝ), g (w + t • traceNormalVec) = g w) (y : traceRn n) :
    traceFlattenMapInv i e g (traceFlattenMap i e g y) = y := by
  simp only [traceFlattenMapInv_apply, traceFlattenMap_apply, traceShearS_traceShearT hg,
    traceSwapCoord_self, LinearIsometryEquiv.symm_apply_apply]

theorem traceFlattenMap_traceFlattenMapInv {i : Fin n} {e : traceRn n ≃ₗᵢ[ℝ] traceRn n}
    {g : traceRn n → ℝ}
    (hg : ∀ (w : traceRn n) (t : ℝ), g (w + t • traceNormalVec) = g w) (z : traceRn n) :
    traceFlattenMap i e g (traceFlattenMapInv i e g z) = z := by
  simp only [traceFlattenMapInv_apply, traceFlattenMap_apply, traceShearT_traceShearS hg,
    traceSwapCoord_self, LinearIsometryEquiv.apply_symm_apply]

theorem contDiff_traceFlattenMap {i : Fin n} {e : traceRn n ≃ₗᵢ[ℝ] traceRn n}
    {g : traceRn n → ℝ} (hg : ContDiff ℝ (1 : ℕ∞) g)
    (he : ContDiff ℝ (1 : ℕ∞) (e : traceRn n → traceRn n)) :
    ContDiff ℝ (1 : ℕ∞) (traceFlattenMap i e g) := by
  have h1 : ContDiff ℝ (1 : ℕ∞) (fun y : traceRn n => traceSwapCoord i (e y)) :=
    ((traceSwapCoord i).contDiff).comp he
  have h2 : ContDiff ℝ (1 : ℕ∞)
      (fun y : traceRn n => traceShearT g (traceSwapCoord i (e y))) :=
    (contDiff_traceShearT hg).comp h1
  exact h2

theorem contDiff_traceFlattenMapInv {i : Fin n} {e : traceRn n ≃ₗᵢ[ℝ] traceRn n}
    {g : traceRn n → ℝ} (hg : ContDiff ℝ (1 : ℕ∞) g) :
    ContDiff ℝ (1 : ℕ∞) (traceFlattenMapInv i e g) := by
  have h1 : ContDiff ℝ (1 : ℕ∞) (fun z : traceRn n => traceSwapCoord i (traceShearS g z)) :=
    ((traceSwapCoord i).contDiff).comp (contDiff_traceShearS hg)
  have h2 : ContDiff ℝ (1 : ℕ∞)
      (fun z : traceRn n => e.symm (traceSwapCoord i (traceShearS g z))) :=
    (e.symm.contDiff).comp h1
  exact h2

set_option maxHeartbeats 1600000 in
/-- **`traceIsC1Boundary` 蕴含 `IsC1Boundary`**。

两个定义在字面上不同：`traceIsC1Boundary` 允许每个边界点的法向坐标 `i : Fin n` 是任意的、
并把「拉平」写成绕某点 `x` 的造形 `{f y < y i}`（`f` 沿 `eᵢ` 平移不变）；而
`IsC1Boundary`（`Extension.IsCkBoundary U 1`）固定用法向坐标 `lastCoord`，并要求拉平映射是
`OpenPartialHomeomorph`（两侧都是 `C¹`）。

证明：设给定 `i, e, r, f`。取坐标置换 `P = traceSwapCoord i`（交换 `i` 与 `lastCoord` 的
线性等距同构），令 `g = traceGraphFun i f = f ∘ P`，则 `P` 把造形 `{f y < y i}` 送到
`{g w < w_lastCoord}`（`traceGraphFun_image`），把球 `ball (e x) r` 送到
`ball (P (e x)) r`（线性等距同构保持球）。再取法向剪切
`T w = w - g w • e_last`（`traceShearT`，其逆为 `S z = z + g z • e_last`），它把上造形
`{g w < w_lastCoord}` 送到半空间 `{0 < z_lastCoord}`（`traceShearT_image`）。合成
`Ψ = T ∘ P ∘ e`（`traceFlattenMap`）就是所需的拉平映射，其逆为
`e⁻¹ ∘ P ∘ S`（`traceFlattenMapInv`）；`Ψ` 与 `Ψ⁻¹` 都整体 `C¹`，故 `Ψ` 在
`source = ball x r` 上、`Ψ.symm` 在 `target = Ψ '' ball x r` 上都是 `C¹`，
且在 `ball x r` 上 `Ψ '' (U ∩ ball x r) = {0 < z_lastCoord} ∩ Ψ '' ball x r`。 -/
theorem traceIsC1Boundary.to_isC1Boundary {U : Set (traceRn n)}
    (h : traceIsC1Boundary U) : IsC1Boundary U := by
  intro x hx
  obtain ⟨i, e, r, f, hr, hf, hfinv, hUeq, hFeq⟩ := h x hx
  -- 记法
  set G : traceRn n → ℝ := traceGraphFun i f with hG
  set Φ : traceRn n → traceRn n := traceFlattenMap i e G with hΦ
  set Φinv : traceRn n → traceRn n := traceFlattenMapInv i e G with hΦinv
  -- `G` 沿法向不变
  have hGinv : ∀ (w : traceRn n) (t : ℝ), G (w + t • traceNormalVec) = G w := by
    intro w t
    rw [hG]
    exact traceGraphFun_inv hfinv w t
  -- 剪切 `T` 单射
  have hTinj : Function.Injective (traceShearT G) := traceShearT_injective hGinv
  -- 互逆
  have hΦleft : ∀ y, Φinv (Φ y) = y := by
    intro y
    rw [hΦ, hΦinv]
    exact traceFlattenMapInv_traceFlattenMap hGinv y
  have hΦright : ∀ z, Φ (Φinv z) = z := by
    intro z
    rw [hΦ, hΦinv]
    exact traceFlattenMap_traceFlattenMapInv hGinv z
  -- `C¹`
  have hGcd : ContDiff ℝ (1 : ℕ∞) G := by
    rw [hG]
    exact contDiff_traceGraphFun hf
  have hΦcd : ContDiff ℝ (1 : ℕ∞) Φ := by
    rw [hΦ]
    exact contDiff_traceFlattenMap hGcd e.contDiff
  have hΦinvcd : ContDiff ℝ (1 : ℕ∞) Φinv := by
    rw [hΦinv]
    exact contDiff_traceFlattenMapInv hGcd
  -- Φ 是开映射（用其全局逆 Φinv 是连续双射来证）
  have hopen_image : ∀ s : Set (traceRn n), IsOpen s → IsOpen (Φ '' s) := by
    intro s hs
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨y, hy, rfl⟩
    have hmem : Φinv (Φ y) ∈ s := by rw [hΦleft y]; exact hy
    have hopen : IsOpen (Φinv ⁻¹' s) := hΦinvcd.continuous.isOpen_preimage s hs
    refine Filter.mem_of_superset (hopen.mem_nhds hmem) ?_
    intro w hw
    rw [← hΦright w]
    exact ⟨Φinv w, hw, rfl⟩
  -- 拉平用开部分同胚
  let Ψ : OpenPartialHomeomorph (traceRn n) (traceRn n) :=
    { toFun := Φ
      invFun := Φinv
      source := Metric.ball x r
      target := Φ '' Metric.ball x r
      map_source' := fun y hy => ⟨y, hy, rfl⟩
      map_target' := fun z hz => by
        obtain ⟨y, hy, rfl⟩ := hz
        rw [hΦleft]
        exact hy
      left_inv' := fun y _ => hΦleft y
      right_inv' := fun z _ => hΦright z
      open_source := Metric.isOpen_ball
      open_target := hopen_image _ Metric.isOpen_ball
      continuousOn_toFun := hΦcd.continuous.continuousOn
      continuousOn_invFun := hΦinvcd.continuous.continuousOn }
  -- 像的计算
  have himg_Φ : ∀ s : Set (traceRn n), Φ '' s
      = traceShearT G '' (traceSwapCoord i '' (e '' s)) := by
    intro s
    rw [hΦ]
    exact traceFlattenMap_image i e G s
  have himg_e : e '' Metric.ball x r = Metric.ball (e x) r := e.image_ball x r
  have himg_P : traceSwapCoord i '' Metric.ball (e x) r
      = Metric.ball (traceSwapCoord i (e x)) r := (traceSwapCoord i).image_ball (e x) r
  have himg_ball : Φ '' Metric.ball x r
      = traceShearT G '' Metric.ball (traceSwapCoord i (e x)) r := by
    rw [himg_Φ, himg_e, himg_P]
  have hsetT : traceShearT G '' {w : traceRn n | G w < w (lastCoord (n := n))}
      = {z : traceRn n | 0 < z (lastCoord (n := n))} := traceShearT_image hGinv
  have hsetP : traceSwapCoord i '' {y : traceRn n | f y < y i}
      = {w : traceRn n | G w < w (lastCoord (n := n))} := by
    rw [hG]
    exact traceGraphFun_image i f
  have hmain : Φ '' (U ∩ Metric.ball x r)
      = Φ '' Metric.ball x r ∩ {z : traceRn n | 0 < z (lastCoord (n := n))} := by
    rw [himg_Φ]
    calc traceShearT G '' (traceSwapCoord i '' (e '' (U ∩ Metric.ball x r)))
        = traceShearT G '' (traceSwapCoord i ''
            ({y : traceRn n | f y < y i} ∩ Metric.ball (e x) r)) := by rw [hUeq]
      _ = traceShearT G '' (traceSwapCoord i '' {y : traceRn n | f y < y i}
            ∩ traceSwapCoord i '' Metric.ball (e x) r) := by
            rw [Set.image_inter (traceSwapCoord i).injective]
      _ = traceShearT G '' ({w : traceRn n | G w < w (lastCoord (n := n))}
            ∩ Metric.ball (traceSwapCoord i (e x)) r) := by rw [hsetP, himg_P]
      _ = traceShearT G '' {w : traceRn n | G w < w (lastCoord (n := n))}
            ∩ traceShearT G '' Metric.ball (traceSwapCoord i (e x)) r := by
            rw [Set.image_inter hTinj]
      _ = {z : traceRn n | 0 < z (lastCoord (n := n))}
            ∩ traceShearT G '' Metric.ball (traceSwapCoord i (e x)) r := by rw [hsetT]
      _ = Φ '' Metric.ball x r ∩ {z : traceRn n | 0 < z (lastCoord (n := n))} := by
            rw [himg_ball, Set.inter_comm]
  refine ⟨Metric.ball x r, Metric.isOpen_ball, ?_, Ψ, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_self]
    exact hr
  · intro y hy
    exact hy
  · exact hΦcd.contDiffOn
  · exact hΦinvcd.contDiffOn
  · show Φ '' (U ∩ Metric.ball x r)
      = Φ '' Metric.ball x r ∩ {y : traceRn n | 0 < y (lastCoord (n := n))}
    exact hmain

/-- **`traceIsC1Boundary` 区域上「直到边界光滑」的稠密性**（`k = 1`、`1 ≤ p < ∞`，无条件）。

`CbarDensity.cbApprox_of_isC1Boundary_one` 讲的是 `IsC1Boundary`（`Extension.IsCkBoundary U 1`，
用拉平微分同胚编码）的区域；本定理把它搬到迹理论使用的 `traceIsC1Boundary`（造形 + 旋转编码）
上，桥是 `traceIsC1Boundary.to_isC1Boundary`。

即 Evans §5.3.3 定理 3 的 `k = 1` 情形：`C^∞(Ω̄)` 在 `W^{1,p}(Ω)` 中稠密
（逐多指标的弱导数在 `L^p(Ω)` 中收敛）。这是下一步构造迹算子的唯一缺失前置输入。 -/
theorem cbApprox_of_traceIsC1Boundary_one {U : Set (traceRn n)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hC1 : traceIsC1Boundary U) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u) :
    ∃ uₘ : ℕ → traceRn n → ℝ,
      (∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (uₘ m)) ∧
      (∀ m, MemWkpOn p 1 U (uₘ m)) ∧
      ∀ α : MultiIndex n, α.length ≤ 1 → ∃ g, HasWeakDerivMulti u α g ∧
        Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (uₘ m) α x - g x) p
          (volume.restrict U)) Filter.atTop (nhds 0) :=
  cbApprox_of_isC1Boundary_one hUo hUb (traceIsC1Boundary.to_isC1Boundary hC1) hp1 hp hu

/-- 迹定理假设组给出的 `C¹` 边界可以换成 `Extension.IsCkBoundary U 1`
（`ExtensionExists.extension_exists` 所需的编码）。 -/
theorem traceHyp.to_isC1Boundary {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) : IsC1Boundary U :=
  traceIsC1Boundary.to_isC1Boundary h.isC1Boundary

end TraceBoundaryBridge


open MeasureTheory Measure
open scoped Topology ENNReal NNReal Pointwise


variable {m : ℕ}

/-! ## 1. Hausdorff 测度与 Lebesgue 测度（同维数）的换算 -/

/-- `ℋ^m` 与 `m` 维 Lebesgue 测度在 `ℝ^m` 上的比值（`AddHaar` 标量因子）。 -/
noncomputable def traceHausdorffFactor (m : ℕ) : ℝ≥0∞ :=
  (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin m)))
    (Measure.hausdorffMeasure (m : ℝ) : Measure (EuclideanSpace ℝ (Fin m))) : ℝ≥0∞)

theorem traceHausdorffFactor_ne_top (m : ℕ) : traceHausdorffFactor m ≠ ⊤ :=
  ENNReal.coe_ne_top

theorem traceHausdorffFactor_ne_zero (m : ℕ) : traceHausdorffFactor m ≠ 0 := by
  rw [traceHausdorffFactor, Ne, ENNReal.coe_eq_zero]
  exact Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero m

/-- 在参数空间 `ℝ^m` 上，`ℋ^m = c⁻¹ · ℒ^m`。 -/
theorem trace_hausdorffMeasure_eq_factor_inv_mul (m : ℕ) (s : Set (traceRn m)) :
    Measure.hausdorffMeasure (m : ℝ) s = (traceHausdorffFactor m)⁻¹ * volume s := by
  have hdef : (Measure.euclideanHausdorffMeasure m : Measure (traceRn m))
      = (traceHausdorffFactor m) •
        (Measure.hausdorffMeasure (m : ℝ) : Measure (traceRn m)) :=
    Measure.euclideanHausdorffMeasure_def m
  have hvol : (Measure.euclideanHausdorffMeasure m : Measure (traceRn m)) = volume :=
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume m
  have h1 : (traceHausdorffFactor m) •
      (Measure.hausdorffMeasure (m : ℝ) : Measure (traceRn m)) = volume := by
    rw [← hdef, hvol]
  have h2 : traceHausdorffFactor m * Measure.hausdorffMeasure (m : ℝ) s = volume s := by
    have h3 := congrArg (fun μ : Measure (traceRn m) => μ s) h1
    simpa [smul_apply, smul_eq_mul] using h3
  calc Measure.hausdorffMeasure (m : ℝ) s
      = (traceHausdorffFactor m)⁻¹ *
          (traceHausdorffFactor m * Measure.hausdorffMeasure (m : ℝ) s) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (traceHausdorffFactor_ne_zero m)
          (traceHausdorffFactor_ne_top m), one_mul]
    _ = (traceHausdorffFactor m)⁻¹ * volume s := by rw [h2]

/-! ## 2. 图形参数化 -/

/-- 图形参数化 `y ↦ (y, f y)`：`m` 维参数空间到 `m+1` 维空间，法向坐标为 `i`。 -/
noncomputable def traceGraphParam (i : Fin (m + 1)) (f : traceRn (m + 1) → ℝ)
    (y : traceRn m) : traceRn (m + 1) :=
  bndPoint (n := m) i (f (bndPoint (n := m) i 0 y.ofLp)) y.ofLp

theorem traceGraphParam_apply (i : Fin (m + 1)) (f : traceRn (m + 1) → ℝ) (y : traceRn m) :
    traceGraphParam i f y = bndPoint (n := m) i (f (bndPoint (n := m) i 0 y.ofLp)) y.ofLp :=
  rfl

/-- 坐标卡的第 `i` 个坐标与其余坐标的关系：`x = bndPoint i (x i) (x 去掉第 i 坐标)`。 -/
theorem bndPoint_self_removeNth (i : Fin (m + 1)) (x : traceRn (m + 1)) :
    bndPoint (n := m) i (x i) (i.removeNth x.ofLp) = x := by
  rw [bndPoint, Fin.insertNth_self_removeNth]

/-- `bndPoint` 与法向偏移的关系。 -/
theorem bndPoint_zero_eq_add (i : Fin (m + 1)) (x : traceRn (m + 1)) :
    bndPoint (n := m) i 0 (i.removeNth x.ofLp) = x + (-(x i)) • bndAxisDir i := by
  have h := bndPoint_eq_add (n := m) i (x i) 0 (i.removeNth x.ofLp)
  rw [bndPoint_self_removeNth] at h
  rw [h]
  norm_num

/-- 若 `f` 沿法向不变，则图形参数化的像恰是图像。 -/
theorem traceGraphParam_range {i : Fin (m + 1)} {f : traceRn (m + 1) → ℝ}
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • bndAxisDir i) = f y) :
    Set.range (traceGraphParam (m := m) i f) = {x : traceRn (m + 1) | x i = f x} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    show traceGraphParam (m := m) i f y i = f (traceGraphParam (m := m) i f y)
    rw [traceGraphParam_apply, bndPoint_apply_same]
    conv_rhs => rw [bndPoint_eq_base_add]
    rw [hfinv]
  · intro hx
    rw [Set.mem_range]
    refine ⟨WithLp.toLp 2 (i.removeNth x.ofLp), ?_⟩
    rw [traceGraphParam_apply]
    simp only [WithLp.ofLp_toLp]
    rw [bndPoint_zero_eq_add, hfinv, ← hx, bndPoint_self_removeNth]

/-- 图形参数化是单射。 -/
theorem traceGraphParam_injective (i : Fin (m + 1)) (f : traceRn (m + 1) → ℝ) :
    Function.Injective (traceGraphParam (m := m) i f) := by
  intro a b hab
  have h := congrArg (fun z : traceRn (m + 1) => i.removeNth z.ofLp) hab
  simp only [traceGraphParam_apply, bndPoint, WithLp.ofLp_toLp, Fin.removeNth_insertNth] at h
  have h' : (WithLp.toLp 2 a.ofLp : traceRn m) = WithLp.toLp 2 b.ofLp := by rw [h]
  exact h'

/-! ## 3. 图形参数化的 Lipschitz 界 -/

set_option maxHeartbeats 1000000 in
/-- `C¹` 函数在闭球上是 Lipschitz 的。 -/
theorem trace_exists_lipschitzOnWith_closedBall {f : traceRn (m + 1) → ℝ}
    (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (Metric.closedBall (0 : traceRn (m + 1)) R) := by
  have hcont : Continuous (fun x : traceRn (m + 1) => ‖fderiv ℝ f x‖) :=
    continuous_norm.comp (hf.continuous_fderiv (by simp))
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      ∀ x ∈ Metric.closedBall (0 : traceRn (m + 1)) R, ‖fderiv ℝ f x‖ ≤ C := by
    have h := (isCompact_closedBall (0 : traceRn (m + 1)) R).exists_bound_of_continuousOn
      (f := fun x : traceRn (m + 1) => ‖fderiv ℝ f x‖) hcont.continuousOn
    obtain ⟨C, hC⟩ := h
    exact ⟨C, fun x hx => by simpa only [norm_norm] using hC x hx⟩
  refine ⟨Real.toNNReal C, ?_⟩
  refine (convex_closedBall (0 : traceRn (m + 1)) R).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ => (hf.differentiable (by simp)) x) (fun x hx => ?_)
  have h1 : ‖fderiv ℝ f x‖ ≤ C := hC x hx
  rw [← NNReal.coe_le_coe]
  show ‖fderiv ℝ f x‖ ≤ (Real.toNNReal C : ℝ)
  rw [Real.coe_toNNReal']
  exact le_max_of_le_left h1

theorem trace_norm_removeNth_le (i : Fin (m + 1)) (z : traceRn (m + 1)) :
    ‖(WithLp.toLp 2 (i.removeNth z.ofLp) : traceRn m)‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ∑ j : Fin m, ‖(WithLp.toLp 2 (i.removeNth z.ofLp) : traceRn m).ofLp j‖ ^ 2
      = ∑ j : Fin m, ‖z.ofLp (i.succAbove j)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  rw [h1, Fin.sum_univ_succAbove (fun k => ‖z.ofLp k‖ ^ 2) i]
  have h2 : (0 : ℝ) ≤ ‖z.ofLp i‖ ^ 2 := sq_nonneg _
  linarith

/-- 图形参数化的 Lipschitz 界：`Lip ≤ 1 + Lip f`。 -/
theorem traceGraphParam_lipschitzOnWith {i : Fin (m + 1)} {f : traceRn (m + 1) → ℝ}
    {L : ℝ≥0} {R : ℝ}
    (hL : LipschitzOnWith L f (Metric.closedBall (0 : traceRn (m + 1)) R)) :
    LipschitzOnWith (1 + L) (traceGraphParam (m := m) i f)
      (Metric.closedBall (0 : traceRn m) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  have hmem : ∀ y : traceRn m, y ∈ Metric.closedBall (0 : traceRn m) R →
      bndPoint (n := m) i 0 y.ofLp ∈ Metric.closedBall (0 : traceRn (m + 1)) R := by
    intro y hy
    simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    have h := (isometry_bndPoint (n := m) (i := i) (c := 0)).dist_eq y (0 : traceRn m)
    have h0 : bndPoint (n := m) i 0 (0 : traceRn m).ofLp = 0 := by simp [bndPoint]
    simp only [h0, dist_zero_right] at h
    rw [h]
    exact hy
  have h1 : traceGraphParam (m := m) i f a
      = bndPoint (n := m) i 0 a.ofLp + f (bndPoint (n := m) i 0 a.ofLp) • bndAxisDir i := by
    rw [traceGraphParam_apply, bndPoint_eq_base_add]
  have h2 : traceGraphParam (m := m) i f b
      = bndPoint (n := m) i 0 b.ofLp + f (bndPoint (n := m) i 0 b.ofLp) • bndAxisDir i := by
    rw [traceGraphParam_apply, bndPoint_eq_base_add]
  have hEq : traceGraphParam (m := m) i f a - traceGraphParam (m := m) i f b
      = (bndPoint (n := m) i 0 a.ofLp - bndPoint (n := m) i 0 b.ofLp)
        + (f (bndPoint (n := m) i 0 a.ofLp) - f (bndPoint (n := m) i 0 b.ofLp))
          • bndAxisDir i := by
    rw [h1, h2, sub_smul]
    abel
  have hnorm : ‖bndAxisDir (n := m) i‖ = 1 := by
    simp [bndAxisDir]
  have hdist : dist (bndPoint (n := m) i 0 a.ofLp) (bndPoint (n := m) i 0 b.ofLp)
      = dist a b := (isometry_bndPoint (n := m) (i := i) (c := 0)).dist_eq a b
  calc dist (traceGraphParam (m := m) i f a) (traceGraphParam (m := m) i f b)
      = ‖traceGraphParam (m := m) i f a - traceGraphParam (m := m) i f b‖ := dist_eq_norm ..
    _ = ‖(bndPoint (n := m) i 0 a.ofLp - bndPoint (n := m) i 0 b.ofLp)
        + (f (bndPoint (n := m) i 0 a.ofLp) - f (bndPoint (n := m) i 0 b.ofLp))
          • bndAxisDir i‖ := by rw [hEq]
    _ ≤ ‖bndPoint (n := m) i 0 a.ofLp - bndPoint (n := m) i 0 b.ofLp‖
        + ‖(f (bndPoint (n := m) i 0 a.ofLp) - f (bndPoint (n := m) i 0 b.ofLp))
          • bndAxisDir i‖ := norm_add_le _ _
    _ = dist (bndPoint (n := m) i 0 a.ofLp) (bndPoint (n := m) i 0 b.ofLp)
        + |f (bndPoint (n := m) i 0 a.ofLp) - f (bndPoint (n := m) i 0 b.ofLp)| := by
        rw [dist_eq_norm, norm_smul, hnorm, mul_one, Real.norm_eq_abs]
    _ = dist a b + |f (bndPoint (n := m) i 0 a.ofLp) - f (bndPoint (n := m) i 0 b.ofLp)| := by
        rw [hdist]
    _ ≤ dist a b + L * dist a b := by
        have hlip := hL.dist_le_mul (x := bndPoint (n := m) i 0 a.ofLp)
          (y := bndPoint (n := m) i 0 b.ofLp) (hmem a ha) (hmem b hb)
        have hlip' : |f (bndPoint (n := m) i 0 a.ofLp) - f (bndPoint (n := m) i 0 b.ofLp)|
            ≤ L * dist a b := by
          rw [← Real.dist_eq, ← hdist]
          exact hlip
        linarith
    _ = (↑(1 + L) : ℝ) * dist a b := by push_cast; ring

/-! ## 4. 图像上的曲面测度上界 -/

/-- **图像上的曲面测度上界**：图像的 `ℋ^m` 测度被参数球的 Lebesgue 测度控制。 -/
theorem trace_hausdorffMeasure_graph_le {i : Fin (m + 1)} {f : traceRn (m + 1) → ℝ}
    (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      μH[((m : ℕ) : ℝ)] (traceGraphParam (m := m) i f '' Metric.closedBall (0 : traceRn m) R)
        ≤ C * volume (Metric.closedBall (0 : traceRn m) R) := by
  obtain ⟨L, hL⟩ := trace_exists_lipschitzOnWith_closedBall hf R
  refine ⟨((1 + L : ℝ≥0) : ℝ≥0∞) ^ ((m : ℕ) : ℝ) * (traceHausdorffFactor m)⁻¹, ?_, ?_⟩
  · rw [ENNReal.rpow_natCast]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.inv_ne_top.2 (traceHausdorffFactor_ne_zero m))
  · have h := (traceGraphParam_lipschitzOnWith (i := i) (f := f) hL).hausdorffMeasure_image_le
      (show (0 : ℝ) ≤ (m : ℝ) by positivity)
    calc μH[((m : ℝ))] (traceGraphParam (m := m) i f '' Metric.closedBall (0 : traceRn m) R)
        ≤ ((1 + L : ℝ≥0) : ℝ≥0∞) ^ ((m : ℕ) : ℝ) *
            μH[((m : ℝ))] (Metric.closedBall (0 : traceRn m) R) := h
      _ = ((1 + L : ℝ≥0) : ℝ≥0∞) ^ ((m : ℕ) : ℝ) *
            ((traceHausdorffFactor m)⁻¹ * volume (Metric.closedBall (0 : traceRn m) R)) := by
          rw [trace_hausdorffMeasure_eq_factor_inv_mul]
      _ = ((1 + L : ℝ≥0) : ℝ≥0∞) ^ ((m : ℕ) : ℝ) * (traceHausdorffFactor m)⁻¹ *
            volume (Metric.closedBall (0 : traceRn m) R) := by ring

/-- 闭球的体积有限。 -/
theorem trace_volume_closedBall_lt_top (m : ℕ) (R : ℝ) :
    volume (Metric.closedBall (0 : traceRn m) R) < ⊤ :=
  IsCompact.measure_lt_top (isCompact_closedBall (0 : traceRn m) R)

/-! ## 5. 单个坐标卡上的曲面测度上界 -/

/-- **单个坐标卡上的曲面测度上界**。 -/
theorem trace_chart_surface_le {i : Fin (m + 1)} {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)}
    {r : ℝ} {f : traceRn (m + 1) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • EuclideanSpace.single i 1) = f y)
    (x : traceRn (m + 1)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      μH[((m + 1 : ℕ) : ℝ) - 1]
          (e.symm '' ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r))
        ≤ C * volume (Metric.closedBall (0 : traceRn m) (‖e x‖ + r)) := by
  classical
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  obtain ⟨C, hCtop, hC⟩ := trace_hausdorffMeasure_graph_le (m := m) hf (‖e x‖ + r)
  refine ⟨C, hCtop, ?_⟩
  have hiso : μH[((m : ℝ))]
      (e.symm '' ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r))
      = μH[((m : ℝ))] ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r) :=
    (e.symm.toIsometryEquiv).hausdorffMeasure_image _ _
  rw [hcast, hiso, ← traceGraphParam_range hfinv, Set.inter_comm]
  have hA : traceGraphParam (m := m) i f ⁻¹' Metric.ball (e x) r
      ⊆ Metric.closedBall (0 : traceRn m) (‖e x‖ + r) := by
    intro y hy
    simp only [Set.mem_preimage, Metric.mem_ball] at hy
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hy' : (WithLp.toLp 2 (i.removeNth (traceGraphParam (m := m) i f y).ofLp) : traceRn m) = y := by
      have hrm : i.removeNth (traceGraphParam (m := m) i f y).ofLp = y.ofLp := by
        rw [traceGraphParam_apply]
        simp only [bndPoint, WithLp.ofLp_toLp, Fin.removeNth_insertNth]
      rw [hrm]
    have h1 : ‖y‖ ≤ ‖traceGraphParam (m := m) i f y‖ := by
      conv_lhs => rw [← hy']
      exact trace_norm_removeNth_le i (traceGraphParam (m := m) i f y)
    have h2 : ‖traceGraphParam (m := m) i f y‖
        ≤ ‖traceGraphParam (m := m) i f y - e x‖ + ‖e x‖ := by
      have h4 := norm_sub_norm_le (traceGraphParam (m := m) i f y) (e x)
      linarith
    have h3 : ‖traceGraphParam (m := m) i f y - e x‖
        = dist (traceGraphParam (m := m) i f y) (e x) := by
      rw [dist_eq_norm]
    linarith
  calc μH[((m : ℝ))] (Metric.ball (e x) r ∩ Set.range (traceGraphParam (m := m) i f))
      = μH[((m : ℝ))] (traceGraphParam (m := m) i f ''
          (traceGraphParam (m := m) i f ⁻¹' Metric.ball (e x) r)) := by
        rw [Set.image_preimage_eq_inter_range, Set.inter_comm]
    _ ≤ μH[((m : ℝ))] (traceGraphParam (m := m) i f ''
          Metric.closedBall (0 : traceRn m) (‖e x‖ + r)) :=
        measure_mono (Set.image_mono hA)
    _ ≤ C * volume (Metric.closedBall (0 : traceRn m) (‖e x‖ + r)) := hC


/-- 曲面测度是 Hausdorff 测度限制在边界上：对 `s ⊆ ∂U` 有 `σ(s) = ℋ^{n-1}(s)`。 -/
theorem traceSurfaceMeasure_apply_of_subset {U : Set (traceRn (m + 1))}
    {s : Set (traceRn (m + 1))} (hs : s ⊆ frontier U) :
    traceSurfaceMeasure U s = μH[((m + 1 : ℕ) : ℝ) - 1] s := by
  have h1 : (Measure.restrict (Measure.hausdorffMeasure (((m + 1 : ℕ) : ℝ) - 1))
      (frontier U) : Measure (traceRn (m + 1)))
      = traceSurfaceMeasure U := rfl
  rw [← h1, Measure.restrict_apply' measurableSet_frontier]
  congr 1
  exact Set.inter_eq_left.2 hs

/-! ## 6. 紧集上的曲面测度上界（主定理） -/

set_option maxHeartbeats 2000000 in
/-- **曲面测度的局部上界**：`C¹` 边界区域上，紧集所截的边界曲面测度被某个固定有界集的
Lebesgue 测度控制（常数只依赖于紧集与坐标卡覆盖，不依赖区域本身）。 -/
theorem traceSurfaceMeasure_compact_le {U : Set (traceRn (m + 1))}
    (hC1 : traceIsC1Boundary U) {K : Set (traceRn (m + 1))} (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ R : ℝ,
      traceSurfaceMeasure U (frontier U ∩ K) ≤ C * volume (Metric.closedBall (0 : traceRn m) R) := by
  classical
  choose i_ e_ r_ f_ hAll using hC1
  have hScomp : IsCompact (frontier U ∩ K) := by
    rw [Set.inter_comm]
    exact hK.inter_right isClosed_frontier
  have hcov : frontier U ∩ K ⊆ ⋃ x : {z : traceRn (m + 1) // z ∈ frontier U ∩ K},
      Metric.ball x.1 (r_ x.1 x.2.1) := by
    intro z hz
    exact Set.mem_iUnion.2 ⟨⟨z, hz⟩, by
      simp only [Metric.mem_ball, dist_self]
      exact (hAll z hz.1).1⟩
  obtain ⟨t, ht⟩ := hScomp.elim_finite_subcover
    (fun x : {z : traceRn (m + 1) // z ∈ frontier U ∩ K} => Metric.ball x.1 (r_ x.1 x.2.1))
    (fun _ => Metric.isOpen_ball) hcov
  -- 每个坐标卡对应的半径与常数
  set Rf : {z : traceRn (m + 1) // z ∈ frontier U ∩ K} → ℝ :=
    fun x => ‖e_ x.1 x.2.1 x.1‖ + r_ x.1 x.2.1 with hRf
  have hRf_nonneg : ∀ x : {z : traceRn (m + 1) // z ∈ frontier U ∩ K}, 0 ≤ Rf x := by
    intro x
    have hr := (hAll x.1 x.2.1).1
    have h2 : (0 : ℝ) ≤ ‖e_ x.1 x.2.1 x.1‖ := norm_nonneg _
    rw [hRf]
    linarith
  set Cf : {z : traceRn (m + 1) // z ∈ frontier U ∩ K} → ℝ≥0∞ := fun x =>
    Classical.choose (trace_chart_surface_le (m := m) (i := i_ x.1 x.2.1) (e := e_ x.1 x.2.1)
      (r := r_ x.1 x.2.1) (f := f_ x.1 x.2.1) (hAll x.1 x.2.1).2.1
      (hAll x.1 x.2.1).2.2.1 x.1) with hCf
  have hCf_spec : ∀ x : {z : traceRn (m + 1) // z ∈ frontier U ∩ K}, Cf x ≠ ⊤ ∧
      μH[((m + 1 : ℕ) : ℝ) - 1]
        ((e_ x.1 x.2.1).symm '' ({y : traceRn (m + 1) | y (i_ x.1 x.2.1) = f_ x.1 x.2.1 y}
          ∩ Metric.ball (e_ x.1 x.2.1 x.1) (r_ x.1 x.2.1)))
        ≤ Cf x * volume (Metric.closedBall (0 : traceRn m) (Rf x)) := by
    intro x
    have h := Classical.choose_spec (trace_chart_surface_le (m := m) (i := i_ x.1 x.2.1)
      (e := e_ x.1 x.2.1) (r := r_ x.1 x.2.1) (f := f_ x.1 x.2.1)
      (hAll x.1 x.2.1).2.1 (hAll x.1 x.2.1).2.2.1 x.1)
    simpa [hCf, hRf] using h
  -- 每一片的估计
  have hstep : ∀ x ∈ t, traceSurfaceMeasure U (frontier U ∩ Metric.ball x.1 (r_ x.1 x.2.1))
      ≤ Cf x * volume (Metric.closedBall (0 : traceRn m) (Rf x)) := by
    intro x _
    have hms : traceSurfaceMeasure U (frontier U ∩ Metric.ball x.1 (r_ x.1 x.2.1))
        = μH[((m + 1 : ℕ) : ℝ) - 1] (frontier U ∩ Metric.ball x.1 (r_ x.1 x.2.1)) :=
      traceSurfaceMeasure_apply_of_subset Set.inter_subset_left
    have hchart : frontier U ∩ Metric.ball x.1 (r_ x.1 x.2.1)
        = (e_ x.1 x.2.1).symm '' ({y : traceRn (m + 1) | y (i_ x.1 x.2.1) = f_ x.1 x.2.1 y}
            ∩ Metric.ball (e_ x.1 x.2.1 x.1) (r_ x.1 x.2.1)) := by
      conv_rhs => rw [← (hAll x.1 x.2.1).2.2.2.2]
      ext z
      constructor
      · intro hz
        exact ⟨e_ x.1 x.2.1 z, ⟨z, hz, rfl⟩, by simp⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨v, hv, hvw⟩ := hw
        rw [← hvw]
        simpa [Set.mem_inter_iff, Metric.mem_ball] using hv
    rw [hms, hchart]
    exact (hCf_spec x).2
  refine ⟨∑ x ∈ t, Cf x, ?_, ∑ x ∈ t, (Rf x + 1), ?_⟩
  · exact ENNReal.sum_ne_top.2 (fun x _ => (hCf_spec x).1)
  · have hsub : frontier U ∩ K ⊆ ⋃ x ∈ t, frontier U ∩ Metric.ball x.1 (r_ x.1 x.2.1) := by
      intro z hz
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (ht hz)
      exact Set.mem_iUnion₂.2 ⟨x, hx, hz.1, hzx⟩
    calc traceSurfaceMeasure U (frontier U ∩ K)
        ≤ traceSurfaceMeasure U (⋃ x ∈ t, frontier U ∩ Metric.ball x.1 (r_ x.1 x.2.1)) :=
          measure_mono hsub
      _ ≤ ∑ x ∈ t, traceSurfaceMeasure U (frontier U ∩ Metric.ball x.1 (r_ x.1 x.2.1)) :=
          measure_biUnion_finset_le t _
      _ ≤ ∑ x ∈ t, Cf x * volume (Metric.closedBall (0 : traceRn m) (Rf x)) :=
          Finset.sum_le_sum hstep
      _ ≤ ∑ x ∈ t, Cf x *
            volume (Metric.closedBall (0 : traceRn m) (∑ x ∈ t, (Rf x + 1))) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hRle : Rf x ≤ ∑ y ∈ t, (Rf y + 1) := by
            have h1 : Rf x ≤ Rf x + 1 := by linarith
            have h2 : Rf x + 1 ≤ ∑ y ∈ t, (Rf y + 1) :=
              Finset.single_le_sum (f := fun y => Rf y + 1)
                (fun y _ => by linarith [hRf_nonneg y]) hx
            linarith
          gcongr
      _ = (∑ x ∈ t, Cf x) *
            volume (Metric.closedBall (0 : traceRn m) (∑ x ∈ t, (Rf x + 1))) :=
          (Finset.sum_mul _ _ _).symm

/-- **紧集上曲面测度的一致上界**：`σ(∂U ∩ K) ≤ C_K` 且 `C_K < ⊤`
（与 `traceSurfaceMeasure_lt_top_of_isCompact` 等价，但给出显式常数）。 -/
theorem traceSurfaceMeasure_compact_le_const {n : ℕ} [NeZero n] {U : Set (traceRn n)}
    (hC1 : traceIsC1Boundary U) {K : Set (traceRn n)} (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ traceSurfaceMeasure U (frontier U ∩ K) ≤ C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨C, hCtop, R, hR⟩ := traceSurfaceMeasure_compact_le hC1 hK
  exact ⟨C * volume (Metric.closedBall (0 : traceRn m) R),
    ENNReal.mul_lt_top hCtop.lt_top (trace_volume_closedBall_lt_top m R), hR⟩

/-- **曲面测度的局部上界**（任意维数 `n ≥ 1` 的版本）。 -/
theorem traceSurfaceMeasure_compact_le' {n : ℕ} [NeZero n] {U : Set (traceRn n)}
    (hC1 : traceIsC1Boundary U) {K : Set (traceRn n)} (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ R : ℝ,
      traceSurfaceMeasure U (frontier U ∩ K) ≤
        C * volume (Metric.closedBall (0 : traceRn (n - 1)) R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact traceSurfaceMeasure_compact_le hC1 hK

/-- 推论：紧集所截的边界曲面测度有限（曲面测度在紧集上局部有限）。 -/
theorem traceSurfaceMeasure_lt_top_of_isCompact {n : ℕ} [NeZero n] {U : Set (traceRn n)}
    (hC1 : traceIsC1Boundary U) {K : Set (traceRn n)} (hK : IsCompact K) :
    traceSurfaceMeasure U (frontier U ∩ K) < ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨C, hCtop, R, hR⟩ := traceSurfaceMeasure_compact_le hC1 hK
  exact lt_of_le_of_lt hR (ENNReal.mul_lt_top hCtop.lt_top (trace_volume_closedBall_lt_top m R))



/-! ## 曲面测度的局部上界（`∂U` 上的 `ℋⁿ⁻¹` 被 Lebesgue 测度局部控制）

本节兑现 `traceOperatorCore_nonempty` 所缺的**第一个**几何输入：对 `C¹` 边界区域 `U` 与紧集 `K`，
边界曲面测度 `σ = ℋⁿ⁻¹⌊∂U` 在 `∂U ∩ K` 上的总量被某个固定有界集的 `n` 维 Lebesgue 测度控制：

`σ(∂U ∩ K) ≤ C_K · ℒⁿ(球)`，`C_K < ⊤`。

**证明结构**（与 Evans §5.5 的「局部拉平 + Lipschitz 图像估计」一致）：

1. `traceHausdorffFactor`、`trace_hausdorffMeasure_eq_factor_inv_mul`：在参数空间 `ℝᵐ` 上
   `ℋᵐ = c⁻¹ · ℒᵐ`（`c` 是 Mathlib 的 `addHaarScalarFactor`，非零且有限）；
2. `traceGraphParam`：图像参数化 `y ↦ (y, f y)`，其像恰是 `{x | x i = f x}`，且是单射；
3. `trace_exists_lipschitzOnWith_closedBall`：`C¹` 函数在闭球上 Lipschitz
   （用 `fderiv` 在紧球上的有界性 + 中值不等式）；
4. `traceGraphParam_lipschitzOnWith`：图像参数化的 Lipschitz 常数为 `1 + Lip f`；
5. `trace_hausdorffMeasure_graph_le`：**图像的 `ℋᵐ` 测度 ≤ `C · ℒᵐ(参数球)`**
   （Hausdorff 测度的 Lipschitz 像估计 `LipschitzOnWith.hausdorffMeasure_image_le`）；
6. `trace_chart_surface_le`：把单个拉平坐标卡上的曲面测度化归到第 5 条；
7. `traceSurfaceMeasure_compact_le`：用 `traceIsC1Boundary` 给出的开球覆盖 + 紧性取有限子覆盖，
   逐片求和得到主定理；`traceSurfaceMeasure_lt_top_of_isCompact` 给出有限性推论。

**注意**：这里只用了**单侧**（Lipschitz 像）估计，得到的是曲面测度相对 Lebesgue 测度的**上界**；
精确的面积公式 `∫ √(1+‖∇f‖²)` 仍然没有用到、也不需要。
-/



/-- 曲面测度的展开式：`σ(s) = ℋⁿ⁻¹(s ∩ ∂U)`（对任意 `s`）。 -/
theorem traceSurfaceMeasure_apply (n : ℕ) (U : Set (traceRn n)) (s : Set (traceRn n)) :
    traceSurfaceMeasure U s = μH[((n : ℕ) : ℝ) - 1] (s ∩ frontier U) := by
  have h1 : (Measure.restrict (Measure.hausdorffMeasure (((n : ℕ) : ℝ) - 1)) (frontier U)
      : Measure (traceRn n)) = traceSurfaceMeasure U := rfl
  rw [← h1, Measure.restrict_apply' measurableSet_frontier]

/-- 推论：有界 `C¹` 区域上，全空间上的边界曲面测度有限。 -/
theorem traceSurfaceMeasure_univ_lt_top {n : ℕ} [NeZero n] {U : Set (traceRn n)}
    (hUb : Bornology.IsBounded U) (hC1 : traceIsC1Boundary U) :
    traceSurfaceMeasure U Set.univ < ⊤ := by
  have hbdd : Bornology.IsBounded (closure U) := hUb.closure
  have hcomp : IsCompact (closure U) := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    exact ⟨isClosed_closure, hbdd⟩
  have hcomp' : IsCompact (frontier U) :=
    hcomp.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfin : traceSurfaceMeasure U (frontier U) < ⊤ := by
    have h := traceSurfaceMeasure_lt_top_of_isCompact (n := n) hC1 hcomp'
    simpa only [Set.inter_self] using h
  have hEq : traceSurfaceMeasure U Set.univ = traceSurfaceMeasure U (frontier U) := by
    rw [traceSurfaceMeasure_apply, traceSurfaceMeasure_apply]
    simp
  rwa [hEq]

/-- 推论：有界 `C¹` 区域上，边界曲面测度是 σ-有限的（事实上有限）。 -/
theorem traceSigmaFinite_of_isBounded {n : ℕ} [NeZero n] {U : Set (traceRn n)}
    (hUb : Bornology.IsBounded U) (hC1 : traceIsC1Boundary U) :
    SigmaFinite (traceSurfaceMeasure U) := by
  have h : traceSurfaceMeasure U Set.univ < ⊤ :=
    traceSurfaceMeasure_univ_lt_top hUb hC1
  haveI : IsFiniteMeasure (traceSurfaceMeasure U) := ⟨h⟩
  infer_instance


/-! ## 声明汇总：曲面测度的局部上界（2026-11-28 新增）

| 声明 | 内容 | 状态 |
|---|---|---|
| `traceHausdorffFactor` | `ℋᵐ` 与 `ℒᵐ` 在 `ℝᵐ` 上的比值 `addHaarScalarFactor volume ℋᵐ` | ✓ |
| `trace_hausdorffMeasure_eq_factor_inv_mul` | `ℋᵐ(s) = c⁻¹ · ℒᵐ(s)`（参数空间） | ✓ |
| `traceGraphParam` / `traceGraphParam_apply` | 图像参数化 `y ↦ (y, f y)` | ✓ |
| `traceGraphParam_range` | 像 = 图像 `{x | xᵢ = f x}`（`f` 沿法向不变） | ✓ |
| `traceGraphParam_injective` | 单射 | ✓ |
| `bndPoint_self_removeNth` / `bndPoint_zero_eq_add` | 坐标卡的「去掉第 i 坐标」恒等式 | ✓ |
| `trace_exists_lipschitzOnWith_closedBall` | `C¹` 函数在闭球上 Lipschitz | ✓ |
| `trace_norm_removeNth_le` | `‖去掉第 i 坐标‖ ≤ ‖·‖` | ✓ |
| `traceGraphParam_lipschitzOnWith` | 图像参数化 Lipschitz 常数 `≤ 1 + Lip f` | ✓ |
| `trace_hausdorffMeasure_graph_le` | **图像的 `ℋᵐ` 测度 ≤ `C · ℒᵐ(参数球)`** | ✓ |
| `trace_volume_closedBall_lt_top` | 闭球体积有限 | ✓ |
| `trace_chart_surface_le` | 单个拉平坐标卡上的曲面测度上界 | ✓ |
| `traceSurfaceMeasure_apply_of_subset` | `s ⊆ ∂U ⇒ σ(s) = ℋⁿ⁻¹(s)` | ✓ |
| `traceSurfaceMeasure_compact_le` | **`σ(∂U ∩ K) ≤ C_K · ℒᵐ(球)`，`C_K < ⊤`** | ✓ |
| `traceSurfaceMeasure_compact_le'` | 任意 `n ≥ 1` 的版本 | ✓ |
| `traceSurfaceMeasure_lt_top_of_isCompact` | **`σ(∂U ∩ K) < ⊤`**（紧集上局部有限） | ✓ |
| `traceSurfaceMeasure_apply` | `σ(s) = ℋⁿ⁻¹(s ∩ ∂U)` | ✓ |
| `traceSurfaceMeasure_univ_lt_top` | 有界区域上 `σ(∂U) < ⊤` | ✓ |
| `traceSigmaFinite_of_isBounded` | 有界 `C¹` 区域上 `σ` 是 σ-有限的 | ✓ |

方法要点：只用 Hausdorff 测度的 **Lipschitz 像估计**
（`LipschitzOnWith.hausdorffMeasure_image_le`）给出**单侧**上界，
**没有**使用、也不需要精确面积公式 `ℋⁿ⁻¹(graph f) = ∫√(1+‖∇f‖²)`。
本文件仍余 1 个 `sorry`：`traceOperatorCore_kernel`。
-/

/-! ## 图形上积分的单侧比较（2026-11-28 新增）

本节的命题是迹不等式的**积分层面**输入：把图像上的曲面测度积分转化为参数空间上的
Lebesgue 积分，且只沿**单侧**（曲面 → 参数）比较，因此**不需要**精确面积公式
`ℋⁿ⁻¹(graph f) = ∫ √(1 + ‖∇f‖²)`。

* `trace_lintegral_image_le_lipschitz`：抽象 Lipschitz 参数化 `Γ` 的像上的积分被参数积分控制，
  常数为 `L ^ m · (traceHausdorffFactor m)⁻¹`；
* `trace_lintegral_graph_le`：`C¹` 图形的版本（`L` 由 `trace_exists_lipschitzOnWith_closedBall` 取得）；
* `trace_lintegral_chart_le`：单个坐标卡上的版本（复合 `e⁻¹ ∘ γ` 仍是 Lipschitz 的，
  等距同构不改变 Lipschitz 常数，因此不需要 Hausdorff 测度的等距不变性）；
* `trace_lintegral_chart_pow_le`：取 `h = |u|^q` 的常用形式（`q = 1` 即 `L¹` 情形）。

证明用**层饼公式**（`lintegral_eq_lintegral_measure_ofReal_le`）把积分拆成水平集的测度，
再用 `LipschitzOnWith.hausdorffMeasure_image_le` 逐层作单侧估计，最后拼回参数积分。
这比逐点比较更强：它对**任意**非负可测被积函数成立。

取 `h = |u| ^ p` 即得 `∫_graph |u|^p dσ ≤ C ∫_param |u ∘ γ|^p`，这是
`trace_chart_surface_le` 从「测度」到「积分」的推广。
-/

/-- 图像参数化的连续性。 -/
theorem continuous_traceGraphParam {i : Fin (m + 1)} {f : traceRn (m + 1) → ℝ}
    (hf : Continuous f) : Continuous (traceGraphParam (m := m) i f) := by
  have h1 : Continuous fun y : traceRn m => bndPoint (n := m) i 0 y.ofLp :=
    (isometry_bndPoint (n := m) (i := i) (c := 0)).continuous
  have h2 : Continuous fun y : traceRn m => f (bndPoint (n := m) i 0 y.ofLp) • bndAxisDir i :=
    (hf.comp h1).smul continuous_const
  have hEq : traceGraphParam (m := m) i f
      = fun y => bndPoint (n := m) i 0 y.ofLp + f (bndPoint (n := m) i 0 y.ofLp) • bndAxisDir i := by
    funext y
    rw [traceGraphParam_apply, bndPoint_eq_base_add]
  rw [hEq]
  exact h1.add h2

set_option maxHeartbeats 1000000 in
/-- **像上的积分比较（单侧，抽象 Lipschitz 参数化）**。 -/
theorem trace_lintegral_image_le_lipschitz {Γ : traceRn m → traceRn (m + 1)}
    (hΓc : Continuous Γ) {L : ℝ≥0} {R : ℝ}
    (hΓL : LipschitzOnWith L Γ (Metric.closedBall (0 : traceRn m) R))
    {s : Set (traceRn m)} (hs : MeasurableSet s)
    (hsub : s ⊆ Metric.closedBall (0 : traceRn m) R)
    {h : traceRn (m + 1) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x in Γ '' s, h x ∂μH[((m : ℕ) : ℝ)]
      ≤ (L : ℝ≥0∞) ^ m * (traceHausdorffFactor m)⁻¹ *
        ∫⁻ y in s, h (Γ y) ∂volume := by
  classical
  have hΓm : Measurable Γ := hΓc.measurable
  set K : ℝ≥0∞ := (L : ℝ≥0∞) with hK
  have hKtop : K ≠ ⊤ := ENNReal.coe_ne_top
  have hc0 : traceHausdorffFactor m ≠ 0 := traceHausdorffFactor_ne_zero m
  set C0 : ℝ≥0∞ := K ^ m * (traceHausdorffFactor m)⁻¹ with hC0
  have hC0top : C0 ≠ ⊤ := by
    rw [hC0]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hKtop) (ENNReal.inv_ne_top.2 hc0)
  have hkey : ∀ t : Set (traceRn (m + 1)), t ∩ Γ '' s = Γ '' (s ∩ Γ ⁻¹' t) := by
    intro t
    ext x
    constructor
    · rintro ⟨hx, y, hy, rfl⟩
      exact ⟨y, ⟨hy, hx⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hys⟩, rfl⟩
      exact ⟨hys, y, hy, rfl⟩
  have hstep : ∀ t : ℝ,
      (μH[((m : ℕ) : ℝ)].restrict (Γ '' s)) {x | ENNReal.ofReal t ≤ h x}
        ≤ C0 * ((volume.restrict s) {y | ENNReal.ofReal t ≤ h (Γ y)}) := by
    intro t
    have hmeas : MeasurableSet {x : traceRn (m + 1) | ENNReal.ofReal t ≤ h x} :=
      measurableSet_le measurable_const hh
    have hmeas2 : MeasurableSet {y : traceRn m | ENNReal.ofReal t ≤ h (Γ y)} :=
      measurableSet_le measurable_const (hh.comp hΓm)
    rw [restrict_apply hmeas, hkey]
    have hLip : LipschitzOnWith L Γ (s ∩ Γ ⁻¹' {x | ENNReal.ofReal t ≤ h x}) :=
      hΓL.mono (fun y hy => hsub hy.1)
    have h1 := hLip.hausdorffMeasure_image_le (d := ((m : ℕ) : ℝ)) (by positivity)
    have h1' : μH[((m : ℕ) : ℝ)] (Γ '' (s ∩ Γ ⁻¹' {x | ENNReal.ofReal t ≤ h x}))
        ≤ K ^ m * μH[((m : ℕ) : ℝ)] (s ∩ Γ ⁻¹' {x | ENNReal.ofReal t ≤ h x}) := by
      rw [ENNReal.rpow_natCast] at h1
      rw [hK]
      exact h1
    have h2 : μH[((m : ℕ) : ℝ)] (s ∩ Γ ⁻¹' {x | ENNReal.ofReal t ≤ h x})
        = (traceHausdorffFactor m)⁻¹ *
            ((volume.restrict s) {y | ENNReal.ofReal t ≤ h (Γ y)}) := by
      have hset : s ∩ Γ ⁻¹' {x | ENNReal.ofReal t ≤ h x}
          = {y : traceRn m | ENNReal.ofReal t ≤ h (Γ y)} ∩ s := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        exact and_comm
      rw [hset, trace_hausdorffMeasure_eq_factor_inv_mul, restrict_apply hmeas2]
    calc μH[((m : ℕ) : ℝ)] (Γ '' (s ∩ Γ ⁻¹' {x | ENNReal.ofReal t ≤ h x}))
        ≤ K ^ m * μH[((m : ℕ) : ℝ)] (s ∩ Γ ⁻¹' {x | ENNReal.ofReal t ≤ h x}) := h1'
      _ = K ^ m * ((traceHausdorffFactor m)⁻¹ *
            ((volume.restrict s) {y | ENNReal.ofReal t ≤ h (Γ y)})) := by rw [h2]
      _ = C0 * ((volume.restrict s) {y | ENNReal.ofReal t ≤ h (Γ y)}) := by rw [hC0, mul_assoc]
  calc ∫⁻ x in Γ '' s, h x ∂μH[((m : ℕ) : ℝ)]
      = ∫⁻ t in Set.Ioi (0 : ℝ),
          (μH[((m : ℕ) : ℝ)].restrict (Γ '' s)) {x | ENNReal.ofReal t ≤ h x} :=
        lintegral_eq_lintegral_measure_ofReal_le _ hh.aemeasurable
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
          C0 * ((volume.restrict s) {y | ENNReal.ofReal t ≤ h (Γ y)}) :=
        lintegral_mono hstep
    _ = C0 * ∫⁻ t in Set.Ioi (0 : ℝ),
          (volume.restrict s) {y | ENNReal.ofReal t ≤ h (Γ y)} :=
        lintegral_const_mul' _ _ hC0top
    _ = C0 * ∫⁻ y in s, h (Γ y) ∂volume := by
        rw [lintegral_eq_lintegral_measure_ofReal_le (volume.restrict s)
          (f := fun y => h (Γ y)) (hh.comp hΓm).aemeasurable]
    _ = (L : ℝ≥0∞) ^ m * (traceHausdorffFactor m)⁻¹ * ∫⁻ y in s, h (Γ y) ∂volume := by
        rw [hC0, hK]

/-- **图形上积分的单侧比较**（`C¹` 函数、闭球上的图形）。 -/
theorem trace_lintegral_graph_le {i : Fin (m + 1)} {f : traceRn (m + 1) → ℝ}
    (hf : ContDiff ℝ 1 f) {R : ℝ} {s : Set (traceRn m)} (hs : MeasurableSet s)
    (hsub : s ⊆ Metric.closedBall (0 : traceRn m) R)
    {h : traceRn (m + 1) → ℝ≥0∞} (hh : Measurable h) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∫⁻ x in traceGraphParam (m := m) i f '' s, h x ∂μH[((m : ℕ) : ℝ)]
        ≤ C * ∫⁻ y in s, h (traceGraphParam (m := m) i f y) ∂volume := by
  obtain ⟨L, hL⟩ := trace_exists_lipschitzOnWith_closedBall (m := m) hf R
  refine ⟨((1 + L : ℝ≥0) : ℝ≥0∞) ^ m * (traceHausdorffFactor m)⁻¹, ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.inv_ne_top.2 (traceHausdorffFactor_ne_zero m))
  · exact trace_lintegral_image_le_lipschitz (continuous_traceGraphParam hf.continuous)
      (traceGraphParam_lipschitzOnWith (i := i) (f := f) hL) hs hsub hh

set_option maxHeartbeats 4000000 in
/-- **单个坐标卡上的积分比较（单侧）**：迹不等式中「曲面 → 参数」的那一半。 -/
theorem trace_lintegral_chart_le {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {r : ℝ} {f : traceRn (m + 1) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • EuclideanSpace.single i 1) = f y)
    (x : traceRn (m + 1))
    {h : traceRn (m + 1) → ℝ≥0∞} (hh : Measurable h) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∫⁻ z in e.symm '' ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r), h z
          ∂μH[(m : ℝ)]
        ≤ C * ∫⁻ t in (traceGraphParam (m := m) i f) ⁻¹'
              ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r),
            h (e.symm (traceGraphParam (m := m) i f t)) ∂volume := by
  classical
  set γ := traceGraphParam (m := m) i f with hγdef
  set S : Set (traceRn (m + 1)) := {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r
    with hSdef
  set s : Set (traceRn m) := γ ⁻¹' S with hsdef
  set R : ℝ := ‖e x‖ + r with hRdef
  have hSclosed : IsClosed {y : traceRn (m + 1) | y i = f y} :=
    isClosed_eq (by fun_prop) hf.continuous
  have hSmeas : MeasurableSet S :=
    hSclosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hsmeas : MeasurableSet s :=
    hSmeas.preimage (continuous_traceGraphParam hf.continuous).measurable
  have hSsub : S ⊆ Set.range γ := by
    rw [traceGraphParam_range hfinv]
    exact Set.inter_subset_left
  have hsub : s ⊆ Metric.closedBall (0 : traceRn m) R := by
    intro y hy
    simp only [hsdef, hSdef, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq] at hy
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hrm : (WithLp.toLp 2 (i.removeNth (γ y).ofLp) : traceRn m) = y := by
      have htmp : i.removeNth (γ y).ofLp = y.ofLp := by
        rw [hγdef, traceGraphParam_apply]
        simp only [bndPoint, WithLp.ofLp_toLp, Fin.removeNth_insertNth]
      rw [htmp]
    have h1 : ‖y‖ ≤ ‖γ y‖ := by
      conv_lhs => rw [← hrm]
      exact trace_norm_removeNth_le i (γ y)
    have h2 : ‖γ y‖ ≤ ‖γ y - e x‖ + ‖e x‖ := by
      have h4 := norm_sub_norm_le (γ y) (e x)
      linarith
    have h3 : ‖γ y - e x‖ = dist (γ y) (e x) := by rw [dist_eq_norm]
    have h4 : dist (γ y) (e x) < r := hy.2
    rw [hRdef]
    linarith
  obtain ⟨L, hL⟩ := trace_exists_lipschitzOnWith_closedBall (m := m) hf R
  have hΓc : Continuous fun t : traceRn m => e.symm (γ t) :=
    e.symm.continuous.comp (hγdef ▸ continuous_traceGraphParam hf.continuous)
  have hΓL : LipschitzOnWith (1 + L) (fun t : traceRn m => e.symm (γ t))
      (Metric.closedBall (0 : traceRn m) R) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have hiso : dist (e.symm (γ a)) (e.symm (γ b)) = dist (γ a) (γ b) :=
      (e.symm.toIsometryEquiv).dist_eq (γ a) (γ b)
    rw [hiso]
    exact (traceGraphParam_lipschitzOnWith (i := i) (f := f) hL).dist_le_mul a ha b hb
  refine ⟨((1 + L : ℝ≥0) : ℝ≥0∞) ^ m * (traceHausdorffFactor m)⁻¹, ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.inv_ne_top.2 (traceHausdorffFactor_ne_zero m))
  · have hC := trace_lintegral_image_le_lipschitz hΓc hΓL hsmeas hsub hh
    have himg : (fun t : traceRn m => e.symm (γ t)) '' s = e.symm '' S := by
      rw [← Set.image_image]
      congr 1
      rw [hsdef, Set.image_preimage_eq_inter_range, Set.inter_eq_left.2 hSsub]
    rwa [himg] at hC

/-- 取 `h = |u|^q` 的常用形式（`q = 1` 即迹不等式的 `L¹` 情形）。 -/
theorem trace_lintegral_chart_pow_le {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {r : ℝ} {f : traceRn (m + 1) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • EuclideanSpace.single i 1) = f y)
    (x : traceRn (m + 1)) {u : traceRn (m + 1) → ℝ} (hu : Measurable u) (q : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∫⁻ z in e.symm '' ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r),
          ENNReal.ofReal (|u z| ^ q) ∂μH[((m : ℕ) : ℝ)]
        ≤ C * ∫⁻ t in (traceGraphParam (m := m) i f) ⁻¹'
              ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r),
            ENNReal.ofReal (|u (e.symm (traceGraphParam (m := m) i f t))| ^ q) ∂volume :=
  trace_lintegral_chart_le hf hfinv x (by fun_prop)


set_option maxHeartbeats 2000000 in
/-- **单个坐标卡上的迹积分估计（曲面侧）**。 -/
theorem trace_lintegral_frontier_chart_le {U : Set (traceRn (m + 1))} {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {r : ℝ} {f : traceRn (m + 1) → ℝ}
    {x : traceRn (m + 1)} (hf : ContDiff ℝ 1 f)
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • EuclideanSpace.single i 1) = f y)
    (hb : e '' (frontier U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r)
    {h : traceRn (m + 1) → ℝ≥0∞} (hh : Measurable h) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∫⁻ z in frontier U ∩ Metric.ball x r, h z ∂(traceSurfaceMeasure U)
        ≤ C * ∫⁻ t in (traceGraphParam (m := m) i f) ⁻¹'
              ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r),
            h (e.symm (traceGraphParam (m := m) i f t)) ∂volume := by
  obtain ⟨C, hCtop, hC⟩ := trace_lintegral_chart_le (e := e) (r := r) hf hfinv x hh
  refine ⟨C, hCtop, ?_⟩
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hsymm : e.symm '' (e '' (frontier U ∩ Metric.ball x r))
      = frontier U ∩ Metric.ball x r := by
    rw [Set.image_image]
    have hid : (fun y : traceRn (m + 1) => e.symm (e y)) = id := by
      funext y
      simp
    rw [hid, Set.image_id]
  have hset : frontier U ∩ Metric.ball x r
      = e.symm '' ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r) := by
    rw [← hsymm, hb]
  calc ∫⁻ z in frontier U ∩ Metric.ball x r, h z ∂(traceSurfaceMeasure U)
      = ∫⁻ z in frontier U ∩ Metric.ball x r, h z ∂μH[((m : ℕ) : ℝ)] := by
        rw [traceSurfaceMeasure, hcast,
          Measure.restrict_restrict_of_subset (Set.inter_subset_left)]
    _ = ∫⁻ z in e.symm '' ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r),
          h z ∂μH[((m : ℕ) : ℝ)] := by rw [hset]
    _ ≤ C * ∫⁻ t in (traceGraphParam (m := m) i f) ⁻¹'
              ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r),
            h (e.symm (traceGraphParam (m := m) i f t)) ∂volume := hC


set_option maxHeartbeats 2000000 in
/-- **边界点处的坐标卡迹估计**（`traceIsC1Boundary` 的直接推论）。 -/
theorem trace_lintegral_frontier_chart_pow_le {U : Set (traceRn (m + 1))}
    (hC1 : traceIsC1Boundary U) {x : traceRn (m + 1)} (hx : x ∈ frontier U)
    {u : traceRn (m + 1) → ℝ} (hu : Measurable u) (q : ℝ) :
    ∃ (i : Fin (m + 1)) (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (r : ℝ)
      (f : traceRn (m + 1) → ℝ) (C : ℝ≥0∞),
      C ≠ ⊤ ∧ 0 < r ∧ ContDiff ℝ 1 f ∧
      (∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • EuclideanSpace.single i 1) = f y) ∧
      (e '' (frontier U ∩ Metric.ball x r)
        = {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r) ∧
      ∫⁻ z in frontier U ∩ Metric.ball x r, ENNReal.ofReal (|u z| ^ q)
          ∂(traceSurfaceMeasure U)
        ≤ C * ∫⁻ t in (traceGraphParam (m := m) i f) ⁻¹'
              ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r),
            ENNReal.ofReal (|u (e.symm (traceGraphParam (m := m) i f t))| ^ q) ∂volume := by
  obtain ⟨i, e, r, f, hr, hf, hfinv, -, hb⟩ := hC1 x hx
  obtain ⟨C, hCtop, hC⟩ :=
    trace_lintegral_frontier_chart_le hf hfinv hb (h := fun z => ENNReal.ofReal (|u z| ^ q))
      (by fun_prop)
  exact ⟨i, e, r, f, C, hCtop, hr, hf, hfinv, hb, hC⟩


/-! ## 迹估计的分析核心（2026-11-28 新增）

本节把 Evans §5.5 Step 2 的局部核心（曲面侧已在前面证明）补上：

1. `trace_one_dim_trace_unit`：一元迹估计（单侧单位区间版）；
2. `trace_lintegral_image_of_measurePreserving`：测度保持双射下的像积分；
3. `traceChartParam` 及互逆/可测/保测性质：坐标卡的含法向参数化；
4. `trace_param_le_interior`：单张坐标卡上「参数积分 → `W^{1,p}` 内部积分」的估计。

这些工具只依赖 `traceHalfSpaceEstimate` 同一层次的初等分析（一元 FTC + Tonelli +
测度保持换元），**不需要**面积公式或 Gauss–Green。 -/

variable {m : ℕ}

/-!
# 临时开发文件（最终合并回 `Trace.lean`，本文件删除）
-/




/-! ## 一元 FTC：单位区间版本 -/

/-- **一元微积分基本定理给出的逐点界（单位区间版）**：

对 `C¹` 函数 `g`、任意 `c` 与 `t ∈ (c, c+1)`，`|g c| ≤ |g t| + ∫_c^{c+1} |g'|`。 -/
theorem trace_ftc_bound_unit {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (c : ℝ) :
    ∀ t ∈ Set.Ioo c (c + 1), |g c| ≤ |g t| + ∫ s in c..(c + 1), |deriv g s| := by
  intro t ht
  have hdiff : ∀ x : ℝ, HasDerivAt g (deriv g x) x := fun x =>
    ((hg.differentiable (by simp)).differentiableAt).hasDerivAt
  have hcont : Continuous (deriv g) := hg.continuous_deriv_one
  have hcont' : Continuous fun x => |deriv g x| := continuous_abs.comp hcont
  have hfi : IntervalIntegrable (fun x => |deriv g x|) volume c (c + 1) :=
    hcont'.intervalIntegrable c (c + 1)
  have hFTC : ∫ s in t..c, deriv g s = g c - g t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdiff x)
      (hcont.intervalIntegrable t c)
  have hgc : g c = g t + ∫ s in t..c, deriv g s := by rw [hFTC]; ring
  rw [hgc]
  have htri : |g t + ∫ s in t..c, deriv g s| ≤ |g t| + |∫ s in t..c, deriv g s| := by
    have h1 := neg_abs_le (g t)
    have h2 := neg_abs_le (∫ s in t..c, deriv g s)
    have h3 := le_abs_self (g t)
    have h4 := le_abs_self (∫ s in t..c, deriv g s)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine htri.trans (add_le_add le_rfl ?_)
  rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc]
  refine abs_integral_le_integral_abs.trans ?_
  rw [show Set.uIoc t c = Set.Ioc (min t c) (max t c) from rfl,
    ← intervalIntegral.integral_of_le (min_le_max)]
  exact intervalIntegral.integral_mono_interval
    (le_min (le_of_lt ht.1) le_rfl) min_le_max
    (max_le (le_of_lt ht.2) (by linarith)) (ae_of_all _ fun x => abs_nonneg _) hfi

/-- **单位区间上的幂平均不等式**（Jensen）：对连续非负 `h` 与 `q ≥ 1`，
`(∫_c^{c+1} h)^q ≤ ∫_c^{c+1} h^q`（区间长度为 `1`）。 -/
theorem trace_rpow_integral_le_unit {q : ℝ} (hq : 1 ≤ q) (c : ℝ) {h : ℝ → ℝ}
    (hh : ∀ x, 0 ≤ h x) (hc : Continuous h) :
    (∫ x in c..(c + 1), h x) ^ q ≤ ∫ x in c..(c + 1), (h x) ^ q := by
  have hle : c ≤ c + 1 := by linarith
  have hcp : Continuous fun x => (h x) ^ q :=
    (Real.continuous_rpow_const (q := q)).comp hc
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  set ν : Measure ℝ := volume.restrict (Set.Ioc c (c + 1)) with hν
  have hvol : volume (Set.Ioc c (c + 1)) = ENNReal.ofReal 1 := by
    rw [Real.volume_Ioc]; norm_num
  have hν1 : ν Set.univ = 1 := by
    rw [hν, Measure.restrict_apply_univ, hvol, ENNReal.ofReal_one]
  haveI : IsProbabilityMeasure ν := ⟨hν1⟩
  have hIcc1 : IntegrableOn h (Set.Icc c (c + 1)) volume :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  have hIcc2 : IntegrableOn (fun x => (h x) ^ q) (Set.Icc c (c + 1)) volume :=
    hcp.continuousOn.integrableOn_compact isCompact_Icc
  have hI1 : Integrable h ν := hIcc1.mono_set Set.Ioc_subset_Icc_self
  have hI2 : Integrable (fun x => (h x) ^ q) ν := hIcc2.mono_set Set.Ioc_subset_Icc_self
  have hJ : (∫ x, h x ∂ν) ^ q ≤ ∫ x, (h x) ^ q ∂ν :=
    (convexOn_rpow hq).map_integral_le (Real.continuous_rpow_const (q := q)).continuousOn
      isClosed_Ici (ae_of_all _ fun x => hh x) hI1 hI2
  have hS : ∫ x, h x ∂ν = ∫ x in Set.Ioc c (c + 1), h x := by rw [hν]
  have hT : ∫ x, (h x) ^ q ∂ν = ∫ x in Set.Ioc c (c + 1), (h x) ^ q := by rw [hν]
  rw [hS, hT] at hJ
  exact hJ

set_option maxHeartbeats 1200000 in
/-- **一元迹估计（单位区间版）**：`1 ≤ p < ∞` 时存在常数 `C`（只依赖 `p`），使对
一切 `C¹` 函数 `g` 与 `c`，
`|g(c)|^p ≤ C ∫_c^{c+1} (|g|^p + |g'|^p)`。

与 `BoundaryTools.bnd_one_dim_trace` 的区别：区间是**单侧**的 `(c, c+1)`（不越过 `c`），
这正是半空间迹估计所需的形态；`HasCompactSupport` 假设完全不需要。 -/
theorem trace_one_dim_trace_unit {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (g : ℝ → ℝ) (c : ℝ), ContDiff ℝ 1 g →
      ENNReal.ofReal |g c| ^ p.toReal
        ≤ C * ∫⁻ t in Set.Ioo c (c + 1),
            (ENNReal.ofReal |g t| ^ p.toReal
              + ENNReal.ofReal |deriv g t| ^ p.toReal) := by
  have hp1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hr0 : 0 ≤ p.toReal := le_trans zero_le_one hp1
  set K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p.toReal with hKdef
  have hKtop : K < ⊤ := by
    rw [hKdef]
    exact ENNReal.rpow_lt_top_of_nonneg hr0 (by norm_num)
  refine ⟨K + K * K, ?_, ?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨hKtop, ENNReal.mul_lt_top hKtop hKtop⟩
  · intro g c hg
    have hg_cont : Continuous g := hg.continuous
    have hderiv_cont : Continuous (deriv g) := hg.continuous_deriv_one
    have habs_deriv_cont : Continuous fun t : ℝ => |deriv g t| := hderiv_cont.abs
    have hm1 : Measurable fun t : ℝ => ENNReal.ofReal |g t| ^ p.toReal := by
      have h0 : Measurable fun t : ℝ => ENNReal.ofReal |g t| :=
        Measurable.ennreal_ofReal hg_cont.abs.measurable
      exact ENNReal.continuous_rpow_const.measurable.comp h0
    have hm2 : Measurable fun t : ℝ => ENNReal.ofReal |deriv g t| ^ p.toReal := by
      have h0 : Measurable fun t : ℝ => ENNReal.ofReal |deriv g t| :=
        Measurable.ennreal_ofReal habs_deriv_cont.measurable
      exact ENNReal.continuous_rpow_const.measurable.comp h0
    set B : ℝ := ∫ s in c..(c + 1), |deriv g s| with hB
    have hB0 : 0 ≤ B := by
      rw [hB]
      exact intervalIntegral.integral_nonneg (by linarith) (fun s _ => abs_nonneg _)
    set A : ℝ≥0∞ := ∫⁻ t in Set.Ioo c (c + 1), ENNReal.ofReal |g t| ^ p.toReal with hA
    set CB : ℝ≥0∞ := ∫⁻ s in Set.Ioo c (c + 1), ENNReal.ofReal |deriv g s| ^ p.toReal
      with hCB
    -- `B^p` 被 `CB` 控制（区间长度为 1，幂平均常数正是 1）
    have hBbound : (ENNReal.ofReal B) ^ p.toReal ≤ CB := by
      have hreal : B ^ p.toReal
          ≤ (1 : ℝ) ^ p.toReal * ∫ s in c..(c + 1), (|deriv g s|) ^ p.toReal := by
        rw [hB]
        simpa using trace_rpow_integral_le_unit hp1 c (fun x => abs_nonneg (deriv g x))
          habs_deriv_cont
      have hInt : IntegrableOn (fun s : ℝ => |deriv g s| ^ p.toReal)
          (Set.Ioc c (c + 1)) volume := by
        have hcont : Continuous fun s : ℝ => |deriv g s| ^ p.toReal :=
          (Real.continuous_rpow_const (q := p.toReal) hr0).comp habs_deriv_cont
        exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self
      rw [hCB]
      calc ENNReal.ofReal B ^ p.toReal
          = ENNReal.ofReal (B ^ p.toReal) := ENNReal.ofReal_rpow_of_nonneg hB0 hr0
        _ ≤ ENNReal.ofReal ((1 : ℝ) ^ p.toReal
              * ∫ s in c..(c + 1), (|deriv g s|) ^ p.toReal) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal ((1 : ℝ) ^ p.toReal)
              * ENNReal.ofReal (∫ s in c..(c + 1), (|deriv g s|) ^ p.toReal) :=
            ENNReal.ofReal_mul (by positivity)
        _ = 1 * ENNReal.ofReal (∫ s in c..(c + 1), (|deriv g s|) ^ p.toReal) := by
            rw [Real.one_rpow, ENNReal.ofReal_one]
        _ = 1 * ∫⁻ s in Set.Ioo c (c + 1), ENNReal.ofReal |deriv g s| ^ p.toReal := by
            congr 1
            rw [intervalIntegral.integral_of_le (by linarith)]
            rw [ofReal_integral_eq_lintegral_ofReal hInt
              (ae_of_all _ fun s => Real.rpow_nonneg (abs_nonneg (deriv g s)) p.toReal)]
            rw [(bnd_lintegral_Ioo_eq_Ioc (a := c) (b := c + 1) (by linarith)
              (fun s => ENNReal.ofReal ((|deriv g s|) ^ p.toReal))).symm]
            refine lintegral_congr fun s => ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0]
        _ = CB := one_mul _
    -- 逐点界
    have hpt : ∀ t ∈ Set.Ioo c (c + 1),
        ENNReal.ofReal |g c| ^ p.toReal
          ≤ K * (ENNReal.ofReal |g t| ^ p.toReal + CB) := by
      intro t ht
      have h1 : |g c| ≤ |g t| + B := by
        have h := trace_ftc_bound_unit hg c t ht
        rwa [hB]
      have h2 : ENNReal.ofReal |g c| ≤ ENNReal.ofReal |g t| + ENNReal.ofReal B := by
        calc ENNReal.ofReal |g c| ≤ ENNReal.ofReal (|g t| + B) := ENNReal.ofReal_le_ofReal h1
          _ = ENNReal.ofReal |g t| + ENNReal.ofReal B := ENNReal.ofReal_add (abs_nonneg _) hB0
      have h3 := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
        (ENNReal.ofReal |g t|) (ENNReal.ofReal B) hr0
      refine (ENNReal.rpow_le_rpow h2 hr0).trans ?_
      refine h3.trans ?_
      refine mul_le_mul_right ?_ K
      exact add_le_add le_rfl hBbound
    -- 对 `t` 积分
    have hstep : ENNReal.ofReal |g c| ^ p.toReal ≤ K * (A + CB) := by
      have hIntEq : ∫⁻ t in Set.Ioo c (c + 1), ENNReal.ofReal |g c| ^ p.toReal
          = ENNReal.ofReal |g c| ^ p.toReal := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
          show (c + 1) - c = 1 by ring]
        simp
      calc ENNReal.ofReal |g c| ^ p.toReal
          = ∫⁻ t in Set.Ioo c (c + 1), ENNReal.ofReal |g c| ^ p.toReal := hIntEq.symm
        _ ≤ ∫⁻ t in Set.Ioo c (c + 1),
              K * (ENNReal.ofReal |g t| ^ p.toReal + CB) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact hpt t ht
        _ = K * ∫⁻ t in Set.Ioo c (c + 1),
              (ENNReal.ofReal |g t| ^ p.toReal + CB) :=
            lintegral_const_mul K (f := fun t : ℝ =>
              ENNReal.ofReal |g t| ^ p.toReal + CB) (hm1.add measurable_const)
        _ = K * (A + CB) := by
            rw [hA]
            rw [lintegral_add_left (f := fun t : ℝ => ENNReal.ofReal |g t| ^ p.toReal)
              (g := fun _ => CB) hm1]
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
              show (c + 1) - c = 1 by ring]
            simp
    -- 常数放大 `K ≤ K + K*K`
    have hsum : ∫⁻ t in Set.Ioo c (c + 1),
        (ENNReal.ofReal |g t| ^ p.toReal + ENNReal.ofReal |deriv g t| ^ p.toReal)
        = A + CB := by
      rw [hA, hCB, lintegral_add_left hm1]
    refine hstep.trans ?_
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (le_add_right le_rfl) (by positivity)

/-!
# 临时开发文件 2（最终合并回 `Trace.lean`）
-/




/-! ## 基本恒等式 -/

/-- 图形参数化的基点分解：`γ t = bndPoint i 0 t + f(bndPoint i 0 t) • eᵢ`。 -/
theorem traceGraphParam_eq_base (i : Fin (m + 1)) (f : traceRn (m + 1) → ℝ)
    (t : traceRn m) :
    traceGraphParam i f t
      = bndPoint (n := m) i 0 t.ofLp
        + (f (bndPoint (n := m) i 0 t.ofLp)) • bndAxisDir i := by
  rw [traceGraphParam_apply, bndPoint_eq_base_add]

/-- `f` 在坐标卡上只依赖切向坐标。 -/
theorem traceChart_f_base {i : Fin (m + 1)} {f : traceRn (m + 1) → ℝ}
    (hfinv : ∀ (y : traceRn (m + 1)) (s : ℝ), f (y + s • bndAxisDir i) = f y)
    (u : ℝ) (t : traceRn m) :
    f (bndPoint (n := m) i u t.ofLp) = f (bndPoint (n := m) i 0 t.ofLp) := by
  rw [bndPoint_eq_base_add]
  exact hfinv _ u

/-- 单位向量：`e.symm eᵢ` 的范数为 `1`。 -/
theorem traceChart_norm_symm_axis (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) :
    ‖e.symm (bndAxisDir i)‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map]
  simp [bndAxisDir]

/-- 复合仿射道路的导数：`d/du g (a + u • v) = (Dg (a + u • v)) v`。 -/
theorem trace_deriv_affine_comp {g : traceRn (m + 1) → ℝ} (hg : ContDiff ℝ 1 g)
    (a v : traceRn (m + 1)) (u : ℝ) :
    deriv (fun s : ℝ => g (a + s • v)) u = (fderiv ℝ g (a + u • v)) v := by
  have h1 : HasDerivAt (fun s : ℝ => a + s • v) v u := by
    simpa using ((hasDerivAt_id u).smul_const v).const_add a
  have h2 : HasDerivAt (fun s : ℝ => g (a + s • v))
      ((fderiv ℝ g (a + u • v)) v) u :=
    (hg.differentiable (by simp) (a + u • v)).hasFDerivAt.comp_hasDerivAt u h1
  exact h2.deriv

/-- **算子范数被各方向偏导数之和控制**：`‖fderiv g z‖ ≤ Σ_j |D_j g z|`。 -/
theorem trace_norm_fderiv_le_sum {g : traceRn (m + 1) → ℝ} (z : traceRn (m + 1)) :
    ‖fderiv ℝ g z‖ ≤ ∑ j : Fin (m + 1), |iterDeriv g [j] z| := by
  have hiter : ∀ j : Fin (m + 1),
      iterDeriv g [j] z = (fderiv ℝ g z) (EuclideanSpace.single j 1) := by
    intro j
    simp [iterDeriv]
  rw [show (∑ j : Fin (m + 1), |iterDeriv g [j] z|)
      = ∑ j : Fin (m + 1), |(fderiv ℝ g z) (EuclideanSpace.single j 1)| from
    Finset.sum_congr rfl fun j _ => by rw [hiter j]]
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun w => ?_)
  have hw : w = ∑ l : Fin (m + 1), w.ofLp l • EuclideanSpace.single l 1 := by
    simpa using ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr w).symm
  have hkey : (fderiv ℝ g z) w
      = ∑ l : Fin (m + 1), w.ofLp l * (fderiv ℝ g z) (EuclideanSpace.single l 1) := by
    conv_lhs => rw [hw]
    rw [_root_.map_sum]
    simp [ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [hkey, Real.norm_eq_abs]
  calc |∑ l : Fin (m + 1), w.ofLp l * (fderiv ℝ g z) (EuclideanSpace.single l 1)|
      ≤ ∑ l : Fin (m + 1), |w.ofLp l * (fderiv ℝ g z) (EuclideanSpace.single l 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin (m + 1), ‖w‖ * |(fderiv ℝ g z) (EuclideanSpace.single l 1)| := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        simpa using PiLp.norm_apply_le (x := w) (i := l)
    _ = ‖w‖ * (∑ l : Fin (m + 1), |(fderiv ℝ g z) (EuclideanSpace.single l 1)|) :=
        (Finset.mul_sum ..).symm
    _ = (∑ l : Fin (m + 1), |(fderiv ℝ g z) (EuclideanSpace.single l 1)|) * ‖w‖ :=
        mul_comm ..

/-- 方向导数被各坐标偏导数之和控制（含算子范数）。 -/
theorem trace_abs_fderiv_apply_le {g : traceRn (m + 1) → ℝ} {z : traceRn (m + 1)}
    {v : traceRn (m + 1)} (hv : ‖v‖ ≤ 1) :
    |(fderiv ℝ g z) v| ≤ ∑ j : Fin (m + 1), |iterDeriv g [j] z| := by
  have h1 : |(fderiv ℝ g z) v| ≤ ‖fderiv ℝ g z‖ * ‖v‖ := by
    simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ g z) v
  have h2 : ‖fderiv ℝ g z‖ * ‖v‖ ≤ ‖fderiv ℝ g z‖ := by
    calc ‖fderiv ℝ g z‖ * ‖v‖ ≤ ‖fderiv ℝ g z‖ * 1 := by
          refine mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ = ‖fderiv ℝ g z‖ := mul_one _
  exact (h1.trans h2).trans (trace_norm_fderiv_le_sum z)

/-- **和式的 `q` 次幂被各项 `q` 次幂之和控制**（`q ≥ 1`，有限和）。 -/
theorem trace_sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {q : ℝ} (hq : 1 ≤ q) :
    ∑ i ∈ s, f i ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hq)

/-- **单项的方向导数 `q` 次幂被 `Σ_j |D_j g|^q` 控制**。 -/
theorem trace_abs_fderiv_apply_rpow_le {g : traceRn (m + 1) → ℝ} {z : traceRn (m + 1)}
    {v : traceRn (m + 1)} (hv : ‖v‖ ≤ 1) {q : ℝ} (hq : 1 ≤ q) :
    ENNReal.ofReal |(fderiv ℝ g z) v| ^ q
      ≤ ((m + 1 : ℕ) : ℝ≥0∞) ^ (q - 1) *
          ∑ j : Fin (m + 1), ENNReal.ofReal (|iterDeriv g [j] z| ^ q) := by
  have h1 : |(fderiv ℝ g z) v| ≤ ∑ j : Fin (m + 1), |iterDeriv g [j] z| :=
    trace_abs_fderiv_apply_le hv
  have h2 : ENNReal.ofReal |(fderiv ℝ g z) v| ^ q
      ≤ ENNReal.ofReal (∑ j : Fin (m + 1), |iterDeriv g [j] z|) ^ q := by
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) (by linarith)
  have h3 : ENNReal.ofReal (∑ j : Fin (m + 1), |iterDeriv g [j] z|)
      = ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro j _
    exact abs_nonneg _
  have h5 : (∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ q)
      = ∑ j : Fin (m + 1), ENNReal.ofReal (|iterDeriv g [j] z| ^ q) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
  refine h2.trans ?_
  rw [h3]
  calc (∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z|) ^ q
      ≤ ((Finset.univ : Finset (Fin (m + 1))).card : ℝ≥0∞) ^ (q - 1) *
          ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ q :=
        ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin (m + 1)))
          (fun j => ENNReal.ofReal |iterDeriv g [j] z|) hq
    _ = ((m + 1 : ℕ) : ℝ≥0∞) ^ (q - 1) *
          ∑ j : Fin (m + 1), ENNReal.ofReal (|iterDeriv g [j] z| ^ q) := by
        rw [h5, Finset.card_univ, Fintype.card_fin]

/-!
# 临时开发文件 3（最终合并回 `Trace.lean`）
-/




/-! ## 测度保持映射下的像积分（一般引理） -/

/-- **测度保持双射下的像积分**：若 `Φinv` 是 `Φ` 的双侧逆且可测，则
`∫_{p ∈ R} H(Φ p) = ∫_{z ∈ Φ '' R} H z`。 -/
theorem trace_lintegral_image_of_measurePreserving
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    {Φ : α → β} {Φinv : β → α}
    (hΦ : MeasurePreserving Φ μ ν) (hleft : ∀ p, Φinv (Φ p) = p)
    (hright : ∀ z, Φ (Φinv z) = z) (hΦinv : Measurable Φinv)
    {H : β → ℝ≥0∞} (hH : Measurable H) {R : Set α} (hR : MeasurableSet R) :
    ∫⁻ p in R, H (Φ p) ∂μ = ∫⁻ z in Φ '' R, H z ∂ν := by
  have hinj : Function.Injective Φ := fun a b hab => by
    have h := congrArg Φinv hab
    rwa [hleft a, hleft b] at h
  have himg : Φ '' R = Φinv ⁻¹' R := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [Set.mem_preimage, hleft p]
      exact hp
    · intro hz
      rw [Set.mem_preimage] at hz
      exact ⟨Φinv z, hz, hright z⟩
  have hRimg : MeasurableSet (Φ '' R) := by
    rw [himg]
    exact hR.preimage hΦinv
  have hpre : Φ ⁻¹' (Φ '' R) = R := Set.preimage_image_eq R hinj
  set G : β → ℝ≥0∞ := (Φ '' R).indicator H with hG
  have hGmeas : Measurable G := hH.indicator hRimg
  have hind : R.indicator (fun p => H (Φ p)) = fun p => G (Φ p) := by
    funext p
    by_cases hp : p ∈ R
    · have hmem : Φ p ∈ Φ '' R := Set.mem_image_of_mem Φ hp
      rw [Set.indicator_of_mem hp, hG, Set.indicator_of_mem hmem]
    · have hmem : Φ p ∉ Φ '' R := fun h => hp (hpre ▸ Set.mem_preimage.mpr h)
      rw [Set.indicator_of_notMem hp, hG, Set.indicator_of_notMem hmem]
  calc ∫⁻ p in R, H (Φ p) ∂μ
      = ∫⁻ p, R.indicator (fun p => H (Φ p)) p ∂μ :=
        (lintegral_indicator hR (f := fun p => H (Φ p))).symm
    _ = ∫⁻ p, G (Φ p) ∂μ := by rw [hind]
    _ = ∫⁻ z, G z ∂(Measure.map Φ μ) :=
        (lintegral_map (f := G) (g := Φ) hGmeas hΦ.measurable).symm
    _ = ∫⁻ z, G z ∂ν := by rw [hΦ.map_eq]
    _ = ∫⁻ z in Φ '' R, H z ∂ν := by
        rw [hG]
        exact lintegral_indicator hRimg (f := H)

/-! ## 坐标卡的含法向参数化 -/

/-- 坐标卡的含法向参数化：`(t, u) ↦ e.symm (bndPoint i u t)`（`t` 切向、`u` 法向）。 -/
noncomputable def traceChartParam (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (p : traceRn m × ℝ) : traceRn (m + 1) :=
  e.symm (bndPoint (n := m) i p.2 p.1.ofLp)

/-- `traceChartParam` 的逆。 -/
noncomputable def traceChartParamInv (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (z : traceRn (m + 1)) : traceRn m × ℝ :=
  (WithLp.toLp 2 (bndSplitEquiv (n := m) i (e z)).2, (bndSplitEquiv (n := m) i (e z)).1)

@[simp] theorem traceChartParam_apply (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (p : traceRn m × ℝ) :
    traceChartParam i e p = e.symm (bndPoint (n := m) i p.2 p.1.ofLp) := rfl

@[simp] theorem traceChartParamInv_apply (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (z : traceRn (m + 1)) :
    traceChartParamInv i e z
      = (WithLp.toLp 2 (bndSplitEquiv (n := m) i (e z)).2,
          (bndSplitEquiv (n := m) i (e z)).1) := rfl

/-- `bndSplitEquiv` 与 `bndPoint` 的配对关系。 -/
theorem bndSplitEquiv_bndPoint (i : Fin (m + 1)) (u : ℝ) (y : bndParam m) :
    bndSplitEquiv (n := m) i (bndPoint (n := m) i u y) = (u, y) := by
  rw [bndSplitEquiv_apply]
  refine Prod.ext ?_ ?_
  · simp
  · funext j
    simp

/-- `(bndSplitEquiv i).symm` 的显式公式。 -/
theorem bndSplitEquiv_symm_eq (i : Fin (m + 1)) :
    (⇑(bndSplitEquiv (n := m) i).symm : ℝ × bndParam m → traceRn (m + 1))
      = fun q => bndPoint (n := m) i q.1 q.2 := by
  funext q
  rcases q with ⟨t, y⟩
  exact bndSplitEquiv_symm_apply i t y

/-- `bndPoint` 是 `bndSplitEquiv` 的逆（配对形式）。 -/
theorem bndPoint_bndSplitEquiv (i : Fin (m + 1)) (w : traceRn (m + 1)) :
    bndPoint (n := m) i (bndSplitEquiv (n := m) i w).1 (bndSplitEquiv (n := m) i w).2 = w := by
  rw [bndSplitEquiv_apply]
  convert bndPoint_self_removeNth (m := m) i w using 2
  ext j
  rfl

theorem traceChartParamInv_traceChartParam (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (p : traceRn m × ℝ) :
    traceChartParamInv i e (traceChartParam i e p) = p := by
  obtain ⟨t, u⟩ := p
  simp only [traceChartParam_apply, traceChartParamInv_apply,
    LinearIsometryEquiv.apply_symm_apply, bndSplitEquiv_bndPoint, WithLp.toLp_ofLp]

theorem traceChartParam_traceChartParamInv (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (z : traceRn (m + 1)) :
    traceChartParam i e (traceChartParamInv i e z) = z := by
  simp only [traceChartParam_apply, traceChartParamInv_apply, WithLp.ofLp_toLp,
    bndPoint_bndSplitEquiv, LinearIsometryEquiv.symm_apply_apply]

theorem measurable_traceChartParam (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) :
    Measurable (traceChartParam (m := m) i e) := by
  have hsplit : Measurable fun q : ℝ × bndParam m => bndPoint (n := m) i q.1 q.2 := by
    have h := (bndSplitEquiv (n := m) i).symm.measurable
    rw [bndSplitEquiv_symm_eq] at h
    exact h
  have hofLp : Measurable fun t : traceRn m => t.ofLp :=
    (PiLp.volume_preserving_ofLp (Fin m)).measurable
  have hpair : Measurable fun p : traceRn m × ℝ => (p.2, p.1.ofLp) :=
    measurable_snd.prodMk (hofLp.comp measurable_fst)
  exact e.symm.continuous.measurable.comp (hsplit.comp hpair)

theorem measurable_traceChartParamInv (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) :
    Measurable (traceChartParamInv (m := m) i e) := by
  have h1 : Measurable fun z : traceRn (m + 1) => bndSplitEquiv (n := m) i (e z) :=
    (bndSplitEquiv (n := m) i).measurable.comp e.continuous.measurable
  have h2 : Measurable fun z : traceRn (m + 1) => (bndSplitEquiv (n := m) i (e z)).2 :=
    measurable_snd.comp h1
  have h3 : Measurable fun z : traceRn (m + 1) => (bndSplitEquiv (n := m) i (e z)).1 :=
    measurable_fst.comp h1
  exact (PiLp.volume_preserving_toLp (Fin m)).measurable.comp h2 |>.prodMk h3

theorem measurePreserving_traceChartParam (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) :
    MeasurePreserving (traceChartParam (m := m) i e) (volume.prod volume) volume := by
  have hsplit : MeasurePreserving (fun q : ℝ × bndParam m => bndPoint (n := m) i q.1 q.2)
      (volume.prod volume) volume := by
    have h := MeasurePreserving.symm (bndSplitEquiv (n := m) i)
      (bnd_measurePreserving_split (n := m) i)
    rw [bndSplitEquiv_symm_eq] at h
    exact h
  have hofLp : MeasurePreserving (fun t : traceRn m => t.ofLp) volume volume :=
    PiLp.volume_preserving_ofLp (Fin m)
  have hpair : MeasurePreserving (fun p : traceRn m × ℝ => (p.1.ofLp, p.2))
      (volume.prod volume) (volume.prod volume) :=
    hofLp.prod (MeasurePreserving.id (volume : Measure ℝ))
  have hswap : MeasurePreserving (Prod.swap : bndParam m × ℝ → ℝ × bndParam m)
      (volume.prod volume) (volume.prod volume) := measurePreserving_swap
  have hiso : MeasurePreserving (fun z : traceRn (m + 1) => e.symm z) volume volume :=
    LinearIsometryEquiv.measurePreserving e.symm
  have hcomp := hiso.comp (hsplit.comp (hswap.comp hpair))
  have hfun : ((fun z : traceRn (m + 1) => e.symm z)
        ∘ (fun q : ℝ × bndParam m => bndPoint (n := m) i q.1 q.2)
        ∘ Prod.swap ∘ (fun p : traceRn m × ℝ => (p.1.ofLp, p.2)))
      = traceChartParam (m := m) i e := by
    funext p
    simp [traceChartParam, Function.comp]
  rw [hfun] at hcomp
  exact hcomp

/-!
# 临时开发文件 4（最终合并回 `Trace.lean`）
-/




set_option maxHeartbeats 4000000 in
/-- **单张坐标卡上的「参数 → 内部积分」估计**（Evans §5.5 Step 2 的局部核心）。

设 `e` 把 `U ∩ ball x r` 拉平成造形 `{f < ·ᵢ}`（`f` 沿 `eᵢ` 不变），且 `s + 1 ≤ r`。
则参数空间上的迹积分被 `U ∩ ball x r` 上的 `(|g|^q + Σ_j |D_j g|^q)` 控制。

证明：对每个参数点 `t`，沿法向 `e.symm eᵢ` 用一元 FTC（`trace_one_dim_trace_unit`），
把边界值换成法向单位区间上的积分；再对 `t` 积分，用 Tonelli 把 `(t, u)` 上的积分
化为 `R` 上的积分；最后用**测度保持参数化** `traceChartParam` 把 `R` 的像送回 `U` 内。 -/
theorem trace_param_le_interior
    {U : Set (traceRn (m + 1))} {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)}
    {r s : ℝ} {f : traceRn (m + 1) → ℝ} {x : traceRn (m + 1)}
    (hf : ContDiff ℝ 1 f)
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • bndAxisDir i) = f y)
    (hU : e '' (U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | f y < y i} ∩ Metric.ball (e x) r)
    (hsr : s + 1 ≤ r)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {g : traceRn (m + 1) → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∫⁻ t in (traceGraphParam (m := m) i f) ⁻¹'
            ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) s),
          ENNReal.ofReal |g (e.symm (traceGraphParam (m := m) i f t))| ^ p.toReal ∂volume
        ≤ C * ∫⁻ z in U ∩ Metric.ball x r,
            (ENNReal.ofReal |g z| ^ p.toReal
              + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal) ∂volume := by
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hq0 : 0 ≤ p.toReal := le_trans zero_le_one hq1
  obtain ⟨C₁, hC₁top, hC₁⟩ := trace_one_dim_trace_unit hp hptop
  set C₂ : ℝ≥0∞ := ((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) with hC₂
  have hC₂top : C₂ < ⊤ := by
    rw [hC₂]
    exact ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp)
  have h1C₂top : (1 + C₂) < ⊤ := by
    rw [ENNReal.add_lt_top]
    exact ⟨by simp, hC₂top⟩
  set γ : traceRn m → traceRn (m + 1) := traceGraphParam (m := m) i f with hγ
  set F : traceRn m → ℝ := fun t => f (bndPoint (n := m) i 0 t.ofLp) with hF
  set vv : traceRn (m + 1) := e.symm (bndAxisDir i) with hvv
  have hvv1 : ‖vv‖ = 1 := traceChart_norm_symm_axis i e
  set T : Set (traceRn m) :=
    γ ⁻¹' ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) s) with hT
  set R : Set (traceRn m × ℝ) :=
    {pt | pt.1 ∈ T ∧ F pt.1 < pt.2 ∧ pt.2 < F pt.1 + 1} with hR
  set G : traceRn (m + 1) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal |g z| ^ p.toReal
      + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal with hG
  set H : traceRn (m + 1) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal |g z| ^ p.toReal
      + C₂ * ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal with hH
  -- 连续性与可测性
  have hγcont : Continuous γ := by
    rw [hγ]
    exact continuous_traceGraphParam hf.continuous
  have hFmeas : Measurable F := by
    rw [hF]
    exact hf.continuous.measurable.comp
      ((measurable_bndPoint (n := m) (i := i) 0).comp
        (PiLp.volume_preserving_ofLp (Fin m)).measurable)
  have hrange : Set.range γ ⊆ {y : traceRn (m + 1) | y i = f y} := by
    rw [hγ, traceGraphParam_range hfinv]
  have hTeq : T = γ ⁻¹' Metric.ball (e x) s := by
    rw [hT]
    ext t
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨hrange (Set.mem_range_self t), h⟩
  have hTmeas : MeasurableSet T := by
    rw [hTeq]
    exact Metric.isOpen_ball.measurableSet.preimage hγcont.measurable
  have hRmeas : MeasurableSet R := by
    rw [hR]
    have h1 : MeasurableSet {pt : traceRn m × ℝ | pt.1 ∈ T} := hTmeas.preimage measurable_fst
    have hFm : Measurable fun pt : traceRn m × ℝ => F pt.1 := hFmeas.comp measurable_fst
    have h2 : MeasurableSet {pt : traceRn m × ℝ | F pt.1 < pt.2} :=
      measurableSet_lt hFm measurable_snd
    have h3 : MeasurableSet {pt : traceRn m × ℝ | pt.2 < F pt.1 + 1} :=
      measurableSet_lt measurable_snd (hFm.add_const 1)
    exact h1.inter (h2.inter h3)
  have hAmeas : Measurable fun z : traceRn (m + 1) => ENNReal.ofReal |g z| ^ p.toReal :=
    ENNReal.continuous_rpow_const.measurable.comp
      (Measurable.ennreal_ofReal hg.continuous.abs.measurable)
  have hSmeas : Measurable fun z : traceRn (m + 1) =>
      ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal := by
    refine Finset.measurable_sum _ fun j _ => ?_
    have hcont : Continuous (iterDeriv g [j]) := by
      have hjeq : iterDeriv g [j]
          = fun z : traceRn (m + 1) => (fderiv ℝ g z) (EuclideanSpace.single j 1) := by
        funext z; simp [iterDeriv]
      rw [hjeq]
      exact (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ENNReal.continuous_rpow_const.measurable.comp
      (Measurable.ennreal_ofReal hcont.abs.measurable)
  have hGfun : G = (fun z : traceRn (m + 1) => ENNReal.ofReal |g z| ^ p.toReal)
      + (fun z : traceRn (m + 1) =>
          ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal) := by
    rw [hG]
    funext z
    rw [Pi.add_apply]
  have hHfun : H = (fun z : traceRn (m + 1) => ENNReal.ofReal |g z| ^ p.toReal)
      + (C₂ • fun z : traceRn (m + 1) =>
          ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal) := by
    rw [hH]
    funext z
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hGmeas : Measurable G := hGfun ▸ hAmeas.add hSmeas
  have hHmeas : Measurable H := hHfun ▸ hAmeas.add (measurable_const.smul hSmeas)
  -- 逐点界
  have hpoint : ∀ t ∈ T, ENNReal.ofReal |g (e.symm (γ t))| ^ p.toReal
      ≤ C₁ * ∫⁻ u in Set.Ioo (F t) (F t + 1),
          H (traceChartParam (m := m) i e (t, u)) := by
    intro t _
    set a : traceRn (m + 1) := e.symm (bndPoint (n := m) i 0 t.ofLp) with ha
    have hγt : γ t = bndPoint (n := m) i (F t) t.ofLp := by
      rw [hγ, hF]
      exact traceGraphParam_apply i f t
    have hbase : ∀ u : ℝ, e.symm (bndPoint (n := m) i u t.ofLp) = a + u • vv := by
      intro u
      rw [bndPoint_eq_base_add, map_add, map_smul]
    have hchart : ∀ u : ℝ, traceChartParam (m := m) i e (t, u) = a + u • vv := by
      intro u
      rw [traceChartParam_apply]
      exact hbase u
    have hcd : ContDiff ℝ 1 (fun u : ℝ => g (a + u • vv)) := by
      have h1 : ContDiff ℝ 1 (fun u : ℝ => a + u • vv) := by fun_prop
      exact hg.comp h1
    have h1 := hC₁ (fun u : ℝ => g (a + u • vv)) (F t) hcd
    have hLHS : g (a + F t • vv) = g (e.symm (γ t)) := by
      rw [← hbase (F t), ← hγt]
    rw [hLHS] at h1
    have hderiv : ∀ u : ℝ, deriv (fun s : ℝ => g (a + s • vv)) u
        = (fderiv ℝ g (a + u • vv)) vv := fun u => trace_deriv_affine_comp hg a vv u
    have hHle : ∀ u : ℝ,
        ENNReal.ofReal |g (a + u • vv)| ^ p.toReal
          + ENNReal.ofReal |deriv (fun s : ℝ => g (a + s • vv)) u| ^ p.toReal
        ≤ H (traceChartParam (m := m) i e (t, u)) := by
      intro u
      simp only [hderiv u, hchart u, hH]
      have hb : ENNReal.ofReal |(fderiv ℝ g (a + u • vv)) vv| ^ p.toReal
          ≤ C₂ * ∑ j : Fin (m + 1),
              ENNReal.ofReal |iterDeriv g [j] (a + u • vv)| ^ p.toReal := by
        have hb0 := trace_abs_fderiv_apply_rpow_le (m := m) (g := g) (z := a + u • vv)
          (v := vv) (le_of_eq hvv1) hq1
        have hsum : (∑ j : Fin (m + 1),
              ENNReal.ofReal (|iterDeriv g [j] (a + u • vv)| ^ p.toReal))
            = ∑ j : Fin (m + 1),
                ENNReal.ofReal |iterDeriv g [j] (a + u • vv)| ^ p.toReal := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0).symm
        rw [hsum, ← hC₂] at hb0
        exact hb0
      exact add_le_add le_rfl hb
    calc ENNReal.ofReal |g (e.symm (γ t))| ^ p.toReal
        ≤ C₁ * ∫⁻ u in Set.Ioo (F t) (F t + 1),
            (ENNReal.ofReal |g (a + u • vv)| ^ p.toReal
              + ENNReal.ofReal |deriv (fun s : ℝ => g (a + s • vv)) u| ^ p.toReal) := h1
      _ ≤ C₁ * ∫⁻ u in Set.Ioo (F t) (F t + 1),
            H (traceChartParam (m := m) i e (t, u)) := by
          refine mul_le_mul_of_nonneg_left ?_ (bot_le : (0 : ℝ≥0∞) ≤ _)
          exact lintegral_mono hHle
  -- 对 `t` 积分
  have hstep2 : ∫⁻ t in T, ENNReal.ofReal |g (e.symm (γ t))| ^ p.toReal
      ≤ C₁ * ∫⁻ t in T,
          ∫⁻ u in Set.Ioo (F t) (F t + 1), H (traceChartParam (m := m) i e (t, u)) := by
    calc ∫⁻ t in T, ENNReal.ofReal |g (e.symm (γ t))| ^ p.toReal
        ≤ ∫⁻ t in T, C₁ * ∫⁻ u in Set.Ioo (F t) (F t + 1),
            H (traceChartParam (m := m) i e (t, u)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hTmeas] with t ht
          exact hpoint t ht
      _ = C₁ * ∫⁻ t in T,
            ∫⁻ u in Set.Ioo (F t) (F t + 1), H (traceChartParam (m := m) i e (t, u)) := by
          rw [lintegral_const_mul' C₁
            (fun t => ∫⁻ u in Set.Ioo (F t) (F t + 1), H (traceChartParam (m := m) i e (t, u)))
            hC₁top.ne]
  -- Tonelli：`(t, u)` 积分 = `R` 上的积分
  have hΦmeas : Measurable (traceChartParam (m := m) i e) := measurable_traceChartParam i e
  have hstep3 : ∫⁻ t in T, ∫⁻ u in Set.Ioo (F t) (F t + 1),
        H (traceChartParam (m := m) i e (t, u))
      = ∫⁻ pt in R, H (traceChartParam (m := m) i e pt) := by
    have hΨmeas : Measurable fun pt : traceRn m × ℝ =>
        R.indicator (fun pt => H (traceChartParam (m := m) i e pt)) pt :=
      (hHmeas.comp hΦmeas).indicator hRmeas
    rw [← lintegral_indicator hTmeas, ← lintegral_indicator hRmeas]
    rw [show (volume : Measure (traceRn m × ℝ)) = volume.prod volume from rfl]
    rw [lintegral_prod _ hΨmeas.aemeasurable]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ T
    · rw [Set.indicator_of_mem ht]
      have hinner : (fun u : ℝ =>
            R.indicator (fun pt : traceRn m × ℝ => H (traceChartParam (m := m) i e pt)) (t, u))
          = (Set.Ioo (F t) (F t + 1)).indicator
              (fun u => H (traceChartParam (m := m) i e (t, u))) := by
        funext u
        by_cases hu : u ∈ Set.Ioo (F t) (F t + 1)
        · have hmemR : (t, u) ∈ R := by
            rw [hR]
            exact ⟨ht, hu.1, hu.2⟩
          rw [Set.indicator_of_mem hmemR, Set.indicator_of_mem hu]
        · have hnotR : (t, u) ∉ R := by
            rw [hR]
            exact fun hcon => hu ⟨hcon.2.1, hcon.2.2⟩
          rw [Set.indicator_of_notMem hnotR, Set.indicator_of_notMem hu]
      rw [hinner, lintegral_indicator measurableSet_Ioo]
    · rw [Set.indicator_of_notMem ht]
      have hzero : (fun u : ℝ =>
          R.indicator (fun pt : traceRn m × ℝ => H (traceChartParam (m := m) i e pt)) (t, u))
          = 0 := by
        funext u
        rw [Pi.zero_apply]
        have hnotR : (t, u) ∉ R := by
          rw [hR]
          exact fun hcon => ht hcon.1
        exact Set.indicator_of_notMem hnotR _
      rw [hzero]
      exact (lintegral_zero (μ := volume)).symm
  -- 测度保持参数化：`R` 上的积分 = 像上的积分
  have htrans : ∫⁻ pt in R, H (traceChartParam (m := m) i e pt)
      = ∫⁻ z in traceChartParam (m := m) i e '' R, H z :=
    trace_lintegral_image_of_measurePreserving (measurePreserving_traceChartParam i e)
      (traceChartParamInv_traceChartParam i e) (traceChartParam_traceChartParamInv i e)
      (measurable_traceChartParamInv i e) hHmeas hRmeas
  -- 像落在 `U ∩ ball x r` 内
  have hsub : traceChartParam (m := m) i e '' R ⊆ U ∩ Metric.ball x r := by
    rintro z ⟨pt, hpt, rfl⟩
    obtain ⟨hptT, hpt1, hpt2⟩ := hpt
    rw [traceChartParam_apply]
    have hfval : f (bndPoint (n := m) i pt.2 pt.1.ofLp) = F pt.1 :=
      traceChart_f_base hfinv pt.2 pt.1
    have hγpt : γ pt.1 = bndPoint (n := m) i (F pt.1) pt.1.ofLp := by
      rw [hγ, hF]
      exact traceGraphParam_apply i f pt.1
    have hballe : γ pt.1 ∈ Metric.ball (e x) s := by
      have h := hptT
      rw [hTeq] at h
      exact h
    have hshape : bndPoint (n := m) i pt.2 pt.1.ofLp ∈ {y : traceRn (m + 1) | f y < y i} := by
      simp only [Set.mem_ofPred_eq]
      rw [hfval, bndPoint_apply_same]
      exact hpt1
    have hball : bndPoint (n := m) i pt.2 pt.1.ofLp ∈ Metric.ball (e x) r := by
      rw [Metric.mem_ball]
      have hdist1 : dist (bndPoint (n := m) i pt.2 pt.1.ofLp)
            (bndPoint (n := m) i (F pt.1) pt.1.ofLp) = |pt.2 - F pt.1| := by
        rw [bndPoint_eq_add (n := m) i (F pt.1) pt.2 pt.1.ofLp, dist_eq_norm]
        have hsub' : bndPoint (n := m) i (F pt.1) pt.1.ofLp + (pt.2 - F pt.1) • bndAxisDir i
            - bndPoint (n := m) i (F pt.1) pt.1.ofLp
            = (pt.2 - F pt.1) • bndAxisDir i := by abel
        rw [hsub', norm_smul, Real.norm_eq_abs]
        simp [bndAxisDir]
      have htrian : dist (bndPoint (n := m) i pt.2 pt.1.ofLp) (e x)
          ≤ dist (bndPoint (n := m) i pt.2 pt.1.ofLp) (γ pt.1) + dist (γ pt.1) (e x) :=
        dist_triangle _ _ _
      rw [hγpt, hdist1] at htrian
      have h2 : dist (bndPoint (n := m) i (F pt.1) pt.1.ofLp) (e x) < s :=
        Metric.mem_ball.mp hballe
      have h3 : |pt.2 - F pt.1| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      linarith
    have hmem : bndPoint (n := m) i pt.2 pt.1.ofLp ∈ e '' (U ∩ Metric.ball x r) := by
      rw [hU]
      exact ⟨hshape, hball⟩
    obtain ⟨w, hw, hwe⟩ := hmem
    rw [← hwe, LinearIsometryEquiv.symm_apply_apply]
    exact hw
  -- 内部积分放大到 `G`
  have hHG : ∀ z : traceRn (m + 1), H z ≤ (1 + C₂) * G z := by
    intro z
    have hHval : H z = ENNReal.ofReal |g z| ^ p.toReal
        + C₂ * ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal := rfl
    have hGval : G z = ENNReal.ofReal |g z| ^ p.toReal
        + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal := rfl
    rw [hHval, hGval]
    set A : ℝ≥0∞ := ENNReal.ofReal |g z| ^ p.toReal with hA2
    set S : ℝ≥0∞ := ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal with hS2
    have h1 : A ≤ A + S := le_add_right le_rfl
    have h2 : C₂ * S ≤ C₂ * (A + S) := mul_le_mul_of_nonneg_left (le_add_left le_rfl) bot_le
    calc A + C₂ * S ≤ (A + S) + C₂ * (A + S) := add_le_add h1 h2
      _ = (1 + C₂) * (A + S) := by rw [add_mul, one_mul]
  -- 组装
  refine ⟨C₁ * (1 + C₂), ENNReal.mul_lt_top hC₁top h1C₂top, ?_⟩
  calc ∫⁻ t in T, ENNReal.ofReal |g (e.symm (γ t))| ^ p.toReal
      ≤ C₁ * ∫⁻ t in T,
          ∫⁻ u in Set.Ioo (F t) (F t + 1), H (traceChartParam (m := m) i e (t, u)) := hstep2
    _ = C₁ * ∫⁻ z in traceChartParam (m := m) i e '' R, H z := by rw [hstep3, htrans]
    _ ≤ C₁ * ∫⁻ z in U ∩ Metric.ball x r, H z := by
        refine mul_le_mul_of_nonneg_left ?_ (bot_le : (0 : ℝ≥0∞) ≤ _)
        exact lintegral_mono_set hsub
    _ ≤ C₁ * ∫⁻ z in U ∩ Metric.ball x r, (1 + C₂) * G z := by
        refine mul_le_mul_of_nonneg_left ?_ (bot_le : (0 : ℝ≥0∞) ≤ _)
        exact lintegral_mono hHG
    _ = C₁ * (1 + C₂) * ∫⁻ z in U ∩ Metric.ball x r, G z := by
        have hcm : ∫⁻ z in U ∩ Metric.ball x r, (1 + C₂) * G z
            = (1 + C₂) * ∫⁻ z in U ∩ Metric.ball x r, G z :=
          lintegral_const_mul' (1 + C₂) G h1C₂top.ne
        rw [hcm, mul_assoc]

/-! ### 有限覆盖下的曲面测度次可加性（全局求和的第一步） -/

set_option maxHeartbeats 800000 in
/-- **有限覆盖下的曲面测度次可加性**：若 `frontier U ⊆ ⋃ k, B k`（`k` 取遍有限类型），则
`∫_{∂U} h dσ ≤ Σ_k ∫_{∂U ∩ B_k} h dσ`（`σ = ℋⁿ⁻¹⌊∂U`）。

这是把单卡估计拼成全局迹估计的**纯测度论**一步：只需有限并的次可加性
（`lintegral_iUnion_le`，Mathlib 的 `lintegral_finset_sum` 不存在，故用
`tsum` 版本 + `tsum_fintype`），不涉及任何几何。 -/
theorem trace_lintegral_le_sum_cover {U : Set (traceRn n)} {κ : Type*} [Fintype κ]
    (B : κ → Set (traceRn n)) (hcover : frontier U ⊆ ⋃ k, B k)
    {h : traceRn n → ℝ≥0∞} :
    ∫⁻ z in frontier U, h z ∂(Measure.hausdorffMeasure ((n : ℝ) - 1))
      ≤ ∑ k, ∫⁻ z in frontier U ∩ B k, h z ∂(Measure.hausdorffMeasure ((n : ℝ) - 1)) := by
  have h1 : ∫⁻ z in frontier U, h z ∂(Measure.hausdorffMeasure ((n : ℝ) - 1))
      ≤ ∫⁻ z in ⋃ k, (frontier U ∩ B k), h z ∂(Measure.hausdorffMeasure ((n : ℝ) - 1)) := by
    refine lintegral_mono_set ?_
    intro z hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcover hz)
    exact Set.mem_iUnion.mpr ⟨k, hz, hk⟩
  refine h1.trans ?_
  refine (lintegral_iUnion_le (fun k => frontier U ∩ B k) h).trans ?_
  rw [tsum_fintype]

/-! ## 剩余缺口（精确，2026-11-28 第二轮）

本轮把迹不等式拆成两半（曲面侧 / 内部侧），并**补齐了内部侧的单卡核心**：

1. **已完成（曲面 → 参数）**：`trace_lintegral_chart_le` / `trace_lintegral_frontier_chart_le` /
   `trace_lintegral_frontier_chart_pow_le` 给出
   `∫_{∂U ∩ B_x} |u|^q dσ ≤ C ∫_{param} |u ∘ e⁻¹ ∘ γ|^q`，
   只用层饼公式 + Lipschitz 像估计（`trace_lintegral_image_le_lipschitz`），
   **不需要**精确面积公式。

2. **已完成（参数 → `W^{1,p}(U)` 内部积分，单卡、厚度 `1`）**（本轮新增，见上一节）：

   * `trace_one_dim_trace_unit`：一元迹估计 `|g c|^q ≤ C ∫_{(c,c+1)} (|g|^q + |g'|^q)`。
     证明只用一元 FTC（`trace_ftc_bound_unit`）+ 单位区间上的幂平均
     （`trace_rpow_integral_le_unit`，`ConvexOn.map_integral_le`）。**不需要**紧支撑假设，
     且区间是**单侧**的（这正是半空间所需的形态；
     `BoundaryTools.bnd_one_dim_trace` 的区间是双侧 `(c−1,c+1)`，无法直接用于半空间）。
   * `trace_lintegral_image_of_measurePreserving`：测度保持双射下
     `∫_{p ∈ R} H(Φ p) = ∫_{z ∈ Φ '' R} H z`。
   * `traceChartParam`（`= (t,u) ↦ e⁻¹(bndPoint i u t)`）及其
     `traceChartParamInv`、双向互逆（`traceChartParamInv_traceChartParam`、
     `traceChartParam_traceChartParamInv`）、可测性、**保测性**
     （`measurePreserving_traceChartParam`，由 `bnd_measurePreserving_split`、
     `measurePreserving_swap`、`PiLp.volume_preserving_ofLp`
     `LinearIsometryEquiv.measurePreserving` 复合而成）。
   * `trace_param_le_interior`：**单卡**估计
     `∫_{param} |g(e⁻¹ γ t)|^q ≤ C ∫_{U ∩ B_r} (|g|^q + Σ_j |D_j g|^q)`，
     条件只是 `s + 1 ≤ r`。证明：沿法向 `e⁻¹ eᵢ` 逐点用一元 FTC（区间 `(F t, F t+1)`），
     再对 `t` 积分并用 Tonelli（`lintegral_prod`）把 `(t,u)` 上的积分化为
     `R = {(t,u) : t ∈ T, F t < u < F t + 1}` 上的积分；
     最后用保测参数化把 `R` 的像送回 `U ∩ ball x r`（含 `Φ '' R ⊆ U ∩ ball x r` 的几何验证）。
     **不需要**面积公式、`ContDiffBump` 截断或 `|det DΦ| = 1`：保测性直接由
     `bndSplitEquiv`（Fubini 载体）与等距同构给出。

3. **未完成（把单卡估计拼成全局迹不等式）**：

   * **厚度参数化**：`trace_param_le_interior` 的板厚固定为 `1`（来自 `trace_one_dim_trace_unit`），
     因此要求 `s + 1 ≤ r`；而 `traceIsC1Boundary` 给出的卡半径 `r` 可以任意小。
     修法：把板厚 `1` 换成参数 `δ > 0`（`Set.Ioo (F t) (F t + δ)`），
     一元估计换成
     `|g c|^q ≤ C(δ) ∫_{(c,c+δ)} (|g|^q + |g'|^q)`。
     最省事的路线：对 `G u := g (c + δ u)` 用 `trace_one_dim_trace_unit`（在 `u = 0` 处），
     再用区间伸缩 `intervalIntegral.integral_comp_add_mul`
     （`∫_{0}^{1} F(c+δu) du = δ⁻¹ ∫_{c}^{c+δ} F`）与
     `ofReal_integral_eq_lintegral_ofReal` / `bnd_lintegral_Ioo_eq_Ioc` 把实积分换回 `∫⁻`；
     常数取 `C(δ) = C₁ · (δ⁻¹ + δ^{q-1})`。之后在覆盖中取 `s = δ = r/2` 即可。
   * **有限覆盖求和**：由 `U` 有界（`frontier U ⊆ closure U` 紧）与 `traceIsC1Boundary`
     逐点给的卡，用 `IsCompact.elim_finite_subcover` 取有限覆盖（模式见
     `traceSurfaceMeasure_compact_le`），再用
     `∫_{∂U} h dσ ≤ Σ_k ∫_{∂U ∩ B_k} h dσ`（有限并的次可加性：`lintegral_mono_set`
     + 对 `Finset` 归纳 + `lintegral_add_left`/`lintegral_indicator`；
     Mathlib 没有 `lintegral_finset_sum`）把单卡估计求和。
     结果是 `C^∞(Ū)` 上的迹不等式
     `‖g‖_{L^p(∂U;σ)} ≤ C ‖g‖_{W^{1,p}(U)}`（`1 ≤ p < ∞`）。

4. **未完成（延拓到 `W^{1,p}` 并构造 `traceOperatorCore`）**：
   用 `cbApprox_of_traceIsC1Boundary_one`（`C^∞(Ū)` 稠密）取逼近序列 `uₘ → u`；
   迹不等式给出 `uₘ|_{∂U}` 在 `L^p(σ)` 中 Cauchy，取 a.e. 收敛子列得迹函数。
   为保证 `traceOperatorCore.congr_ae`（**逐函数相等**而非 `a.e.` 相等，`k = 1` 时）
   与 `map_add`/`map_smul`（**逐函数**线性），必须让迹通过一个「`a.e.` 等价类 + 逐点定义的
   线性代表」中间空间来定义，即 Mathlib 的 `MeasureTheory.Lp`
   （其加法在存储代表上逐点定义，故 `⇑(y + z) = ⇑y + ⇑z` 是定义等式）。
   所需三块：
   * `traceClass : (traceRn n → ℝ) → Lp ℝ p σ`（光滑函数上取 `u|_{∂U}` 的类，
     一般 `u` 取逼近序列在完备空间 `Lp` 中的极限）；
   * 独立性（不同逼近序列同极限）与线性性（`traceClass (u+v) = traceClass u + traceClass v`）
     由 `wkpENorm_add_le` + 迹估计的线性性给出；
   * `traceOperatorCore.toFun u is := if is = [] then ⇑(traceClass u) else 0`，
     六个字段逐条验证（`k = 1` 时 `is.length ≤ 0` 只有 `is = []`）。

5. **`k > 1` 与 `p = ⊤`**：`k > 1` 需要逐阶弱导数的迹（对每个 `α` 用 `k = 1` 的结论）；
   `p = ⊤` 需要 `L^∞` 版本的半空间估计（`bnd_trace_inequality` 目前只对 `p < ⊤`）。

**注意**：本轮完成的是第 2 条（内部侧的单卡核心）；第 3 条的分析部分随后在
「板厚 `δ` 的一元迹估计与全局迹不等式」一节中补齐（见下），第 4 条仍是
`traceOperatorCore_nonempty` 尚未关闭的**唯一**剩余原因。
-/

/-! ## 板厚 `δ` 的一元迹估计与全局迹不等式（2026-11-28 第三轮）

本节兑现 `traceOperatorCore_nonempty` 的两个分析前置（任务 1、2）：

1. **板厚参数化**（任务 1，已完成）：把 `trace_one_dim_trace_unit` 的板厚 `1` 换成任意
   `δ > 0`，常数含 `δ⁻¹ + δ^(p-1)`：

   * `trace_one_dim_trace_real_unit`：先取实数形式的单位区间估计
     `|g c|^q ≤ C ∫_c^{c+1} (|g|^q + |g'|^q)`（由 `trace_one_dim_trace_unit` 经
     `toReal` 与 `ofReal_integral_eq_lintegral_ofReal` / `bnd_lintegral_Ioo_eq_Ioc` 换回实积分）；
   * `trace_one_dim_trace_real_delta`：对 `u ↦ g (c + δ u)` 用上式，
     再用 `intervalIntegral.integral_comp_add_mul` 伸缩回 `∫_c^{c+δ}`，
     得常数 `C (δ⁻¹ + δ^(q-1))`；
   * `trace_one_dim_trace_delta`：换回 `∫⁻`（`ENNReal.ofReal` 分配律 + `rpow` 的 `ofReal` 等式）；
   * `trace_param_le_interior_delta`：单卡估计，条件由 `s + 1 ≤ r` 减弱为 `s + δ ≤ r`
     （常数对 `g` 一致），这是覆盖求和所需的形态。

2. **有限覆盖求和**（任务 2，已完成）：得到 `C¹` 函数上的全局迹不等式。

   * `trace_lintegral_chart_le_uniform` / `trace_lintegral_frontier_chart_le_uniform`：
     曲面侧估计的**一致常数**版本（常数与被积函数 `h` 无关，这是与 `u` 无关所必需）；
   * `trace_chart_le_interior`：单卡的「曲面 + 内部」合并估计
     `∫_{∂U ∩ ball x (r/2)} |u|^q dσ ≤ C ∫_U (|u|^q + Σ_j |D_j u|^q)`，常数对一切 `C¹` 的
     `u` 一致；
   * `trace_isCompact_frontier`：`U` 有界 ⟹ `∂U` 紧；
   * `trace_lintegral_le_sum_cover_surf`：曲面测度上的有限并次可加性；
   * `trace_lintegral_frontier_le_energy`：**全局迹不等式（积分形式）**
     `∫_{∂U} |u|^q dσ ≤ C ∫_U (|u|^q + Σ_j |D_j u|^q)`，`q = p.toReal`，`1 ≤ p < ∞`；
   * `trace_eLpNorm_frontier_le_energy`：**`eLpNorm` 形式**
     `‖u‖_{L^p(∂U;σ)} ≤ C (∫_U (|u|^q + Σ_j |D_j u|^q))^{1/q}`；
   * `exists_contDiff_one_eqOn_closure`：`C¹(Ū)` 的函数可换成整体 `C¹` 且在 `closure U`
     上一致的代表（光滑 Urysohn 剪切 + `IsCompact.exists_cthickening_subset_open`），
     使全局迹不等式可用于 `C¹(Ū)` 函数（下一步延拓所需）。

以上五个量全部**已证**，无 `sorry`，常数对 `U` 固定后一致。 -/

set_option maxHeartbeats 4000000 in
/-! ## 板厚参数 `δ` 的一元迹估计（任务 1） -/

/-- 一元迹估计的实数形式（单位区间）。 -/
theorem trace_one_dim_trace_real_unit {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ → ℝ) (c : ℝ), ContDiff ℝ 1 g →
      |g c| ^ p.toReal ≤ C * ∫ t in c..(c + 1), (|g t| ^ p.toReal + |deriv g t| ^ p.toReal) := by
  obtain ⟨C₁, hC₁top, hC₁⟩ := trace_one_dim_trace_unit hp hptop
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hq0 : 0 ≤ p.toReal := le_trans zero_le_one hq1
  refine ⟨C₁.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro g c hg
  have hgc : Continuous g := hg.continuous
  have hdc : Continuous (deriv g) := hg.continuous_deriv_one
  have hqc : Continuous fun t => |g t| ^ p.toReal :=
    (Real.continuous_rpow_const (q := p.toReal)).comp hgc.abs
  have hqc' : Continuous fun t => |deriv g t| ^ p.toReal :=
    (Real.continuous_rpow_const (q := p.toReal)).comp hdc.abs
  have hInt : IntegrableOn (fun t => |g t| ^ p.toReal + |deriv g t| ^ p.toReal)
      (Set.Ioc c (c + 1)) volume :=
    ((hqc.add hqc').continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hnonneg : ∀ t, 0 ≤ |g t| ^ p.toReal + |deriv g t| ^ p.toReal := fun t =>
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hkey : (∫⁻ t in Set.Ioo c (c + 1),
        (ENNReal.ofReal |g t| ^ p.toReal + ENNReal.ofReal |deriv g t| ^ p.toReal))
      = ENNReal.ofReal (∫ t in c..(c + 1),
          (|g t| ^ p.toReal + |deriv g t| ^ p.toReal)) := by
    have h1 : (∫⁻ t in Set.Ioc c (c + 1),
        ENNReal.ofReal (|g t| ^ p.toReal + |deriv g t| ^ p.toReal))
        = ENNReal.ofReal (∫ t in Set.Ioc c (c + 1),
            (|g t| ^ p.toReal + |deriv g t| ^ p.toReal)) :=
      (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hnonneg)).symm
    rw [bnd_lintegral_Ioo_eq_Ioc (a := c) (b := c + 1) (by linarith)]
    rw [intervalIntegral.integral_of_le (show c ≤ c + 1 by linarith)]
    rw [← h1]
    refine lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _), ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0,
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
  have h1 := hC₁ g c hg
  rw [hkey] at h1
  have hLHS : ENNReal.ofReal |g c| ^ p.toReal = ENNReal.ofReal (|g c| ^ p.toReal) :=
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0
  rw [hLHS] at h1
  have hI0 : 0 ≤ ∫ t in c..(c + 1), (|g t| ^ p.toReal + |deriv g t| ^ p.toReal) :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hnonneg t)
  have hBtop : C₁ * ENNReal.ofReal (∫ t in c..(c + 1),
      (|g t| ^ p.toReal + |deriv g t| ^ p.toReal)) ≠ ⊤ :=
    ENNReal.mul_ne_top hC₁top.ne ENNReal.ofReal_ne_top
  have h2 := ENNReal.toReal_mono hBtop h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hI0, ENNReal.toReal_ofReal
    (Real.rpow_nonneg (abs_nonneg _) _)] at h2
  exact h2

/-- 一元迹估计的实数形式（板厚 `δ > 0`）：常数含 `δ⁻¹ + δ^(q-1)`。 -/
theorem trace_one_dim_trace_real_delta {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℝ → ℝ) (c δ : ℝ), 0 < δ → ContDiff ℝ 1 g →
      |g c| ^ p.toReal ≤ C * (δ⁻¹ + δ ^ (p.toReal - 1)) *
        ∫ t in c..(c + δ), (|g t| ^ p.toReal + |deriv g t| ^ p.toReal) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := trace_one_dim_trace_real_unit hp hptop
  refine ⟨C₁, hC₁0, ?_⟩
  intro g c δ hδ hg
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  set G : ℝ → ℝ := fun u => g (c + δ * u) with hGdef
  have hGcd : ContDiff ℝ 1 G := hg.comp (by fun_prop)
  have hdc : Continuous (deriv g) := hg.continuous_deriv_one
  have hderiv : ∀ u : ℝ, deriv G u = δ * deriv g (c + δ * u) := by
    intro u
    have hd1 : DifferentiableAt ℝ (fun u : ℝ => c + δ * u) u := by fun_prop
    have hd2 : DifferentiableAt ℝ g (c + δ * u) :=
      (hg.differentiable (by simp)).differentiableAt
    have hinner : deriv (fun u : ℝ => c + δ * u) u = δ := by
      simp
    have hcomp : deriv (fun u : ℝ => g (c + δ * u)) u
        = deriv g (c + δ * u) * deriv (fun u : ℝ => c + δ * u) u :=
      deriv_comp (𝕜 := ℝ) (𝕜' := ℝ) (h := fun u : ℝ => c + δ * u) (h₂ := g) (x := u) hd2 hd1
    rw [hGdef, hcomp, hinner, mul_comm]
  have habs : ∀ u : ℝ, |deriv G u| ^ p.toReal
      = |δ| ^ p.toReal * |deriv g (c + δ * u)| ^ p.toReal := by
    intro u
    rw [hderiv u, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hcont1 : Continuous fun u : ℝ => |G u| ^ p.toReal :=
    (Real.continuous_rpow_const (q := p.toReal)).comp hGcd.continuous.abs
  have hcont2 : Continuous fun u : ℝ => |deriv G u| ^ p.toReal := by
    have hEq : (fun u : ℝ => |deriv G u| ^ p.toReal)
        = fun u => |δ| ^ p.toReal * |deriv g (c + δ * u)| ^ p.toReal := by
      funext u
      exact habs u
    rw [hEq]
    exact continuous_const.mul ((Real.continuous_rpow_const (q := p.toReal)).comp
      ((hdc.comp (by fun_prop : Continuous fun u : ℝ => c + δ * u)).abs))
  have h1 := hC₁ G 0 hGcd
  have hG0 : G 0 = g c := by simp [hGdef]
  rw [hG0] at h1
  have h1' : |g c| ^ p.toReal
      ≤ C₁ * ∫ t in (0:ℝ)..1, (|G t| ^ p.toReal + |deriv G t| ^ p.toReal) := by
    simpa using h1
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1)
    (hcont2.intervalIntegrable 0 1)] at h1'
  clear h1
  -- 两个积分的伸缩
  set A : ℝ := ∫ t in c..(c + δ), |g t| ^ p.toReal with hA
  set A' : ℝ := ∫ t in c..(c + δ), |deriv g t| ^ p.toReal with hA'
  have hI1 : (∫ u in (0:ℝ)..1, |G u| ^ p.toReal) = δ⁻¹ * A := by
    have hsub : (fun u : ℝ => |G u| ^ p.toReal)
        = fun u => |g (c + δ * u)| ^ p.toReal := by
      funext u
      rw [hGdef]
    rw [hsub, intervalIntegral.integral_comp_add_mul (f := fun t : ℝ => |g t| ^ p.toReal)
      (a := (0:ℝ)) (b := 1) (c := δ) (d := c) hδ.ne']
    simp only [mul_zero, mul_one, add_zero, smul_eq_mul]
    rw [← hA]
  have hI2 : (∫ u in (0:ℝ)..1, |deriv G u| ^ p.toReal) = δ ^ (p.toReal - 1) * A' := by
    have hsub : (fun u : ℝ => |deriv G u| ^ p.toReal)
        = fun u => |δ| ^ p.toReal * |deriv g (c + δ * u)| ^ p.toReal := by
      funext u
      exact habs u
    rw [hsub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_mul (f := fun t : ℝ => |deriv g t| ^ p.toReal)
      (a := (0:ℝ)) (b := 1) (c := δ) (d := c) hδ.ne']
    rw [abs_of_pos hδ, Real.rpow_sub_one hδ.ne']
    simp only [mul_zero, mul_one, add_zero, smul_eq_mul]
    rw [← hA']
    ring
  rw [hI1, hI2] at h1'
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact intervalIntegral.integral_nonneg (show c ≤ c + δ by linarith) fun t _ =>
      Real.rpow_nonneg (abs_nonneg _) _
  have hA'0 : 0 ≤ A' := by
    rw [hA']
    exact intervalIntegral.integral_nonneg (show c ≤ c + δ by linarith) fun t _ =>
      Real.rpow_nonneg (abs_nonneg _) _
  have hfac0 : 0 ≤ δ ^ (p.toReal - 1) := Real.rpow_nonneg hδ.le _
  have hinv0 : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hsplit : (∫ t in c..(c + δ), (|g t| ^ p.toReal + |deriv g t| ^ p.toReal)) = A + A' := by
    have hi1 : IntervalIntegrable (fun t : ℝ => |g t| ^ p.toReal) volume c (c + δ) :=
      ((Real.continuous_rpow_const (q := p.toReal)).comp hg.continuous.abs).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => |deriv g t| ^ p.toReal) volume c (c + δ) :=
      ((Real.continuous_rpow_const (q := p.toReal)).comp hdc.abs).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, ← hA, ← hA']
  rw [hsplit]
  calc |g c| ^ p.toReal
      ≤ C₁ * (δ⁻¹ * A + δ ^ (p.toReal - 1) * A') := h1'
    _ ≤ C₁ * ((δ⁻¹ + δ ^ (p.toReal - 1)) * (A + A')) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₁0
        nlinarith [mul_nonneg hinv0 hA'0, mul_nonneg hfac0 hA0]
    _ = C₁ * (δ⁻¹ + δ ^ (p.toReal - 1)) * (A + A') := by ring

/-- **一元迹估计（板厚 `δ > 0`）**：`1 ≤ p < ∞` 时存在常数 `C`（只依赖 `p`），使对
一切 `C¹` 函数 `g`、实数 `c` 与 `δ > 0`，
`ENNReal.ofReal |g(c)| ^ p ≤ C (δ⁻¹ + δ^{p-1}) ∫⁻_{(c,c+δ)} (|g|^p + |g'|^p)`。 -/
theorem trace_one_dim_trace_delta {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (g : ℝ → ℝ) (c δ : ℝ), 0 < δ → ContDiff ℝ 1 g →
      ENNReal.ofReal |g c| ^ p.toReal
        ≤ C * (ENNReal.ofReal δ⁻¹ + ENNReal.ofReal δ ^ (p.toReal - 1)) *
          ∫⁻ t in Set.Ioo c (c + δ),
            (ENNReal.ofReal |g t| ^ p.toReal
              + ENNReal.ofReal |deriv g t| ^ p.toReal) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := trace_one_dim_trace_real_delta hp hptop
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hq0 : 0 ≤ p.toReal := le_trans zero_le_one hq1
  refine ⟨ENNReal.ofReal C₁, ENNReal.ofReal_lt_top, ?_⟩
  intro g c δ hδ hg
  have hgc : Continuous g := hg.continuous
  have hdc : Continuous (deriv g) := hg.continuous_deriv_one
  have hqc : Continuous fun t => |g t| ^ p.toReal :=
    (Real.continuous_rpow_const (q := p.toReal)).comp hgc.abs
  have hqc' : Continuous fun t => |deriv g t| ^ p.toReal :=
    (Real.continuous_rpow_const (q := p.toReal)).comp hdc.abs
  have hnonneg : ∀ t, 0 ≤ |g t| ^ p.toReal + |deriv g t| ^ p.toReal := fun t =>
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hInt : IntegrableOn (fun t => |g t| ^ p.toReal + |deriv g t| ^ p.toReal)
      (Set.Ioc c (c + δ)) volume :=
    ((hqc.add hqc').continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (Set.Ioc_subset_Icc_self)
  have hkey : (∫⁻ t in Set.Ioo c (c + δ),
        (ENNReal.ofReal |g t| ^ p.toReal + ENNReal.ofReal |deriv g t| ^ p.toReal))
      = ENNReal.ofReal (∫ t in c..(c + δ),
          (|g t| ^ p.toReal + |deriv g t| ^ p.toReal)) := by
    have h1 : (∫⁻ t in Set.Ioc c (c + δ),
        ENNReal.ofReal (|g t| ^ p.toReal + |deriv g t| ^ p.toReal))
        = ENNReal.ofReal (∫ t in Set.Ioc c (c + δ),
            (|g t| ^ p.toReal + |deriv g t| ^ p.toReal)) :=
      (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hnonneg)).symm
    rw [bnd_lintegral_Ioo_eq_Ioc (a := c) (b := c + δ) (by linarith)]
    rw [intervalIntegral.integral_of_le (show c ≤ c + δ by linarith)]
    rw [← h1]
    refine lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _), ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0,
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
  have hreal := hC₁ g c δ hδ hg
  have hLHS : ENNReal.ofReal |g c| ^ p.toReal = ENNReal.ofReal (|g c| ^ p.toReal) :=
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0
  rw [hkey, hLHS]
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (mul_nonneg hC₁0 (add_nonneg (inv_nonneg.mpr hδ.le)
      (Real.rpow_nonneg hδ.le _))),
    ENNReal.ofReal_mul hC₁0, ENNReal.ofReal_add (inv_nonneg.mpr hδ.le)
      (Real.rpow_nonneg hδ.le _), ENNReal.ofReal_rpow_of_nonneg hδ.le (show (0:ℝ) ≤ p.toReal - 1 by linarith)]
theorem trace_param_le_interior_delta
    {U : Set (traceRn (m + 1))} {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)}
    {r s δ : ℝ} {f : traceRn (m + 1) → ℝ} {x : traceRn (m + 1)}
    (hf : ContDiff ℝ 1 f)
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • bndAxisDir i) = f y)
    (hU : e '' (U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | f y < y i} ∩ Metric.ball (e x) r)
    (hδ : 0 < δ) (hsr : s + δ ≤ r)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (g : traceRn (m + 1) → ℝ), ContDiff ℝ 1 g →
      ∫⁻ t in (traceGraphParam (m := m) i f) ⁻¹'
            ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) s),
          ENNReal.ofReal |g (e.symm (traceGraphParam (m := m) i f t))| ^ p.toReal ∂volume
        ≤ C * ∫⁻ z in U ∩ Metric.ball x r,
            (ENNReal.ofReal |g z| ^ p.toReal
              + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal) ∂volume := by
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hq0 : 0 ≤ p.toReal := le_trans zero_le_one hq1
  obtain ⟨C₁, hC₁top, hC₁⟩ := trace_one_dim_trace_delta hp hptop
  set D : ℝ≥0∞ := ENNReal.ofReal δ⁻¹ + ENNReal.ofReal δ ^ (p.toReal - 1) with hD
  have hDtop : D < ⊤ := by
    rw [hD]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp)⟩
  have hC₁Dtop : C₁ * D < ⊤ := ENNReal.mul_lt_top hC₁top hDtop
  set C₂ : ℝ≥0∞ := ((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) with hC₂
  have hC₂top : C₂ < ⊤ := by
    rw [hC₂]
    exact ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp)
  have h1C₂top : (1 + C₂) < ⊤ := by
    rw [ENNReal.add_lt_top]
    exact ⟨by simp, hC₂top⟩
  refine ⟨C₁ * D * (1 + C₂), ENNReal.mul_lt_top hC₁Dtop h1C₂top, ?_⟩
  intro g hg
  set γ : traceRn m → traceRn (m + 1) := traceGraphParam (m := m) i f with hγ
  set F : traceRn m → ℝ := fun t => f (bndPoint (n := m) i 0 t.ofLp) with hF
  set vv : traceRn (m + 1) := e.symm (bndAxisDir i) with hvv
  have hvv1 : ‖vv‖ = 1 := traceChart_norm_symm_axis i e
  set T : Set (traceRn m) :=
    γ ⁻¹' ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) s) with hT
  set R : Set (traceRn m × ℝ) :=
    {pt | pt.1 ∈ T ∧ F pt.1 < pt.2 ∧ pt.2 < F pt.1 + δ} with hR
  set G : traceRn (m + 1) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal |g z| ^ p.toReal
      + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal with hG
  set H : traceRn (m + 1) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal |g z| ^ p.toReal
      + C₂ * ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal with hH
  -- 连续性与可测性
  have hγcont : Continuous γ := by
    rw [hγ]
    exact continuous_traceGraphParam hf.continuous
  have hFmeas : Measurable F := by
    rw [hF]
    exact hf.continuous.measurable.comp
      ((measurable_bndPoint (n := m) (i := i) 0).comp
        (PiLp.volume_preserving_ofLp (Fin m)).measurable)
  have hrange : Set.range γ ⊆ {y : traceRn (m + 1) | y i = f y} := by
    rw [hγ, traceGraphParam_range hfinv]
  have hTeq : T = γ ⁻¹' Metric.ball (e x) s := by
    rw [hT]
    ext t
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨hrange (Set.mem_range_self t), h⟩
  have hTmeas : MeasurableSet T := by
    rw [hTeq]
    exact Metric.isOpen_ball.measurableSet.preimage hγcont.measurable
  have hRmeas : MeasurableSet R := by
    rw [hR]
    have h1 : MeasurableSet {pt : traceRn m × ℝ | pt.1 ∈ T} := hTmeas.preimage measurable_fst
    have hFm : Measurable fun pt : traceRn m × ℝ => F pt.1 := hFmeas.comp measurable_fst
    have h2 : MeasurableSet {pt : traceRn m × ℝ | F pt.1 < pt.2} :=
      measurableSet_lt hFm measurable_snd
    have h3 : MeasurableSet {pt : traceRn m × ℝ | pt.2 < F pt.1 + δ} :=
      measurableSet_lt measurable_snd (hFm.add_const δ)
    exact h1.inter (h2.inter h3)
  have hAmeas : Measurable fun z : traceRn (m + 1) => ENNReal.ofReal |g z| ^ p.toReal :=
    ENNReal.continuous_rpow_const.measurable.comp
      (Measurable.ennreal_ofReal hg.continuous.abs.measurable)
  have hSmeas : Measurable fun z : traceRn (m + 1) =>
      ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal := by
    refine Finset.measurable_sum _ fun j _ => ?_
    have hcont : Continuous (iterDeriv g [j]) := by
      have hjeq : iterDeriv g [j]
          = fun z : traceRn (m + 1) => (fderiv ℝ g z) (EuclideanSpace.single j 1) := by
        funext z; simp [iterDeriv]
      rw [hjeq]
      exact (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ENNReal.continuous_rpow_const.measurable.comp
      (Measurable.ennreal_ofReal hcont.abs.measurable)
  have hGfun : G = (fun z : traceRn (m + 1) => ENNReal.ofReal |g z| ^ p.toReal)
      + (fun z : traceRn (m + 1) =>
          ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal) := by
    rw [hG]
    funext z
    rw [Pi.add_apply]
  have hHfun : H = (fun z : traceRn (m + 1) => ENNReal.ofReal |g z| ^ p.toReal)
      + (C₂ • fun z : traceRn (m + 1) =>
          ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal) := by
    rw [hH]
    funext z
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hGmeas : Measurable G := hGfun ▸ hAmeas.add hSmeas
  have hHmeas : Measurable H := hHfun ▸ hAmeas.add (measurable_const.smul hSmeas)
  -- 逐点界
  have hpoint : ∀ t ∈ T, ENNReal.ofReal |g (e.symm (γ t))| ^ p.toReal
      ≤ C₁ * D * ∫⁻ u in Set.Ioo (F t) (F t + δ),
          H (traceChartParam (m := m) i e (t, u)) := by
    intro t _
    set a : traceRn (m + 1) := e.symm (bndPoint (n := m) i 0 t.ofLp) with ha
    have hγt : γ t = bndPoint (n := m) i (F t) t.ofLp := by
      rw [hγ, hF]
      exact traceGraphParam_apply i f t
    have hbase : ∀ u : ℝ, e.symm (bndPoint (n := m) i u t.ofLp) = a + u • vv := by
      intro u
      rw [bndPoint_eq_base_add, map_add, map_smul]
    have hchart : ∀ u : ℝ, traceChartParam (m := m) i e (t, u) = a + u • vv := by
      intro u
      rw [traceChartParam_apply]
      exact hbase u
    have hcd : ContDiff ℝ 1 (fun u : ℝ => g (a + u • vv)) := by
      have h1 : ContDiff ℝ 1 (fun u : ℝ => a + u • vv) := by fun_prop
      exact hg.comp h1
    have h1 := hC₁ (fun u : ℝ => g (a + u • vv)) (F t) δ hδ hcd
    have hLHS : g (a + F t • vv) = g (e.symm (γ t)) := by
      rw [← hbase (F t), ← hγt]
    rw [hLHS] at h1
    have hderiv : ∀ u : ℝ, deriv (fun s : ℝ => g (a + s • vv)) u
        = (fderiv ℝ g (a + u • vv)) vv := fun u => trace_deriv_affine_comp hg a vv u
    have hHle : ∀ u : ℝ,
        ENNReal.ofReal |g (a + u • vv)| ^ p.toReal
          + ENNReal.ofReal |deriv (fun s : ℝ => g (a + s • vv)) u| ^ p.toReal
        ≤ H (traceChartParam (m := m) i e (t, u)) := by
      intro u
      simp only [hderiv u, hchart u, hH]
      have hb : ENNReal.ofReal |(fderiv ℝ g (a + u • vv)) vv| ^ p.toReal
          ≤ C₂ * ∑ j : Fin (m + 1),
              ENNReal.ofReal |iterDeriv g [j] (a + u • vv)| ^ p.toReal := by
        have hb0 := trace_abs_fderiv_apply_rpow_le (m := m) (g := g) (z := a + u • vv)
          (v := vv) (le_of_eq hvv1) hq1
        have hsum : (∑ j : Fin (m + 1),
              ENNReal.ofReal (|iterDeriv g [j] (a + u • vv)| ^ p.toReal))
            = ∑ j : Fin (m + 1),
                ENNReal.ofReal |iterDeriv g [j] (a + u • vv)| ^ p.toReal := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0).symm
        rw [hsum, ← hC₂] at hb0
        exact hb0
      exact add_le_add le_rfl hb
    calc ENNReal.ofReal |g (e.symm (γ t))| ^ p.toReal
        ≤ C₁ * D * ∫⁻ u in Set.Ioo (F t) (F t + δ),
            (ENNReal.ofReal |g (a + u • vv)| ^ p.toReal
              + ENNReal.ofReal |deriv (fun s : ℝ => g (a + s • vv)) u| ^ p.toReal) := h1
      _ ≤ C₁ * D * ∫⁻ u in Set.Ioo (F t) (F t + δ),
            H (traceChartParam (m := m) i e (t, u)) := by
          refine mul_le_mul_of_nonneg_left ?_ (bot_le : (0 : ℝ≥0∞) ≤ _)
          exact lintegral_mono hHle
  -- 对 `t` 积分
  have hstep2 : ∫⁻ t in T, ENNReal.ofReal |g (e.symm (γ t))| ^ p.toReal
      ≤ C₁ * D * ∫⁻ t in T,
          ∫⁻ u in Set.Ioo (F t) (F t + δ), H (traceChartParam (m := m) i e (t, u)) := by
    calc ∫⁻ t in T, ENNReal.ofReal |g (e.symm (γ t))| ^ p.toReal
        ≤ ∫⁻ t in T, C₁ * D * ∫⁻ u in Set.Ioo (F t) (F t + δ),
            H (traceChartParam (m := m) i e (t, u)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hTmeas] with t ht
          exact hpoint t ht
      _ = C₁ * D * ∫⁻ t in T,
            ∫⁻ u in Set.Ioo (F t) (F t + δ), H (traceChartParam (m := m) i e (t, u)) := by
          rw [lintegral_const_mul' (C₁ * D)
            (fun t => ∫⁻ u in Set.Ioo (F t) (F t + δ), H (traceChartParam (m := m) i e (t, u)))
            hC₁Dtop.ne]
  -- Tonelli：`(t, u)` 积分 = `R` 上的积分
  have hΦmeas : Measurable (traceChartParam (m := m) i e) := measurable_traceChartParam i e
  have hstep3 : ∫⁻ t in T, ∫⁻ u in Set.Ioo (F t) (F t + δ),
        H (traceChartParam (m := m) i e (t, u))
      = ∫⁻ pt in R, H (traceChartParam (m := m) i e pt) := by
    have hΨmeas : Measurable fun pt : traceRn m × ℝ =>
        R.indicator (fun pt => H (traceChartParam (m := m) i e pt)) pt :=
      (hHmeas.comp hΦmeas).indicator hRmeas
    rw [← lintegral_indicator hTmeas, ← lintegral_indicator hRmeas]
    rw [show (volume : Measure (traceRn m × ℝ)) = volume.prod volume from rfl]
    rw [lintegral_prod _ hΨmeas.aemeasurable]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ T
    · rw [Set.indicator_of_mem ht]
      have hinner : (fun u : ℝ =>
            R.indicator (fun pt : traceRn m × ℝ => H (traceChartParam (m := m) i e pt)) (t, u))
          = (Set.Ioo (F t) (F t + δ)).indicator
              (fun u => H (traceChartParam (m := m) i e (t, u))) := by
        funext u
        by_cases hu : u ∈ Set.Ioo (F t) (F t + δ)
        · have hmemR : (t, u) ∈ R := by
            rw [hR]
            exact ⟨ht, hu.1, hu.2⟩
          rw [Set.indicator_of_mem hmemR, Set.indicator_of_mem hu]
        · have hnotR : (t, u) ∉ R := by
            rw [hR]
            exact fun hcon => hu ⟨hcon.2.1, hcon.2.2⟩
          rw [Set.indicator_of_notMem hnotR, Set.indicator_of_notMem hu]
      rw [hinner, lintegral_indicator measurableSet_Ioo]
    · rw [Set.indicator_of_notMem ht]
      have hzero : (fun u : ℝ =>
          R.indicator (fun pt : traceRn m × ℝ => H (traceChartParam (m := m) i e pt)) (t, u))
          = 0 := by
        funext u
        rw [Pi.zero_apply]
        have hnotR : (t, u) ∉ R := by
          rw [hR]
          exact fun hcon => ht hcon.1
        exact Set.indicator_of_notMem hnotR _
      rw [hzero]
      exact (lintegral_zero (μ := volume)).symm
  -- 测度保持参数化：`R` 上的积分 = 像上的积分
  have htrans : ∫⁻ pt in R, H (traceChartParam (m := m) i e pt)
      = ∫⁻ z in traceChartParam (m := m) i e '' R, H z :=
    trace_lintegral_image_of_measurePreserving (measurePreserving_traceChartParam i e)
      (traceChartParamInv_traceChartParam i e) (traceChartParam_traceChartParamInv i e)
      (measurable_traceChartParamInv i e) hHmeas hRmeas
  -- 像落在 `U ∩ ball x r` 内
  have hsub : traceChartParam (m := m) i e '' R ⊆ U ∩ Metric.ball x r := by
    rintro z ⟨pt, hpt, rfl⟩
    obtain ⟨hptT, hpt1, hpt2⟩ := hpt
    rw [traceChartParam_apply]
    have hfval : f (bndPoint (n := m) i pt.2 pt.1.ofLp) = F pt.1 :=
      traceChart_f_base hfinv pt.2 pt.1
    have hγpt : γ pt.1 = bndPoint (n := m) i (F pt.1) pt.1.ofLp := by
      rw [hγ, hF]
      exact traceGraphParam_apply i f pt.1
    have hballe : γ pt.1 ∈ Metric.ball (e x) s := by
      have h := hptT
      rw [hTeq] at h
      exact h
    have hshape : bndPoint (n := m) i pt.2 pt.1.ofLp ∈ {y : traceRn (m + 1) | f y < y i} := by
      simp only [Set.mem_ofPred_eq]
      rw [hfval, bndPoint_apply_same]
      exact hpt1
    have hball : bndPoint (n := m) i pt.2 pt.1.ofLp ∈ Metric.ball (e x) r := by
      rw [Metric.mem_ball]
      have hdist1 : dist (bndPoint (n := m) i pt.2 pt.1.ofLp)
            (bndPoint (n := m) i (F pt.1) pt.1.ofLp) = |pt.2 - F pt.1| := by
        rw [bndPoint_eq_add (n := m) i (F pt.1) pt.2 pt.1.ofLp, dist_eq_norm]
        have hsub' : bndPoint (n := m) i (F pt.1) pt.1.ofLp + (pt.2 - F pt.1) • bndAxisDir i
            - bndPoint (n := m) i (F pt.1) pt.1.ofLp
            = (pt.2 - F pt.1) • bndAxisDir i := by abel
        rw [hsub', norm_smul, Real.norm_eq_abs]
        simp [bndAxisDir]
      have htrian : dist (bndPoint (n := m) i pt.2 pt.1.ofLp) (e x)
          ≤ dist (bndPoint (n := m) i pt.2 pt.1.ofLp) (γ pt.1) + dist (γ pt.1) (e x) :=
        dist_triangle _ _ _
      rw [hγpt, hdist1] at htrian
      have h2 : dist (bndPoint (n := m) i (F pt.1) pt.1.ofLp) (e x) < s :=
        Metric.mem_ball.mp hballe
      have h3 : |pt.2 - F pt.1| < δ := by
        rw [abs_lt]
        constructor <;> linarith
      linarith
    have hmem : bndPoint (n := m) i pt.2 pt.1.ofLp ∈ e '' (U ∩ Metric.ball x r) := by
      rw [hU]
      exact ⟨hshape, hball⟩
    obtain ⟨w, hw, hwe⟩ := hmem
    rw [← hwe, LinearIsometryEquiv.symm_apply_apply]
    exact hw
  -- 内部积分放大到 `G`
  have hHG : ∀ z : traceRn (m + 1), H z ≤ (1 + C₂) * G z := by
    intro z
    have hHval : H z = ENNReal.ofReal |g z| ^ p.toReal
        + C₂ * ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal := rfl
    have hGval : G z = ENNReal.ofReal |g z| ^ p.toReal
        + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal := rfl
    rw [hHval, hGval]
    set A : ℝ≥0∞ := ENNReal.ofReal |g z| ^ p.toReal with hA2
    set S : ℝ≥0∞ := ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv g [j] z| ^ p.toReal with hS2
    have h1 : A ≤ A + S := le_add_right le_rfl
    have h2 : C₂ * S ≤ C₂ * (A + S) := mul_le_mul_of_nonneg_left (le_add_left le_rfl) bot_le
    calc A + C₂ * S ≤ (A + S) + C₂ * (A + S) := add_le_add h1 h2
      _ = (1 + C₂) * (A + S) := by rw [add_mul, one_mul]
  -- 组装
  calc ∫⁻ t in T, ENNReal.ofReal |g (e.symm (γ t))| ^ p.toReal
      ≤ C₁ * D * ∫⁻ t in T,
          ∫⁻ u in Set.Ioo (F t) (F t + δ), H (traceChartParam (m := m) i e (t, u)) := hstep2
    _ = C₁ * D * ∫⁻ z in traceChartParam (m := m) i e '' R, H z := by rw [hstep3, htrans]
    _ ≤ C₁ * D * ∫⁻ z in U ∩ Metric.ball x r, H z := by
        refine mul_le_mul_of_nonneg_left ?_ (bot_le : (0 : ℝ≥0∞) ≤ _)
        exact lintegral_mono_set hsub
    _ ≤ C₁ * D * ∫⁻ z in U ∩ Metric.ball x r, (1 + C₂) * G z := by
        refine mul_le_mul_of_nonneg_left ?_ (bot_le : (0 : ℝ≥0∞) ≤ _)
        exact lintegral_mono hHG
    _ = C₁ * D * (1 + C₂) * ∫⁻ z in U ∩ Metric.ball x r, G z := by
        have hcm : ∫⁻ z in U ∩ Metric.ball x r, (1 + C₂) * G z
            = (1 + C₂) * ∫⁻ z in U ∩ Metric.ball x r, G z :=
          lintegral_const_mul' (1 + C₂) G h1C₂top.ne
        rw [hcm]; ring

/-- 单个坐标卡上的积分比较（单侧，**对全体可测 h 一致**）。 -/
theorem trace_lintegral_chart_le_uniform {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {r : ℝ} {f : traceRn (m + 1) → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • EuclideanSpace.single i 1) = f y)
    (x : traceRn (m + 1)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (h : traceRn (m + 1) → ℝ≥0∞), Measurable h →
      ∫⁻ z in e.symm '' ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r), h z
          ∂μH[(m : ℝ)]
        ≤ C * ∫⁻ t in (traceGraphParam (m := m) i f) ⁻¹'
              ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r),
            h (e.symm (traceGraphParam (m := m) i f t)) ∂volume := by
  classical
  set γ := traceGraphParam (m := m) i f with hγdef
  set S : Set (traceRn (m + 1)) := {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r
    with hSdef
  set s : Set (traceRn m) := γ ⁻¹' S with hsdef
  set R : ℝ := ‖e x‖ + r with hRdef
  have hSclosed : IsClosed {y : traceRn (m + 1) | y i = f y} :=
    isClosed_eq (by fun_prop) hf.continuous
  have hSmeas : MeasurableSet S :=
    hSclosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hsmeas : MeasurableSet s :=
    hSmeas.preimage (continuous_traceGraphParam hf.continuous).measurable
  have hSsub : S ⊆ Set.range γ := by
    rw [traceGraphParam_range hfinv]
    exact Set.inter_subset_left
  have hsub : s ⊆ Metric.closedBall (0 : traceRn m) R := by
    intro y hy
    simp only [hsdef, hSdef, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq] at hy
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hrm : (WithLp.toLp 2 (i.removeNth (γ y).ofLp) : traceRn m) = y := by
      have htmp : i.removeNth (γ y).ofLp = y.ofLp := by
        rw [hγdef, traceGraphParam_apply]
        simp only [bndPoint, WithLp.ofLp_toLp, Fin.removeNth_insertNth]
      rw [htmp]
    have h1 : ‖y‖ ≤ ‖γ y‖ := by
      conv_lhs => rw [← hrm]
      exact trace_norm_removeNth_le i (γ y)
    have h2 : ‖γ y‖ ≤ ‖γ y - e x‖ + ‖e x‖ := by
      have h4 := norm_sub_norm_le (γ y) (e x)
      linarith
    have h3 : ‖γ y - e x‖ = dist (γ y) (e x) := by rw [dist_eq_norm]
    have h4 : dist (γ y) (e x) < r := hy.2
    rw [hRdef]
    linarith
  obtain ⟨L, hL⟩ := trace_exists_lipschitzOnWith_closedBall (m := m) hf R
  have hΓc : Continuous fun t : traceRn m => e.symm (γ t) :=
    e.symm.continuous.comp (hγdef ▸ continuous_traceGraphParam hf.continuous)
  have hΓL : LipschitzOnWith (1 + L) (fun t : traceRn m => e.symm (γ t))
      (Metric.closedBall (0 : traceRn m) R) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    have hiso : dist (e.symm (γ a)) (e.symm (γ b)) = dist (γ a) (γ b) :=
      (e.symm.toIsometryEquiv).dist_eq (γ a) (γ b)
    rw [hiso]
    exact (traceGraphParam_lipschitzOnWith (i := i) (f := f) hL).dist_le_mul a ha b hb
  refine ⟨((1 + L : ℝ≥0) : ℝ≥0∞) ^ m * (traceHausdorffFactor m)⁻¹, ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.inv_ne_top.2 (traceHausdorffFactor_ne_zero m))
  · intro h hh
    have hC := trace_lintegral_image_le_lipschitz hΓc hΓL hsmeas hsub hh
    have himg : (fun t : traceRn m => e.symm (γ t)) '' s = e.symm '' S := by
      rw [← Set.image_image]
      congr 1
      rw [hsdef, Set.image_preimage_eq_inter_range, Set.inter_eq_left.2 hSsub]
    rwa [himg] at hC

set_option maxHeartbeats 2000000 in
/-- **单个坐标卡上的迹积分估计（曲面侧）**。 -/
theorem trace_lintegral_frontier_chart_le_uniform {U : Set (traceRn (m + 1))} {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {r : ℝ} {f : traceRn (m + 1) → ℝ}
    {x : traceRn (m + 1)} (hf : ContDiff ℝ 1 f)
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • EuclideanSpace.single i 1) = f y)
    (hb : e '' (frontier U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r)
    :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (h : traceRn (m + 1) → ℝ≥0∞), Measurable h →
      ∫⁻ z in frontier U ∩ Metric.ball x r, h z ∂(traceSurfaceMeasure U)
        ≤ C * ∫⁻ t in (traceGraphParam (m := m) i f) ⁻¹'
              ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r),
            h (e.symm (traceGraphParam (m := m) i f t)) ∂volume := by
  obtain ⟨C, hCtop, hC⟩ := trace_lintegral_chart_le_uniform (e := e) (r := r) hf hfinv x
  refine ⟨C, hCtop, ?_⟩
  intro h hh
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hsymm : e.symm '' (e '' (frontier U ∩ Metric.ball x r))
      = frontier U ∩ Metric.ball x r := by
    rw [Set.image_image]
    have hid : (fun y : traceRn (m + 1) => e.symm (e y)) = id := by
      funext y
      simp
    rw [hid, Set.image_id]
  have hset : frontier U ∩ Metric.ball x r
      = e.symm '' ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r) := by
    rw [← hsymm, hb]
  calc ∫⁻ z in frontier U ∩ Metric.ball x r, h z ∂(traceSurfaceMeasure U)
      = ∫⁻ z in frontier U ∩ Metric.ball x r, h z ∂μH[((m : ℕ) : ℝ)] := by
        rw [traceSurfaceMeasure, hcast,
          Measure.restrict_restrict_of_subset (Set.inter_subset_left)]
    _ = ∫⁻ z in e.symm '' ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r),
          h z ∂μH[((m : ℕ) : ℝ)] := by rw [hset]
    _ ≤ C * ∫⁻ t in (traceGraphParam (m := m) i f) ⁻¹'
              ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r),
            h (e.symm (traceGraphParam (m := m) i f t)) ∂volume := hC h hh



/-- 有界区域的边界紧。 -/
theorem trace_isCompact_frontier {U : Set (traceRn n)} (hUb : Bornology.IsBounded U) :
    IsCompact (frontier U) := by
  have hbdd : Bornology.IsBounded (closure U) := hUb.closure
  have hcomp : IsCompact (closure U) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbdd⟩
  exact hcomp.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- 曲面测度上的有限覆盖次可加性（`trace_lintegral_le_sum_cover` 的 `σ` 版本）。 -/
theorem trace_lintegral_le_sum_cover_surf {U : Set (traceRn n)} {κ : Type*} [Fintype κ]
    (B : κ → Set (traceRn n)) (hcover : frontier U ⊆ ⋃ k, B k) {h : traceRn n → ℝ≥0∞} :
    ∫⁻ z in frontier U, h z ∂(traceSurfaceMeasure U)
      ≤ ∑ k, ∫⁻ z in frontier U ∩ B k, h z ∂(traceSurfaceMeasure U) := by
  have h1 : ∫⁻ z in frontier U, h z ∂(traceSurfaceMeasure U)
      ≤ ∫⁻ z in ⋃ k, (frontier U ∩ B k), h z ∂(traceSurfaceMeasure U) := by
    refine lintegral_mono_set ?_
    intro z hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcover hz)
    exact Set.mem_iUnion.mpr ⟨k, hz, hk⟩
  refine h1.trans ?_
  refine (lintegral_iUnion_le (fun k => frontier U ∩ B k) h).trans ?_
  rw [tsum_fintype]

set_option maxHeartbeats 4000000 in
/-- **单张坐标卡上的合并估计**（曲面侧 + 内部侧）：设 `e` 把 `U ∩ ball x r` 拉平成造形、
把 `∂U ∩ ball x r` 拉平成图像，则半径 `r/2` 的边界片上的迹积分被 `U` 上的能量控制，
且常数对一切 `C¹` 函数一致。 -/
theorem trace_chart_le_interior {U : Set (traceRn (m + 1))} {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {r : ℝ} {f : traceRn (m + 1) → ℝ}
    {x : traceRn (m + 1)}
    (hf : ContDiff ℝ 1 f)
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • bndAxisDir i) = f y)
    (hU : e '' (U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | f y < y i} ∩ Metric.ball (e x) r)
    (hb : e '' (frontier U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r)
    (hr : 0 < r) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u : traceRn (m + 1) → ℝ), ContDiff ℝ 1 u →
      ∫⁻ z in frontier U ∩ Metric.ball x (r / 2), ENNReal.ofReal |u z| ^ p.toReal
          ∂(traceSurfaceMeasure U)
        ≤ C * ∫⁻ z in U,
            (ENNReal.ofReal |u z| ^ p.toReal
              + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv u [j] z| ^ p.toReal) := by
  set ρ : ℝ := r / 2 with hρdef
  have hρr : ρ ≤ r := by rw [hρdef]; linarith
  have hbρ : e '' (frontier U ∩ Metric.ball x ρ)
      = {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) ρ := by
    have hint : frontier U ∩ Metric.ball x ρ
        = (frontier U ∩ Metric.ball x r) ∩ Metric.ball x ρ := by
      ext z
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, Metric.ball_subset_ball hρr h2⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    calc e '' (frontier U ∩ Metric.ball x ρ)
        = e '' ((frontier U ∩ Metric.ball x r) ∩ Metric.ball x ρ) := by rw [hint]
      _ = e '' (frontier U ∩ Metric.ball x r) ∩ e '' (Metric.ball x ρ) :=
          Set.image_inter e.injective
      _ = ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r)
            ∩ Metric.ball (e x) ρ := by rw [hb, e.image_ball x ρ]
      _ = {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) ρ := by
          rw [Set.inter_assoc, Set.inter_eq_right.mpr (Metric.ball_subset_ball hρr)]
  obtain ⟨C₁, hC₁top, hC₁⟩ :=
    trace_lintegral_frontier_chart_le_uniform (U := U) (i := i) (e := e) (r := ρ) (f := f)
      (x := x) hf hfinv hbρ
  obtain ⟨C₂, hC₂top, hC₂⟩ :=
    trace_param_le_interior_delta (U := U) (i := i) (e := e) (r := r) (s := ρ) (δ := ρ)
      (f := f) (x := x) hf hfinv hU (by rw [hρdef]; linarith)
      (by rw [hρdef]; linarith) hp hptop
  refine ⟨C₁ * C₂, ENNReal.mul_lt_top hC₁top.lt_top hC₂top, ?_⟩
  intro u hu
  have hmeas : Measurable fun z : traceRn (m + 1) => ENNReal.ofReal |u z| ^ p.toReal :=
    ENNReal.continuous_rpow_const.measurable.comp
      (Measurable.ennreal_ofReal hu.continuous.abs.measurable)
  have h1 := hC₁ _ hmeas
  have h2 := hC₂ u hu
  calc ∫⁻ z in frontier U ∩ Metric.ball x ρ, ENNReal.ofReal |u z| ^ p.toReal
        ∂(traceSurfaceMeasure U)
      ≤ C₁ * ∫⁻ t in (traceGraphParam (m := m) i f) ⁻¹'
            ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) ρ),
          ENNReal.ofReal |u (e.symm (traceGraphParam (m := m) i f t))| ^ p.toReal := h1
    _ ≤ C₁ * (C₂ * ∫⁻ z in U ∩ Metric.ball x r,
            (ENNReal.ofReal |u z| ^ p.toReal
              + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv u [j] z| ^ p.toReal)) := by
        refine mul_le_mul_of_nonneg_left h2 (bot_le : (0 : ℝ≥0∞) ≤ _)
    _ = C₁ * C₂ * ∫⁻ z in U ∩ Metric.ball x r,
            (ENNReal.ofReal |u z| ^ p.toReal
              + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv u [j] z| ^ p.toReal) := by
        rw [mul_assoc]
    _ ≤ C₁ * C₂ * ∫⁻ z in U,
            (ENNReal.ofReal |u z| ^ p.toReal
              + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv u [j] z| ^ p.toReal) := by
        refine mul_le_mul_of_nonneg_left ?_ (bot_le : (0 : ℝ≥0∞) ≤ _)
        exact lintegral_mono_set Set.inter_subset_left

set_option maxHeartbeats 4000000 in
/-- **全局迹不等式（积分形式）**：`C¹` 有界区域上，边界曲面测度上的 `L^q` 积分被 `U` 上的
能量 `∫_U (|u|^q + Σ_j |D_j u|^q)` 控制（`q = p.toReal`，`1 ≤ p < ∞`）。

证明：`∂U` 紧（`U` 有界）⟹ 用 `IsCompact.elim_finite_subcover` 从 `traceIsC1Boundary`
逐点给的坐标卡中抽出有限族 `ball x_k (r_k/2)`；每片上用 `trace_chart_le_interior`
（曲面侧 + 内部侧），再用 `trace_lintegral_le_sum_cover_surf` 求和。 -/
theorem trace_lintegral_frontier_le_energy {U : Set (traceRn (m + 1))}
    (hUb : Bornology.IsBounded U) (hC1 : traceIsC1Boundary U)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u : traceRn (m + 1) → ℝ), ContDiff ℝ 1 u →
      ∫⁻ z in frontier U, ENNReal.ofReal |u z| ^ p.toReal ∂(traceSurfaceMeasure U)
        ≤ C * ∫⁻ z in U,
            (ENNReal.ofReal |u z| ^ p.toReal
              + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv u [j] z| ^ p.toReal) := by
  classical
  have hcomp : IsCompact (frontier U) := trace_isCompact_frontier hUb
  choose i_ e_ r_ f_ hAll using hC1
  -- 每张坐标卡的常数（与 `u` 无关）
  have hsingle : ∀ x : {z : traceRn (m + 1) // z ∈ frontier U}, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (u : traceRn (m + 1) → ℝ), ContDiff ℝ 1 u →
        ∫⁻ z in frontier U ∩ Metric.ball x.1 (r_ x.1 x.2 / 2), ENNReal.ofReal |u z| ^ p.toReal
            ∂(traceSurfaceMeasure U)
          ≤ C * ∫⁻ z in U,
              (ENNReal.ofReal |u z| ^ p.toReal
                + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv u [j] z| ^ p.toReal) := by
    intro x
    obtain ⟨hr, hf, hfinv, hU, hb⟩ := hAll x.1 x.2
    exact trace_chart_le_interior hf hfinv hU hb hr hp hptop
  choose C_ hC_top hC_le using hsingle
  -- 半径 `r/2` 的球覆盖 `∂U`
  have hcov : frontier U ⊆ ⋃ x : {z : traceRn (m + 1) // z ∈ frontier U},
      Metric.ball x.1 (r_ x.1 x.2 / 2) := by
    intro z hz
    refine Set.mem_iUnion.2 ⟨⟨z, hz⟩, ?_⟩
    simp only [Metric.mem_ball, dist_self]
    have hr := (hAll z hz).1
    linarith
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
    (fun x : {z : traceRn (m + 1) // z ∈ frontier U} => Metric.ball x.1 (r_ x.1 x.2 / 2))
    (fun _ => Metric.isOpen_ball) hcov
  refine ⟨∑ x : {z : {w : traceRn (m + 1) // w ∈ frontier U} // z ∈ t}, C_ x.1, ?_, ?_⟩
  · exact ENNReal.sum_lt_top.mpr (fun x _ => hC_top x.1)
  · intro u hu
    have hcov' : frontier U ⊆ ⋃ k : {x : {w : traceRn (m + 1) // w ∈ frontier U} // x ∈ t},
        Metric.ball k.1.1 (r_ k.1.1 k.1.2 / 2) := by
      intro z hz
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (ht hz)
      exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hzx⟩
    calc ∫⁻ z in frontier U, ENNReal.ofReal |u z| ^ p.toReal ∂(traceSurfaceMeasure U)
        ≤ ∑ k : {x : {w : traceRn (m + 1) // w ∈ frontier U} // x ∈ t},
            ∫⁻ z in frontier U ∩ Metric.ball k.1.1 (r_ k.1.1 k.1.2 / 2),
              ENNReal.ofReal |u z| ^ p.toReal ∂(traceSurfaceMeasure U) :=
          trace_lintegral_le_sum_cover_surf _ hcov'
      _ ≤ ∑ k : {x : {w : traceRn (m + 1) // w ∈ frontier U} // x ∈ t},
            C_ k.1 * ∫⁻ z in U,
              (ENNReal.ofReal |u z| ^ p.toReal
                + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv u [j] z| ^ p.toReal) :=
          Finset.sum_le_sum (fun k _ => hC_le k.1 u hu)
      _ = (∑ k : {x : {w : traceRn (m + 1) // w ∈ frontier U} // x ∈ t}, C_ k.1) *
            ∫⁻ z in U,
              (ENNReal.ofReal |u z| ^ p.toReal
                + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv u [j] z| ^ p.toReal) := by
          rw [Finset.sum_mul]

/-- **`C¹(Ū)` 的函数整体 `C¹` 延拓**：若 `U` 有界、`u` 在 `closure U` 的某开邻域上 `C¹`，
则存在整体 `C¹` 的 `v` 使 `v = u` 于 `closure U` 上（从而在 `U` 与 `∂U` 上都一致）。

构造：取 `ε > 0` 使 `cthickening ε (closure U) ⊆ V`（`IsCompact.exists_cthickening_subset_open`），
再用光滑 Urysohn 函数 `f`（`exists_contDiff_zero_iff_one_iff_of_isClosed`，零集
`(thickening ε (closure U))ᶜ`、一集 `closure U`）剪切：`v = f * u`。`v` 在 `V` 上光滑
（乘积）、在开集 `(cthickening ε (closure U))ᶜ` 上为零（`f` 在其上为零），二者覆盖全空间。 -/
theorem exists_contDiff_one_eqOn_closure {U : Set (traceRn n)} {u : traceRn n → ℝ}
    (hUb : Bornology.IsBounded U) (hu : traceMemCkUpTo 1 U u) :
    ∃ v : traceRn n → ℝ, ContDiff ℝ 1 v ∧ ∀ x ∈ closure U, v x = u x := by
  obtain ⟨V, hVopen, hUV, huV⟩ := hu
  have hK : IsCompact (closure U) := by
    have hbdd : Bornology.IsBounded (closure U) := hUb.closure
    exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbdd⟩
  obtain ⟨ε, hε, hεV⟩ := hK.exists_cthickening_subset_open hVopen hUV
  have hδ : 0 < ε / 2 := by linarith
  have hδK : Metric.cthickening (ε / 2) (closure U) ⊆ V :=
    (Metric.cthickening_mono (by linarith) _).trans hεV
  have hdisj : Disjoint ((Metric.thickening (ε / 2) (closure U))ᶜ) (closure U) := by
    rw [Set.disjoint_left]
    intro x hx hxU
    exact hx (Metric.self_subset_thickening hδ _ hxU)
  obtain ⟨f, hf, -, hf0, hf1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed
    (s := (Metric.thickening (ε / 2) (closure U))ᶜ) (t := closure U)
    Metric.isOpen_thickening.isClosed_compl isClosed_closure hdisj
  refine ⟨fun x => f x * u x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ V
    · exact (hf.contDiffOn.mul huV).contDiffAt (hVopen.mem_nhds hx)
    · have hxW : x ∈ (Metric.cthickening (ε / 2) (closure U))ᶜ := fun hcon => hx (hδK hcon)
      have hWopen : IsOpen (Metric.cthickening (ε / 2) (closure U))ᶜ :=
        Metric.isClosed_cthickening.isOpen_compl
      have hzero : ∀ y ∈ (Metric.cthickening (ε / 2) (closure U))ᶜ, f y = 0 := by
        intro y hy
        refine (hf0 y).mp ?_
        exact fun hcon => hy (Metric.thickening_subset_cthickening (ε / 2) _ hcon)
      have heq : (fun y => f y * u y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hWopen.mem_nhds hxW] with y hy
        rw [hzero y hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  · intro x hx
    show f x * u x = u x
    rw [(hf1 x).mp hx, one_mul]

/-- **光滑函数的边界迹估计（`eLpNorm` 形式）**：`1 ≤ p < ∞` 时，
`‖u‖_{L^p(∂U;σ)} ≤ C (∫_U (|u|^q + Σ_j |D_j u|^q))^{1/q}`，`q = p.toReal`。 -/
theorem trace_eLpNorm_frontier_le_energy {U : Set (traceRn (m + 1))}
    (hUb : Bornology.IsBounded U) (hC1 : traceIsC1Boundary U)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u : traceRn (m + 1) → ℝ), ContDiff ℝ 1 u →
      eLpNorm u p (traceSurfaceMeasure U)
        ≤ C * (∫⁻ z in U,
            (ENNReal.ofReal |u z| ^ p.toReal
              + ∑ j : Fin (m + 1), ENNReal.ofReal |iterDeriv u [j] z| ^ p.toReal))
          ^ (1 / p.toReal) := by
  obtain ⟨C₀, hC₀top, hC₀⟩ := trace_lintegral_frontier_le_energy hUb hC1 hp hptop
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
    simpa using h1
  have hq0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hq1
  have hp0 : p ≠ 0 := by
    refine ne_of_gt ?_
    exact lt_of_lt_of_le (by norm_num) hp
  refine ⟨C₀ ^ (1 / p.toReal),
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hC₀top.ne, ?_⟩
  intro u hu
  have hmeas : AEStronglyMeasurable u (traceSurfaceMeasure U) :=
    hu.continuous.aestronglyMeasurable
  have hσ_eq : (traceSurfaceMeasure U).restrict (frontier U) = traceSurfaceMeasure U := by
    rw [traceSurfaceMeasure, Measure.restrict_restrict_of_subset (le_refl (frontier U))]
  have hσ : (∫⁻ x in frontier U, ENNReal.ofReal |u x| ^ p.toReal ∂(traceSurfaceMeasure U))
      = ∫⁻ x, ENNReal.ofReal |u x| ^ p.toReal ∂(traceSurfaceMeasure U) := by
    rw [hσ_eq]
  have hInt : (∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂(traceSurfaceMeasure U))
      = ∫⁻ x in frontier U, ENNReal.ofReal |u x| ^ p.toReal ∂(traceSurfaceMeasure U) := by
    rw [hσ]
    exact lintegral_congr fun x => by rw [Real.eNorm_eq_ofReal_abs]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas, hInt]
  refine (ENNReal.rpow_le_rpow (hC₀ u hu) (by positivity)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]


/-- **`Lp` 的线性代表选取**：存在线性映射 `s : Lp ℝ p μ →ₗ[ℝ] (α → ℝ)`，使每个
`Lp` 元素都是其 `s`-像的 `a.e.` 等价类。

这是迹算子 `map_add`/`map_smul`/`congr_ae`（要求在**函数层面**逐点线性、逐函数相等）
能够同时成立的关键：`⇑(y + z) = ⇑y + ⇑z` 只有 `a.e.` 意义，而 `s` 由 `Lp` 的一组
基上任意选取代表元再线性延拓得到，故 `s (y + z) = s y + s z` 是**定义等式**。 -/
theorem trace_exists_linear_representative {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} :
    ∃ s : Lp ℝ p μ →ₗ[ℝ] (α → ℝ), ∀ y : Lp ℝ p μ, ⇑y =ᵐ[μ] s y := by
  classical
  set b := Module.Basis.ofVectorSpace ℝ (Lp ℝ p μ) with hb
  refine ⟨(Finsupp.linearCombination ℝ (fun i => ⇑(b i))).comp b.repr.toLinearMap, ?_⟩
  intro y
  have key : ∀ c : (Module.Basis.ofVectorSpaceIndex ℝ (Lp ℝ p μ)) →₀ ℝ,
      ⇑(Finsupp.linearCombination ℝ b c)
        =ᵐ[μ] Finsupp.linearCombination ℝ (fun i => ⇑(b i)) c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero =>
        rw [map_zero, map_zero]
        simpa using Lp.coeFn_zero ℝ p μ
    | add f g hf hg =>
        rw [map_add, map_add]
        exact (Lp.coeFn_add _ _).trans (hf.add hg)
    | single i a =>
        rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
        exact Lp.coeFn_smul a (b i)
  have hy : Finsupp.linearCombination ℝ b (b.repr y) = y := by
    rw [← Module.Basis.coe_repr_symm]
    exact LinearEquiv.symm_apply_apply b.repr y
  show ⇑y =ᵐ[μ] Finsupp.linearCombination ℝ (fun i => ⇑(b i)) (b.repr y)
  conv_lhs => rw [← hy]
  exact key (b.repr y)

variable {n : ℕ}

/-! ## 任务 1：迹只依赖 `u` 在 `U` 上的 `a.e.` 类 -/

/-- `u` 在 `U` 上的 `a.e.` 类属于 `W^{1,p}(U)`：存在一个整体定义的代表 `v ∈ W^{1,p}(U)`
在 `U` 上与 `u` 几乎处处相等。

`MemWkpOn` 用的是**全空间**弱导数，因此它对「在 `U` 上 `a.e.` 相等」并不不变；
本谓词把 `MemWkpOn` 搬到 `u` 在 `U` 上的 `a.e.` 类上，从而是类不变量
（`traceLocalW1p_congr`）。 -/
def traceLocalW1p (p : ℝ≥0∞) (U : Set (traceRn n)) (u : traceRn n → ℝ) : Prop :=
  ∃ v, MemWkpOn p 1 U v ∧ u =ᵐ[volume.restrict U] v

/-- 局部 `W^{1,p}(U)` 谓词只看 `u` 在 `U` 上的 `a.e.` 类。 -/
theorem traceLocalW1p_congr {p : ℝ≥0∞} {U : Set (traceRn n)} {u v : traceRn n → ℝ}
    (h : u =ᵐ[volume.restrict U] v) :
    traceLocalW1p p U u ↔ traceLocalW1p p U v := by
  constructor
  · rintro ⟨w, hw, huw⟩
    exact ⟨w, hw, h.symm.trans huw⟩
  · rintro ⟨w, hw, hvw⟩
    exact ⟨w, hw, h.trans hvw⟩

/-- 整体属于 `W^{1,p}(U)` 的函数局部属于 `W^{1,p}(U)`。 -/
theorem traceLocalW1p_of_memWkpOn {p : ℝ≥0∞} {U : Set (traceRn n)} {u : traceRn n → ℝ}
    (hu : MemWkpOn p 1 U u) : traceLocalW1p p U u :=
  ⟨u, hu, Filter.EventuallyEq.rfl⟩

/-- **规范代表**：把 `u` 在 `U` 外的值清零。 -/
noncomputable def traceCanonRep (U : Set (traceRn n)) (u : traceRn n → ℝ) : traceRn n → ℝ :=
  U.indicator u

/-- 规范代表与 `u` 在 `U` 上 `a.e.` 相等。 -/
theorem traceCanonRep_ae_eq_self {U : Set (traceRn n)} (hU : MeasurableSet U)
    (u : traceRn n → ℝ) : u =ᵐ[volume.restrict U] traceCanonRep U u := by
  rw [Filter.EventuallyEq, ae_restrict_iff' hU]
  filter_upwards with x hx
  exact (Set.indicator_of_mem hx u).symm

/-- **规范代表把 `U` 上的 `a.e.` 相等提升为整个空间上的 `a.e.` 相等**。 -/
theorem traceCanonRep_congr_ae {U : Set (traceRn n)} (hU : MeasurableSet U)
    {u v : traceRn n → ℝ} (h : u =ᵐ[volume.restrict U] v) :
    traceCanonRep U u =ᵐ[volume] traceCanonRep U v := by
  rw [Filter.EventuallyEq, ae_iff]
  have hnull : (volume.restrict U) {x | u x ≠ v x} = 0 := ae_iff.mp h
  rw [Measure.restrict_apply' hU] at hnull
  refine measure_mono_null ?_ hnull
  intro x hx
  have hxU : x ∈ U := by
    by_contra hmem
    exact hx (by simp only [traceCanonRep, Set.indicator_of_notMem hmem])
  refine ⟨fun huv => hx ?_, hxU⟩
  simp only [traceCanonRep, Set.indicator_of_mem hxU, huv]

/-- 局部 `W^{1,p}(U)` 谓词在规范代表上不变。 -/
theorem traceLocalW1p_canonRep {p : ℝ≥0∞} {U : Set (traceRn n)} (hU : MeasurableSet U)
    (u : traceRn n → ℝ) :
    traceLocalW1p p U u ↔ traceLocalW1p p U (traceCanonRep U u) :=
  traceLocalW1p_congr (traceCanonRep_ae_eq_self hU u)

/-- **`wkpENorm` 只依赖 `u` 在 `U` 上的 `a.e.` 类**。 -/
theorem wkpENorm_congr_of_ae_eq {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (hUo : IsOpen U) {u v : traceRn n → ℝ} (huv : u =ᵐ[volume.restrict U] v)
    (hu : MemWkpOn p k U u) (hv : MemWkpOn p k U v) :
    wkpENorm p k U u hu = wkpENorm p k U v hv := by
  rw [wkpENorm, wkpENorm]
  refine Finset.sum_congr rfl fun is _ => ?_
  have h1 : HasWeakDerivMulti u is.1 (Classical.choose (hu is.1 (mem_listsUpTo.mp is.2))) :=
    (Classical.choose_spec (hu is.1 (mem_listsUpTo.mp is.2))).1
  have h2 : HasWeakDerivMulti v is.1 (Classical.choose (hv is.1 (mem_listsUpTo.mp is.2))) :=
    (Classical.choose_spec (hv is.1 (mem_listsUpTo.mp is.2))).1
  exact eLpNorm_congr_ae (cb_hasWeakDerivMulti_ae_eq_on_open hUo huv h1 h2)

/-- **在 `U` 上 `a.e.` 为零的函数半范数为零**。 -/
theorem wkpENorm_eq_zero_of_ae_eq_zero {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (hUo : IsOpen U) {u : traceRn n → ℝ} (hu0 : u =ᵐ[volume.restrict U] 0)
    (hu : MemWkpOn p k U u) :
    wkpENorm p k U u hu = 0 := by
  rw [wkpENorm_congr_of_ae_eq hUo hu0 hu (memWkpOn_zero p k U), wkpENorm_zero]

/-! ## 任务 2：密度序列的 `L^p(σ)` Cauchy -/

section TraceClass

variable [NeZero n]

/-- 有界 `C¹` 区域上，连续函数在边界曲面测度下属于 `L^p`。 -/
theorem traceMemLp_of_continuous {U : Set (traceRn n)} (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {p : ℝ≥0∞} {a : traceRn n → ℝ} (ha : Continuous a) :
    MemLp a p (traceSurfaceMeasure U) := by
  haveI : IsFiniteMeasure (traceSurfaceMeasure U) :=
    ⟨traceSurfaceMeasure_univ_lt_top hUb hC1⟩
  have hK : IsCompact (frontier U) := trace_isCompact_frontier hUb
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  exact MemLp.of_bound ha.aestronglyMeasurable C (by
    filter_upwards [ae_restrict_mem measurableSet_frontier] with x hx
    exact hC x hx)

/-- 连续函数的边界迹作为 `L^p(σ)` 元素。 -/
noncomputable def traceSmoothLp {U : Set (traceRn n)} (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) (p : ℝ≥0∞) (a : traceRn n → ℝ) (ha : Continuous a) :
    Lp ℝ p (traceSurfaceMeasure U) :=
  MemLp.toLp a (traceMemLp_of_continuous hUb hC1 ha)

theorem traceSmoothLp_coeFn {U : Set (traceRn n)} (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) (p : ℝ≥0∞) (a : traceRn n → ℝ) (ha : Continuous a) :
    ⇑(traceSmoothLp hUb hC1 p a ha) =ᵐ[traceSurfaceMeasure U] a :=
  MemLp.coeFn_toLp _

theorem traceSmoothLp_add {U : Set (traceRn n)} (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) (p : ℝ≥0∞) {a b : traceRn n → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    traceSmoothLp hUb hC1 p (a + b) (ha.add hb)
      = traceSmoothLp hUb hC1 p a ha + traceSmoothLp hUb hC1 p b hb := by
  refine Lp.ext ?_
  have h1 : ⇑(traceSmoothLp hUb hC1 p (a + b) (ha.add hb))
      =ᵐ[traceSurfaceMeasure U] (a + b) := traceSmoothLp_coeFn hUb hC1 p (a + b) (ha.add hb)
  have h2 : ⇑(traceSmoothLp hUb hC1 p a ha + traceSmoothLp hUb hC1 p b hb)
      =ᵐ[traceSurfaceMeasure U] (a + b) :=
    (Lp.coeFn_add _ _).trans ((traceSmoothLp_coeFn hUb hC1 p a ha).add
      (traceSmoothLp_coeFn hUb hC1 p b hb))
  exact h1.trans h2.symm

theorem traceSmoothLp_smul {U : Set (traceRn n)} (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) (p : ℝ≥0∞) (c : ℝ) {a : traceRn n → ℝ}
    (ha : Continuous a) :
    traceSmoothLp hUb hC1 p (c • a) (ha.const_smul c)
      = c • traceSmoothLp hUb hC1 p a ha := by
  refine Lp.ext ?_
  have h1 : ⇑(traceSmoothLp hUb hC1 p (c • a) (ha.const_smul c))
      =ᵐ[traceSurfaceMeasure U] (c • a) :=
    traceSmoothLp_coeFn hUb hC1 p (c • a) (ha.const_smul c)
  have h2 : ⇑(c • traceSmoothLp hUb hC1 p a ha)
      =ᵐ[traceSurfaceMeasure U] (c • a) :=
    (Lp.coeFn_smul c _).trans ((traceSmoothLp_coeFn hUb hC1 p a ha).const_smul c)
  exact h1.trans h2.symm

end TraceClass



/-! ## 迹算子构造：步骤 1–2（2026-11-28 第四轮完成）

本区把 `traceOperatorCore_nonempty`（`k = 1`、`p ≠ ⊤`）的构造拆成可复用的解析组件，
已完成 **步骤 1（`a.e.` 类不变性）** 与 **步骤 2（密度序列的 `L^p(σ)` Cauchy 与极限）**。

**步骤 1：迹只依赖 `u` 在 `U` 上的 `a.e.` 类**

* `traceLocalW1p p U u`：`∃ v, MemWkpOn p 1 U v ∧ u =ᵐ[volume.restrict U] v`
  ——`MemWkpOn` 用全空间弱导数，对「`U` 上 `a.e.` 相等」并不不变；本谓词把它搬到
  `u` 在 `U` 上的 `a.e.` 类上，从而是**类不变量**（`traceLocalW1p_congr`）；
* `traceCanonRep U u = U.indicator u`：规范代表把 `U` 上的 `a.e.` 相等提升为
  **全空间** `a.e.` 相等（`traceCanonRep_congr_ae`），且 `traceLocalW1p` 在它上面不变
  （`traceLocalW1p_canonRep`）；
* `wkpENorm_congr_of_ae_eq`：`wkpENorm` 只依赖 `u` 在 `U` 上的 `a.e.` 类
  （逐分量用 `cb_hasWeakDerivMulti_ae_eq_on_open`）；
* `wkpENorm_eq_zero_of_ae_eq_zero`：在 `U` 上 `a.e.` 为零的函数半范数为零。

**步骤 2：密度序列的迹在 `L^p(σ)` 中 Cauchy，且有唯一极限**

* `traceMemLp_of_continuous` / `traceSmoothLp`：连续函数在边界曲面测度下的 `L^p` 元素，
  对加法、数乘线性（`traceSmoothLp_add`、`traceSmoothLp_smul`）；
* `traceEnergy`（迹估计中的能量泛函）、`traceJetSum`（`L^p(U)` 半范数之和）；
  `lintegral_abs_rpow_eq_eLpNorm_rpow`、`traceEnergy_eq`（能量按分量展开为 `eLpNorm` 的
  `q` 次幂）、`traceEnergy_le_jetSum_rpow`、`traceEnergy_rpow_inv_le_jetSum`；
* `trace_eLpNorm_le_jetSum`：**迹估计的半范数之和形式**
  `‖u‖_{L^p(∂U;σ)} ≤ C Σ_{|α|≤1} ‖D^α u‖_{L^p(U)}`（`1 ≤ p < ∞`，常数 `C < ∞`）；
* `iterDeriv_sub`：光滑函数的迭代导数对减法线性；
* `traceJetErr`、`traceJetErr_tendsto`、`traceJetErr_congr`：密度序列的弱导数逼近误差，
  各分量趋于零时误差和也趋于零，且只依赖弱导数代表在 `U` 上的 `a.e.` 类；
* `eLpNorm_sub_sub_le`、`traceJetSum_sub_le`：差的 jet 半范数被两组逼近误差之和控制；
* `traceApprox_cauchy`：**密度序列的迹在 `L^p(σ)` 中 Cauchy**（`ε`-`N` 估计，
  `Metric.cauchySeq_iff`）；
* `traceApprox_exists_tendsto`：**极限存在**（`Lp` 完备性，
  `cauchySeq_tendsto_of_complete`）；
* `traceApprox_tendsto_unique`：**极限的独立性**：两组弱导数在 `U` 上 `a.e.` 相同的密度
  序列给出同一 `L^p(σ)` 极限。

**尚未完成（步骤 3–6）**：

3. `traceClass : (traceRn n → ℝ) → Lp ℝ p (traceSurfaceMeasure U)`：需要把
   `traceApprox_exists_tendsto` 与 `traceApprox_tendsto_unique` 打包成
   「`∃ y, 一切密度序列都收敛到 y`」的形式后用 `Classical.choice` 取极限；
   以及 `bound`（迹范数被 `wkpENorm` 控制）与 `toFun`/`map_add`/`map_smul`/`congr_ae`
   的组装（用 `trace_exists_linear_representative` 的线性代表 `s`）。
4. `eq_of_memCkUpTo`：`u ∈ C¹(Ū)` 时迹等于经典边值。需要：由
   `exists_contDiff_one_eqOn_closure` 取整体 `C¹` 代表 `v`，证 `MemWkpOn p 1 U v`
   （`hasWeakDeriv_of_contDiff_one` + 有界区域上连续函数属 `L^p`），
   再用迹估计说明密度序列的迹收敛到 `v|_{∂U}`。
5. `n = 0` 的真空情形（`traceIsC1Boundary` 迫使 `frontier U = ∅`，故 `σ = 0`，取零算子），
   用 `Nat.exists_eq_succ_of_ne_zero` 分流。

`traceOperatorCore_nonempty` 已在 `k = 1`、`p ≠ ⊤` 下**证明**（见文件末尾「迹算子的构造」）。 -/

open Filter

variable {n : ℕ}

section Energy

variable [NeZero n]

/-- 迹估计中出现的能量泛函：`E(u) = ∫⁻_U (|u|^q + Σ_j |D_j u|^q)`，`q = p.toReal`。 -/
noncomputable def traceEnergy (p : ℝ≥0∞) (U : Set (traceRn n)) (u : traceRn n → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in U, (ENNReal.ofReal |u z| ^ p.toReal
    + ∑ j : Fin n, ENNReal.ofReal |iterDeriv u [j] z| ^ p.toReal)

/-- 迹估计的「`L^p(U)` 半范数之和」形式。 -/
noncomputable def traceJetSum (p : ℝ≥0∞) (U : Set (traceRn n)) (u : traceRn n → ℝ) : ℝ≥0∞ :=
  eLpNorm u p (volume.restrict U)
    + ∑ j : Fin n, eLpNorm (iterDeriv u [j]) p (volume.restrict U)

/-- 光滑函数的一阶偏导连续。 -/
theorem continuous_iterDeriv_one {u : traceRn n → ℝ} (hu : ContDiff ℝ 1 u) (j : Fin n) :
    Continuous (iterDeriv u [j]) := by
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have h2 : Continuous fun x : traceRn n => (fderiv ℝ u x) (EuclideanSpace.single j 1) :=
    hfd.clm_apply (continuous_const : Continuous fun _ : traceRn n => EuclideanSpace.single j (1 : ℝ))
  simpa [iterDeriv_cons] using h2

/-- `∫⁻ |f|^q` 等于 `eLpNorm f p` 的 `q` 次幂（`q = p.toReal`）。 -/
theorem lintegral_abs_rpow_eq_eLpNorm_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {U : Set (traceRn n)} {f : traceRn n → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U)) :
    ∫⁻ z in U, ENNReal.ofReal |f z| ^ p.toReal
      = (eLpNorm f p (volume.restrict U)) ^ p.toReal := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have h1 : ∫⁻ z in U, ENNReal.ofReal |f z| ^ p.toReal
      = ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂(volume.restrict U) := by
    refine lintegral_congr fun z => ?_
    rw [Real.eNorm_eq_ofReal_abs]
  rw [h1, lintegral_rpow_eNorm_eq_rpow_eLpNorm' (f := f) (q := p.toReal) hq,
    eLpNorm_eq_eLpNorm' hp0 hptop hf]

/-- 光滑函数的能量泛函按分量展开为 `eLpNorm` 的 `q` 次幂之和。 -/
theorem traceEnergy_eq {U : Set (traceRn n)} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {u : traceRn n → ℝ} (hu : ContDiff ℝ 1 u) :
    traceEnergy p U u
      = (eLpNorm u p (volume.restrict U)) ^ p.toReal
        + ∑ j : Fin n, (eLpNorm (iterDeriv u [j]) p (volume.restrict U)) ^ p.toReal := by
  have hcontj : ∀ j : Fin n, Continuous (iterDeriv u [j]) := fun j =>
    continuous_iterDeriv_one hu j
  have hbase : Continuous fun z : traceRn n => ENNReal.ofReal |u z| :=
    ENNReal.continuous_ofReal.comp hu.continuous.abs
  have hA : Measurable fun z : traceRn n => ENNReal.ofReal |u z| ^ p.toReal :=
    ENNReal.continuous_rpow_const.measurable.comp hbase.measurable
  have hB : ∀ j : Fin n,
      Measurable fun z : traceRn n => ENNReal.ofReal |iterDeriv u [j] z| ^ p.toReal := by
    intro j
    have hb : Continuous fun z : traceRn n => ENNReal.ofReal |iterDeriv u [j] z| :=
      ENNReal.continuous_ofReal.comp (hcontj j).abs
    exact ENNReal.continuous_rpow_const.measurable.comp hb.measurable
  rw [traceEnergy, lintegral_add_left hA, lintegral_finsetSum _ (fun j _ => hB j)]
  congr 1
  · exact lintegral_abs_rpow_eq_eLpNorm_rpow hp0 hptop hu.continuous.aestronglyMeasurable
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact lintegral_abs_rpow_eq_eLpNorm_rpow hp0 hptop (hcontj j).aestronglyMeasurable

/-- **能量泛函被 `L^p(U)` 半范数之和的 `q` 次幂控制**。 -/
theorem traceEnergy_le_jetSum_rpow {U : Set (traceRn n)} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {u : traceRn n → ℝ} (hu : ContDiff ℝ 1 u) :
    traceEnergy p U u ≤ (traceJetSum p U u) ^ p.toReal := by
  have hq1 : 1 ≤ p.toReal := by
    have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp1
    simpa using h1
  rw [traceEnergy_eq hp0 hptop hu, traceJetSum]
  set x : ℝ≥0∞ := eLpNorm u p (volume.restrict U) with hx
  set S : ℝ≥0∞ := ∑ j : Fin n, eLpNorm (iterDeriv u [j]) p (volume.restrict U) with hS
  have hsum : ∑ j : Fin n, (eLpNorm (iterDeriv u [j]) p (volume.restrict U)) ^ p.toReal
      ≤ S ^ p.toReal := by
    rw [hS]
    exact trace_sum_rpow_le_rpow_sum Finset.univ
      (fun j : Fin n => eLpNorm (iterDeriv u [j]) p (volume.restrict U)) hq1
  calc x ^ p.toReal
        + ∑ j : Fin n, (eLpNorm (iterDeriv u [j]) p (volume.restrict U)) ^ p.toReal
      ≤ x ^ p.toReal + S ^ p.toReal := by gcongr
    _ ≤ (x + S) ^ p.toReal := ENNReal.add_rpow_le_rpow_add x S hq1

/-- **`q` 次根形式**：`E(u)^{1/q} ≤ Σ_{|α|≤1} ‖D^α u‖_{L^p(U)}`。 -/
theorem traceEnergy_rpow_inv_le_jetSum {U : Set (traceRn n)} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {u : traceRn n → ℝ} (hu : ContDiff ℝ 1 u) :
    (traceEnergy p U u) ^ (1 / p.toReal) ≤ traceJetSum p U u := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  refine (ENNReal.rpow_le_rpow (traceEnergy_le_jetSum_rpow hp1 hp0 hptop hu)
    (by positivity)).trans (le_of_eq ?_)
  rw [one_div, ← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]

/-- **迹估计（半范数之和形式）**：`1 ≤ p < ∞` 时存在常数 `C < ∞`，使
`‖u‖_{L^p(∂U;σ)} ≤ C Σ_{|α|≤1} ‖D^α u‖_{L^p(U)}` 对一切 `C¹` 的 `u` 成立。 -/
theorem trace_eLpNorm_le_jetSum {U : Set (traceRn n)} (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u : traceRn n → ℝ), ContDiff ℝ 1 u →
      eLpNorm u p (traceSurfaceMeasure U) ≤ C * traceJetSum p U u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨C, hCtop, hC⟩ := trace_eLpNorm_frontier_le_energy hUb hC1 hp1 hptop
  refine ⟨C, hCtop, fun u hu => ?_⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact absurd hp1 (not_le.mpr zero_lt_one)
  have hE : (traceEnergy p U u) ^ (1 / p.toReal) ≤ traceJetSum p U u :=
    traceEnergy_rpow_inv_le_jetSum hp1 hp0 hptop hu
  calc eLpNorm u p (traceSurfaceMeasure U)
      ≤ C * (traceEnergy p U u) ^ (1 / p.toReal) := hC u hu
    _ ≤ C * traceJetSum p U u := by gcongr

/-- 光滑函数的迭代导数对减法线性。 -/
theorem iterDeriv_sub {u v : traceRn n → ℝ} (is : MultiIndex n)
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) :
    iterDeriv (u - v) is = fun x => iterDeriv u is x - iterDeriv v is x := by
  have h1 : (u - v) = fun x => u x + -v x := by
    funext x; rfl
  have hneg : iterDeriv (fun x => -v x) is = fun x => -iterDeriv v is x :=
    iterDeriv_neg v is hv
  rw [h1, iterDeriv_add u (fun x => -v x) is hu hv.neg, hneg]
  funext x
  rfl

/-! ### 逼近误差与 Cauchy 估计 -/

/-- 密度序列的弱导数逼近误差（与     raceJetSum 的结构平行：[] 与各 [j]）。 -/
noncomputable def traceJetErr (p : ℝ≥0∞) (U : Set (traceRn n))
    (g : MultiIndex n → traceRn n → ℝ) (a : traceRn n → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => a x - g [] x) p (volume.restrict U)
    + ∑ j : Fin n, eLpNorm (fun x => iterDeriv a [j] x - g [j] x) p (volume.restrict U)

/-- 每个多指标的逼近误差都趋于零时，    raceJetErr 也趋于零。 -/
theorem traceJetErr_tendsto {p : ℝ≥0∞} {U : Set (traceRn n)}
    {g : MultiIndex n → traceRn n → ℝ} {a : ℕ → traceRn n → ℝ}
    (hconv : ∀ α : MultiIndex n, α.length ≤ 1 →
      Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (a m) α x - g α x) p
        (volume.restrict U)) atTop (nhds 0)) :
    Filter.Tendsto (fun m => traceJetErr p U g (a m)) atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (a m) [] x - g [] x) p
      (volume.restrict U)) atTop (nhds 0) := hconv [] (by simp)
  have hj : Filter.Tendsto (fun m => ∑ j : Fin n,
      eLpNorm (fun x => iterDeriv (a m) [j] x - g [j] x) p (volume.restrict U))
      atTop (nhds (∑ j : Fin n, (0 : ℝ≥0∞))) :=
    tendsto_finsetSum _ (fun j _ => hconv [j] (by simp))
  have h := h0.add hj
  simpa [traceJetErr] using h

/--     raceJetErr 只依赖弱导数代表在 U 上的 .e. 类。 -/
theorem traceJetErr_congr {p : ℝ≥0∞} {U : Set (traceRn n)} {a : traceRn n → ℝ}
    {g₁ g₂ : MultiIndex n → traceRn n → ℝ}
    (h0 : g₁ [] =ᵐ[volume.restrict U] g₂ [])
    (hj : ∀ j : Fin n, g₁ [j] =ᵐ[volume.restrict U] g₂ [j]) :
    traceJetErr p U g₁ a = traceJetErr p U g₂ a := by
  have h0' : (fun x => a x - g₁ [] x) =ᵐ[volume.restrict U] (fun x => a x - g₂ [] x) := by
    filter_upwards [h0] with x hx
    rw [hx]
  have hj' : ∀ j : Fin n, (fun x => iterDeriv a [j] x - g₁ [j] x)
      =ᵐ[volume.restrict U] (fun x => iterDeriv a [j] x - g₂ [j] x) := by
    intro j
    filter_upwards [hj j] with x hx
    rw [hx]
  rw [traceJetErr, traceJetErr, eLpNorm_congr_ae h0']
  congr 1
  exact Finset.sum_congr rfl (fun j _ => eLpNorm_congr_ae (hj' j))

/-- 差的 eLpNorm 被两项误差之和控制。 -/
theorem eLpNorm_sub_sub_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {μ : Measure (traceRn n)}
    {f₁ f₂ g : traceRn n → ℝ} :
    eLpNorm (fun x => f₁ x - f₂ x) p μ
      ≤ eLpNorm (fun x => f₁ x - g x) p μ + eLpNorm (fun x => f₂ x - g x) p μ := by
  have h : (fun x => f₁ x - f₂ x)
      =ᵐ[μ] ((fun x => f₁ x - g x) - (fun x => f₂ x - g x)) := by
    filter_upwards with x
    simp only [Pi.sub_apply]
    ring
  rw [eLpNorm_congr_ae h]
  exact eLpNorm_sub_le hp1

/-- **Jet 半范数之和的差估计**：、 的差被两组逼近误差控制。 -/
theorem traceJetSum_sub_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {U : Set (traceRn n)}
    {a b : traceRn n → ℝ} (ha : ContDiff ℝ (↑(⊤ : ℕ∞)) a)
    (hb : ContDiff ℝ (↑(⊤ : ℕ∞)) b) {g₁ g₂ : MultiIndex n → traceRn n → ℝ}
    (hae : ∀ α : MultiIndex n, α.length ≤ 1 → g₁ α =ᵐ[volume.restrict U] g₂ α) :
    traceJetSum p U (fun x => a x - b x) ≤ traceJetErr p U g₁ a + traceJetErr p U g₂ b := by
  have hb' : traceJetErr p U g₂ b = traceJetErr p U g₁ b :=
    traceJetErr_congr (h0 := (hae [] (by simp)).symm) (hj := fun j => (hae [j] (by simp)).symm)
  rw [hb', traceJetSum, traceJetErr, traceJetErr]
  have hsub : ∀ j : Fin n, iterDeriv (fun x => a x - b x) [j]
      = fun x => iterDeriv a [j] x - iterDeriv b [j] x := fun j =>
    iterDeriv_sub [j] ha hb
  simp only [hsub]
  have h0 := eLpNorm_sub_sub_le (p := p) (μ := volume.restrict U) hp1
    (f₁ := a) (f₂ := b) (g := g₁ [])
  have hj : ∀ j : Fin n, eLpNorm (fun x => iterDeriv a [j] x - iterDeriv b [j] x) p
        (volume.restrict U) ≤ eLpNorm (fun x => iterDeriv a [j] x - g₁ [j] x) p
          (volume.restrict U) + eLpNorm (fun x => iterDeriv b [j] x - g₁ [j] x) p
            (volume.restrict U) :=
    fun j => eLpNorm_sub_sub_le (p := p) (μ := volume.restrict U) hp1
  calc eLpNorm (fun x => a x - b x) p (volume.restrict U)
        + ∑ j : Fin n, eLpNorm (fun x => iterDeriv a [j] x - iterDeriv b [j] x) p
            (volume.restrict U)
      ≤ (eLpNorm (fun x => a x - g₁ [] x) p (volume.restrict U)
          + eLpNorm (fun x => b x - g₁ [] x) p (volume.restrict U))
        + ∑ j : Fin n, (eLpNorm (fun x => iterDeriv a [j] x - g₁ [j] x) p
            (volume.restrict U)
          + eLpNorm (fun x => iterDeriv b [j] x - g₁ [j] x) p (volume.restrict U)) :=
        add_le_add h0 (Finset.sum_le_sum (fun j _ => hj j))
    _ = (eLpNorm (fun x => a x - g₁ [] x) p (volume.restrict U)
          + ∑ j : Fin n, eLpNorm (fun x => iterDeriv a [j] x - g₁ [j] x) p
              (volume.restrict U))
        + (eLpNorm (fun x => b x - g₁ [] x) p (volume.restrict U)
          + ∑ j : Fin n, eLpNorm (fun x => iterDeriv b [j] x - g₁ [j] x) p
              (volume.restrict U)) := by
        rw [Finset.sum_add_distrib]
        ac_rfl

/-! ### Cauchy 性与极限 -/

/-- **密度序列的迹在 `L^p(σ)` 中 Cauchy**。

这就是 `traceOperatorCore_nonempty` 的第二步：把迹估计用到光滑逼近序列的差上，
再用弱导数的 `L^p(U)` 收敛性把误差压到零。 -/
theorem traceApprox_cauchy {U : Set (traceRn n)} (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {a : ℕ → traceRn n → ℝ} (ha : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (a m))
    {g : MultiIndex n → traceRn n → ℝ}
    (hconv : ∀ α : MultiIndex n, α.length ≤ 1 →
      Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (a m) α x - g α x) p
        (volume.restrict U)) atTop (nhds 0)) :
    CauchySeq (fun m => traceSmoothLp hUb hC1 p (a m) (ha m).continuous) := by
  have hp1 : 1 ≤ p := Fact.out
  obtain ⟨C, hCtop, hC⟩ := trace_eLpNorm_le_jetSum (n := n) hUb hC1 hp1 hptop
  have herr : Filter.Tendsto (fun m => traceJetErr p U g (a m)) atTop (nhds 0) :=
    traceJetErr_tendsto hconv
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set K : ℝ := C.toReal with hKdef
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hCeq : C = ENNReal.ofReal K := (ENNReal.ofReal_toReal hCtop.ne).symm
  set ε' : ℝ := ε / (2 * (K + 1)) with hε'def
  have hK1 : 0 < K + 1 := by linarith
  have hε'pos : 0 < ε' := by
    rw [hε'def]
    positivity
  have hev : ∀ᶠ m in atTop, traceJetErr p U g (a m) < ENNReal.ofReal ε' :=
    herr.eventually (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr hε'pos))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun m hm k hk => ?_⟩
  set y : ℕ → Lp ℝ p (traceSurfaceMeasure U) :=
    fun m => traceSmoothLp hUb hC1 p (a m) (ha m).continuous with hydef
  -- 关键估计：`eLpNorm (a m - a k) < ofReal ε`
  have hAmk : eLpNorm (fun x => a m x - a k x) p (traceSurfaceMeasure U)
      < ENNReal.ofReal ε := by
    have h1 : eLpNorm (fun x => a m x - a k x) p (traceSurfaceMeasure U)
        ≤ C * traceJetSum p U (fun x => a m x - a k x) :=
      hC _ (((ha m).sub (ha k)).of_le (m := 1) (by simp))
    have h2 : traceJetSum p U (fun x => a m x - a k x)
        ≤ traceJetErr p U g (a m) + traceJetErr p U g (a k) :=
      traceJetSum_sub_le (n := n) hp1 (ha m) (ha k)
        (fun α _ => Filter.EventuallyEq.refl _ (g α))
    have h3 : traceJetErr p U g (a m) + traceJetErr p U g (a k)
        ≤ ENNReal.ofReal (2 * ε') := by
      have h2e : (2 : ℝ) * ε' = ε' + ε' := by ring
      rw [h2e, ENNReal.ofReal_add (le_of_lt hε'pos) (le_of_lt hε'pos)]
      exact add_le_add (le_of_lt (hN m hm)) (le_of_lt (hN k hk))
    have h4 : C * ENNReal.ofReal (2 * ε') = ENNReal.ofReal (K * (2 * ε')) := by
      rw [hCeq, ← ENNReal.ofReal_mul (show (0:ℝ) ≤ K by linarith)]
    have h5 : K * (2 * ε') < ε := by
      have h2 : K * (2 * ε') = K * ε / (K + 1) := by
        rw [hε'def]
        field_simp
      rw [h2, div_lt_iff₀ hK1]
      nlinarith [hK0, hε]
    calc eLpNorm (fun x => a m x - a k x) p (traceSurfaceMeasure U)
        ≤ C * traceJetSum p U (fun x => a m x - a k x) := h1
      _ ≤ C * (traceJetErr p U g (a m) + traceJetErr p U g (a k)) := by gcongr
      _ ≤ C * ENNReal.ofReal (2 * ε') := by gcongr
      _ = ENNReal.ofReal (K * (2 * ε')) := h4
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr h5
  -- 把 `L^p` 距离化成上式左端
  have hdist : dist (y m) (y k) = (eLpNorm (fun x => a m x - a k x) p
      (traceSurfaceMeasure U)).toReal := by
    rw [Lp.dist_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [traceSmoothLp_coeFn hUb hC1 p (a m) (ha m).continuous,
      traceSmoothLp_coeFn hUb hC1 p (a k) (ha k).continuous] with x h2 h3
    simp only [hydef, Pi.sub_apply, h2, h3]
  rw [hdist]
  exact ENNReal.toReal_lt_of_lt_ofReal hAmk

/-- **迹极限的存在性**：满足密度收敛条件的光滑序列，其迹在 `L^p(σ)` 中有极限。 -/
theorem traceApprox_exists_tendsto {U : Set (traceRn n)} (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {a : ℕ → traceRn n → ℝ} (ha : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (a m))
    {g : MultiIndex n → traceRn n → ℝ}
    (hconv : ∀ α : MultiIndex n, α.length ≤ 1 →
      Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (a m) α x - g α x) p
        (volume.restrict U)) atTop (nhds 0)) :
    ∃ y : Lp ℝ p (traceSurfaceMeasure U),
      Filter.Tendsto (fun m => traceSmoothLp hUb hC1 p (a m) (ha m).continuous)
        atTop (nhds y) := by
  exact cauchySeq_tendsto_of_complete (traceApprox_cauchy hUb hC1 hptop ha hconv)

end Energy


variable {n : ℕ}

section Unique

variable [NeZero n]

/-- **迹极限的独立性**：两组弱导数在 `U` 上 `a.e.` 相同的密度序列，其迹的 `L^p(σ)` 极限相同。

证明：对 `a m - b m` 用迹估计（半范数之和形式），再用 `traceJetSum_sub_le` 把差控制为
两组逼近误差之和；误差趋于零，故差的 `L^p(σ)` 范数趋于零。 -/
theorem traceApprox_tendsto_unique {U : Set (traceRn n)} (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {a b : ℕ → traceRn n → ℝ} (ha : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (a m))
    (hb : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (b m))
    {g₁ g₂ : MultiIndex n → traceRn n → ℝ}
    (hconv₁ : ∀ α : MultiIndex n, α.length ≤ 1 →
      Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (a m) α x - g₁ α x) p
        (volume.restrict U)) atTop (nhds 0))
    (hconv₂ : ∀ α : MultiIndex n, α.length ≤ 1 →
      Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (b m) α x - g₂ α x) p
        (volume.restrict U)) atTop (nhds 0))
    (hae : ∀ α : MultiIndex n, α.length ≤ 1 → g₁ α =ᵐ[volume.restrict U] g₂ α)
    {y z : Lp ℝ p (traceSurfaceMeasure U)}
    (hy : Filter.Tendsto (fun m => traceSmoothLp hUb hC1 p (a m) (ha m).continuous)
      atTop (nhds y))
    (hz : Filter.Tendsto (fun m => traceSmoothLp hUb hC1 p (b m) (hb m).continuous)
      atTop (nhds z)) :
    y = z := by
  have hp1 : 1 ≤ p := Fact.out
  obtain ⟨C, hCtop, hC⟩ := trace_eLpNorm_le_jetSum (n := n) hUb hC1 hp1 hptop
  set Y : ℕ → Lp ℝ p (traceSurfaceMeasure U) :=
    fun m => traceSmoothLp hUb hC1 p (a m) (ha m).continuous with hYdef
  set Z : ℕ → Lp ℝ p (traceSurfaceMeasure U) :=
    fun m => traceSmoothLp hUb hC1 p (b m) (hb m).continuous with hZdef
  have e₁ : Filter.Tendsto (fun m => traceJetErr p U g₁ (a m)) atTop (nhds 0) :=
    traceJetErr_tendsto hconv₁
  have e₂ : Filter.Tendsto (fun m => traceJetErr p U g₂ (b m)) atTop (nhds 0) :=
    traceJetErr_tendsto hconv₂
  -- 用 `ε`-`N` 语言证明距离趋于零
  have hdist0 : Filter.Tendsto (fun m => dist (Y m) (Z m)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set K : ℝ := C.toReal with hKdef
    have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
    have hCeq : C = ENNReal.ofReal K := (ENNReal.ofReal_toReal hCtop.ne).symm
    set δ : ℝ := ε / (2 * (K + 1)) with hδdef
    have hK1 : 0 < K + 1 := by linarith
    have hδpos : 0 < δ := by
      rw [hδdef]
      positivity
    have ev₁ : ∀ᶠ m in atTop, traceJetErr p U g₁ (a m) < ENNReal.ofReal δ :=
      e₁.eventually (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr hδpos))
    have ev₂ : ∀ᶠ m in atTop, traceJetErr p U g₂ (b m) < ENNReal.ofReal δ :=
      e₂.eventually (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr hδpos))
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ev₁
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ev₂
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have hm₁ : traceJetErr p U g₁ (a m) < ENNReal.ofReal δ :=
      hN₁ m (le_trans (le_max_left _ _) hm)
    have hm₂ : traceJetErr p U g₂ (b m) < ENNReal.ofReal δ :=
      hN₂ m (le_trans (le_max_right _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    have hdist : dist (Y m) (Z m)
        = (eLpNorm (fun x => a m x - b m x) p (traceSurfaceMeasure U)).toReal := by
      rw [Lp.dist_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [traceSmoothLp_coeFn hUb hC1 p (a m) (ha m).continuous,
        traceSmoothLp_coeFn hUb hC1 p (b m) (hb m).continuous] with x h2 h3
      simp only [hYdef, hZdef, Pi.sub_apply, h2, h3]
    rw [hdist]
    refine ENNReal.toReal_lt_of_lt_ofReal ?_
    calc eLpNorm (fun x => a m x - b m x) p (traceSurfaceMeasure U)
        ≤ C * traceJetSum p U (fun x => a m x - b m x) :=
          hC _ (((ha m).sub (hb m)).of_le (m := 1) (by simp))
      _ ≤ C * (traceJetErr p U g₁ (a m) + traceJetErr p U g₂ (b m)) := by
          gcongr
          exact traceJetSum_sub_le (n := n) hp1 (ha m) (hb m) hae
      _ ≤ C * ENNReal.ofReal (2 * δ) := by
          gcongr
          rw [show (2 : ℝ) * δ = δ + δ from by ring,
            ENNReal.ofReal_add (le_of_lt hδpos) (le_of_lt hδpos)]
          exact add_le_add (le_of_lt hm₁) (le_of_lt hm₂)
      _ = ENNReal.ofReal (K * (2 * δ)) := by
          rw [hCeq, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ K by linarith)]
      _ < ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_lt_ofReal_iff hε]
          have h2 : K * (2 * δ) = K * ε / (K + 1) := by
            rw [hδdef]
            field_simp
          rw [h2, div_lt_iff₀ hK1]
          nlinarith [hK0, hε]
  have hY : Filter.Tendsto Y atTop (nhds y) := by
    simpa [hYdef] using hy
  have hZ : Filter.Tendsto Z atTop (nhds z) := by
    simpa [hZdef] using hz
  have hsub : Filter.Tendsto (fun m => Y m - Z m) atTop (nhds (y - z)) := hY.sub hZ
  have hzero : Filter.Tendsto (fun m => Y m - Z m) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [dist_eq_norm] using hdist0
  exact sub_eq_zero.mp (tendsto_nhds_unique hsub hzero)

end Unique


/-! # 迹算子的构造（`k = 1`、`p ≠ ⊤`）

本节把 `traceOperatorCore_nonempty` 的构造拆成可复用的组件并完成证明：

* `traceGeo`：构造所需的区域数据（有界开、`C¹` 边界、`1 ≤ p < ∞`）；
* `traceApproxData` / `traceLimitOfMem` / `traceClass`：由 `W^{1,p}(U)` 的弱导数
  代表经光滑逼近取 `L^p(σ)` 极限，得到迹类；
* `traceClass_add` / `traceClass_smul` / `traceClass_congr_ae`：线性与类不变性；
* `traceClass_eLpNorm_le`：迹估计；
* `traceToFun` / `traceCoreOfGeo`：组装成 `traceOperatorCore p 1 U`；
* `traceOperatorCore_nonempty`：`k = 1`、`p ≠ ⊤` 情形（含 `n = 0` 的真空情形）。 -/


/-! ## `k = 1` 的多指标求和分解 -/

/-- `listsUpTo 0 = {[]}`：长度不超过 `0` 的多指标只有空列表。 -/
theorem trace_listsUpTo_zero : listsUpTo (n := n) 0 = {[]} := by
  ext l
  rw [mem_listsUpTo, Finset.mem_singleton]
  constructor
  · intro h; exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
  · intro h; subst h; simp

/-- `listsUpTo 1` 由空列表与单方向列表组成。 -/
theorem trace_listsUpTo_one :
    listsUpTo (n := n) 1 = insert [] (Finset.univ.image (fun j : Fin n => [j])) := by
  ext l
  rw [mem_listsUpTo, Finset.mem_insert, Finset.mem_image]
  constructor
  · intro h
    match l, h with
    | [], _ => exact Or.inl rfl
    | [j], _ => exact Or.inr ⟨j, Finset.mem_univ _, rfl⟩
    | _ :: _ :: _, h => exact absurd h (by simp)
  · rintro (rfl | ⟨j, -, rfl⟩)
    · simp
    · simp

/-- `k = 1` 时迹元组的乘积范数就是零阶迹的 `L^p(σ)` 半范数。 -/
theorem traceTupleENorm_one (p : ℝ≥0∞) (U : Set (traceRn n))
    (f : MultiIndex n → traceRn n → ℝ) :
    traceTupleENorm p 1 U f = eLpNorm (f []) p (traceSurfaceMeasure U) := by
  rw [traceTupleENorm, trace_listsUpTo_zero]
  have h : ∀ is ∈ ({[]} : Finset (List (Fin n))).attach,
      eLpNorm (f ↑is) p (traceSurfaceMeasure U)
        = eLpNorm (f []) p (traceSurfaceMeasure U) := by
    rintro ⟨l, hl⟩ -
    have hl' : l = [] := by simpa using hl
    subst hl'
    rfl
  rw [Finset.sum_congr rfl h]
  simp

/-- 沿 `|α| ≤ 1` 的多指标求和分解为「空列表 + 各单方向」。 -/
theorem trace_sum_listsUpTo_one (F : List (Fin n) → ℝ≥0∞) :
    (∑ is ∈ (listsUpTo (n := n) 1).attach, F is.1) = F [] + ∑ j : Fin n, F [j] := by
  rw [Finset.sum_attach, trace_listsUpTo_one,
    Finset.sum_insert (by simp : ([] : List (Fin n)) ∉ Finset.univ.image (fun j : Fin n => [j])),
    Finset.sum_image (by
      intro i _ j _ h
      simpa using h)]



/-! ## `wkpENorm` 在 `k = 1` 时的展开 -/

/-- `k = 1` 时 `wkpENorm` 展开为「`L^p(U)` 半范数 + 各方向弱导数的半范数」。 -/
theorem trace_wkpENorm_one_eq {p : ℝ≥0∞} {U : Set (traceRn n)} {u : traceRn n → ℝ}
    (hu : MemWkpOn p 1 U u) :
    wkpENorm p 1 U u hu
      = eLpNorm u p (volume.restrict U)
        + ∑ j : Fin n, eLpNorm (Classical.choose (hu [j] (by simp))) p
            (volume.restrict U) := by
  rw [wkpENorm]
  set F : List (Fin n) → ℝ≥0∞ := fun is =>
    if h : is.length ≤ 1 then eLpNorm (Classical.choose (hu is h)) p (volume.restrict U)
    else 0 with hF
  have h1 : (∑ is ∈ (listsUpTo (n := n) 1).attach,
      eLpNorm (Classical.choose (hu is.1 (mem_listsUpTo.mp is.2))) p (volume.restrict U))
      = ∑ is ∈ (listsUpTo (n := n) 1).attach, F is.1 := by
    refine Finset.sum_congr rfl fun is _ => ?_
    show eLpNorm (Classical.choose (hu is.1 (mem_listsUpTo.mp is.2))) p
        (volume.restrict U) = F is.1
    simp only [hF]
    rw [dif_pos (mem_listsUpTo.mp is.2)]
  have hnil : F [] = eLpNorm u p (volume.restrict U) := by
    simp only [hF]
    rw [dif_pos (by simp : ([].length : ℕ) ≤ 1)]
    rw [show Classical.choose (hu [] (by simp)) = u from
      (Classical.choose_spec (hu [] (by simp))).1]
  have hsingle : ∀ j : Fin n, F [j]
      = eLpNorm (Classical.choose (hu [j] (by simp))) p (volume.restrict U) := by
    intro j
    simp only [hF]
    rw [dif_pos (by simp : ([j].length : ℕ) ≤ 1)]
  rw [h1, trace_sum_listsUpTo_one F, hnil,
    Finset.sum_congr rfl (fun j _ => hsingle j)]

/-! ## `C¹` 函数的 Sobolev 成员性与一阶 `iterDeriv` 运算 -/

/-- `C¹` 函数（区域有界）属于 `W^{1,p}(U)`。 -/
theorem memWkpOn_one_of_contDiff_one {U : Set (traceRn n)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {p : ℝ≥0∞} {v : traceRn n → ℝ}
    (hv : ContDiff ℝ 1 v) : MemWkpOn p 1 U v := by
  have hK : IsCompact (closure U) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hUb.closure⟩
  haveI hfin : IsFiniteMeasure (volume.restrict U) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hUb.measure_lt_top
  have hbound : ∀ f : traceRn n → ℝ, Continuous f → MemLp f p (volume.restrict U) := by
    intro f hf
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    exact hC x (subset_closure hx)
  intro is his
  have hlen : is = [] ∨ ∃ j : Fin n, is = [j] := by
    match is, his with
    | [], _ => exact Or.inl rfl
    | [j], _ => exact Or.inr ⟨j, rfl⟩
    | _ :: _ :: _, h => exact absurd h (by simp)
  rcases hlen with rfl | ⟨j, rfl⟩
  · exact ⟨v, rfl, hbound v hv.continuous⟩
  · refine ⟨iterDeriv v [j], ⟨v, rfl, hasWeakDeriv_of_contDiff_one hv j⟩, ?_⟩
    have hcont : Continuous (iterDeriv v [j]) := by
      have hEq : iterDeriv v [j]
          = fun x => (fderiv ℝ v x) (EuclideanSpace.single j 1) := by
        funext x; simp [iterDeriv]
      rw [hEq]
      exact (hv.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hbound _ hcont

/-- 一阶迭代导数对减法线性（只需 `C¹`）。 -/
theorem trace_iterDeriv_sub_one {u v : traceRn n → ℝ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (j : Fin n) :
    iterDeriv (u - v) [j] = fun x => iterDeriv u [j] x - iterDeriv v [j] x := by
  funext x
  have h1 : DifferentiableAt ℝ u x := (hu.differentiable (by simp)).differentiableAt
  have h2 : DifferentiableAt ℝ v x := (hv.differentiable (by simp)).differentiableAt
  simp only [iterDeriv_cons, iterDeriv_nil]
  rw [fderiv_sub h1 h2]
  rfl



/-! ## Jet 半范数之和的差估计（`C¹` 版本） -/

section TraceJetSumOne

variable [NeZero n]

/-- **Jet 半范数之和的差估计（`C¹` 版本）**：`a - b` 的 jet 半范数之和不大于两组逼近误差之和。

与 `traceJetSum_sub_le` 的区别：只要求 `a`、`b` 是 `C¹`（迹估计 `trace_eLpNorm_le_jetSum`
本身就只要求 `C¹`）。 -/
theorem traceJetSum_sub_le_one {p : ℝ≥0∞} (hp1 : 1 ≤ p) {U : Set (traceRn n)}
    {a b : traceRn n → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    {g₁ g₂ : MultiIndex n → traceRn n → ℝ}
    (hae : ∀ α : MultiIndex n, α.length ≤ 1 → g₁ α =ᵐ[volume.restrict U] g₂ α) :
    traceJetSum p U (fun x => a x - b x) ≤ traceJetErr p U g₁ a + traceJetErr p U g₂ b := by
  have hb' : traceJetErr p U g₂ b = traceJetErr p U g₁ b :=
    traceJetErr_congr (h0 := (hae [] (by simp)).symm) (hj := fun j => (hae [j] (by simp)).symm)
  rw [hb', traceJetSum, traceJetErr, traceJetErr]
  have hsub : ∀ j : Fin n, iterDeriv (fun x => a x - b x) [j]
      = fun x => iterDeriv a [j] x - iterDeriv b [j] x := fun j =>
    trace_iterDeriv_sub_one ha hb j
  simp only [hsub]
  have h0 := eLpNorm_sub_sub_le (p := p) (μ := volume.restrict U) hp1
    (f₁ := a) (f₂ := b) (g := g₁ [])
  have hj : ∀ j : Fin n, eLpNorm (fun x => iterDeriv a [j] x - iterDeriv b [j] x) p
        (volume.restrict U) ≤ eLpNorm (fun x => iterDeriv a [j] x - g₁ [j] x) p
          (volume.restrict U) + eLpNorm (fun x => iterDeriv b [j] x - g₁ [j] x) p
            (volume.restrict U) :=
    fun j => eLpNorm_sub_sub_le (p := p) (μ := volume.restrict U) hp1
  calc eLpNorm (fun x => a x - b x) p (volume.restrict U)
        + ∑ j : Fin n, eLpNorm (fun x => iterDeriv a [j] x - iterDeriv b [j] x) p
            (volume.restrict U)
      ≤ (eLpNorm (fun x => a x - g₁ [] x) p (volume.restrict U)
          + eLpNorm (fun x => b x - g₁ [] x) p (volume.restrict U))
        + ∑ j : Fin n, (eLpNorm (fun x => iterDeriv a [j] x - g₁ [j] x) p
            (volume.restrict U)
          + eLpNorm (fun x => iterDeriv b [j] x - g₁ [j] x) p (volume.restrict U)) :=
        add_le_add h0 (Finset.sum_le_sum (fun j _ => hj j))
    _ = (eLpNorm (fun x => a x - g₁ [] x) p (volume.restrict U)
          + ∑ j : Fin n, eLpNorm (fun x => iterDeriv a [j] x - g₁ [j] x) p
              (volume.restrict U))
        + (eLpNorm (fun x => b x - g₁ [] x) p (volume.restrict U)
          + ∑ j : Fin n, eLpNorm (fun x => iterDeriv b [j] x - g₁ [j] x) p
              (volume.restrict U)) := by
        rw [Finset.sum_add_distrib]
        ac_rfl

end TraceJetSumOne


/-! ## 迹极限的构造（`k = 1`、`p ≠ ⊤`、`n ≥ 1`） -/

/-- 迹算子构造（`k = 1`、`p ≠ ⊤`）所需的区域数据：`U` 有界开、`∂U` 是 `C¹` 的、`1 ≤ p < ∞`。 -/
structure traceGeo (p : ℝ≥0∞) (U : Set (traceRn n)) : Prop where
  /-- `U` 是开集。 -/
  isOpen : IsOpen U
  /-- `U` 有界。 -/
  isBounded : Bornology.IsBounded U
  /-- `∂U` 是 `C¹` 的。 -/
  isC1Boundary : traceIsC1Boundary U
  /-- `1 ≤ p`。 -/
  one_le_p : 1 ≤ p
  /-- `p ≠ ⊤`。 -/
  p_ne_top : p ≠ ⊤

/-- 由迹定理假设组与 `p ≠ ⊤` 得到构造所需的区域数据。 -/
theorem traceGeo_of_hyp {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)} (h : traceHyp p k U)
    (hptop : p ≠ ⊤) : traceGeo p U where
  isOpen := h.isOpen
  isBounded := h.isBounded
  isC1Boundary := h.isC1Boundary
  one_le_p := h.one_le_p
  p_ne_top := hptop

section TraceConstruction

variable [NeZero n]

/-- **光滑逼近数据的存在性**：`v ∈ W^{1,p}(U)` 时存在光滑逼近序列 `a` 与弱导数代表 `g`，
使 `g α` 是 `v` 沿 `α` 的弱导数（`|α| ≤ 1`），且 `iterDeriv (a m) α → g α` 于 `L^p(U)`。 -/
theorem traceApproxData_exists {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {v : traceRn n → ℝ} (hv : MemWkpOn p 1 U v) :
    ∃ d : (ℕ → (traceRn n → ℝ)) × (MultiIndex n → (traceRn n → ℝ)),
      (∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (d.1 m)) ∧
        ∀ α : MultiIndex n, α.length ≤ 1 →
          HasWeakDerivMulti v α (d.2 α) ∧
            Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (d.1 m) α x - d.2 α x) p
              (volume.restrict U)) Filter.atTop (nhds 0) := by
  classical
  obtain ⟨a, ha, -, hjet⟩ :=
    cbApprox_of_traceIsC1Boundary_one G.isOpen G.isBounded G.isC1Boundary G.one_le_p
      G.p_ne_top hv
  refine ⟨(a, fun α => if hα : α.length ≤ 1 then Classical.choose (hjet α hα) else 0), ha, ?_⟩
  intro α hα
  have hspec := Classical.choose_spec (hjet α hα)
  simpa only [dif_pos hα] using hspec

/-- 光滑逼近序列与弱导数代表（`traceApproxData_exists` 的 `Classical.choose`）。 -/
noncomputable def traceApproxData {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {v : traceRn n → ℝ} (hv : MemWkpOn p 1 U v) :
    (ℕ → (traceRn n → ℝ)) × (MultiIndex n → (traceRn n → ℝ)) :=
  Classical.choose (traceApproxData_exists G hv)

theorem traceApproxData_contDiff {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {v : traceRn n → ℝ} (hv : MemWkpOn p 1 U v) (m : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) ((traceApproxData G hv).1 m) := by
  simpa only [traceApproxData] using
    (Classical.choose_spec (traceApproxData_exists G hv)).1 m

theorem traceApproxData_jet {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {v : traceRn n → ℝ} (hv : MemWkpOn p 1 U v) {α : MultiIndex n} (hα : α.length ≤ 1) :
    HasWeakDerivMulti v α ((traceApproxData G hv).2 α) ∧
      Filter.Tendsto (fun m => eLpNorm (fun x =>
        iterDeriv ((traceApproxData G hv).1 m) α x - (traceApproxData G hv).2 α x) p
        (volume.restrict U)) Filter.atTop (nhds 0) := by
  simpa only [traceApproxData] using
    (Classical.choose_spec (traceApproxData_exists G hv)).2 α hα

/-- 迹的 `L^p(σ)` 极限：由 `MemWkpOn` 数据经光滑逼近、`traceApprox_exists_tendsto` 取得。 -/
noncomputable def traceLimitOfMem {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {v : traceRn n → ℝ} (hv : MemWkpOn p 1 U v) : Lp ℝ p (traceSurfaceMeasure U) := by
  classical
  haveI : Fact (1 ≤ p) := ⟨G.one_le_p⟩
  exact Classical.choose (traceApprox_exists_tendsto (U := U) G.isBounded G.isC1Boundary
    G.p_ne_top
    (a := fun m => (traceApproxData G hv).1 m)
    (fun m => traceApproxData_contDiff G hv m)
    (g := fun α => (traceApproxData G hv).2 α)
    (fun α hα => (traceApproxData_jet G hv hα).2))

theorem traceLimitOfMem_spec {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    [Fact (1 ≤ p)] {v : traceRn n → ℝ} (hv : MemWkpOn p 1 U v) :
    Filter.Tendsto (fun m => traceSmoothLp G.isBounded G.isC1Boundary p
      ((traceApproxData G hv).1 m) ((traceApproxData_contDiff G hv m).continuous))
      Filter.atTop (nhds (traceLimitOfMem G hv)) := by
  classical
  exact Classical.choose_spec (traceApprox_exists_tendsto (U := U) G.isBounded G.isC1Boundary
    G.p_ne_top
    (a := fun m => (traceApproxData G hv).1 m)
    (fun m => traceApproxData_contDiff G hv m)
    (g := fun α => (traceApproxData G hv).2 α)
    (fun α hα => (traceApproxData_jet G hv hα).2))

/-- 迹极限只依赖代表在 `U` 上的 `a.e.` 类。 -/
theorem traceLimitOfMem_ae_eq {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {v w : traceRn n → ℝ} (hv : MemWkpOn p 1 U v) (hw : MemWkpOn p 1 U w)
    (hvw : v =ᵐ[volume.restrict U] w) :
    traceLimitOfMem G hv = traceLimitOfMem G hw := by
  classical
  haveI : Fact (1 ≤ p) := ⟨G.one_le_p⟩
  refine traceApprox_tendsto_unique (U := U) G.isBounded G.isC1Boundary G.p_ne_top
    (a := fun m => (traceApproxData G hv).1 m)
    (b := fun m => (traceApproxData G hw).1 m)
    (fun m => traceApproxData_contDiff G hv m)
    (fun m => traceApproxData_contDiff G hw m)
    (g₁ := fun α => (traceApproxData G hv).2 α)
    (g₂ := fun α => (traceApproxData G hw).2 α)
    (fun α hα => (traceApproxData_jet G hv hα).2)
    (fun α hα => (traceApproxData_jet G hw hα).2) ?_
    (traceLimitOfMem_spec G hv) (traceLimitOfMem_spec G hw)
  intro α hα
  exact cb_hasWeakDerivMulti_ae_eq_on_open G.isOpen hvw
    (traceApproxData_jet G hv hα).1 (traceApproxData_jet G hw hα).1

/-- **迹类**：`u` 在 `U` 上的 `a.e.` 类属于 `W^{1,p}(U)` 时取迹极限，否则取零。 -/
noncomputable def traceClass {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    (u : traceRn n → ℝ) : Lp ℝ p (traceSurfaceMeasure U) := by
  classical
  exact if h : traceLocalW1p p U u then
    traceLimitOfMem G (Classical.choose_spec
      (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ u =ᵐ[volume.restrict U] w from h)).1
  else 0

/-- 迹类只依赖 `u` 在 `U` 上的 `a.e.` 类。 -/
theorem traceClass_congr_ae {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {u v : traceRn n → ℝ} (huv : u =ᵐ[volume.restrict U] v) :
    traceClass G u = traceClass G v := by
  classical
  by_cases h : traceLocalW1p p U u
  · have h' : traceLocalW1p p U v := (traceLocalW1p_congr huv).mp h
    have hs := Classical.choose_spec
      (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ u =ᵐ[volume.restrict U] w from h)
    have hs' := Classical.choose_spec
      (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ v =ᵐ[volume.restrict U] w from h')
    simp only [traceClass, dif_pos h, dif_pos h']
    exact traceLimitOfMem_ae_eq G hs.1 hs'.1 (hs.2.symm.trans (huv.trans hs'.2))
  · have h' : ¬ traceLocalW1p p U v := fun hv => h ((traceLocalW1p_congr huv).mpr hv)
    simp only [traceClass, dif_neg h, dif_neg h']

end TraceConstruction


/-! ### 迹极限与迹类的线性 -/

section TraceConstructionLin

variable [NeZero n]

/-- 迹极限对加法线性。 -/
theorem traceLimitOfMem_add {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {v w : traceRn n → ℝ} (hv : MemWkpOn p 1 U v) (hw : MemWkpOn p 1 U w) :
    traceLimitOfMem G (hv.add hw) = traceLimitOfMem G hv + traceLimitOfMem G hw := by
  classical
  haveI : Fact (1 ≤ p) := ⟨G.one_le_p⟩
  set A := traceApproxData G hv with hA
  set B := traceApproxData G hw with hB
  set C := traceApproxData G (hv.add hw) with hC
  have hsum_conv : Filter.Tendsto (fun m => traceSmoothLp G.isBounded G.isC1Boundary p
      (fun y => A.1 m y + B.1 m y)
      ((traceApproxData_contDiff G hv m).add (traceApproxData_contDiff G hw m)).continuous)
      Filter.atTop (nhds (traceLimitOfMem G hv + traceLimitOfMem G hw)) := by
    have hEq : (fun m => traceSmoothLp G.isBounded G.isC1Boundary p
          (fun y => A.1 m y + B.1 m y)
          ((traceApproxData_contDiff G hv m).add
            (traceApproxData_contDiff G hw m)).continuous)
        = fun m => traceSmoothLp G.isBounded G.isC1Boundary p (A.1 m)
              ((traceApproxData_contDiff G hv m).continuous)
            + traceSmoothLp G.isBounded G.isC1Boundary p (B.1 m)
              ((traceApproxData_contDiff G hw m).continuous) := by
      funext m
      exact traceSmoothLp_add G.isBounded G.isC1Boundary p
        ((traceApproxData_contDiff G hv m).continuous)
        ((traceApproxData_contDiff G hw m).continuous)
    rw [hEq]
    exact (traceLimitOfMem_spec G hv).add (traceLimitOfMem_spec G hw)
  refine traceApprox_tendsto_unique (U := U) G.isBounded G.isC1Boundary G.p_ne_top
    (a := fun m => C.1 m) (b := fun m => fun y => A.1 m y + B.1 m y)
    (fun m => traceApproxData_contDiff G (hv.add hw) m)
    (fun m => (traceApproxData_contDiff G hv m).add (traceApproxData_contDiff G hw m))
    (g₁ := fun α => C.2 α) (g₂ := fun α => fun y => A.2 α y + B.2 α y) ?_ ?_ ?_
    (traceLimitOfMem_spec G (hv.add hw)) hsum_conv
  · intro α hα
    exact (traceApproxData_jet G (hv.add hw) hα).2
  · intro α hα
    have h1 := (traceApproxData_jet G hv hα).2
    have h2 := (traceApproxData_jet G hw hα).2
    have hcongr : (fun m => eLpNorm (fun x => iterDeriv (fun y => A.1 m y + B.1 m y) α x
          - (fun y => A.2 α y + B.2 α y) x) p (volume.restrict U))
        = fun m => eLpNorm ((fun y => iterDeriv (A.1 m) α y - A.2 α y)
            + (fun y => iterDeriv (B.1 m) α y - B.2 α y)) p (volume.restrict U) := by
      funext m
      refine eLpNorm_congr_ae ?_
      filter_upwards with x
      rw [iterDeriv_add (A.1 m) (B.1 m) α (traceApproxData_contDiff G hv m)
        (traceApproxData_contDiff G hw m)]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [hcongr]
    have hle : (fun m => eLpNorm ((fun y => iterDeriv (A.1 m) α y - A.2 α y)
          + (fun y => iterDeriv (B.1 m) α y - B.2 α y)) p (volume.restrict U))
        ≤ fun m => eLpNorm (fun y => iterDeriv (A.1 m) α y - A.2 α y) p
            (volume.restrict U)
          + eLpNorm (fun y => iterDeriv (B.1 m) α y - B.2 α y) p (volume.restrict U) :=
      fun m => eLpNorm_add_le G.one_le_p
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => 0)
      (h := fun m => eLpNorm (fun y => iterDeriv (A.1 m) α y - A.2 α y) p
          (volume.restrict U)
        + eLpNorm (fun y => iterDeriv (B.1 m) α y - B.2 α y) p (volume.restrict U))
      tendsto_const_nhds (by simpa using h1.add h2) (fun _ => bot_le) hle
  · intro α hα
    have hC' : HasWeakDerivMulti (v + w) α (C.2 α) := (traceApproxData_jet G (hv.add hw) hα).1
    have hAB : HasWeakDerivMulti (v + w) α (fun y => A.2 α y + B.2 α y) :=
      (traceApproxData_jet G hv hα).1.add (traceApproxData_jet G hw hα).1
    exact ae_restrict_of_ae (hC'.ae_eq hAB)

/-- 迹极限对数乘线性。 -/
theorem traceLimitOfMem_const_mul {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    (c : ℝ) {v : traceRn n → ℝ} (hv : MemWkpOn p 1 U v) :
    traceLimitOfMem G (hv.const_mul c) = c • traceLimitOfMem G hv := by
  classical
  haveI : Fact (1 ≤ p) := ⟨G.one_le_p⟩
  set A := traceApproxData G hv with hA
  set C := traceApproxData G (hv.const_mul c) with hC
  have hsum_conv : Filter.Tendsto (fun m => traceSmoothLp G.isBounded G.isC1Boundary p
      (fun y => c * A.1 m y)
      ((traceApproxData_contDiff G hv m).const_smul c).continuous)
      Filter.atTop (nhds (c • traceLimitOfMem G hv)) := by
    have hEq : (fun m => traceSmoothLp G.isBounded G.isC1Boundary p
          (fun y => c * A.1 m y)
          ((traceApproxData_contDiff G hv m).const_smul c).continuous)
        = fun m => c • traceSmoothLp G.isBounded G.isC1Boundary p (A.1 m)
              ((traceApproxData_contDiff G hv m).continuous) := by
      funext m
      exact traceSmoothLp_smul G.isBounded G.isC1Boundary p c
        ((traceApproxData_contDiff G hv m).continuous)
    rw [hEq]
    exact Filter.Tendsto.const_smul (traceLimitOfMem_spec G hv) c
  refine traceApprox_tendsto_unique (U := U) G.isBounded G.isC1Boundary G.p_ne_top
    (a := fun m => C.1 m) (b := fun m => fun y => c * A.1 m y)
    (fun m => traceApproxData_contDiff G (hv.const_mul c) m)
    (fun m => (traceApproxData_contDiff G hv m).const_smul c)
    (g₁ := fun α => C.2 α) (g₂ := fun α => fun y => c * A.2 α y) ?_ ?_ ?_
    (traceLimitOfMem_spec G (hv.const_mul c)) hsum_conv
  · intro α hα
    exact (traceApproxData_jet G (hv.const_mul c) hα).2
  · intro α hα
    have h1 := (traceApproxData_jet G hv hα).2
    have hcongr : (fun m => eLpNorm (fun x => iterDeriv (fun y => c * A.1 m y) α x
          - (fun y => c * A.2 α y) x) p (volume.restrict U))
        = fun m => eLpNorm (c • (fun y => iterDeriv (A.1 m) α y - A.2 α y)) p
            (volume.restrict U) := by
      funext m
      refine eLpNorm_congr_ae ?_
      filter_upwards with x
      rw [iterDeriv_const_mul c (A.1 m) α (traceApproxData_contDiff G hv m)]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcongr]
    have hnorm : ∀ m, eLpNorm (c • (fun y => iterDeriv (A.1 m) α y - A.2 α y)) p
        (volume.restrict U)
        = ENNReal.ofReal |c| * eLpNorm (fun y => iterDeriv (A.1 m) α y - A.2 α y) p
            (volume.restrict U) := by
      intro m
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
    simp only [hnorm]
    have hmul := ENNReal.Tendsto.const_mul h1 (a := ENNReal.ofReal |c|)
      (Or.inr ENNReal.ofReal_ne_top)
    simpa using hmul
  · intro α hα
    have hC' : HasWeakDerivMulti (c • v) α (C.2 α) :=
      (traceApproxData_jet G (hv.const_mul c) hα).1
    have hAB : HasWeakDerivMulti (c • v) α (fun y => c * A.2 α y) :=
      HasWeakDerivMulti.const_mul c (traceApproxData_jet G hv hα).1
    exact ae_restrict_of_ae (hC'.ae_eq hAB)

/-- 迹类对加法线性。 -/
theorem traceClass_add {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {u v : traceRn n → ℝ} (hu : MemWkpOn p 1 U u) (hv : MemWkpOn p 1 U v) :
    traceClass G (u + v) = traceClass G u + traceClass G v := by
  classical
  have hu' : traceLocalW1p p U u := traceLocalW1p_of_memWkpOn hu
  have hv' : traceLocalW1p p U v := traceLocalW1p_of_memWkpOn hv
  have huv' : traceLocalW1p p U (u + v) := traceLocalW1p_of_memWkpOn (hu.add hv)
  set cu := Classical.choose
    (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ u =ᵐ[volume.restrict U] w from hu')
  set cv := Classical.choose
    (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ v =ᵐ[volume.restrict U] w from hv')
  set cuv := Classical.choose
    (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ (u + v) =ᵐ[volume.restrict U] w from huv')
  have hcu : MemWkpOn p 1 U cu ∧ u =ᵐ[volume.restrict U] cu :=
    Classical.choose_spec (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ u =ᵐ[volume.restrict U] w
      from hu')
  have hcv : MemWkpOn p 1 U cv ∧ v =ᵐ[volume.restrict U] cv :=
    Classical.choose_spec (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ v =ᵐ[volume.restrict U] w
      from hv')
  have hcuv : MemWkpOn p 1 U cuv ∧ (u + v) =ᵐ[volume.restrict U] cuv :=
    Classical.choose_spec (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ (u + v) =ᵐ[volume.restrict U] w
      from huv')
  simp only [traceClass, dif_pos hu', dif_pos hv', dif_pos huv']
  have hsum_ae : cuv =ᵐ[volume.restrict U] (cu + cv) := by
    have h1 : (u + v) =ᵐ[volume.restrict U] (cu + cv) := hcu.2.add hcv.2
    exact hcuv.2.symm.trans h1
  rw [traceLimitOfMem_ae_eq G hcuv.1 (hcu.1.add hcv.1) hsum_ae,
    traceLimitOfMem_add G hcu.1 hcv.1]

/-- 迹类对数乘线性。 -/
theorem traceClass_smul {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U) (c : ℝ)
    {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u) :
    traceClass G (c • u) = c • traceClass G u := by
  classical
  have hu' : traceLocalW1p p U u := traceLocalW1p_of_memWkpOn hu
  have hu'c : traceLocalW1p p U (c • u) := traceLocalW1p_of_memWkpOn (hu.const_mul c)
  set cu := Classical.choose
    (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ u =ᵐ[volume.restrict U] w from hu')
  set cuc := Classical.choose
    (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ (c • u) =ᵐ[volume.restrict U] w from hu'c)
  have hcu : MemWkpOn p 1 U cu ∧ u =ᵐ[volume.restrict U] cu :=
    Classical.choose_spec (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ u =ᵐ[volume.restrict U] w
      from hu')
  have hcuc : MemWkpOn p 1 U cuc ∧ (c • u) =ᵐ[volume.restrict U] cuc :=
    Classical.choose_spec (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ (c • u) =ᵐ[volume.restrict U] w
      from hu'c)
  simp only [traceClass, dif_pos hu', dif_pos hu'c]
  have hsmul_ae : cuc =ᵐ[volume.restrict U] (c • cu) := by
    have h1 : (c • u) =ᵐ[volume.restrict U] (c • cu) := hcu.2.const_smul c
    exact hcuc.2.symm.trans h1
  rw [traceLimitOfMem_ae_eq G hcuc.1 (hcu.1.const_mul c) hsmul_ae,
    traceLimitOfMem_const_mul G c hcu.1]

end TraceConstructionLin


/-! ### `C¹` 函数的 `MemLp` 与 `eLpNorm` 的极限 -/

section TraceEstimate

variable [NeZero n]

/-- 有界开区域上连续函数属于 `L^p`。 -/
theorem trace_memLp_restrict_of_continuous {p : ℝ≥0∞} {U : Set (traceRn n)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {u : traceRn n → ℝ} (hu : Continuous u) :
    MemLp u p (volume.restrict U) := by
  haveI hfin : IsFiniteMeasure (volume.restrict U) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hUb.measure_lt_top
  have hK : IsCompact (closure U) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hUb.closure⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  refine MemLp.of_bound hu.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
  exact hC x (subset_closure hx)

/-- 有界开区域上 `C¹` 函数的一阶迭代导数属于 `L^p`。 -/
theorem trace_memLp_iterDeriv_one {p : ℝ≥0∞} {U : Set (traceRn n)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {u : traceRn n → ℝ} (hu : ContDiff ℝ 1 u) (j : Fin n) :
    MemLp (iterDeriv u [j]) p (volume.restrict U) := by
  have hcont : Continuous (iterDeriv u [j]) := by
    have hEq : iterDeriv u [j]
        = fun x => (fderiv ℝ u x) (EuclideanSpace.single j 1) := by
      funext x; simp [iterDeriv]
    rw [hEq]
    exact (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  exact trace_memLp_restrict_of_continuous hUo hUb hcont

/-- `W^{1,p}(U)` 中函数的弱导数属于 `L^p(U)`。 -/
theorem trace_memLp_of_hasWeakDerivMulti {p : ℝ≥0∞} {U : Set (traceRn n)}
    {v g : traceRn n → ℝ} (hv : MemWkpOn p 1 U v) {α : MultiIndex n} (hα : α.length ≤ 1)
    (hg : HasWeakDerivMulti v α g) : MemLp g p (volume.restrict U) := by
  obtain ⟨g₀, hg₀, hmem⟩ := hv α hα
  have h : g =ᵐ[volume.restrict U] g₀ := ae_restrict_of_ae (hg.ae_eq hg₀)
  show eLpNorm g p (volume.restrict U) < ⊤
  rw [eLpNorm_congr_ae h]
  exact hmem

/-- `Lp` 中的收敛蕴含 `eLpNorm` 的收敛。 -/
theorem trace_tendsto_eLpNorm {p : ℝ≥0∞} {μ : Measure (traceRn n)} [Fact (1 ≤ p)]
    {f : ℕ → Lp ℝ p μ} {y : Lp ℝ p μ} (hf : Filter.Tendsto f Filter.atTop (nhds y)) :
    Filter.Tendsto (fun m => eLpNorm (⇑(f m)) p μ) Filter.atTop
      (nhds (eLpNorm (⇑y) p μ)) := by
  have hz : ∀ z : Lp ℝ p μ, ((‖z‖₊ : NNReal) : ℝ≥0∞) = eLpNorm (⇑z) p μ := by
    intro z
    rw [Lp.nnNorm_def, ENNReal.coe_toNNReal (Lp.eLpNorm_ne_top z)]
  have h1 : Filter.Tendsto (fun m => (‖f m‖₊ : NNReal)) Filter.atTop (nhds ‖y‖₊) :=
    (continuous_nnNorm.tendsto y).comp hf
  have h2 : Filter.Tendsto (fun m => ((‖f m‖₊ : NNReal) : ℝ≥0∞)) Filter.atTop
      (nhds ((‖y‖₊ : NNReal) : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.tendsto ‖y‖₊).comp h1
  have h3 : (fun m => ((‖f m‖₊ : NNReal) : ℝ≥0∞)) = fun m => eLpNorm (⇑(f m)) p μ :=
    funext fun m => hz (f m)
  have h4 : ((‖y‖₊ : NNReal) : ℝ≥0∞) = eLpNorm (⇑y) p μ := hz y
  rw [h3, h4] at h2
  exact h2

/-- 若 `f m → g` 于 `L^p(μ)`，则 `eLpNorm (f m) → eLpNorm g`。 -/
theorem trace_tendsto_eLpNorm_of_sub {p : ℝ≥0∞} {μ : Measure (traceRn n)} [Fact (1 ≤ p)]
    {f : ℕ → (traceRn n → ℝ)} {g : traceRn n → ℝ} (hf : ∀ m, MemLp (f m) p μ)
    (hg : MemLp g p μ)
    (h : Filter.Tendsto (fun m => eLpNorm (fun x => f m x - g x) p μ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => eLpNorm (f m) p μ) Filter.atTop (nhds (eLpNorm g p μ)) := by
  set F : ℕ → Lp ℝ p μ := fun m => (hf m).toLp (f m) with hFdef
  set Gg : Lp ℝ p μ := hg.toLp g with hGdef
  have hdist : Filter.Tendsto (fun m => dist (F m) Gg) Filter.atTop (nhds 0) := by
    have hEq : ∀ m, dist (F m) Gg = (eLpNorm (fun x => f m x - g x) p μ).toReal := by
      intro m
      rw [Lp.dist_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hf m).coeFn_toLp, hg.coeFn_toLp] with x h1 h2
      simp only [hFdef, hGdef, Pi.sub_apply, h1, h2]
    have h2 : Filter.Tendsto (fun m => (eLpNorm (fun x => f m x - g x) p μ).toReal)
        Filter.atTop (nhds 0) := by
      have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
      have h4 : ((0 : ℝ≥0∞).toReal) = (0 : ℝ) := by simp
      rw [h4] at h3
      exact h3
    simpa only [hEq] using h2
  have hF : Filter.Tendsto F Filter.atTop (nhds Gg) :=
    tendsto_iff_dist_tendsto_zero.mpr hdist
  have h5 : Filter.Tendsto (fun m => eLpNorm (⇑(F m)) p μ) Filter.atTop
      (nhds (eLpNorm (⇑Gg) p μ)) := trace_tendsto_eLpNorm hF
  have h6 : (fun m => eLpNorm (f m) p μ) = fun m => eLpNorm (⇑(F m)) p μ := by
    funext m
    exact (eLpNorm_congr_ae ((hf m).coeFn_toLp)).symm
  rw [h6, show eLpNorm g p μ = eLpNorm (⇑Gg) p μ from
    (eLpNorm_congr_ae hg.coeFn_toLp).symm]
  exact h5

/-! ### 迹估计常数的选取 -/

/-- 迹估计中的常数（`trace_eLpNorm_le_jetSum` 的 `Classical.choose`）。 -/
noncomputable def traceEstConst {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U) : ℝ≥0∞ :=
  Classical.choose (trace_eLpNorm_le_jetSum (n := n) G.isBounded G.isC1Boundary G.one_le_p
    G.p_ne_top)

theorem traceEstConst_lt_top {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U) :
    traceEstConst G < ⊤ :=
  (Classical.choose_spec (trace_eLpNorm_le_jetSum (n := n) G.isBounded G.isC1Boundary
    G.one_le_p G.p_ne_top)).1

theorem traceEstConst_spec {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {u : traceRn n → ℝ} (hu : ContDiff ℝ 1 u) :
    eLpNorm u p (traceSurfaceMeasure U) ≤ traceEstConst G * traceJetSum p U u :=
  (Classical.choose_spec (trace_eLpNorm_le_jetSum (n := n) G.isBounded G.isC1Boundary
    G.one_le_p G.p_ne_top)).2 u hu

set_option maxHeartbeats 1600000 in
/-- **迹极限的迹估计**：`eLpNorm (traceLimitOfMem G hv) p σ ≤ C * wkpENorm p 1 U v hv`。 -/
theorem traceLimitOfMem_eLpNorm_le {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {v : traceRn n → ℝ} (hv : MemWkpOn p 1 U v) :
    eLpNorm (⇑(traceLimitOfMem G hv)) p (traceSurfaceMeasure U)
      ≤ traceEstConst G * wkpENorm p 1 U v hv := by
  classical
  haveI : Fact (1 ≤ p) := ⟨G.one_le_p⟩
  set A := traceApproxData G hv with hA
  have hlim : Filter.Tendsto (fun m => eLpNorm (⇑(traceSmoothLp G.isBounded G.isC1Boundary p
      (A.1 m) ((traceApproxData_contDiff G hv m).continuous))) p (traceSurfaceMeasure U))
      Filter.atTop (nhds (eLpNorm (⇑(traceLimitOfMem G hv)) p (traceSurfaceMeasure U))) :=
    trace_tendsto_eLpNorm (traceLimitOfMem_spec G hv)
  have hnil : Filter.Tendsto (fun m => eLpNorm (A.1 m) p (volume.restrict U)) Filter.atTop
      (nhds (eLpNorm v p (volume.restrict U))) := by
    have hnil0 : Filter.Tendsto (fun m => eLpNorm (fun x => A.1 m x - A.2 [] x) p
        (volume.restrict U)) Filter.atTop (nhds 0) :=
      (traceApproxData_jet G hv (α := []) (by simp)).2
    have hA0 : A.2 [] = v := (traceApproxData_jet G hv (α := []) (by simp)).1
    rw [← hA0]
    exact trace_tendsto_eLpNorm_of_sub
      (fun m => trace_memLp_restrict_of_continuous G.isOpen G.isBounded
        (traceApproxData_contDiff G hv m).continuous)
      (trace_memLp_of_hasWeakDerivMulti hv (α := []) (by simp)
        (traceApproxData_jet G hv (α := []) (by simp)).1) hnil0
  have hsum : Filter.Tendsto (fun m => ∑ j : Fin n, eLpNorm (iterDeriv (A.1 m) [j]) p
      (volume.restrict U)) Filter.atTop
      (nhds (∑ j : Fin n, eLpNorm (A.2 [j]) p (volume.restrict U))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    exact trace_tendsto_eLpNorm_of_sub
      (fun m => trace_memLp_iterDeriv_one G.isOpen G.isBounded
        ((traceApproxData_contDiff G hv m).of_le (m := 1) (by simp)) j)
      (trace_memLp_of_hasWeakDerivMulti hv (α := [j]) (by simp)
        (traceApproxData_jet G hv (α := [j]) (by simp)).1)
      (traceApproxData_jet G hv (α := [j]) (by simp)).2
  have hjet_choose : (eLpNorm v p (volume.restrict U)
      + ∑ j : Fin n, eLpNorm (A.2 [j]) p (volume.restrict U))
      = eLpNorm v p (volume.restrict U)
        + ∑ j : Fin n, eLpNorm (Classical.choose (hv [j] (by simp))) p
            (volume.restrict U) := by
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    refine eLpNorm_congr_ae ?_
    have h1 : HasWeakDerivMulti v [j] (A.2 [j]) :=
      (traceApproxData_jet G hv (α := [j]) (by simp)).1
    have h2 : HasWeakDerivMulti v [j] (Classical.choose (hv [j] (by simp))) :=
      (Classical.choose_spec (hv [j] (by simp))).1
    exact ae_restrict_of_ae (h1.ae_eq h2)
  have hJ : Filter.Tendsto (fun m => traceJetSum p U (A.1 m)) Filter.atTop
      (nhds (wkpENorm p 1 U v hv)) := by
    rw [trace_wkpENorm_one_eq hv, ← hjet_choose]
    exact hnil.add hsum
  have hC : Filter.Tendsto (fun m => traceEstConst G * traceJetSum p U (A.1 m)) Filter.atTop
      (nhds (traceEstConst G * wkpENorm p 1 U v hv)) := by
    have h := ENNReal.Tendsto.const_mul hJ (a := traceEstConst G)
      (Or.inr (traceEstConst_lt_top G).ne)
    simpa using h
  refine le_of_tendsto_of_tendsto' hlim hC fun m => ?_
  refine le_trans (le_of_eq ?_) (traceEstConst_spec G
    ((traceApproxData_contDiff G hv m).of_le (m := 1) (by simp)))
  exact eLpNorm_congr_ae
    (traceSmoothLp_coeFn G.isBounded G.isC1Boundary p (A.1 m) _)

/-- 迹类的迹估计（`MemWkpOn` 版本）。 -/
theorem traceClass_eLpNorm_le {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u) :
    eLpNorm (⇑(traceClass G u)) p (traceSurfaceMeasure U)
      ≤ traceEstConst G * wkpENorm p 1 U u hu := by
  classical
  have hu' : traceLocalW1p p U u := traceLocalW1p_of_memWkpOn hu
  have hc : MemWkpOn p 1 U (Classical.choose
      (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ u =ᵐ[volume.restrict U] w from hu'))
      ∧ u =ᵐ[volume.restrict U] (Classical.choose
      (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ u =ᵐ[volume.restrict U] w from hu')) :=
    Classical.choose_spec (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ u =ᵐ[volume.restrict U] w
      from hu')
  simp only [traceClass, dif_pos hu']
  rw [wkpENorm_congr_of_ae_eq G.isOpen hc.2 hu hc.1]
  exact traceLimitOfMem_eLpNorm_le G hc.1

end TraceEstimate


/-! ### 迹极限的独立性（`C¹` 版本） -/

section TraceUniqueOne

variable [NeZero n]

/-- **迹极限的独立性（`C¹` 版本）**：两组 `C¹` 序列的弱导数在 `U` 上 `a.e.` 相同时，
其迹的 `L^p(σ)` 极限相同。

与 `traceApprox_tendsto_unique` 的区别：光滑性只要求 `C¹`（用 `traceJetSum_sub_le_one`）。 -/
theorem traceApprox_tendsto_unique_one {U : Set (traceRn n)} (hUb : Bornology.IsBounded U)
    (hC1 : traceIsC1Boundary U) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {a b : ℕ → traceRn n → ℝ} (ha : ∀ m, ContDiff ℝ 1 (a m))
    (hb : ∀ m, ContDiff ℝ 1 (b m))
    {g₁ g₂ : MultiIndex n → traceRn n → ℝ}
    (hconv₁ : ∀ α : MultiIndex n, α.length ≤ 1 →
      Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (a m) α x - g₁ α x) p
        (volume.restrict U)) Filter.atTop (nhds 0))
    (hconv₂ : ∀ α : MultiIndex n, α.length ≤ 1 →
      Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (b m) α x - g₂ α x) p
        (volume.restrict U)) Filter.atTop (nhds 0))
    (hae : ∀ α : MultiIndex n, α.length ≤ 1 → g₁ α =ᵐ[volume.restrict U] g₂ α)
    {y z : Lp ℝ p (traceSurfaceMeasure U)}
    (hy : Filter.Tendsto (fun m => traceSmoothLp hUb hC1 p (a m) (ha m).continuous)
      Filter.atTop (nhds y))
    (hz : Filter.Tendsto (fun m => traceSmoothLp hUb hC1 p (b m) (hb m).continuous)
      Filter.atTop (nhds z)) :
    y = z := by
  have hp1 : 1 ≤ p := Fact.out
  obtain ⟨C, hCtop, hC⟩ := trace_eLpNorm_le_jetSum (n := n) hUb hC1 hp1 hptop
  set Y : ℕ → Lp ℝ p (traceSurfaceMeasure U) :=
    fun m => traceSmoothLp hUb hC1 p (a m) (ha m).continuous with hYdef
  set Z : ℕ → Lp ℝ p (traceSurfaceMeasure U) :=
    fun m => traceSmoothLp hUb hC1 p (b m) (hb m).continuous with hZdef
  have e₁ : Filter.Tendsto (fun m => traceJetErr p U g₁ (a m)) Filter.atTop (nhds 0) :=
    traceJetErr_tendsto hconv₁
  have e₂ : Filter.Tendsto (fun m => traceJetErr p U g₂ (b m)) Filter.atTop (nhds 0) :=
    traceJetErr_tendsto hconv₂
  have hdist0 : Filter.Tendsto (fun m => dist (Y m) (Z m)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set K : ℝ := C.toReal with hKdef
    have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
    have hCeq : C = ENNReal.ofReal K := (ENNReal.ofReal_toReal hCtop.ne).symm
    set δ : ℝ := ε / (2 * (K + 1)) with hδdef
    have hK1 : 0 < K + 1 := by linarith
    have hδpos : 0 < δ := by
      rw [hδdef]
      positivity
    have ev₁ : ∀ᶠ m in Filter.atTop, traceJetErr p U g₁ (a m) < ENNReal.ofReal δ :=
      e₁.eventually (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr hδpos))
    have ev₂ : ∀ᶠ m in Filter.atTop, traceJetErr p U g₂ (b m) < ENNReal.ofReal δ :=
      e₂.eventually (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.mpr hδpos))
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ev₁
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ev₂
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have hm₁ : traceJetErr p U g₁ (a m) < ENNReal.ofReal δ :=
      hN₁ m (le_trans (le_max_left _ _) hm)
    have hm₂ : traceJetErr p U g₂ (b m) < ENNReal.ofReal δ :=
      hN₂ m (le_trans (le_max_right _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    have hdist : dist (Y m) (Z m)
        = (eLpNorm (fun x => a m x - b m x) p (traceSurfaceMeasure U)).toReal := by
      rw [Lp.dist_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [traceSmoothLp_coeFn hUb hC1 p (a m) (ha m).continuous,
        traceSmoothLp_coeFn hUb hC1 p (b m) (hb m).continuous] with x h2 h3
      simp only [hYdef, hZdef, Pi.sub_apply, h2, h3]
    rw [hdist]
    refine ENNReal.toReal_lt_of_lt_ofReal ?_
    calc eLpNorm (fun x => a m x - b m x) p (traceSurfaceMeasure U)
        ≤ C * traceJetSum p U (fun x => a m x - b m x) :=
          hC _ ((ha m).sub (hb m))
      _ ≤ C * (traceJetErr p U g₁ (a m) + traceJetErr p U g₂ (b m)) := by
          gcongr
          exact traceJetSum_sub_le_one (n := n) hp1 (ha m) (hb m) hae
      _ ≤ C * ENNReal.ofReal (2 * δ) := by
          gcongr
          rw [show (2 : ℝ) * δ = δ + δ from by ring,
            ENNReal.ofReal_add (le_of_lt hδpos) (le_of_lt hδpos)]
          exact add_le_add (le_of_lt hm₁) (le_of_lt hm₂)
      _ = ENNReal.ofReal (K * (2 * δ)) := by
          rw [hCeq, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ K by linarith)]
      _ < ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_lt_ofReal_iff hε]
          have h2 : K * (2 * δ) = K * ε / (K + 1) := by
            rw [hδdef]
            field_simp
          rw [h2, div_lt_iff₀ hK1]
          nlinarith [hK0, hε]
  have hY : Filter.Tendsto Y Filter.atTop (nhds y) := by
    simpa [hYdef] using hy
  have hZ : Filter.Tendsto Z Filter.atTop (nhds z) := by
    simpa [hZdef] using hz
  have hsub : Filter.Tendsto (fun m => Y m - Z m) Filter.atTop (nhds (y - z)) := hY.sub hZ
  have hzero : Filter.Tendsto (fun m => Y m - Z m) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [dist_eq_norm] using hdist0
  exact sub_eq_zero.mp (tendsto_nhds_unique hsub hzero)

end TraceUniqueOne

/-! ### `C¹(Ū)` 上的经典边值与迹类 -/

section TraceClassical

variable [NeZero n]

/-- `C¹` 函数的迭代弱导数（`|α| ≤ 1`）。 -/
theorem hasWeakDerivMulti_iterDeriv_of_contDiff_one {v : traceRn n → ℝ} (hv : ContDiff ℝ 1 v)
    {α : MultiIndex n} (hα : α.length ≤ 1) : HasWeakDerivMulti v α (iterDeriv v α) := by
  match α, hα with
  | [], _ => exact rfl
  | [j], _ => exact ⟨v, rfl, hasWeakDeriv_of_contDiff_one hv j⟩
  | _ :: _ :: _, h => exact absurd h (by simp)

/-- 若 `v` 与 `w` 在 `U` 上 `a.e.` 相等且 `w` 是 `C¹` 的，则迹极限就是 `w` 的 `L^p(σ)` 类。 -/
theorem traceLimitOfMem_eq_smoothLp {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {v w : traceRn n → ℝ} (hv : MemWkpOn p 1 U v) (hwc : ContDiff ℝ 1 w)
    (hvw : v =ᵐ[volume.restrict U] w) :
    traceLimitOfMem G hv = traceSmoothLp G.isBounded G.isC1Boundary p w hwc.continuous := by
  classical
  haveI : Fact (1 ≤ p) := ⟨G.one_le_p⟩
  set A := traceApproxData G hv with hA
  refine traceApprox_tendsto_unique_one (U := U) G.isBounded G.isC1Boundary G.p_ne_top
    (a := fun m => A.1 m) (b := fun _ => w)
    (fun m => (traceApproxData_contDiff G hv m).of_le (m := 1) (by simp)) (fun _ => hwc)
    (g₁ := fun α => A.2 α) (g₂ := fun α => iterDeriv w α) ?_ ?_ ?_
    (traceLimitOfMem_spec G hv) tendsto_const_nhds
  · intro α hα
    exact (traceApproxData_jet G hv hα).2
  · intro α hα
    simpa using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ≥0∞))
      Filter.atTop (nhds 0))
  · intro α hα
    exact cb_hasWeakDerivMulti_ae_eq_on_open G.isOpen hvw
      (traceApproxData_jet G hv hα).1 (hasWeakDerivMulti_iterDeriv_of_contDiff_one hwc hα)

/-- `C¹` 整体代表给出的迹类等于它的 `L^p(σ)` 类。 -/
theorem traceClass_of_contDiff_rep {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {u v : traceRn n → ℝ} (hvc : ContDiff ℝ 1 v) (heq : ∀ x ∈ closure U, v x = u x) :
    traceClass G u = traceSmoothLp G.isBounded G.isC1Boundary p v hvc.continuous := by
  classical
  have hv : MemWkpOn p 1 U v := memWkpOn_one_of_contDiff_one G.isOpen G.isBounded hvc
  have hvu : v =ᵐ[volume.restrict U] u := by
    rw [Filter.EventuallyEq, ae_restrict_iff' G.isOpen.measurableSet]
    filter_upwards with x hx
    exact heq x (subset_closure hx)
  have hu' : traceLocalW1p p U u := ⟨v, hv, hvu.symm⟩
  have hc := Classical.choose_spec
    (show ∃ w : traceRn n → ℝ, MemWkpOn p 1 U w ∧ u =ᵐ[volume.restrict U] w from hu')
  simp only [traceClass, dif_pos hu']
  exact traceLimitOfMem_eq_smoothLp G hc.1 hvc (hc.2.symm.trans hvu.symm)

end TraceClassical


/-! ### `Lp` 的线性代表与迹算子 -/

section TraceOperatorFun

variable [NeZero n]

/-- `Lp` 元素的线性代表（`trace_exists_linear_representative` 的 `Classical.choose`）。 -/
noncomputable def traceLinRep (p : ℝ≥0∞) (U : Set (traceRn n)) :
    Lp ℝ p (traceSurfaceMeasure U) →ₗ[ℝ] (traceRn n → ℝ) :=
  Classical.choose (trace_exists_linear_representative (α := traceRn n)
    (μ := traceSurfaceMeasure U) (p := p))

theorem traceLinRep_spec (p : ℝ≥0∞) (U : Set (traceRn n))
    (y : Lp ℝ p (traceSurfaceMeasure U)) :
    ⇑y =ᵐ[traceSurfaceMeasure U] traceLinRep p U y :=
  (Classical.choose_spec (trace_exists_linear_representative (α := traceRn n)
    (μ := traceSurfaceMeasure U) (p := p))) y

/-- 迹算子（`k = 1`）：零阶槽位取迹类的线性代表，其余槽位取零。 -/
noncomputable def traceToFun {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    (u : traceRn n → ℝ) : MultiIndex n → traceRn n → ℝ :=
  fun is => if is = [] then traceLinRep p U (traceClass G u) else 0

theorem traceToFun_nil {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    (u : traceRn n → ℝ) :
    traceToFun G u [] = traceLinRep p U (traceClass G u) := by
  simp [traceToFun]

theorem traceTupleENorm_traceToFun {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    (u : traceRn n → ℝ) :
    traceTupleENorm p 1 U (traceToFun G u)
      = eLpNorm (⇑(traceClass G u)) p (traceSurfaceMeasure U) := by
  rw [traceTupleENorm_one, traceToFun_nil]
  exact eLpNorm_congr_ae (traceLinRep_spec p U (traceClass G u)).symm

/-- `C¹(Ū)` 函数的迹（零阶槽位）等于经典边值。 -/
theorem traceToFun_nil_ae {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U)
    {u : traceRn n → ℝ} (hu : traceMemCkUpTo 1 U u) :
    traceToFun G u [] =ᵐ[traceSurfaceMeasure U] u := by
  obtain ⟨v, hvc, heq⟩ := exists_contDiff_one_eqOn_closure G.isBounded hu
  rw [traceToFun_nil]
  have h1 : ⇑(traceClass G u) =ᵐ[traceSurfaceMeasure U] traceLinRep p U (traceClass G u) :=
    traceLinRep_spec p U _
  have h2 : ⇑(traceClass G u) =ᵐ[traceSurfaceMeasure U] v := by
    rw [traceClass_of_contDiff_rep G hvc heq]
    exact traceSmoothLp_coeFn G.isBounded G.isC1Boundary p v hvc.continuous
  have h3 : traceLinRep p U (traceClass G u) =ᵐ[traceSurfaceMeasure U] v := h1.symm.trans h2
  have hσ : ∀ᵐ x ∂(traceSurfaceMeasure U), x ∈ closure U := by
    rw [traceSurfaceMeasure, ae_restrict_iff' measurableSet_frontier]
    filter_upwards with x hx using frontier_subset_closure hx
  filter_upwards [h3, hσ] with x hx1 hx2
  rw [hx1, heq x hx2]

end TraceOperatorFun


/-! ### 迹算子核心的构造与存在性 -/

section TraceCore

variable [NeZero n]

/-- 由区域数据构造的迹算子核心（`k = 1`）。 -/
noncomputable def traceCoreOfGeo {p : ℝ≥0∞} {U : Set (traceRn n)} (G : traceGeo p U) :
    traceOperatorCore p 1 U := by
  refine ⟨traceToFun G, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    funext is
    simp only [traceToFun]
    split_ifs with his
    · rw [traceClass_congr_ae G huv]
    · rfl
  · intro u v hu hv
    funext is
    simp only [traceToFun, Pi.add_apply]
    split_ifs with his
    · rw [traceClass_add G hu hv, map_add]
    · simp
  · intro c u hu
    funext is
    simp only [traceToFun, Pi.smul_apply]
    split_ifs with his
    · rw [traceClass_smul G c hu, map_smul]
    · simp
  · exact ⟨traceEstConst G, traceEstConst_lt_top G, fun u hu => by
      rw [traceTupleENorm_traceToFun]
      exact traceClass_eLpNorm_le G hu⟩
  · intro u hu is his
    have hlen : is.length = 0 := Nat.le_zero.mp (by simpa using his)
    have his' : is = [] := List.eq_nil_of_length_eq_zero hlen
    subst his'
    simpa using traceToFun_nil_ae G hu

end TraceCore

/-- `n = 0` 的真空情形：`traceIsC1Boundary` 迫使 `frontier U = ∅`，从而曲面测度为零，
迹算子取零算子即可。 -/
theorem traceOperatorCore_nonempty_zero {p : ℝ≥0∞} {U : Set (traceRn 0)}
    (h : traceHyp p 1 U) : Nonempty (traceOperatorCore p 1 U) := by
  have hfront : frontier U = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨i, -⟩ := h.isC1Boundary x hx
    exact Fin.elim0 i
  have hσ : traceSurfaceMeasure U = 0 := by
    simp [traceSurfaceMeasure, hfront]
  refine ⟨⟨0, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u v huv
    rfl
  · intro u v hu hv
    simp
  · intro c u hu
    simp
  · refine ⟨0, ENNReal.zero_lt_top, fun u hu => ?_⟩
    show traceTupleENorm p 1 U (0 : MultiIndex 0 → traceRn 0 → ℝ) ≤ 0 * wkpENorm p 1 U u hu
    rw [traceTupleENorm_zero]
    simp
  · intro u hu is his
    show (0 : traceRn 0 → ℝ) =ᵐ[traceSurfaceMeasure U] iterDeriv u is
    rw [hσ, Filter.EventuallyEq]
    simp

/-- **迹算子的「线性 + 有界 + `C^k` 上取经典边值」部分存在**：`theorem:ch05-零迹函数`
的 (1)(2)，在 `k = 1`、`p ≠ ⊤` 下**已无条件证明**（不再是公理）。

TODO(statement fixed): 本陈述是 Evans 的 (1)(2)（`a.e.` 依赖、线性性、迹估计、
`C^k(Ū)` 上等于经典边值）限制到 `k = 1`、`p ≠ ⊤` 的形式；一般 `k` 与 `p = ⊤` 的陈述
需要 `C^∞(Ū)` 在 `W^{k,p}(U)` 中的稠密性（`k > 1`）与 `p = ⊤` 的单独处理。 -/
theorem traceOperatorCore_nonempty {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤) :
    Nonempty (traceOperatorCore p k U) := by
  subst hk
  by_cases hn : n = 0
  · subst hn
    exact traceOperatorCore_nonempty_zero h
  · haveI : NeZero n := ⟨hn⟩
    exact ⟨traceCoreOfGeo (traceGeo_of_hyp h hptop)⟩



/-! ## 核刻画的正向（`W^{k,p}_0(U) ⊆ ker T_k`，零 `sorry`）

本节只用迹算子的 (1)(2)（线性、有界、`C^k(Ū)` 上取经典边值，即 `traceOperatorCore`
的字段）证明核刻画的**正向**：

`u ∈ W^{k,p}_0(U) ⇒ T_k u = 0` 于 `∂U` 上 `σ`-a.e.。

证明是标准的逼近论证，不使用任何 Gauss–Green / 面积公式：

1. 由 `MemWkp0On` 的**定义**取出试验函数列 `uₘ ∈ C_c^∞(U)` 与各阶弱导数 `g_α`，
   使 `D^α uₘ → g_α` 于 `L^p(U)`（`|α| ≤ k`）；
2. 试验函数的各阶经典导数在 `∂U` 上 `σ`-a.e. 为零
   （`trace_iterDeriv_testFunction_ae_eq_zero`：`tsupport (iterDeriv uₘ α) ⊆ tsupport uₘ ⊆ U`，
   而 `U` 开给出 `∂U ∩ U = ∅`）；
3. 于是 (1) 给出 `T_k uₘ = D^α uₘ = 0`（`σ`-a.e.）；
4. 由线性性 `T_k u = T_k uₘ + T_k (u - uₘ)`，并用 (2) 的估计
   `‖T_k (u - uₘ)‖ ≤ C‖u - uₘ‖_{W^{k,p}(U)} → 0`，得 `T_k u = 0`（`σ`-a.e.）。

技术要点：`wkpENorm` 用 `Classical.choose` 取弱导数代表，故第 4 步需要把
「`wkpENorm` 的选取」与「`MemWkp0On` 给出的显式 `g_α`」对齐
（`trace_wkpENorm_tendsto_zero`，用弱导数的 `a.e.` 唯一性 `HasWeakDerivMulti.ae_eq`）。

反向（`ker T_k ⊆ W^{k,p}_0(U)`）仍缺，精确缺口见 `traceOperatorCore_kernel` 的 docstring。 -/

/-- 迹元组的单个分量被迹元组的乘积范数控制（`p` 任意，含 `p = ⊤`）。 -/
theorem trace_eLpNorm_le_tupleENorm {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    {f : MultiIndex n → traceRn n → ℝ} {is : MultiIndex n} (his : is.length ≤ k - 1) :
    eLpNorm (f is) p (traceSurfaceMeasure U) ≤ traceTupleENorm p k U f := by
  have hmem : is ∈ listsUpTo (n := n) (k - 1) := mem_listsUpTo.mpr his
  have hsingle := Finset.single_le_sum
    (s := (listsUpTo (n := n) (k - 1)).attach)
    (f := fun j : {l // l ∈ listsUpTo (n := n) (k - 1)} =>
      eLpNorm (f j.1) p (traceSurfaceMeasure U))
    (a := (⟨is, hmem⟩ : {l // l ∈ listsUpTo (n := n) (k - 1)}))
    (fun _ _ => zero_le) (Finset.mem_attach _ _)
  simpa [traceTupleENorm] using hsingle

/-- **试验函数的各阶迭代导数在 `∂U` 上 `σ`-a.e. 为零**。

若 `φ ∈ C_c^∞(U)`（`TestFunction U φ`）且 `U` 开，则 `tsupport φ ⊆ U` 给出
`tsupport φ ∩ ∂U = ∅`（因为 `∂U ∩ U = ∅`）；于是 `φ` 在开集 `(tsupport φ)ᶜ`（包含 `∂U`）
上恒为零，由 `iterDeriv_eq_zero_of_eq_zero_on_open` 得各阶导数在 `∂U` 上为零。
曲面测度 `σ = ℋ^{n-1}⌊∂U` 集中在 `∂U` 上，故结论成立。 -/
theorem trace_iterDeriv_testFunction_ae_eq_zero {U : Set (traceRn n)} (hU : IsOpen U)
    {φ : traceRn n → ℝ} (hφ : TestFunction U φ) (is : MultiIndex n) :
    iterDeriv φ is =ᵐ[traceSurfaceMeasure U] 0 := by
  have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
  have hzero : ∀ x ∈ (tsupport φ)ᶜ, φ x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hiter := iterDeriv_eq_zero_of_eq_zero_on_open hopen hzero is
  have hdisj : Disjoint (frontier U) (tsupport φ) := by
    rw [Set.disjoint_left]
    intro x hx hxt
    have hxU : x ∈ U := hφ.tsupport_subset hxt
    have hmem : x ∈ U ∩ frontier U := ⟨hxU, hx⟩
    rw [hU.inter_frontier_eq] at hmem
    exact hmem
  rw [traceSurfaceMeasure, Filter.EventuallyEq, ae_restrict_iff' measurableSet_frontier]
  filter_upwards with x hx
  exact hiter x (Set.disjoint_left.mp hdisj hx)

/-- **有限个趋于 `0` 的 `ℝ≥0∞` 数列之和趋于 `0`**。

`ℝ≥0∞` 的加法在 `𝓝 0` 处可用 `Tendsto.add`（`ContinuousAdd ℝ≥0∞` 已就位），
这里对 `Finset` 归纳即可。 -/
theorem trace_tendsto_sum_zero {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ≥0∞}
    (hg : ∀ i ∈ s, Filter.Tendsto (g i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => ∑ i ∈ s, g i m) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Filter.Tendsto (g a) Filter.atTop (nhds 0) :=
      hg a (Finset.mem_insert_self a s)
    have h2 : Filter.Tendsto (fun m => ∑ i ∈ s, g i m) Filter.atTop (nhds 0) :=
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := h1.add h2
    simpa [Finset.sum_insert ha] using h3

/-- **有限常数乘趋于零的 `ℝ≥0∞` 数列仍趋于零**。

注意 `ℝ≥0∞` 的乘法在 `(0, ⊤)` 处不连续（`0 * ⊤ = 0`，但 `x * ⊤ = ⊤` 对 `x ≠ 0`），
所以 `Tendsto.const_mul` 不适用（它要求 `SeparatelyContinuousMul ℝ≥0∞`，该实例不存在）；
本引理用「常数有限」这一额外假设（`C ≠ ⊤`）直接按 `ENNReal.tendsto_nhds_zero` 验证。 -/
theorem trace_tendsto_const_mul_zero {C : ℝ≥0∞} (hC : C ≠ ⊤) {f : ℕ → ℝ≥0∞}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => C * f m) Filter.atTop (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero] at hf ⊢
  intro ε hε
  rcases eq_or_ne C 0 with h0 | h0
  · filter_upwards with m
    show C * f m ≤ ε
    rw [h0, zero_mul]
    exact zero_le
  rcases eq_or_ne ε ⊤ with hεtop | hεfin
  · filter_upwards with m
    show C * f m ≤ ε
    rw [hεtop]
    exact le_top
  · have hpos : 0 < ε / C := ENNReal.div_pos hε.ne' hC
    filter_upwards [hf (ε / C) hpos] with m hm
    show C * f m ≤ ε
    calc C * f m ≤ C * (ε / C) := by gcongr
      _ = ε := ENNReal.mul_div_cancel h0 hC

/-- **若常数 `A` 被一列趋于 `0` 的 `ℝ≥0∞` 数逐项控制，则 `A = 0`**。

用 `ENNReal.tendsto_nhds_zero` 的 `≤ ε` 刻画：对每个 `ε > 0` 有 `A ≤ ε`，
再用 `ENNReal.le_of_forall_pos_le_add` 得 `A ≤ 0`。 -/
theorem trace_eq_zero_of_forall_le_tendsto_zero {A : ℝ≥0∞} {f : ℕ → ℝ≥0∞}
    (hle : ∀ m, A ≤ f m) (hf : Filter.Tendsto f Filter.atTop (nhds 0)) : A = 0 := by
  have hAle : ∀ ε : ℝ≥0∞, 0 < ε → A ≤ ε := by
    rw [ENNReal.tendsto_nhds_zero] at hf
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hf ε hε)
    exact (hle N).trans (hN N le_rfl)
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add ?_
  intro ε hε _
  simpa using hAle (↑ε) (by exact_mod_cast hε)

set_option maxHeartbeats 1000000 in
/-- **弱导数半范数沿逼近列趋于零**。

设 `v m` 光滑、`u - v m ∈ W^{k,p}(U)`，且每个 `D^α (v m)` 在 `L^p(U)` 中收敛到 `u` 的
某个弱导数 `g_α`（`|α| ≤ k`）。则 `wkpENorm p k U (u - v m) → 0`。

证明：`wkpENorm` 是有限和，逐项用弱导数在 `a.e.` 意义下的唯一性
（`HasWeakDerivMulti.ae_eq`）把 `Classical.choose` 取出的代表换成显式的
`g_α + (-1) • D^α (v m)`，其 `L^p` 半范数等于 `‖D^α (v m) - g_α‖`（差一个整体变号）。 -/
theorem trace_wkpENorm_tendsto_zero {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    {u : traceRn n → ℝ} {v : ℕ → traceRn n → ℝ}
    (hv : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (v m))
    (hsub : ∀ m, MemWkpOn p k U (u - v m))
    (happrox : ∀ α : MultiIndex n, α.length ≤ k → ∃ g, HasWeakDerivMulti u α g ∧
      Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (v m) α x - g x) p
        (volume.restrict U)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => wkpENorm p k U (u - v m) (hsub m)) Filter.atTop (nhds 0) := by
  have hterm : ∀ (α : MultiIndex n) (hα : α.length ≤ k),
      Filter.Tendsto (fun m => eLpNorm (Classical.choose (hsub m α hα)) p
        (volume.restrict U)) Filter.atTop (nhds 0) := by
    intro α hα
    obtain ⟨g, hg, htend⟩ := happrox α hα
    have heqfun : (fun m => eLpNorm (Classical.choose (hsub m α hα)) p (volume.restrict U))
        = fun m => eLpNorm (fun x => iterDeriv (v m) α x - g x) p (volume.restrict U) := by
      funext m
      have h1 := (Classical.choose_spec (hsub m α hα)).1
      have h2 : HasWeakDerivMulti (u - v m) α (g + (-1 : ℝ) • iterDeriv (v m) α) := by
        have hgu : HasWeakDerivMulti u α g := hg
        have hneg : HasWeakDerivMulti ((-1 : ℝ) • v m) α ((-1 : ℝ) • iterDeriv (v m) α) :=
          (hasWeakDerivMulti_iterDeriv (hv m) α).const_mul (-1)
        have hsum := hgu.add hneg
        have hfun : u + (-1 : ℝ) • v m = u - v m := by
          rw [neg_one_smul, sub_eq_add_neg]
        rw [hfun] at hsum
        exact hsum
      have hae : Classical.choose (hsub m α hα)
          =ᵐ[volume] (g + (-1 : ℝ) • iterDeriv (v m) α) := h1.ae_eq h2
      rw [eLpNorm_congr_ae (ae_restrict_of_ae hae)]
      have hnegfun : (g + (-1 : ℝ) • iterDeriv (v m) α : traceRn n → ℝ)
          = -(fun x => iterDeriv (v m) α x - g x) := by
        funext x
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
      rw [hnegfun, eLpNorm_neg]
    rw [heqfun]
    exact htend
  simp only [wkpENorm]
  exact trace_tendsto_sum_zero (s := (listsUpTo (n := n) k).attach)
    (g := fun α m => eLpNorm (Classical.choose (hsub m α.1 (mem_listsUpTo.mp α.2))) p
      (volume.restrict U)) (fun α _ => hterm α.1 (mem_listsUpTo.mp α.2))

end LeanProject.PDE
