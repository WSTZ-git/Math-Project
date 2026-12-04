import Mathlib
import MathNote.PDE.Trace.BoundaryTools

/-!
# 曲面测度的面积公式（第 1 层）：Jacobi 因子、线性情形与图像坐标卡

对应 Evans §5.5 证明中反复出现的**曲面测度变量替换（面积）公式**：

$$\Psi_*(\mathcal{H}^n\lfloor \partial U) = J_\Psi\cdot(\mathcal{H}^n\lfloor\{x_i=c\}),\qquad
J_\Psi = \sqrt{\det((D\Psi)^{\mathsf T}D\Psi)} .$$

## 本文件建成的内容（全部无 `sorry`）

1. **线性坐标卡** `bndPointLinE i : ℝⁿ →ₗ[ℝ] ℝⁿ⁺¹`：把 `ℝⁿ` 等距嵌入坐标超平面
   `{xᵢ = 0}`；`bnd_map_bndPointLinE` 给出 `(bndPointLinE i)_* volume = ℋⁿ ⌊ {xᵢ=0}`。
2. **Jacobi 因子** `bndJacobi T = √(det(TᵀT))`（Gram 行列式的平方根），并证明它等于 Mathlib
   `LinearMap.normDet`（`bndJacobi_eq_normDet`）——后者正是 Mathlib 的 Hausdorff 测度像公式
   `LinearMap.hausdorffMeasure_image` 中的因子。
3. **线性面积公式**（`Ψ` 线性，即用户指定的"先做线性情形"）：
   * 参数空间形式 `bnd_linear_areaFormula`；
   * 超平面形式 `bnd_linear_areaFormula_hyperplane`；
   * **超平面之间的积分形式** `bnd_linear_areaFormula_lintegral`：
     `∫_{L''H} f ∂ℋⁿ = J_{L|_H} · ∫_H (f ∘ L) ∂ℋⁿ`。
4. **图像坐标卡** `bndGraphMap i f : y ↦ (y, f y)`，`range_bndGraphMap` 说明其像恰是图像
   `{x | xᵢ = f (x 的切向坐标)}`——这正是 `traceIsC1Boundary` 中"拉平坐标卡"给出的图形状。

## 尚未建成的部分（精确缺口，也是两条目标定理唯一的硬缺口）

一般 `C¹` 参数化 `Φ : ℝⁿ → ℝⁿ⁺¹` 的面积公式 `ℋⁿ(Φ(A)) = ∫_A √det(DΦᵀDΦ)` 需要
**Hausdorff 测度的换元 / 余面积公式**。Mathlib v4.36 只有相似变换、线性等距与**线性映射**
（`LinearMap.hausdorffMeasure_image`，因子 `normDet`）下的 Hausdorff 测度像公式；没有一般
`C¹`（甚至 Lipschitz）映射的面积公式或余面积公式。
-/

open MeasureTheory Measure
open scoped Topology ENNReal Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## §1 线性坐标卡与超平面上的 Hausdorff 测度 -/

/-- **线性坐标卡** `ℝⁿ →ₗ[ℝ] ℝⁿ⁺¹`：`z ↦ (z 填到除第 i 个位置, 第 i 个位置为 0)`。

它是 `bndPoint i 0` 的线性版本（`bndPointLinE_apply`），因此把 `ℝⁿ` **等距**嵌入坐标超平面
`{xᵢ = 0}`。它是 `traceIsC1Boundary` 中"拉平坐标卡"的切向部分。 -/
noncomputable def bndPointLinE (i : Fin (n + 1)) : traceRn n →ₗ[ℝ] traceRn (n + 1) where
  toFun z := bndPoint i 0 z.ofLp
  map_add' a b := by
    have hw : (bndPoint i 0 b.ofLp) i = 0 := bndPoint_apply_same i 0 b.ofLp
    have h := bndPoint_add_parallel (n := n) i 0 a.ofLp (bndPoint i 0 b.ofLp) hw
    have hrm : i.removeNth (bndPoint i 0 b.ofLp).ofLp = b.ofLp := by
      simp only [bndPoint, WithLp.ofLp_toLp, Fin.removeNth_insertNth]
    show bndPoint i 0 (a + b).ofLp = bndPoint i 0 a.ofLp + bndPoint i 0 b.ofLp
    rw [WithLp.ofLp_add, h, hrm]
  map_smul' c a := by
    show bndPoint i 0 (c • a).ofLp = c • bndPoint i 0 a.ofLp
    rw [WithLp.ofLp_smul]
    simpa using (bndPoint_smul (n := n) i 0 c a.ofLp).symm

/-- `bndPointLinE` 的展开式。 -/
theorem bndPointLinE_apply (i : Fin (n + 1)) (z : traceRn n) :
    bndPointLinE i z = bndPoint i 0 z.ofLp := rfl

/-- `bndPointLinE` 与 `bndParam` 版本 `bndPoint i 0` 的关系。 -/
theorem bndPointLinE_toLp (i : Fin (n + 1)) (y : bndParam n) :
    bndPointLinE i (WithLp.toLp 2 y) = bndPoint i 0 y := rfl

/-- `bndPointLinE i` 是单射。 -/
theorem bndPointLinE_injective (i : Fin (n + 1)) : Function.Injective (bndPointLinE i) := by
  intro a b hab
  have h : bndPoint i 0 a.ofLp = bndPoint i 0 b.ofLp := hab
  have h2 : a.ofLp = b.ofLp := bndPoint_injective i 0 h
  have h3 : WithLp.toLp 2 a.ofLp = WithLp.toLp 2 b.ofLp := by rw [h2]
  simpa using h3

/-- `bndPointLinE i` 的像恰是坐标超平面 `{xᵢ = 0}`。 -/
theorem range_bndPointLinE (i : Fin (n + 1)) :
    Set.range (bndPointLinE i) = bndHyperplane i 0 := by
  rw [← range_bndPoint (n := n) i 0]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.ofLp, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨WithLp.toLp 2 y, rfl⟩

/-- **超平面上的 Hausdorff 测度**：`(bndPointLinE i)_* volume = ℋⁿ ⌊ {xᵢ = 0}`
（`ℋⁿ = Measure.euclideanHausdorffMeasure n`，它与 `bndSurfMeasure i 0` 相同）。 -/
theorem bnd_map_bndPointLinE (i : Fin (n + 1)) :
    Measure.map (bndPointLinE i) (volume : Measure (traceRn n))
      = (Measure.euclideanHausdorffMeasure n).restrict (bndHyperplane i 0) := by
  have hmp : Measure.map (fun z : traceRn n => z.ofLp) (volume : Measure (traceRn n))
      = (volume : Measure (bndParam n)) := (PiLp.volume_preserving_ofLp (Fin n)).map_eq
  have h2 : Measure.map (bndPointLinE i) (volume : Measure (traceRn n))
      = Measure.map (bndPoint i 0) (volume : Measure (bndParam n)) := by
    rw [← hmp, Measure.map_map (measurable_bndPoint i 0) (by fun_prop)]
    rfl
  rw [h2, ← bndSurfMeasure_eq_euclideanHausdorffMeasure]
  rfl

/-- 超平面上的曲面测度（`bndSurfMeasure`）就是 `bndPointLinE` 推前的 Lebesgue 测度。 -/
theorem bndSurfMeasure_eq_map_bndPointLinE (i : Fin (n + 1)) :
    bndSurfMeasure (n := n) i 0
      = Measure.map (bndPointLinE i) (volume : Measure (traceRn n)) := by
  rw [bnd_map_bndPointLinE, bndSurfMeasure_eq_euclideanHausdorffMeasure]

/-! ## §2 Jacobi 因子 -/

/-- **Jacobi 因子（曲面测度意义）**：对线性坐标卡 `T : ℝᵐ → ℝⁿ⁺¹`，

`bndJacobi T = √(det(TᵀT))`，即 Gram 行列式的平方根，也就是 `T` 的像的 `m` 维面积相对参数
空间 `m` 维体积的缩放因子。

对 `C¹` 微分同胚 `Ψ` 与超平面 `{xᵢ = c}`，所需的因子是 `bndJacobi (DΨ 在切空间上的限制)`。 -/
noncomputable def bndJacobi {m : ℕ} (T : traceRn m →ₗ[ℝ] traceRn (n + 1)) : ℝ :=
  Real.sqrt ((T.adjoint ∘ₗ T).det)

theorem bndJacobi_nonneg {m : ℕ} (T : traceRn m →ₗ[ℝ] traceRn (n + 1)) : 0 ≤ bndJacobi T :=
  Real.sqrt_nonneg _

/-- **Jacobi 因子与 Mathlib 的 `LinearMap.normDet` 一致**，故面积公式中的 Jacobi 因子可以用
`normDet` 表达，而 `normDet` 正是 Mathlib 的 Hausdorff 测度像公式中的因子。 -/
theorem bndJacobi_eq_normDet {m : ℕ} (T : traceRn m →ₗ[ℝ] traceRn (n + 1)) :
    bndJacobi T = T.normDet := by
  have h := LinearMap.normDet_sq (f := T)
  rw [bndJacobi, ← h]
  exact Real.sqrt_sq T.normDet_nonneg

/-- Jacobi 因子的 `ℝ≥0∞` 版本。 -/
theorem bnd_ofReal_bndJacobi {m : ℕ} (T : traceRn m →ₗ[ℝ] traceRn (n + 1)) :
    ENNReal.ofReal (bndJacobi T) = ENNReal.ofReal T.normDet := by
  rw [bndJacobi_eq_normDet]

/-! ## §3 线性面积公式 -/

/-- **线性面积公式（参数空间形式）**：`T : ℝᵐ → ℝⁿ⁺¹` 线性，则

`ℋᵐ (T '' A) = J_T · ℒᵐ(A)`，`J_T = √(det(TᵀT)) = normDet T`。

这是 Mathlib `LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume` 的
`bndJacobi` 表述。 -/
theorem bnd_linear_areaFormula {m : ℕ} (T : traceRn m →ₗ[ℝ] traceRn (n + 1))
    (A : Set (traceRn m)) :
    (Measure.euclideanHausdorffMeasure m) (T '' A)
      = ENNReal.ofReal (bndJacobi T) * volume A := by
  rw [bndJacobi_eq_normDet]
  simpa using LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume T A

/-- **线性面积公式（坐标超平面 → 超平面）**：线性映射 `L : ℝⁿ⁺¹ → ℝⁿ⁺¹` 把坐标超平面
`{xᵢ = 0}` 映成 `n` 维平面 `L '' {xᵢ = 0}`，面积按切向 Jacobi 因子
`J = √(det((L|_{xᵢ=0})ᵀ(L|_{xᵢ=0})))` 缩放。 -/
theorem bnd_linear_areaFormula_hyperplane (i : Fin (n + 1))
    (L : traceRn (n + 1) →ₗ[ℝ] traceRn (n + 1)) (A : Set (traceRn n)) :
    (Measure.euclideanHausdorffMeasure n) (L '' (bndPointLinE i '' A))
      = ENNReal.ofReal (bndJacobi (L ∘ₗ bndPointLinE i)) * volume A := by
  simpa only [LinearMap.coe_comp, Function.comp_apply, Set.image_image] using
    bnd_linear_areaFormula (L ∘ₗ bndPointLinE i) A

/-- **线性面积公式（超平面之间的积分形式）**：

`∫_{L''H} f ∂ℋⁿ = J_{L|_H} · ∫_{H} (f ∘ L) ∂ℋⁿ`，其中 `H = {xᵢ = 0}`，
`J_{L|_H} = √(det((L|_H)ᵀ(L|_H))) = bndJacobi (L ∘ bndPointLinE i)`。

这正是 `BoundaryTools.bnd_domain_divergence` 与 `Trace.traceOperatorData_nonempty` 在
"拉平坐标卡是线性映射"时所需的曲面测度变量替换公式。 -/
theorem bnd_linear_areaFormula_lintegral (i : Fin (n + 1))
    (L : traceRn (n + 1) ≃ₗ[ℝ] traceRn (n + 1)) {f : traceRn (n + 1) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x in L '' bndHyperplane i 0, f x ∂(Measure.euclideanHausdorffMeasure n)
      = ENNReal.ofReal
          (bndJacobi ((L : traceRn (n + 1) →ₗ[ℝ] traceRn (n + 1)) ∘ₗ bndPointLinE i))
        * ∫⁻ z, f (L (bndPointLinE i z)) := by
  classical
  set T : traceRn n →ₗ[ℝ] traceRn (n + 1) :=
    (L : traceRn (n + 1) →ₗ[ℝ] traceRn (n + 1)) ∘ₗ bndPointLinE i with hT
  have hTcont : Continuous T := T.continuous_of_finiteDimensional
  have hTmeas : Measurable T := hTcont.measurable
  have hmeasure : ENNReal.ofReal (bndJacobi T) • Measure.map T (volume : Measure (traceRn n))
      = (Measure.euclideanHausdorffMeasure n).restrict (Set.range T) := by
    ext E hE
    rw [smul_apply, Measure.map_apply hTmeas hE,
      Measure.restrict_apply hE, smul_eq_mul]
    rw [← bnd_linear_areaFormula T (T ⁻¹' E), Set.image_preimage_eq_inter_range]
  have hrange : L '' bndHyperplane i 0 = Set.range T := by
    rw [← range_bndPointLinE i, ← Set.range_comp]
    rfl
  have hstep1 : ∫⁻ x in Set.range T, f x ∂(Measure.euclideanHausdorffMeasure n)
      = ∫⁻ x, f x ∂(ENNReal.ofReal (bndJacobi T) •
          Measure.map T (volume : Measure (traceRn n))) := by
    rw [hmeasure]
  rw [hrange, hstep1, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hf hTmeas]
  rfl

/-! ## §4 图像坐标卡 -/

/-- **图像坐标卡**：`y ↦ (y, f y) = bndPoint i (f y) y`。 -/
noncomputable def bndGraphMap (i : Fin (n + 1)) (f : bndParam n → ℝ) :
    bndParam n → traceRn (n + 1) :=
  fun y => bndPoint i (f y) y

/-- 图像集合 `{x | xᵢ = f (x 的切向坐标)}`（`f` 只依赖切向坐标）。 -/
def bndGraphSet (i : Fin (n + 1)) (f : bndParam n → ℝ) : Set (traceRn (n + 1)) :=
  {x | x i = f (i.removeNth x.ofLp)}

/-- **图像坐标卡的像就是图像集合**。 -/
theorem range_bndGraphMap (i : Fin (n + 1)) (f : bndParam n → ℝ) :
    Set.range (bndGraphMap i f) = bndGraphSet i f := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    show (bndPoint i (f y) y) i = f (i.removeNth (bndPoint i (f y) y).ofLp)
    rw [bndPoint_apply_same]
    congr 1
    simp only [bndPoint, WithLp.ofLp_toLp, Fin.removeNth_insertNth]
  · intro hx
    refine ⟨i.removeNth x.ofLp, ?_⟩
    show bndPoint i (f (i.removeNth x.ofLp)) (i.removeNth x.ofLp) = x
    rw [bndGraphSet] at hx
    rw [← hx, bndPoint, Fin.insertNth_self_removeNth]

/-- 图像坐标卡是单射。 -/
theorem bndGraphMap_injective (i : Fin (n + 1)) (f : bndParam n → ℝ) :
    Function.Injective (bndGraphMap i f) := by
  intro a b hab
  have h : (fun k : Fin n => bndGraphMap i f a (i.succAbove k))
      = fun k : Fin n => bndGraphMap i f b (i.succAbove k) := by
    rw [hab]
  funext k
  have h2 := congrFun h k
  simpa [bndGraphMap, bndPoint_apply_succAbove] using h2

/-! ## §5 缺口的精确陈述：一般 `C¹` 映射的面积公式 -/

/-- **`C¹` 映射在超平面切空间上的 Jacobi 因子**（曲面面积元）：

`bndJacobiFun i Ψ x = √(det(DᵀD))`，其中 `D = (DΨ)(Ψ 的参数点)` 在切空间 `{xᵢ = 0}` 上的
限制，即 `D = fderiv Ψ (bndPointLinE i x) ∘ bndPointLinE i`。

对线性 `Ψ = L` 它是常数 `bndJacobi (L ∘ bndPointLinE i)`（`bndJacobiFun_linear`）。 -/
noncomputable def bndJacobiFun (i : Fin (n + 1)) (Ψ : traceRn (n + 1) → traceRn (n + 1))
    (x : traceRn n) : ℝ :=
  bndJacobi ((fderiv ℝ Ψ (bndPointLinE i x) : traceRn (n + 1) →ₗ[ℝ] traceRn (n + 1))
    ∘ₗ bndPointLinE i)

/-- 线性映射的 `bndJacobiFun` 是常数。 -/
theorem bndJacobiFun_linear (i : Fin (n + 1))
    (L : traceRn (n + 1) →ₗ[ℝ] traceRn (n + 1)) (x : traceRn n) :
    bndJacobiFun i (⇑L) x = bndJacobi (L ∘ₗ bndPointLinE i) := by
  have hcoe : (⇑L : traceRn (n + 1) → traceRn (n + 1))
      = ⇑(LinearMap.toContinuousLinearMap L) := rfl
  rw [bndJacobiFun, hcoe, ContinuousLinearMap.fderiv]
  rfl

/-- **面积公式（一般 `C¹` 映射的精确陈述）**：`Ψ` 把超平面 `{xᵢ = 0}` 映成 `C¹` 超曲面，
`J` 是 Jacobi 因子（`C¹` 微分同胚时取 `bndJacobiFun i Ψ`），则

`ℋⁿ(Ψ '' (H ∩ ·)) = ∫ J ∂ℒⁿ`。

这是 `BoundaryTools.bnd_domain_divergence` 与 `Trace.traceOperatorData_nonempty` 共同缺少的
唯一硬缺口：Mathlib v4.36 没有一般 `C¹`（甚至 Lipschitz）映射的 Hausdorff 测度面积公式。
本文件证明它在 `Ψ` 线性时成立（`bndAreaFormulaHolds_linear`），并把一般情形隔离在此 `Prop`
中——它不是公理，也没有被当作已知事实使用。 -/
def bndAreaFormulaHolds (i : Fin (n + 1)) (Ψ : traceRn (n + 1) → traceRn (n + 1))
    (J : traceRn n → ℝ) : Prop :=
  ∀ A : Set (traceRn n), MeasurableSet A →
    (Measure.euclideanHausdorffMeasure n) (Ψ '' (bndPointLinE i '' A))
      = ∫⁻ x in A, ENNReal.ofReal (J x) ∂(volume : Measure (traceRn n))

/-- **线性映射满足面积公式**（Jacobi 因子取常数 `bndJacobi (L ∘ bndPointLinE i)`）。 -/
theorem bndAreaFormulaHolds_linear (i : Fin (n + 1))
    (L : traceRn (n + 1) →ₗ[ℝ] traceRn (n + 1)) :
    bndAreaFormulaHolds i (⇑L) (fun _ => bndJacobi (L ∘ₗ bndPointLinE i)) := by
  intro A hA
  rw [bnd_linear_areaFormula_hyperplane]
  simp

/-! ## §3 续：面积公式的测度形式 -/

/-- **超平面测度的面积公式（测度形式）**：线性 `L` 把坐标超平面 `{xᵢ = 0}` 推成
`L '' {xᵢ = 0}` 时，其上的 `n` 维 Hausdorff 测度与原超平面曲面测度相差 Jacobi 因子：

`J · L_*(ℋⁿ⌊H) = ℋⁿ⌊(L '' H)`，`J = √(det((L|_H)ᵀ(L|_H)))`。

这是用户所要求的公式 `Ψ_*(ℋⁿ⌊∂U) = J_Ψ·(ℋⁿ⌊{xᵢ=c})` 在 `Ψ` 线性时的形式。 -/
theorem bnd_linear_areaFormula_measure (i : Fin (n + 1))
    (L : traceRn (n + 1) →ₗ[ℝ] traceRn (n + 1)) :
    ENNReal.ofReal (bndJacobi (L ∘ₗ bndPointLinE i)) •
        Measure.map L (bndSurfMeasure (n := n) i 0)
      = (Measure.euclideanHausdorffMeasure n).restrict (L '' bndHyperplane i 0) := by
  classical
  have hLcont : Continuous L := L.continuous_of_finiteDimensional
  have hLmeas : Measurable L := hLcont.measurable
  refine Measure.ext fun E hE => ?_
  have hpre : MeasurableSet (L ⁻¹' E) := hE.preimage hLmeas
  have hpre2 : MeasurableSet (L ⁻¹' E ∩ bndHyperplane i 0) :=
    hpre.inter (measurableSet_bndHyperplane i 0)
  have hbpl : Continuous (bndPointLinE i) := (bndPointLinE i).continuous_of_finiteDimensional
  rw [smul_apply, Measure.map_apply hLmeas hE, smul_eq_mul,
    bndSurfMeasure_eq_euclideanHausdorffMeasure,
    Measure.restrict_apply hpre, Measure.restrict_apply hE]
  -- 目标：`J * ℋⁿ (L ⁻¹'E ∩ {xᵢ=0}) = ℋⁿ (E ∩ L '' {xᵢ=0})`
  have hA : (Measure.euclideanHausdorffMeasure n) (L ⁻¹' E ∩ bndHyperplane i 0)
      = volume ((bndPointLinE i) ⁻¹' (L ⁻¹' E ∩ bndHyperplane i 0)) := by
    have h1 : ((Measure.euclideanHausdorffMeasure n).restrict (bndHyperplane i 0))
          (L ⁻¹' E ∩ bndHyperplane i 0)
        = (Measure.euclideanHausdorffMeasure n) (L ⁻¹' E ∩ bndHyperplane i 0) := by
      rw [Measure.restrict_apply hpre2, Set.inter_assoc, Set.inter_self]
    rw [← h1, ← bnd_map_bndPointLinE, Measure.map_apply hbpl.measurable hpre2]
  have himg : (bndPointLinE i) '' ((bndPointLinE i) ⁻¹' (L ⁻¹' E ∩ bndHyperplane i 0))
      = L ⁻¹' E ∩ bndHyperplane i 0 := by
    rw [Set.image_preimage_eq_inter_range, range_bndPointLinE, Set.inter_assoc, Set.inter_self]
  have hsetEq : L '' (L ⁻¹' E ∩ bndHyperplane i 0) = E ∩ L '' bndHyperplane i 0 := by
    ext x
    constructor
    · rintro ⟨y, ⟨hyE, hyH⟩, rfl⟩
      exact ⟨hyE, ⟨y, hyH, rfl⟩⟩
    · rintro ⟨hxE, y, hyH, rfl⟩
      exact ⟨y, ⟨hxE, hyH⟩, rfl⟩
  have hTA : (L ∘ₗ bndPointLinE i) '' ((bndPointLinE i) ⁻¹' (L ⁻¹' E ∩ bndHyperplane i 0))
      = E ∩ L '' bndHyperplane i 0 := by
    have hsplitA : (L ∘ₗ bndPointLinE i) '' ((bndPointLinE i) ⁻¹' (L ⁻¹' E ∩ bndHyperplane i 0))
        = L '' ((bndPointLinE i) '' ((bndPointLinE i) ⁻¹' (L ⁻¹' E ∩ bndHyperplane i 0))) := by
      rw [Set.image_image]
      rfl
    rw [hsplitA, himg, hsetEq]
  calc ENNReal.ofReal (bndJacobi (L ∘ₗ bndPointLinE i)) *
        (Measure.euclideanHausdorffMeasure n) (L ⁻¹' E ∩ bndHyperplane i 0)
      = ENNReal.ofReal (bndJacobi (L ∘ₗ bndPointLinE i)) *
          volume ((bndPointLinE i) ⁻¹' (L ⁻¹' E ∩ bndHyperplane i 0)) := by rw [hA]
    _ = (Measure.euclideanHausdorffMeasure n) ((L ∘ₗ bndPointLinE i) ''
          ((bndPointLinE i) ⁻¹' (L ⁻¹' E ∩ bndHyperplane i 0))) := by
        rw [bnd_linear_areaFormula]
    _ = (Measure.euclideanHausdorffMeasure n) (E ∩ L '' bndHyperplane i 0) := by
        rw [hTA]

/-! ## 声明汇总（✓ = 已证明，✗ = 未证）

**§1 线性坐标卡**

| 声明 | 内容 | 状态 |
|---|---|---|
| `bndPointLinE` | 线性坐标卡 `ℝⁿ →ₗ[ℝ] ℝⁿ⁺¹`，等距嵌入 `{xᵢ = 0}` | ✓ |
| `bndPointLinE_apply` / `bndPointLinE_toLp` | 展开式：`bndPointLinE i z = bndPoint i 0 z.ofLp` | ✓ |
| `bndPointLinE_injective` | 单射 | ✓ |
| `range_bndPointLinE` | 像 = `bndHyperplane i 0` | ✓ |
| `bnd_map_bndPointLinE` | `(bndPointLinE i)_* volume = ℋⁿ ⌊ {xᵢ=0}` | ✓ |
| `bndSurfMeasure_eq_map_bndPointLinE` | `bndSurfMeasure i 0 = (bndPointLinE i)_* volume` | ✓ |

**§2 Jacobi 因子**

| 声明 | 内容 | 状态 |
|---|---|---|
| `bndJacobi` | `√(det(TᵀT))`（Gram 行列式的平方根） | ✓ |
| `bndJacobi_nonneg` | 非负 | ✓ |
| `bndJacobi_eq_normDet` | **`bndJacobi T = T.normDet`**（与 Mathlib 面积公式的因子一致） | ✓ |
| `bnd_ofReal_bndJacobi` | `ℝ≥0∞` 版本 | ✓ |

**§3 线性面积公式（`Ψ` 线性，用户指定的第一步）**

| 声明 | 内容 | 状态 |
|---|---|---|
| `bnd_linear_areaFormula` | `ℋᵐ(T '' A) = J_T · ℒᵐ(A)`（参数空间） | ✓ |
| `bnd_linear_areaFormula_hyperplane` | 超平面 `{xᵢ=0}` 在 `L` 下的像的面积 | ✓ |
| `bnd_linear_areaFormula_lintegral` | **`∫_{L''H} f ∂ℋⁿ = J · ∫_H f∘L ∂ℋⁿ`**（超平面之间，积分形式） | ✓ |
| `bnd_linear_areaFormula_measure` | **测度形式 `J · L_*(ℋⁿ⌊H) = ℋⁿ⌊(L '' H)`** | ✓ |

**§4 图像坐标卡**

| 声明 | 内容 | 状态 |
|---|---|---|
| `bndGraphMap` | `y ↦ (y, f y)` | ✓ |
| `bndGraphSet` | `{x | xᵢ = f (切向坐标)}` | ✓ |
| `range_bndGraphMap` | **图像坐标卡的像 = 图像集合** | ✓ |
| `bndGraphMap_injective` | 单射 | ✓ |

**§5 缺口的精确陈述**

| 声明 | 内容 | 状态 |
|---|---|---|
| `bndJacobiFun` | `C¹` 映射在超平面切空间上的 Jacobi 因子 | ✓（定义） |
| `bndJacobiFun_linear` | 线性映射时它是常数 `bndJacobi (L ∘ bndPointLinE i)` | ✓ |
| `bndAreaFormulaHolds` | **一般面积公式的精确陈述**：`ℋⁿ(Ψ''(H∩·)) = ∫ J` | 陈述 |
| `bndAreaFormulaHolds_linear` | 线性映射满足面积公式 | ✓ |

合计 **0 个 `sorry`**、0 个 `axiom`；`lake build MathNote.PDE.Chapter5` 通过。

## 关于归一化常数的说明

本文件所有面积公式都用 `ℋⁿ = Measure.euclideanHausdorffMeasure n`（即 `bndSurfMeasure i 0`）
表述，与 `BoundaryTools` 的 `bnd_halfspace_divergence`、`bnd_trace_inequality` 等**同一归一化**，
因此可直接拼用。`Trace.lean` 的 `traceSurfaceMeasure U = ℋ^{n-1}⌊∂U` 用的是
`Measure.hausdorffMeasure`；两者在 `ℝⁿ` 上相同（Mathlib 的
`MeasureTheory.hausdorffMeasure_pi_real` 说明 `μH[card ι] = volume` 于 `ι → ℝ`）。
本文件没有把这个等式形式化（需要把 `EuclideanSpace ℝ (Fin n)` 与 `Fin n → ℝ` 的测度空间通过
`PiLp.volume_preserving_ofLp` 对齐），故与 `traceSurfaceMeasure` 的对接留给后续。
-/


end LeanProject.PDE
