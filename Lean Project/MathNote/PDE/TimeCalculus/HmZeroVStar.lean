import MathNote.PDE.TimeCalculus.HmSpaceClosed
import MathNote.PDE.Tools.LpTimeComp

/-!
# 零迹情形的对偶空间 `V* = (H^k_0(Ω))*`（Gelfand 三元组的对偶腿）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`）。

本文件开始**零迹情形**的 (B) 线（`V = H^k_0`），与非零迹的 `HkSpace.lean` 线并行：
零迹时 `MemWkp0On` 自带 `C_c^∞` 逼近列，故 `C_c^∞` 在 `H^k_0` 中稠密，
`HasWeakDerivTimeAgainst` 可以延拓到 `y ∈ V`；这是非零迹情形缺的那一层。

## 编码要点：`V*` 必须是**独立类型**

本工程对 `V = H^1_0` 的经验（`OtherSpaces.H1ZeroVStar`、
`GelfandDeriv.osp_vstarContinuousENorm`）：把 `V*` 写成
`↥(LinearMap.range (imgHLin Ω)) →L[ℝ] ℝ`（**完备化之前**的像子模的对偶）
而不是 `H1ZeroSpace Ω →L[ℝ] ℝ`，并单独给 `ContinuousENorm` 实例。
原因是 mathlib v4.36 在 `E →L[ℝ] ℝ` 上不能自动合成 `ContinuousENorm`
（实例搜索在 `SeminormedAddGroup.toESeminormedAddMonoid` 的 `TopologicalSpace`
参数上分叉），而没有它，`MemLp`/`eLpNorm`/`Integrable` 对 `V*` 值函数无法使用
（表现为 `whnf` 超时或 `Integrable` 类型不匹配）。

本文照抄成一般阶 `k`：

* `HmZeroVStar Ω k = ↥(hmzSub Ω k) →L[ℝ] ℝ`（`hmzSub` 是 `HmSpace.lean` 的像子模）；
* `hmzVStarContinuousENorm`：其上的 `ContinuousENorm` 实例补丁。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

set_option maxHeartbeats 4000000

/-- **零迹情形的对偶空间**：`V* = (H^k_0(Ω))*`，即**完备化空间**
`HmZeroHilb Ω k = ↥(hmzClosedSub Ω k)` 上的连续线性泛函。

与 `OtherSpaces.H1ZeroVStar` 的差别：那里用像子模 `↥(LinearMap.range (imgHLin Ω))`
是**导入环**造成的不得已（`ospVStarRep` 定义在 `H1ZeroSpace.lean` 之前）；
本文件没有导入环（`HmSpace.lean` 已给出 `hmzClosedSub`），故直接用完备化空间的对偶，
这既是数学上正确的 `V*`，也让链 `hmzToPrev : V → H` 与内积配对的类型全部对齐
（无需 `Subtype.inclusion` 搬运）。 -/
abbrev HmZeroVStar (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Type :=
  ↥(hmzClosedSub Ω k) →L[ℝ] ℝ

/-- **`V*` 上的 `ContinuousENorm` 实例补丁**（零迹、任意阶 `k`）。

与 `GelfandDeriv.osp_vstarContinuousENorm`（`k = 1`、`H1ZeroSpace` 写法）同一手法：
`eNorm` 取算子范数的 `ℝ≥0∞` 版本，与 `NNNorm.toENorm` 相同。
**实例唯一性**：本实例的载体是 `↥(hmzClosedSub Ω k) →L ℝ`，与
`osp_vstarContinuousENorm` 的载体 `↥(h1zSub Ω) →L ℝ` 是不同的类型
（`hmzClosedSub Ω 1` 是 `hmzSub Ω 1` 的闭包，`h1zSub Ω` 是 `h1z` 像），
故两者不会同时匹配同一个类型，不构成实例分叉。 -/
noncomputable instance hmzVStarContinuousENorm (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    ContinuousENorm (HmZeroVStar Ω k) where
  eNorm x := ENNReal.ofNNReal ‖x‖₊
  continuous_eNorm := ENNReal.continuous_coe.comp continuous_nnNorm


/-- **三元组第二条腿（零迹）**：`H = H^{k+1}_0 ↪ (H^{k+2}_0)* = V*`，
`x ↦ (w ↦ ⟪x, hmzToPrev w⟫_{H^{k+1}})`。

链 `hmzToPrev : HmZeroHilb Ω (k+2) →L HmZeroHilb Ω (k+1)` 两端都是完备化空间，
故内积与配对类型完全对齐。算子范数 `≤ 1` 用 Cauchy–Schwarz 与
`hmz_norm_toPrev_le`（不经过 `toDualMap` 的等距性）。 -/
noncomputable def hmzToDual (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    HmZeroHilb Ω (k + 1) →L[ℝ] HmZeroVStar Ω (k + 2) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        (InnerProductSpace.toDualMap ℝ (HmZeroHilb Ω (k + 1)) x).comp (hmzToPrev Ω (k + 1))
      map_add' := by
        intro x y
        ext z
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
          InnerProductSpace.toDualMap_apply_apply, inner_add_left]
      map_smul' := by
        intro c x
        ext z
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
          InnerProductSpace.toDualMap_apply_apply, inner_smul_left, RingHom.id_apply,
          smul_eq_mul]
        have hc : (starRingEnd ℝ) c = c := by simp
        rw [hc] }
    1
    (fun x => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun z => ?_)
      calc ‖(InnerProductSpace.toDualMap ℝ (HmZeroHilb Ω (k + 1)) x).comp
              (hmzToPrev Ω (k + 1)) z‖
          = ‖inner ℝ x (hmzToPrev Ω (k + 1) z)‖ := rfl
        _ ≤ ‖x‖ * ‖hmzToPrev Ω (k + 1) z‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * ‖z‖ := by
            gcongr
            exact hmz_norm_toPrev_le z
        _ = (1 * ‖x‖) * ‖z‖ := by ring)

/-- `hmzToDual` 的求值公式：`(hmzToDual x) w = ⟪x, hmzToPrev w⟫`。 -/
@[simp]
theorem hmzToDual_apply (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (x : HmZeroHilb Ω (k + 1)) (w : HmZeroHilb Ω (k + 2)) :
    hmzToDual Ω k x w = inner ℝ x (hmzToPrev Ω (k + 1) w) := rfl

/-- `hmzToDual` 逐点压缩：`‖hmzToDual x‖ ≤ ‖x‖`。 -/
theorem hmz_norm_toDual_le (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (x : HmZeroHilb Ω (k + 1)) : ‖hmzToDual Ω k x‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) (fun z => ?_)
  calc ‖hmzToDual Ω k x z‖ = ‖inner ℝ x (hmzToPrev Ω (k + 1) z)‖ := by
        rw [hmzToDual_apply]
    _ ≤ ‖x‖ * ‖hmzToPrev Ω (k + 1) z‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * ‖z‖ := by
        gcongr
        exact hmz_norm_toPrev_le z
/-- **`hmzToPrev` 的像在 `HmZeroHilb Ω k` 中稠密**（三元组第二条腿的单射性所需）。

证明用现成的「试验函数像稠密」`hmz_mem_closure_testImage`：只需注意
**试验函数在 `k` 阶的像等于 `k+1` 阶像经 `hmzToPrev` 的像**
（`hmzToPrev_mkC` + 成员性证明无关性 `hmzImgFun_irrel`），
故 `closure (range hmzToPrev) ⊇ closure (hmzTestImage) ⊇ hmzSub = hmzClosedSub`。 -/
theorem hmz_range_toPrev_dense (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    Dense (Set.range (hmzToPrev Ω k)) := by
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- 底部元素属于 `hmzSub Ω k`（用 `hmzSub = hmzClosedSub`）
  have hx_sub : ((x : HmZeroHilb Ω k) : HmHilb Ω k) ∈ hmzSub Ω k := by
    rw [hmzSub_eq_closedSub]
    exact x.2
  -- 试验函数像稠密
  obtain ⟨y, hy_test, hdist⟩ :=
    Metric.mem_closure_iff.mp (hmz_mem_closure_testImage hx_sub) ε hε
  obtain ⟨ψ, hψ, hy_eq⟩ := hy_test
  -- `ψ` 作为 `k+1` 阶成员
  set q : HmSubmodule Ω (k + 1) := ⟨ψ, memWkp0On_of_testFunction hψ⟩ with hq
  -- `hmzToPrev (hmzMkC q)` 的底部元素就是 `y`
  have hcoe : (((hmzToPrev Ω k (hmzMkC Ω (k + 1) q) : HmZeroHilb Ω k)) : HmHilb Ω k) = y := by
    rw [hmzToPrev_coe]
    refine PiLp.ext (fun α => ?_)
    rw [hmzRestrictLin_apply, hmzMkC_coe, hmzImgFun_apply, ← hy_eq, hmzImgFun_apply]
    rfl
  refine ⟨hmzToPrev Ω k (hmzMkC Ω (k + 1) q), ⟨hmzMkC Ω (k + 1) q, rfl⟩, ?_⟩
  rw [Subtype.dist_eq]
  rw [hcoe]
  exact hdist
/-- **三元组第二条腿的单射性（零迹）**：`H^{k+1}_0 ↪ (H^{k+2}_0)*`。

与 `HkGelfand.hkToDual_injective` 同一闭集论证，稠密性用刚证的
`hmz_range_toPrev_dense Ω (k+1)`（`range (hmzToPrev : H^{k+2} → H^{k+1})`
在 `H^{k+1}` 中稠密）。 -/
theorem hmzToDual_injective (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    Function.Injective (hmzToDual Ω k) := by
  intro x y hxy
  have hzero : hmzToDual Ω k (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  set F : HmZeroHilb Ω (k + 1) → ℝ := fun z => inner ℝ (x - y) z with hF
  have hsub : Set.range (hmzToPrev Ω (k + 1)) ⊆ F ⁻¹' ({0} : Set ℝ) := by
    rintro _ ⟨w, rfl⟩
    have hw : hmzToDual Ω k (x - y) w = 0 := by
      have h := congrArg (fun f : HmZeroVStar Ω (k + 2) => f w) hzero
      simpa using h
    rw [hmzToDual_apply] at hw
    simpa [hF] using hw
  have hdense : closure (Set.range (hmzToPrev Ω (k + 1))) = Set.univ :=
    dense_iff_closure_eq.mp (hmz_range_toPrev_dense Ω (k + 1))
  have hclosed : IsClosed (F ⁻¹' ({0} : Set ℝ)) := by
    rw [hF]
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hinner : ∀ z : HmZeroHilb Ω (k + 1), inner ℝ (x - y) z = 0 := by
    intro z
    have hz : z ∈ closure (Set.range (hmzToPrev Ω (k + 1))) := by
      rw [hdense]
      exact Set.mem_univ z
    have hzF : z ∈ F ⁻¹' ({0} : Set ℝ) := closure_minimal hsub hclosed hz
    simpa [hF] using hzF
  have hself : inner ℝ (x - y) (x - y) = 0 := hinner (x - y)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
/-- **`L²(0,T;H^{k+1}_0)` 的像落在 `L²(0,T;V*)` 的范数层**（零迹三元组的编码半段）。

`u ∈ L²(0,T;H^{k+1}_0)` 且 `t ↦ u t` 强可测 ⟹ `t ↦ ‖hmzToDual (u t)‖` 属于 `L²(0,T)`。

**绕开 `V*` 的两条 `TopologicalSpace` 实例路径**：对 `continuous_norm` 显式给出
`E := HmZeroVStar Ω (k+2)`，使 `AEStronglyMeasurable.norm` 那条路（实例分叉）不被触发；
强可测性直接由 `Continuous.comp_aestronglyMeasurable` 拼出。

（`MemLpTime 2 T (fun t => hmzToDual Ω k (u t))` 本身在本版 mathlib 里 `whnf` 发散，
故先交付实值范数层；配合 `eLpNorm_norm` 可还原。） -/
theorem memLp_norm_hmzToDual (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) {T : ℝ}
    {u : ℝ → HmZeroHilb Ω (k + 1)} (hu : MemLpTime 2 T u)
    (hmeas : AEStronglyMeasurable u (volume.restrict (Set.Ioo 0 T))) :
    MemLp (fun t => ‖hmzToDual Ω k (u t)‖) 2 (volume.restrict (Set.Ioo 0 T)) := by
  have h1 : AEStronglyMeasurable (fun t => hmzToDual Ω k (u t))
      (volume.restrict (Set.Ioo 0 T)) :=
    (hmzToDual Ω k).continuous.comp_aestronglyMeasurable hmeas
  have h2 : AEStronglyMeasurable (fun t => ‖hmzToDual Ω k (u t)‖)
      (volume.restrict (Set.Ioo 0 T)) :=
    (continuous_norm (E := HmZeroVStar Ω (k + 2))).comp_aestronglyMeasurable h1
  have h3 : eLpNorm (fun t => ‖hmzToDual Ω k (u t)‖) 2 (volume.restrict (Set.Ioo 0 T))
      ≤ eLpNorm (fun t => ‖u t‖) 2 (volume.restrict (Set.Ioo 0 T)) := by
    refine eLpNorm_mono_ae_real h2 ?_
    filter_upwards with t
    refine abs_le.mpr ⟨?_, hmz_norm_toDual_le Ω k (u t)⟩
    have h0 : (0 : ℝ) ≤ ‖(hmzToDual Ω k) (u t)‖ := by positivity
    have h1 : (0 : ℝ) ≤ ‖u t‖ := by positivity
    linarith
  refine lt_of_le_of_lt ?_ hu
  calc eLpNorm (fun t => ‖hmzToDual Ω k (u t)‖) 2 (volume.restrict (Set.Ioo 0 T))
      ≤ eLpNorm (fun t => ‖u t‖) 2 (volume.restrict (Set.Ioo 0 T)) := h3
    _ = eLpNorm u 2 (volume.restrict (Set.Ioo 0 T)) := eLpNorm_norm u hmeas
end otherSpaces

end LeanProject.PDE
