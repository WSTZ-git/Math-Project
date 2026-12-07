import MathNote.PDE.AdditionalTopics.Exercises
import MathNote.PDE.Trace.TraceKernel

/-!
# 习题 5：L^p 商空间上有界线性算子的框架

对应 LaTeX：Chapter-05/section-10.tex 的 enumerate 第 5 项。

习题原文：
> 设 U 有界，边界为 C¹。证明 L^p(U)（1 ≤ p < ∞）中一个「典型」的函数 u
> 在 ∂U 上没有迹。更确切地说，证明不存在有界线性算子 T : L^p(U) → L^p(∂U)，
> 使每当 u ∈ C(Ū) ∩ L^p(U) 时 Tu = u|_{∂U}。

AdditionalTopics/Exercises.lean 中的 exercise5_noTraceOnLp 只是示意性 def。
本文件搭出 (ii)：「L^p 的商空间 Lp ℝ p μ 上给定有界线性算子」的框架：

* LpOp p μ ν：Lp ℝ p μ →L[ℝ] Lp ℝ p ν（商空间之间的连续线性算子）；
* LpOp.onFun：算子在函数 f 的 L^p 类上的作用 T [f]；
* LpOp.norm_onFun_le、LpOp.norm_onFun_le_of_le：**有界性的搬运引理**
  ‖T[f]‖_{L^p(ν)} ≤ ‖T‖ · ‖f‖_{L^p(μ)}（右端用函数层 eLpNorm 表述）；
* LpOp.onFun_congr_ae：T[f] 只依赖 f 的 a.e. 等价类；
* LpOp.IsTraceOn：习题 5 的「Tu = u|_{∂U} 对一切 u ∈ C¹(Ū)」在商空间上的表述。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## L^p 商空间上的有界线性算子 -/

/-- L^p(μ) → L^p(ν) 的连续（即有界）线性算子，定义域与值域都是**商空间** Lᵖ。 -/
abbrev LpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :=
  Lp ℝ p μ →L[ℝ] Lp ℝ p ν

namespace LpOp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ ν : Measure (EuclideanSpace ℝ (Fin n))}

/-- 有界线性算子作用在函数 f 的 L^p 等价类 [f] 上。 -/
noncomputable def onFun (T : LpOp p μ ν) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : MemLp f p μ) : Lp ℝ p ν :=
  T (MemLp.toLp f hf)

/-- **有界性的搬运引理**：‖T[f]‖_{L^p(ν)} ≤ ‖T‖ · ‖f‖_{L^p(μ)}。

右端用函数层的 eLpNorm 表述（‖[f]‖ = (eLpNorm f p μ).toReal，见 Lp.norm_toLp）。 -/
theorem norm_onFun_le (T : LpOp p μ ν) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : MemLp f p μ) :
    ‖T.onFun f hf‖ ≤ ‖T‖ * (eLpNorm f p μ).toReal := by
  calc ‖T.onFun f hf‖ = ‖T (MemLp.toLp f hf)‖ := rfl
    _ ≤ ‖T‖ * ‖MemLp.toLp f hf‖ := T.le_opNorm _
    _ = ‖T‖ * (eLpNorm f p μ).toReal := by rw [Lp.norm_toLp]

/-- 有界性搬运引理（给定常数界 C ≥ ‖T‖）。 -/
theorem norm_onFun_le_of_le (T : LpOp p μ ν) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : MemLp f p μ) {C : ℝ} (hC : ‖T‖ ≤ C) :
    ‖T.onFun f hf‖ ≤ C * (eLpNorm f p μ).toReal :=
  (T.norm_onFun_le f hf).trans
    (mul_le_mul_of_nonneg_right hC ENNReal.toReal_nonneg)

/-- 算子在函数类上的作用只依赖 f 的 a.e. 等价类（商空间上良定义）。 -/
theorem onFun_congr_ae (T : LpOp p μ ν) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g p μ) (h : f =ᵐ[μ] g) :
    T.onFun f hf = T.onFun g hg :=
  congrArg T ((MemLp.toLp_eq_toLp_iff hf hg).mpr h)

/-- 算子把 [f] 送到零类当且仅当 T[f] = 0。 -/
theorem onFun_eq_zero_iff (T : LpOp p μ ν) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : MemLp f p μ) : T.onFun f hf = 0 ↔ T (MemLp.toLp f hf) = 0 := Iff.rfl

/-- **习题 5 的「取经典边值」性质**在商空间上的表述：
对一切 u ∈ C¹(Ū) ∩ L^p(U) ∩ L^p(∂U)，T[u] = [u|_{∂U}]（两边都是 L^p(ν) 中的类）。 -/
def IsTraceOn (U : Set (EuclideanSpace ℝ (Fin n)))
    (T : LpOp p (volume.restrict U) ν) : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (_ : traceMemCkUpTo 1 U u)
    (hU : MemLp u p (volume.restrict U)) (hν : MemLp u p ν),
    T.onFun u hU = MemLp.toLp u hν

end LpOp

end LeanProject.PDE

/-! ## 习题 5 的 ε-族（反证用）

下面的 bump、testFun 是习题 5 反证中 u_ε(x) = φ((x - x₀)/ε) 的实现，
eLpNorm_testFun_lower / eLpNorm_testFun_upper 是拼接所需的两个定量估计
（边界质量按 ε^{n-1} 的下界、内部质量按 ε^n 的上界）。
最后的「与有界线性算子的矛盾」尚未拼接（见文件末尾说明）。 -/

namespace LeanProject.PDE
namespace Exercise5

variable {n : ℕ}

/-- 习题 5 的测试 bump φ：C^∞、tsupport ⊆ ball 0 1、在 closedBall 0 (1/4) 上等于 1、
取值于 [0,1]。 -/
noncomputable def bump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

theorem bump_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) (bump n) := ContDiffBump.contDiff _

theorem bump_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ bump n x :=
  ContDiffBump.nonneg _

theorem bump_le_one (x : EuclideanSpace ℝ (Fin n)) : bump n x ≤ 1 :=
  ContDiffBump.le_one _

theorem bump_one {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) : bump n x = 1 :=
  ContDiffBump.one_of_mem_closedBall _ hx

theorem bump_tsupport_subset :
    tsupport (bump n) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [ContDiffBump.tsupport_eq]
  have hout : (bump n).rOut = (1 : ℝ) / 2 := rfl
  rw [hout]
  exact Metric.closedBall_subset_ball (by norm_num)

/-- 习题 5 反证用的 ε-族 u_ε(x) = φ((x - x₀)/ε)。 -/
noncomputable def testFun (x0 : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  bump n (ε⁻¹ • (x - x0))

theorem testFun_contDiff (x0 : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (testFun (n := n) x0 ε) := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun x : EuclideanSpace ℝ (Fin n) => ε⁻¹ • (x - x0)) := by fun_prop
  exact (bump_contDiff (n := n)).comp h

theorem testFun_nonneg (x0 : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (x) :
    0 ≤ testFun (n := n) x0 ε x := bump_nonneg _

theorem testFun_le_one (x0 : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (x) :
    testFun (n := n) x0 ε x ≤ 1 := bump_le_one _

/-- u_ε 在 x₀ 的 ε/4 闭球上等于 1。 -/
theorem testFun_eq_one {x0 : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall x0 (ε / 4)) :
    testFun (n := n) x0 ε x = 1 := by
  refine bump_one ?_
  rw [Metric.mem_closedBall] at hx ⊢
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
  have h2 : ε⁻¹ * dist x x0 ≤ ε⁻¹ * (ε / 4) :=
    mul_le_mul_of_nonneg_left hx (le_of_lt (inv_pos.mpr hε))
  have h3 : ε⁻¹ * (ε / 4) = 1 / 4 := by field_simp
  rwa [h3] at h2

/-- u_ε 的支撑落在 ball x₀ ε 中。 -/
theorem testFun_support {x0 : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : testFun (n := n) x0 ε x ≠ 0) :
    x ∈ Metric.ball x0 ε := by
  have hz : ε⁻¹ • (x - x0) ∈ tsupport (bump n) :=
    subset_tsupport _ (Function.mem_support.mpr hx)
  have h1 := bump_tsupport_subset (n := n) hz
  rw [Metric.mem_ball, dist_zero_right] at h1
  rw [Metric.mem_ball, dist_eq_norm]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)] at h1
  have h2 : ε * (ε⁻¹ * ‖x - x0‖) < ε * 1 := mul_lt_mul_of_pos_left h1 hε
  have h3 : ε * (ε⁻¹ * ‖x - x0‖) = ‖x - x0‖ := by field_simp
  rw [h3, mul_one] at h2
  exact h2

end Exercise5
end LeanProject.PDE

namespace LeanProject.PDE.Exercise5

variable {n : ℕ}

/-- **边界质量的下界**：u_ε 在 ∂U 上的 L^p 半范数下方被
(σ(∂U ∩ B(x₀, ε/4)))^{1/p} 控制。 -/
theorem eLpNorm_testFun_lower {σ : Measure (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x0 : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) :
    (σ (frontier U ∩ Metric.closedBall x0 (ε / 4))) ^ (1 / p.toReal) ≤
      eLpNorm (testFun (n := n) x0 ε) p σ := by
  have hms : MeasurableSet (frontier U ∩ Metric.closedBall x0 (ε / 4)) :=
    measurableSet_frontier.inter measurableSet_closedBall
  have hind : eLpNorm ((frontier U ∩ Metric.closedBall x0 (ε / 4)).indicator
        (fun _ => (1 : ℝ))) p σ
      = (σ (frontier U ∩ Metric.closedBall x0 (ε / 4))) ^ (1 / p.toReal) := by
    rw [eLpNorm_indicator_const hms.nullMeasurableSet hp0 hptop]
    simp
  rw [← hind]
  refine eLpNorm_mono (f := (frontier U ∩ Metric.closedBall x0 (ε / 4)).indicator
    (fun _ => (1 : ℝ))) ?_ ?_
  · exact (measurable_const.indicator hms).aestronglyMeasurable
  · intro x
    by_cases hx : x ∈ frontier U ∩ Metric.closedBall x0 (ε / 4)
    · rw [Set.indicator_of_mem hx, testFun_eq_one hε hx.2]
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact abs_nonneg _

/-- **内部质量的上界**：u_ε 在 U 上的 L^p 半范数被 vol(B(x₀,ε))^{1/p} 控制。 -/
theorem eLpNorm_testFun_upper {U : Set (EuclideanSpace ℝ (Fin n))}
    {x0 : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hptop : p ≠ ⊤) :
    eLpNorm (testFun (n := n) x0 ε) p (volume.restrict U) ≤
      (volume (Metric.ball x0 ε)) ^ (1 / p.toReal) := by
  have hms : MeasurableSet (Metric.ball x0 ε) := Metric.isOpen_ball.measurableSet
  have hind : eLpNorm ((Metric.ball x0 ε).indicator (fun _ => (1 : ℝ))) p
        (volume.restrict U)
      = (volume.restrict U (Metric.ball x0 ε)) ^ (1 / p.toReal) := by
    rw [eLpNorm_indicator_const hms.nullMeasurableSet hp0 hptop]
    simp
  have hcont : AEStronglyMeasurable (testFun (n := n) x0 ε) (volume.restrict U) :=
    (testFun_contDiff x0 ε).continuous.aestronglyMeasurable
  calc eLpNorm (testFun (n := n) x0 ε) p (volume.restrict U)
      ≤ eLpNorm ((Metric.ball x0 ε).indicator (fun _ => (1 : ℝ))) p
          (volume.restrict U) := by
        refine eLpNorm_mono hcont ?_
        intro x
        by_cases hx : x ∈ Metric.ball x0 ε
        · rw [Set.indicator_of_mem hx, Real.norm_eq_abs,
            abs_of_nonneg (testFun_nonneg x0 ε x)]
          exact testFun_le_one x0 ε x
        · rw [Set.indicator_of_notMem hx, norm_zero]
          have hzero : testFun (n := n) x0 ε x = 0 := by
            by_contra hne
            exact hx (testFun_support hε hne)
          rw [hzero, norm_zero]
    _ = (volume.restrict U (Metric.ball x0 ε)) ^ (1 / p.toReal) := hind
    _ ≤ (volume (Metric.ball x0 ε)) ^ (1 / p.toReal) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        rw [Measure.restrict_apply hms]
        exact measure_mono Set.inter_subset_left

end Exercise5

namespace Exercise5

variable {n : ℕ}

/-! ## 条件版定理：曲面测度下界 ⟹ 不存在有界迹算子

本节补完习题 5 的**条件版**：把习题 5 的 (i)（边界曲面测度按 `ε^{n-1}` 的下界）
作为**显式假设** `hσlow`，证明 `L^p(U) → L^p(∂U, σ)` 上不存在与经典边值相容的
有界线性算子。

`hσlow` 是习题 5 的 (i)（曲面测度下界）：库内只有**上界**
（`traceSurfaceMeasure_compact_le`、`traceSurfaceMeasure_lt_top_of_isCompact`），
下界等价于图形面积公式的 Jacobian 下界，受 `Trace/AreaFormula.lean` 的
`bndAreaFormulaHolds : Prop`（一般 `C¹` 映射的 Hausdorff 面积公式）限制，库内未证，
故只能以显式假设进入定理。

三个辅助声明对应三块工作：

1. `volume_ball_eq`：**体积缩放**，`volume (ball x₀ ε) = ε^n · volume (ball 0 1)`；
2. 主定理证明里的 `huU`、`huσ`：**`u_ε` 的 `MemLp` 实例**；
3. `le_zero_of_le_mul_pow` 与主定理证明的 (1)–(7)：**拼接**，
   把 `A ε^{n-1} ≤ ‖T[u_ε]‖_{L^p(σ)} ≤ C ‖u_ε‖_{L^p(U)} ≤ B ε^n` 合成矛盾。
-/

/-- **球的体积按 `ε ^ n` 缩放**：`volume (ball x₀ ε) = ofReal (ε ^ n) * volume (ball 0 1)`。

由 `Measure.addHaar_ball` 与 `Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n`
（`finrank_euclideanSpace_fin`）得到。 -/
theorem volume_ball_eq [NeZero n] {x0 : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 ≤ ε) :
    volume (Metric.ball x0 ε) =
      ENNReal.ofReal (ε ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [Measure.addHaar_ball volume x0 hε, finrank_euclideanSpace_fin]

/-- **小 `ε` 的算术记账**：若 `c * ε^(n-1) ≤ D * ε^n` 对一切 `ε ∈ (0,1)` 成立且 `D ≥ 0`，
则 `c ≤ 0`。

证明：`ε^n = ε^(n-1) * ε`（`n ≥ 1`），两边除以正数 `ε^(n-1)` 得 `c ≤ D ε`；
取 `ε < min (1/2) (c / (2(D+1)))` 即得 `c ≤ D ε < c`，矛盾。 -/
theorem le_zero_of_le_mul_pow {c D : ℝ} {n : ℕ} (hn : 1 ≤ n) (hD : 0 ≤ D)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → c * ε ^ (n - 1) ≤ D * ε ^ n) : c ≤ 0 := by
  have hdiv : ∀ ε : ℝ, 0 < ε → ε < 1 → c ≤ D * ε := by
    intro ε hε hε1
    have hpow : (0 : ℝ) < ε ^ (n - 1) := pow_pos hε _
    have hεn : ε ^ n = ε ^ (n - 1) * ε := by
      conv_lhs => rw [show n = (n - 1) + 1 from (Nat.succ_pred_eq_of_pos (by omega)).symm]
      rw [pow_succ]
    have h' : c * ε ^ (n - 1) ≤ (D * ε) * ε ^ (n - 1) := by
      calc c * ε ^ (n - 1) ≤ D * ε ^ n := h ε hε hε1
        _ = D * (ε ^ (n - 1) * ε) := by rw [hεn]
        _ = (D * ε) * ε ^ (n - 1) := by ac_rfl
    exact le_of_mul_le_mul_right h' hpow
  by_contra hcon
  push Not at hcon
  set ε : ℝ := min (1 / 2) (c / (2 * (D + 1))) with hεdef
  have hεpos : 0 < ε := lt_min (by norm_num) (div_pos hcon (by positivity))
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hle : c ≤ D * ε := hdiv ε hεpos hε1
  have h1 : ε ≤ c / (2 * (D + 1)) := min_le_right _ _
  have h2 : D * ε ≤ D * (c / (2 * (D + 1))) := mul_le_mul_of_nonneg_left h1 hD
  have h4 : D / (2 * (D + 1)) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h5 : D * (c / (2 * (D + 1))) = c * (D / (2 * (D + 1))) := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm D c]
  have h6 : c * (D / (2 * (D + 1))) < c * (1 / 2) := mul_lt_mul_of_pos_left h4 hcon
  have h3 : D * (c / (2 * (D + 1))) < c := by
    rw [h5] at *
    nlinarith
  linarith

/-- **有界非空开集的边界非空**：`U` 有界、非空（开性未用到）时 `∂U ≠ ∅`。

用 `nonempty_frontier_iff`（`ℝⁿ` 预连通）：只需 `U ≠ univ`；若 `U = univ`，
由 `Metric.isBounded_iff` 得 `U` 的直径有界，而 `x₀ + (C+1) • eᵢ` 与 `x₀` 距离为 `C+1`，
矛盾。 -/
theorem frontier_nonempty [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) :
    (frontier U).Nonempty := by
  rw [nonempty_frontier_iff]
  refine ⟨hUne, ?_⟩
  intro hUuniv
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hUb
  obtain ⟨x0, hx0⟩ := hUne
  have hC0 : (0 : ℝ) ≤ C := by
    have h := hC hx0 hx0
    simpa using h
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hnpos
  set y : EuclideanSpace ℝ (Fin n) := x0 + (C + 1) • EuclideanSpace.single i (1 : ℝ) with hy_def
  have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have hsub : x0 - (x0 + (C + 1) • EuclideanSpace.single i (1 : ℝ))
      = -((C + 1) • EuclideanSpace.single i (1 : ℝ)) := by abel
  have hdist : dist x0 y = C + 1 := by
    rw [hy_def, dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith), hnorm, mul_one]
  have hyU : y ∈ U := by rw [hUuniv]; exact Set.mem_univ _
  have h := hC hx0 hyU
  rw [hdist] at h
  linarith

/-- **习题 5（条件版）**：曲面测度下界 `hσlow`（习题 5 的 (i)）成立时，
不存在 `L^p(U) → L^p(∂U, σ)` 的有界线性算子 `T`，使 `T[u] = [u|_{∂U}]`
对一切 `u ∈ C¹(Ū)`。

LaTeX: `Chapter-05/section-10.tex` 第 36–40 行（`enumerate` 第 5 项）。

笔记原文：「设 $U$ 有界，边界为 $C^{1}$。证明 $L^{p}(U)$（$1\leqslant p<\infty$）中
一个"典型"的函数 $u$ 在 $\partial U$ 上没有迹。更确切地说，证明不存在有界线性算子
$T:L^{p}(U)\to L^{p}(\partial U)$，使每当 $u\in C(\overline{U})\cap L^{p}(U)$ 时
$Tu=u|_{\partial U}$。」

假设对应：
  - 笔记「`U` 有界」            ↔ `hUb : Bornology.IsBounded U`
  - 笔记「`U` 开」              ↔ `hUo : IsOpen U`
  - 笔记「边界为 `C¹`」          ↔ `hC1 : IsC1Boundary U`
  - 笔记「`U` 是区域（非空）」    ↔ `hUne : U.Nonempty`（见下，排除 `U = ∅` 退化情形）
  - 笔记「`1 ≤ p < ∞`」          ↔ `[Fact (1 ≤ p)]`、`hptop : p ≠ ⊤`
  - 笔记习题 5 的 (i)（曲面测度下界） ↔ `hσlow`
结论对应：
  - 笔记「不存在有界线性算子 `T` …」 ↔
    `¬ ∃ T : LpOp p (volume.restrict U) (traceSurfaceMeasure U), T.IsTraceOn U ∧ ∃ C, 0 ≤ C ∧ …`
量词顺序：笔记「不存在 `T`」↔ Lean 的 `¬ ∃ T`（不交换）。

`hσlow` 是习题 5 的 **(i)（曲面测度下界）**：库内只有**上界**
（`traceSurfaceMeasure_compact_le`、`traceSurfaceMeasure_lt_top_of_isCompact`），
下界等价于图形面积公式的 Jacobian 下界，受 `Trace/AreaFormula.lean` 的
`bndAreaFormulaHolds : Prop`（面积公式）限制，库内未证，故作为显式假设进入。

关于 `∃ C, 0 ≤ C ∧ ∀ u, ‖T.onFun u‖ ≤ C * ‖u‖`：`LpOp` 本身就是连续线性映射，
取 `C = ‖T‖` 即得此界（`LpOp.norm_onFun_le`），故这个合取恒真、不构成额外假设；
保留它是为了与「有界线性算子」的字面表述对齐。

关于 `hUne`：`U = ∅` 时 `∂U = ∅`、`hσlow` 空真，而 `T = 0` 满足全部要求，结论为假；
故「`U` 非空」是必需的。非空有界开集（甚至非空有界集）的边界必非空
（`frontier_nonempty`），因此这只是排除退化情形，不削弱结论。

关于 `IsTraceOn`：它要求相容性对 `C¹(Ū) ∩ L^p(U) ∩ L^p(∂U)` 成立，
而 `C¹(Ū) ⊆ C(Ū)`，故这一要求比笔记的 `C(Ū)` 更弱（满足它的算子更少），
于是此处得到的「不存在」**强于**笔记的结论。

证明（对应三块工作）：
  - (0) 测试函数 `u_ε = testFun x₀ (4ε)`：`C¹(Ū)`、两个 `MemLp`（`|u_ε| ≤ 1` + 有限测度）；
  - (1)(2) 边界质量下界：`hσlow` 于半径 `ε` + `eLpNorm_testFun_lower`；
  - (3)(4) 算子有界性 + `IsTraceOn` + `eLpNorm_testFun_upper`；
  - (5)–(7) 取 `p` 次幂化到实数不等式 `c ε^{n-1} ≤ D ε^n`，再用 `le_zero_of_le_mul_pow`。 -/
theorem exercise5_noTraceOnLp_cond [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsC1Boundary U)
    (hUne : U.Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (hσlow : ∃ c : ℝ, 0 < c ∧ ∀ x₀ ∈ frontier U, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ENNReal.ofReal (c * ε ^ (n - 1)) ≤
        traceSurfaceMeasure U (Metric.ball x₀ ε ∩ frontier U)) :
    ¬ ∃ (T : LpOp p (volume.restrict U) (traceSurfaceMeasure U)),
        T.IsTraceOn U ∧ ∃ C : ℝ, 0 ≤ C ∧
          ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemLp u p (volume.restrict U)),
            ‖T.onFun u hu‖ ≤ C * (eLpNorm u p (volume.restrict U)).toReal := by
  rintro ⟨T, hT, C, hC0, hC⟩
  obtain ⟨c, hc, hσ⟩ := hσlow
  -- `p` 的正性与有限性
  have hp1 : (0 : ℝ≥0∞) < p := zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hp0 : p ≠ 0 := hp1.ne'
  have hpR : (0 : ℝ) < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hpr : (0 : ℝ) ≤ 1 / p.toReal := div_nonneg zero_le_one hpR.le
  -- 两个测度的有限性（`hσfin` 由 `U` 有界 + 紧集上曲面测度有限得到）
  have hσfin : IsFiniteMeasure (traceSurfaceMeasure U) :=
    ⟨by simpa using
      traceSurfaceMeasure_univ_lt_top hUb (isC1Boundary_to_traceIsC1Boundary hUo hC1)⟩
  have hUfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  -- 取一个边界点
  obtain ⟨x0, hx0⟩ := frontier_nonempty hUb hUne
  -- 主估计：对一切小 `ε > 0`，`c * ε^{n-1} ≤ D * ε^n`
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      c * ε ^ (n - 1) ≤ (C ^ p.toReal * 4 ^ n *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) * ε ^ n := by
    intro ε hε hε1
    -- (0) 测试函数 `u_ε = testFun x₀ (4ε)`：`C¹(Ū)`、两个 `MemLp`
    have hu_ck : traceMemCkUpTo 1 U (testFun (n := n) x0 (4 * ε)) :=
      traceMemCkUpTo_of_contDiff (k := 1) ((testFun_contDiff x0 (4 * ε)).of_le (by simp))
    have huU : MemLp (testFun (n := n) x0 (4 * ε)) p (volume.restrict U) := by
      refine MemLp.of_bound ?_ 1 ?_
      · exact (testFun_contDiff x0 (4 * ε)).continuous.aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (testFun_nonneg x0 (4 * ε) x)]
        exact testFun_le_one x0 (4 * ε) x
    have huσ : MemLp (testFun (n := n) x0 (4 * ε)) p (traceSurfaceMeasure U) := by
      refine MemLp.of_bound ?_ 1 ?_
      · exact (testFun_contDiff x0 (4 * ε)).continuous.aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (testFun_nonneg x0 (4 * ε) x)]
        exact testFun_le_one x0 (4 * ε) x
    -- (1) 边界质量的下界（`hσlow` 于半径 `ε` + `ball ⊆ closedBall`）
    have hlow : ENNReal.ofReal (c * ε ^ (n - 1)) ≤
        traceSurfaceMeasure U (frontier U ∩ Metric.closedBall x0 ε) := by
      have h1 : ENNReal.ofReal (c * ε ^ (n - 1)) ≤
          traceSurfaceMeasure U (Metric.closedBall x0 ε ∩ frontier U) :=
        (hσ x0 hx0 ε hε hε1).trans (measure_mono (by
          rintro x ⟨hxb, hxf⟩
          exact ⟨Metric.ball_subset_closedBall hxb, hxf⟩))
      rwa [Set.inter_comm] at h1
    -- (2) `eLpNorm` 的下界（ε-族引理，测试尺度取 `4ε` 使闭球半径回到 `ε`）
    have hlow2 : (traceSurfaceMeasure U (frontier U ∩ Metric.closedBall x0 ε)) ^ (1 / p.toReal)
        ≤ eLpNorm (testFun (n := n) x0 (4 * ε)) p (traceSurfaceMeasure U) := by
      have h := eLpNorm_testFun_lower (n := n) (σ := traceSurfaceMeasure U) (U := U)
        (x0 := x0) (ε := 4 * ε) (p := p) (by positivity) hp0 hptop
      rwa [show (4 * ε) / 4 = ε by ring] at h
    -- (3) 算子有界性 + 迹相容性
    have hop : eLpNorm (testFun (n := n) x0 (4 * ε)) p (traceSurfaceMeasure U) ≤
        ENNReal.ofReal C * eLpNorm (testFun (n := n) x0 (4 * ε)) p (volume.restrict U) := by
      rw [← ENNReal.toReal_le_toReal huσ.eLpNorm_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top huU.eLpNorm_ne_top)]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]
      calc (eLpNorm (testFun (n := n) x0 (4 * ε)) p (traceSurfaceMeasure U)).toReal
          = ‖MemLp.toLp (testFun (n := n) x0 (4 * ε)) huσ‖ := (Lp.norm_toLp _ huσ).symm
        _ = ‖T.onFun (testFun (n := n) x0 (4 * ε)) huU‖ := by
            rw [hT (testFun (n := n) x0 (4 * ε)) hu_ck huU huσ]
        _ ≤ C * (eLpNorm (testFun (n := n) x0 (4 * ε)) p (volume.restrict U)).toReal :=
            hC _ huU
    -- (4) 内部质量的上界
    have hup : eLpNorm (testFun (n := n) x0 (4 * ε)) p (volume.restrict U) ≤
        (volume (Metric.ball x0 (4 * ε))) ^ (1 / p.toReal) :=
      eLpNorm_testFun_upper (n := n) (U := U) (x0 := x0) (ε := 4 * ε) (p := p)
        (by positivity) hp0 hptop
    -- (5) 拼成 `A^{1/p} ≤ ofReal C * volume^{1/p}`
    have hchain : ENNReal.ofReal (c * ε ^ (n - 1)) ^ (1 / p.toReal) ≤
        ENNReal.ofReal C * (volume (Metric.ball x0 (4 * ε))) ^ (1 / p.toReal) :=
      (ENNReal.rpow_le_rpow hlow hpr).trans
        (hlow2.trans (hop.trans (mul_le_mul_of_nonneg_left hup
          (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal C))))
    -- (6) 取 `p` 次幂
    have hpow : ENNReal.ofReal (c * ε ^ (n - 1)) ≤
        (ENNReal.ofReal C * (volume (Metric.ball x0 (4 * ε))) ^ (1 / p.toReal)) ^ p.toReal := by
      calc ENNReal.ofReal (c * ε ^ (n - 1))
          = (ENNReal.ofReal (c * ε ^ (n - 1)) ^ (1 / p.toReal)) ^ p.toReal := by
              rw [← ENNReal.rpow_mul, show (1 / p.toReal) * p.toReal = 1 by field_simp,
                ENNReal.rpow_one]
        _ ≤ _ := ENNReal.rpow_le_rpow hchain hpR.le
    -- (7) 化简右端
    have hV : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ := by
      refine ne_top_of_le_ne_top
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top.ne
        (measure_mono Metric.ball_subset_closedBall)
    have hsimp : (ENNReal.ofReal C * (volume (Metric.ball x0 (4 * ε))) ^ (1 / p.toReal)) ^ p.toReal
        = ENNReal.ofReal (C ^ p.toReal * (4 * ε) ^ n) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpR.le, ← ENNReal.rpow_mul,
        show (1 / p.toReal) * p.toReal = 1 by field_simp, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hC0 hpR.le,
        volume_ball_eq (show (0 : ℝ) ≤ 4 * ε by positivity),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have heq : ENNReal.ofReal (C ^ p.toReal * (4 * ε) ^ n) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        = ENNReal.ofReal (C ^ p.toReal * (4 * ε) ^ n *
            (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hV]
      rw [← ENNReal.ofReal_mul (by positivity)]
    rw [hsimp, heq] at hpow
    have hreal : c * ε ^ (n - 1) ≤ C ^ p.toReal * (4 * ε) ^ n *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpow
    rw [mul_pow] at hreal
    calc c * ε ^ (n - 1)
        ≤ C ^ p.toReal * (4 ^ n * ε ^ n) *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := hreal
      _ = (C ^ p.toReal * 4 ^ n *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) * ε ^ n := by ac_rfl
  -- 取小 `ε` 得 `c ≤ 0`，与 `0 < c` 矛盾
  have hD : (0 : ℝ) ≤ C ^ p.toReal * 4 ^ n *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hC0 _) (by positivity)) ENNReal.toReal_nonneg
  have hc0 : c ≤ 0 := le_zero_of_le_mul_pow (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) hD key
  linarith

end Exercise5
