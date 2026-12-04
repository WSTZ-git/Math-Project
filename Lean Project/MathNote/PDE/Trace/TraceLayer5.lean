import MathNote.PDE.Trace.TraceLayer4

/-!
# `traceOperatorCore_kernel` 的 `⇐` 方向：反向几何包含（第 1 项）

`TraceLayer4.trace_layer_graphChart_le_trace` 给出的是**图像上方板层**
`Φ '' (T × (0,δ))` 上的 `L^p` 估计，而截断误差需要的是**整个边界层**
`U ∩ ball x (r/4) ∩ {d < δ}` 上的估计。本文件证明所需的**反向几何包含**：

`U ∩ ball x (r/4) ∩ {d < δ} ⊆ Φ '' (T × (0, (1+L)δ))`，

其中 `L` 是 `f` 在 `closedBall 0 (‖e x‖ + r)` 上的 Lipschitz 常数、
`T = γ ⁻¹' ({yᵢ = f y} ∩ ball (e x) (r/2))`、`Φ = traceGraphChartParam i e F`、
`F t = f (bndPoint i 0 t)`、`γ = traceGraphParam i f`。

## 证明的核心：定量比较 `|yᵢ - f y| ≤ (1+L) d z`

记 `y = e z`。取边界点 `w ∈ ∂U` 使 `dist z w < δ`
（`Metric.infDist_lt_iff` 给 `Uᶜ` 中的点，`trace_exists_frontier_le_dist` 换成 `∂U` 中的点，
距离不增）。由拉平坐标卡的假设 `(e w)ᵢ = f (e w)`，

`yᵢ - f y = (yᵢ - (e w)ᵢ) + (f (e w) - f y)`，

第一项 `≤ ‖y - e w‖ = dist z w`（坐标差不超过范数，`PiLp.norm_apply_le`），
第二项 `≤ L ‖e w - y‖ = L dist z w`（`f` 在闭球上 `L`-Lipschitz，而 `e w` 与 `y` 都在
该闭球内）。故 `|yᵢ - f y| ≤ (1+L) dist z w < (1+L) δ`。

于是取参数 `t = π y`（去掉第 `i` 个坐标）、`s = yᵢ - f y`，则
`Φ (t, s) = e.symm (bndPoint i (f y + s) t) = e.symm y = z`，
且 `s ∈ (0, (1+L)δ)`；还须验证 `t ∈ T`：`γ t` 与 `y` 只差第 `i` 个坐标，
故 `f (γ t) = f y = (γ t)ᵢ`（图像条件），且
`dist (γ t) (e x) ≤ |f y - yᵢ| + dist y (e x) < r/4 + r/4 = r/2`（球条件）。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal NNReal Pointwise

namespace LeanProject.PDE

variable {m : ℕ}

/-! ## 一、`bndPoint` 与投影的互逆 -/

/-- 去掉第 `i` 个坐标后再按第 `i` 个坐标 `yᵢ` 插回，得到 `y` 本身。 -/
theorem bndPoint_reconstruct (i : Fin (m + 1)) (y : traceRn (m + 1)) :
    bndPoint (n := m) i (y i) (traceProjCoord (m := m) i y).ofLp = y := by
  rw [show (traceProjCoord (m := m) i y).ofLp = i.removeNth y.ofLp from rfl]
  exact bndPoint_self_removeNth i y

/-- `bndPoint i 0 t` 与 `y` 只差一个沿 `eᵢ` 方向的平移（`t = π y` 时）。 -/
theorem bndPoint_zero_projCoord (i : Fin (m + 1)) (y : traceRn (m + 1)) :
    bndPoint (n := m) i 0 (traceProjCoord (m := m) i y).ofLp
      = y + (-(y i)) • bndAxisDir i := by
  rw [show (traceProjCoord (m := m) i y).ofLp = i.removeNth y.ofLp from rfl]
  exact bndPoint_zero_eq_add i y

/-! ## 二、反向几何包含 -/

set_option maxHeartbeats 2000000 in
/-- **反向几何包含（第 1 项的结论）**：边界层 `U ∩ ball x (r/4) ∩ {d < δ}` 整个落在
图像上方的板层 `Φ '' (T × (0, (1+L)δ))` 内。

假设：`U` 开、`Uᶜ` 非空（`d` 的定义域非空）、`f` 沿 `eᵢ` 方向不变
（`hfinv`）、坐标卡把 `U ∩ ball x r` 拉平成造形 `{f < yᵢ}`、把 `∂U ∩ ball x r` 拉平成
图像 `{yᵢ = f y}`、`f` 在 `closedBall 0 (‖e x‖ + r)` 上 `L`-Lipschitz、`δ > 0`，
再取两个半径参数 `ρ`（内部球半径）与 `τ`（边界片半径）满足
`ρ + δ ≤ r`、`ρ + (1+L)δ ≤ τ ≤ r`。

结论中的 `δ` 在右端被放宽成 `(1+L)δ`：这是 `trace_layer_graphChart_le_trace` 所需的形态
（板层厚度与 `s` 的取值范围一致）。 -/
theorem traceGraphChartParam_image_subset_rev
    {U : Set (traceRn (m + 1))} {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {r : ℝ} {f : traceRn (m + 1) → ℝ}
    {x : traceRn (m + 1)} (hU : IsOpen U) (hUc : Uᶜ.Nonempty)
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • bndAxisDir i) = f y)
    (hUimage : e '' (U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | f y < y i} ∩ Metric.ball (e x) r)
    (hFimage : e '' (frontier U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r)
    {L : ℝ≥0} (hL : LipschitzOnWith L f (Metric.closedBall (0 : traceRn (m + 1)) (‖e x‖ + r)))
    {δ ρ τ : ℝ} (hδ0 : 0 < δ) (hρr : ρ + δ ≤ r)
    (hρτ : ρ + (1 + (L : ℝ)) * δ ≤ τ) :
    U ∩ Metric.ball x ρ ∩ {z : traceRn (m + 1) | traceBndDist U z < δ}
      ⊆ traceGraphChartParam i e (fun t => f (bndPoint (n := m) i 0 t.ofLp)) ''
          (((traceGraphParam (m := m) i f) ⁻¹'
              ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) τ))
            ×ˢ Set.Ioo 0 ((1 + (L : ℝ)) * δ)) := by
  rintro z ⟨⟨hzU, hzball⟩, hzd⟩
  -- 记号
  set y : traceRn (m + 1) := e z with hydef
  set t : traceRn m := traceProjCoord (m := m) i y with htdef
  set F : traceRn m → ℝ := fun t => f (bndPoint (n := m) i 0 t.ofLp) with hFdef
  -- `z` 在半径 `r` 的球内
  have hzballr : z ∈ Metric.ball x r := Metric.ball_subset_ball (by linarith) hzball
  -- (1) `y = e z` 落在造形区，故 `f y < yᵢ`
  have hyball : y ∈ Metric.ball (e x) r := by
    rw [Metric.mem_ball]
    have h1 : dist y (e x) = dist z x := by
      rw [hydef]
      exact e.toIsometryEquiv.dist_eq z x
    have h2 : dist z x < ρ := hzball
    rw [h1]
    linarith
  have hyshape : f y < y i := by
    have hmem : y ∈ e '' (U ∩ Metric.ball x r) := ⟨z, ⟨hzU, hzballr⟩, hydef.symm⟩
    rw [hUimage] at hmem
    exact hmem.1
  -- (2) 边界点 `w`
  obtain ⟨w₀, hw₀c, hw₀d⟩ := (Metric.infDist_lt_iff hUc).mp hzd
  obtain ⟨w, hwf, hwd⟩ := trace_exists_frontier_le_dist hU hzU hw₀c
  have hzw : dist z w < δ := lt_of_le_of_lt hwd hw₀d
  have hwball : w ∈ Metric.ball x r := by
    rw [Metric.mem_ball]
    have h1 : dist w x ≤ dist w z + dist z x := dist_triangle _ _ _
    have h3 : dist w z < δ := by rw [dist_comm]; exact hzw
    have h2 : dist z x < ρ := hzball
    linarith
  have hwe : e w ∈ ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r) := by
    have hmem : e w ∈ e '' (frontier U ∩ Metric.ball x r) :=
      ⟨w, ⟨hwf, hwball⟩, rfl⟩
    rwa [hFimage] at hmem
  have hwshape : (e w) i = f (e w) := hwe.1
  have hewball : e w ∈ Metric.ball (e x) r := hwe.2
  -- (3) `e w` 与 `y` 都在 `f` 的 Lipschitz 闭球内
  have hmemL1 : e w ∈ Metric.closedBall (0 : traceRn (m + 1)) (‖e x‖ + r) := by
    rw [Metric.mem_closedBall]
    have h1 : dist (e w) 0 ≤ dist (e w) (e x) + dist (e x) 0 := dist_triangle _ _ _
    have h2 : dist (e w) (e x) < r := hewball
    have h3 : dist (e x) 0 = ‖e x‖ := dist_zero_right _
    rw [h3] at h1
    linarith
  have hmemL2 : y ∈ Metric.closedBall (0 : traceRn (m + 1)) (‖e x‖ + r) := by
    rw [Metric.mem_closedBall]
    have h1 : dist y 0 ≤ dist y (e x) + dist (e x) 0 := dist_triangle _ _ _
    have h2 : dist y (e x) < r := hyball
    have h3 : dist (e x) 0 = ‖e x‖ := dist_zero_right _
    rw [h3] at h1
    linarith
  -- (4) 两项估计
  have hcoord : |y i - (e w) i| ≤ dist (e w) y := by
    have h1 : y i - (e w) i = (y - e w) i := by simp
    rw [h1, ← Real.norm_eq_abs]
    calc ‖(y - e w) i‖ ≤ ‖y - e w‖ := PiLp.norm_apply_le (y - e w) i
      _ = dist (e w) y := by rw [dist_eq_norm, norm_sub_rev]
  have hLip : |f (e w) - f y| ≤ (L : ℝ) * dist (e w) y := by
    have h := hL.dist_le_mul (e w) hmemL1 y hmemL2
    rwa [Real.dist_eq] at h
  have hmain : |y i - f y| ≤ (1 + (L : ℝ)) * dist z w := by
    have hrew : y i - f y = (y i - (e w) i) + (f (e w) - f y) := by
      rw [hwshape]; ring
    have hd : dist (e w) y = dist z w := by
      rw [hydef]
      exact (e.toIsometryEquiv.dist_eq w z).trans (dist_comm w z)
    calc |y i - f y| = |(y i - (e w) i) + (f (e w) - f y)| := by rw [hrew]
      _ ≤ |y i - (e w) i| + |f (e w) - f y| := abs_add_le _ _
      _ ≤ dist (e w) y + (L : ℝ) * dist (e w) y := add_le_add hcoord hLip
      _ = (1 + (L : ℝ)) * dist (e w) y := by ring
      _ = (1 + (L : ℝ)) * dist z w := by rw [hd]
  -- (5) `s = yᵢ - f y` 的取值范围
  have hspos : 0 < y i - f y := by linarith [hyshape]
  have hsupper : y i - f y < (1 + (L : ℝ)) * δ := by
    have h1 : (1 + (L : ℝ)) * dist z w < (1 + (L : ℝ)) * δ :=
      mul_lt_mul_of_pos_left hzw (by positivity)
    have h2 := (abs_le.mp hmain).2
    linarith
  -- (6) `F t = f y`
  have hFt : F t = f y := by
    have h1 : bndPoint (n := m) i 0 t.ofLp = y + (-(y i)) • bndAxisDir i := by
      rw [htdef]
      exact bndPoint_zero_projCoord i y
    simp only [hFdef]
    rw [h1]
    exact hfinv y (-(y i))
  set s : ℝ := y i - F t with hsdef
  have hs_eq : s = y i - f y := by rw [hsdef, hFt]
  have hs0 : 0 < s := by rw [hs_eq]; exact hspos
  have hsδ : s < (1 + (L : ℝ)) * δ := by rw [hs_eq]; exact hsupper
  -- (7) 基点重构
  have hbase : bndPoint (n := m) i (y i) t.ofLp = y := by
    rw [htdef]
    exact bndPoint_reconstruct i y
  -- (8) `t ∈ T`
  have hgam_eq : traceGraphParam (m := m) i f t = y + (F t - y i) • bndAxisDir i := by
    have h1 : bndPoint (n := m) i (f (bndPoint (n := m) i 0 t.ofLp)) t.ofLp
        = bndPoint (n := m) i (y i) t.ofLp
            + (f (bndPoint (n := m) i 0 t.ofLp) - y i) • bndAxisDir i :=
      bndPoint_eq_add (n := m) i (y i) (f (bndPoint (n := m) i 0 t.ofLp)) t.ofLp
    simp only [traceGraphParam_apply, hFdef]
    rw [h1, hbase]
  have htT : traceGraphParam (m := m) i f t ∈
      ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) τ) := by
    refine ⟨?_, ?_⟩
    · -- 图像条件：`(γ t)ᵢ = f (γ t)`
      simp only [Set.mem_ofPred_eq]
      have h1 : (y + (F t - y i) • bndAxisDir i) i = y i + (F t - y i) := by
        simp [bndAxisDir]
      have h2 : f (y + (F t - y i) • bndAxisDir i) = f y := hfinv y (F t - y i)
      rw [hgam_eq, h1, h2, hFt]
      ring
    · -- 球条件：`dist (γ t) (e x) < r/2`
      simp only [Metric.mem_ball]
      rw [hgam_eq]
      have hdist : dist (y + (F t - y i) • bndAxisDir i) y = |F t - y i| := by
        rw [dist_eq_norm]
        have hsub : y + (F t - y i) • bndAxisDir i - y = (F t - y i) • bndAxisDir i := by
          abel
        rw [hsub, norm_smul, Real.norm_eq_abs]
        have hnorm : ‖bndAxisDir (n := m) i‖ = 1 := by simp [bndAxisDir]
        rw [hnorm, mul_one]
      have hFs : F t - y i = -(y i - F t) := by ring
      have h1 : |F t - y i| < (1 + (L : ℝ)) * δ := by
        rw [hFs, abs_neg, ← hsdef, abs_of_pos hs0]
        exact hsδ
      have h2 : dist y (e x) < ρ := by
        rw [Metric.mem_ball] at hzball
        have h3 : dist y (e x) = dist z x := by
          rw [hydef]
          exact e.toIsometryEquiv.dist_eq z x
        rw [h3]
        exact hzball
      calc dist (y + (F t - y i) • bndAxisDir i) (e x)
          ≤ dist (y + (F t - y i) • bndAxisDir i) y + dist y (e x) := dist_triangle _ _ _
        _ = |F t - y i| + dist y (e x) := by rw [hdist]
        _ < τ := by linarith
  -- (9) `Φ (t, s) = z`
  refine ⟨(t, s), ⟨htT, ⟨hs0, hsδ⟩⟩, ?_⟩
  rw [traceGraphChartParam_apply]
  have harg : F t + s = y i := by rw [hsdef]; ring
  rw [harg, hbase, hydef, LinearIsometryEquiv.symm_apply_apply]

/-! ## 三、第 2 项：光滑性验证 -/

/-- 图形坐标卡的法向单位向量 `e.symm eᵢ`：剪切参数 `s` 增加时点的运动方向。 -/
noncomputable def traceGraphNormalDir (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) : traceRn (m + 1) :=
  e.symm (bndAxisDir i)

theorem traceGraphNormalDir_norm (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) : ‖traceGraphNormalDir i e‖ = 1 := by
  rw [traceGraphNormalDir, LinearIsometryEquiv.norm_map]
  simp [bndAxisDir]

/-- **剪切坐标卡参数化沿法向是仿射的**：`Φ (t, s) = Φ (t, 0) + s • e.symm eᵢ`。 -/
theorem traceGraphChartParam_affine (i : Fin (m + 1))
    (e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)) (F : traceRn m → ℝ)
    (t : traceRn m) (s : ℝ) :
    traceGraphChartParam i e F (t, s)
      = traceGraphChartParam i e F (t, 0) + s • traceGraphNormalDir i e := by
  have h1 : bndPoint (n := m) i (F t + s) t.ofLp
      = bndPoint (n := m) i (F t + 0) t.ofLp + s • bndAxisDir i := by
    rw [bndPoint_eq_add (n := m) i (F t) (F t + s) t.ofLp, add_zero]
    congr 2
    ring
  rw [traceGraphChartParam_apply, traceGraphChartParam_apply, h1, map_add, map_smul,
    traceGraphNormalDir]

/-- **导数公式（第 2 项的核心）**：`C¹` 函数 `g` 沿剪切法向的导数等于
`g` 在 `Φ(t,s)` 处沿单位向量 `e.symm eᵢ` 的方向导数。 -/
theorem trace_deriv_graphChartParam {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {F : traceRn m → ℝ}
    {g : traceRn (m + 1) → ℝ} (hg : ContDiff ℝ 1 g) (t : traceRn m) (s : ℝ) :
    deriv (fun s => g (traceGraphChartParam i e F (t, s))) s
      = (fderiv ℝ g (traceGraphChartParam i e F (t, s))) (traceGraphNormalDir i e) := by
  have hfun : (fun s => g (traceGraphChartParam i e F (t, s)))
      = fun s => g (traceGraphChartParam i e F (t, 0) + s • traceGraphNormalDir i e) := by
    funext u
    rw [traceGraphChartParam_affine]
  rw [hfun, trace_deriv_affine_comp hg (traceGraphChartParam i e F (t, 0))
    (traceGraphNormalDir i e) s]
  rw [show traceGraphChartParam i e F (t, s)
      = traceGraphChartParam i e F (t, 0) + s • traceGraphNormalDir i e
    from traceGraphChartParam_affine i e F t s]

set_option maxHeartbeats 1000000 in
/-- **第 2 项：光滑性验证**（`trace_layer_graphChart_le_trace` 的三条假设）。

设 `g` 是 `C¹` 函数、`δ > 0`。则对**一切** `t`（故 `a.e.` 亦然）：

* `s ↦ g (Φ(t,s))` 在 `[0,δ]` 上绝对连续（由 `C¹` ⟹ 区间绝对连续）；
* 其导数在 `(0,δ)` 上 `a.e.` 等于 `W (Φ(t,s))`，`W z = fderiv g z (e.symm eᵢ)`；
* `|deriv| ^ p.toReal` 在 `(0,δ)` 上可积（导数连续、区间有界）。 -/
theorem trace_layer_graphChart_hyp {p : ℝ≥0∞} {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {F : traceRn m → ℝ}
    {g : traceRn (m + 1) → ℝ} (hg : ContDiff ℝ 1 g) {T : Set (traceRn m)} {δ : ℝ} :
    (∀ᵐ t ∂(volume.restrict T),
      AbsolutelyContinuousOnInterval (fun s => g (traceGraphChartParam i e F (t, s))) 0 δ) ∧
    (∀ᵐ t ∂(volume.restrict T),
      (fun s => deriv (fun s => g (traceGraphChartParam i e F (t, s))) s)
        =ᵐ[volume.restrict (Set.Ioo 0 δ)]
        (fun s => (fun z => (fderiv ℝ g z) (traceGraphNormalDir i e))
          (traceGraphChartParam i e F (t, s)))) ∧
    (∀ᵐ t ∂(volume.restrict T), IntegrableOn
      (fun s => |deriv (fun s => g (traceGraphChartParam i e F (t, s))) s| ^ p.toReal)
      (Set.Ioo 0 δ) volume) := by
  refine ⟨Eventually.of_forall fun t => ?_, Eventually.of_forall fun t => ?_,
    Eventually.of_forall fun t => ?_⟩
  · have hCd : ContDiff ℝ 1 (fun s : ℝ =>
        traceGraphChartParam i e F (t, 0) + s • traceGraphNormalDir i e) := by fun_prop
    have hfun : (fun s => g (traceGraphChartParam i e F (t, s)))
        = fun s => g (traceGraphChartParam i e F (t, 0) + s • traceGraphNormalDir i e) := by
      funext u
      rw [traceGraphChartParam_affine]
    rw [hfun]
    exact trace_absolutelyContinuousOnInterval_of_contDiff (hg.comp hCd) 0 δ
  · exact Eventually.of_forall fun s => trace_deriv_graphChartParam hg t s
  · have hcont : Continuous fun s : ℝ =>
        (fderiv ℝ g (traceGraphChartParam i e F (t, s))) (traceGraphNormalDir i e) := by
      have h1 : Continuous fun s : ℝ => traceGraphChartParam i e F (t, s) := by
        have hfun : (fun s : ℝ => traceGraphChartParam i e F (t, s))
            = fun s => traceGraphChartParam i e F (t, 0) + s • traceGraphNormalDir i e := by
          funext u
          rw [traceGraphChartParam_affine]
        rw [hfun]
        fun_prop
      exact (hg.continuous_fderiv (by simp)).comp h1 |>.clm_apply continuous_const
    have hfun : (fun s => |deriv (fun s => g (traceGraphChartParam i e F (t, s))) s| ^ p.toReal)
        = fun s => |(fderiv ℝ g (traceGraphChartParam i e F (t, s)))
            (traceGraphNormalDir i e)| ^ p.toReal := by
      funext s
      rw [trace_deriv_graphChartParam hg t s]
    rw [hfun]
    exact ((Real.continuous_rpow_const (q := p.toReal)).comp hcont.abs).continuousOn
      |>.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self

/-! ## 四、坐标卡的缩小与图板层落在 `U` 内 -/

/-- 坐标卡把 `∂U` 拉平成图像：半径缩小后仍成立。 -/
theorem traceChart_image_frontier_restrict {U : Set (traceRn (m + 1))} {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {r r' : ℝ} (hr' : r' ≤ r)
    {f : traceRn (m + 1) → ℝ} {x : traceRn (m + 1)}
    (hb : e '' (frontier U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r) :
    e '' (frontier U ∩ Metric.ball x r')
      = {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r' := by
  have hint : frontier U ∩ Metric.ball x r'
      = (frontier U ∩ Metric.ball x r) ∩ Metric.ball x r' := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, Metric.ball_subset_ball hr' h.2⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  rw [hint, Set.image_inter e.injective, hb, e.image_ball, Set.inter_assoc,
    Set.inter_eq_right.mpr (Metric.ball_subset_ball hr')]

/-- 坐标卡把 `U` 拉平成造形：半径缩小后仍成立。 -/
theorem traceChart_image_U_restrict {U : Set (traceRn (m + 1))} {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {r r' : ℝ} (hr' : r' ≤ r)
    {f : traceRn (m + 1) → ℝ} {x : traceRn (m + 1)}
    (hU : e '' (U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | f y < y i} ∩ Metric.ball (e x) r) :
    e '' (U ∩ Metric.ball x r')
      = {y : traceRn (m + 1) | f y < y i} ∩ Metric.ball (e x) r' := by
  have hint : U ∩ Metric.ball x r' = (U ∩ Metric.ball x r) ∩ Metric.ball x r' := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, Metric.ball_subset_ball hr' h.2⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  rw [hint, Set.image_inter e.injective, hU, e.image_ball, Set.inter_assoc,
    Set.inter_eq_right.mpr (Metric.ball_subset_ball hr')]

set_option maxHeartbeats 2000000 in
/-- **图板层落在 `U ∩ ball x r` 内**（`traceGraphChartParam_image_subset` 的 `τ`、`Δ` 版本）。

与 `TraceLayer4.traceGraphChartParam_image_subset` 相比，这里把「`T` 在半径 `r/2` 的球内、
厚度 `≤ r/2`」放宽成「`T` 在半径 `τ` 的球内、厚度 `Δ`，只要 `τ + Δ ≤ r`」。
这正是全局组装所需：边界层的点距卡中心可达 `r/2 + δ`，故 `T` 的半径必须相应放大。 -/
theorem traceGraphChartParam_image_subset' {U : Set (traceRn (m + 1))} {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {r τ Δ : ℝ} {f : traceRn (m + 1) → ℝ}
    {x : traceRn (m + 1)}
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • bndAxisDir i) = f y)
    (hU : e '' (U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | f y < y i} ∩ Metric.ball (e x) r)
    (hτΔ : τ + Δ ≤ r) {T : Set (traceRn m)}
    (hT : T ⊆ (traceGraphParam (m := m) i f) ⁻¹'
      ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) τ)) :
    traceGraphChartParam i e (fun t => f (bndPoint (n := m) i 0 t.ofLp))
        '' (T ×ˢ Set.Ioo 0 Δ) ⊆ U ∩ Metric.ball x r := by
  rintro z ⟨q, ⟨hqT, hqs⟩, hzq⟩
  rw [← hzq]
  obtain ⟨t, s⟩ := q
  simp only [Set.mem_Ioo] at hqs
  obtain ⟨hs0, hsΔ⟩ := hqs
  set F : traceRn m → ℝ := fun t => f (bndPoint (n := m) i 0 t.ofLp)
  have htT : traceGraphParam (m := m) i f t ∈ Metric.ball (e x) τ := (hT hqT).2
  have hgam : traceGraphParam (m := m) i f t = bndPoint (n := m) i (F t) t.ofLp := by
    rw [traceGraphParam_apply]
  set y : traceRn (m + 1) := bndPoint (n := m) i (F t + s) t.ofLp with hydef
  have hz : traceGraphChartParam i e F (t, s) = e.symm y := by
    rw [traceGraphChartParam_apply, hydef]
  rw [hz]
  have hyshape : f y < y i := by
    have h1 : y = bndPoint (n := m) i 0 t.ofLp + (F t + s) • bndAxisDir i := by
      rw [hydef, bndPoint_eq_base_add]
    have h2 : f y = f (bndPoint (n := m) i 0 t.ofLp) := by rw [h1, hfinv]
    have h3 : y i = F t + s := by rw [hydef, bndPoint_apply_same]
    rw [h2, h3]
    have h4 : F t = f (bndPoint (n := m) i 0 t.ofLp) := rfl
    linarith
  have hyball : y ∈ Metric.ball (e x) r := by
    have h1 : y = traceGraphParam (m := m) i f t + s • bndAxisDir i := by
      rw [hydef, hgam, bndPoint_eq_add (n := m) i (F t) (F t + s) t.ofLp]
      congr 2
      ring
    have hnorm : ‖bndAxisDir (n := m) i‖ = 1 := by simp [bndAxisDir]
    have h3 : dist (traceGraphParam (m := m) i f t + s • bndAxisDir i)
        (traceGraphParam (m := m) i f t) = s := by
      rw [dist_eq_norm]
      have hsub : traceGraphParam (m := m) i f t + s • bndAxisDir i
          - traceGraphParam (m := m) i f t = s • bndAxisDir i := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hnorm, mul_one]
    have h2 : dist (traceGraphParam (m := m) i f t + s • bndAxisDir i) (e x)
        ≤ dist (traceGraphParam (m := m) i f t + s • bndAxisDir i)
            (traceGraphParam (m := m) i f t)
          + dist (traceGraphParam (m := m) i f t) (e x) := dist_triangle _ _ _
    rw [h1, Metric.mem_ball]
    rw [h3] at h2
    have h4 : dist (traceGraphParam (m := m) i f t) (e x) < τ := htT
    linarith
  have hmem : y ∈ e '' (U ∩ Metric.ball x r) := by
    rw [hU]
    exact ⟨hyshape, hyball⟩
  obtain ⟨w, hw, hwe⟩ := hmem
  rw [← hwe, LinearIsometryEquiv.symm_apply_apply]
  exact hw

/-! ## 五、单卡边界层估计 -/

/-- 「jet 和」`Σ_j |∂_j g|^p`（`ℝ≥0∞` 值），单卡估计右端的内部项。 -/
noncomputable def traceJetDensity {m : ℕ} (p : ℝ≥0∞) (g : traceRn (m + 1) → ℝ)
    (z : traceRn (m + 1)) : ℝ≥0∞ :=
  ∑ j : Fin (m + 1), ENNReal.ofReal (|iterDeriv g [j] z| ^ p.toReal)

set_option maxHeartbeats 4000000 in
/-- **单卡边界层估计（第 1 项 + 第 2 项 + 板层估计的合成）**。

设 `e` 把 `U ∩ ball x r` 拉平成造形、把 `∂U ∩ ball x r` 拉平成图像 `{yᵢ = f y}`，
`f` 沿 `eᵢ` 不变且在 `closedBall 0 (‖e x‖ + r)` 上 `L`-Lipschitz，`g` 是 `C¹` 函数，
`δ > 0` 且 `(2+L)δ ≤ r/4`。则

`∫_{U ∩ ball x (r/2+δ) ∩ {d<δ}} |g|^p ≤ 2^{p-1} [ (1+L)δ · c · ∫_{∂U∩ball x r}|g|^p dσ
  + ((1+L)δ)^p · (m+1)^{p-1} ∫_{U∩ball x r} Σ_j |∂_j g|^p ]`。

左端的集合正是全局边界层在该卡上的部分（`δ ≤ δ₀` 时 `layer_cover` 给出
`dist z x_j < r_j/2 + δ`）；右端的边界项用 `trace_lintegral_chart_ge_surface`（第 2 项），
内部项用第 2 项的方向导数公式与 `trace_abs_fderiv_apply_rpow_le`。 -/
theorem trace_lintegral_layer_chart_le {m : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {U : Set (traceRn (m + 1))} {i : Fin (m + 1)}
    {e : traceRn (m + 1) ≃ₗᵢ[ℝ] traceRn (m + 1)} {r : ℝ} {f : traceRn (m + 1) → ℝ}
    {x : traceRn (m + 1)} (hU : IsOpen U) (hUc : Uᶜ.Nonempty)
    (hf : ContDiff ℝ 1 f)
    (hfinv : ∀ (y : traceRn (m + 1)) (t : ℝ), f (y + t • bndAxisDir i) = f y)
    (hUimage : e '' (U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | f y < y i} ∩ Metric.ball (e x) r)
    (hFimage : e '' (frontier U ∩ Metric.ball x r)
      = {y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) r)
    {L : ℝ≥0} (hL : LipschitzOnWith L f (Metric.closedBall (0 : traceRn (m + 1)) (‖e x‖ + r)))
    {g : traceRn (m + 1) → ℝ} (hg : ContDiff ℝ 1 g)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : (2 + (L : ℝ)) * δ ≤ r / 4) :
    ∫⁻ z in U ∩ Metric.ball x (r / 2 + δ) ∩ {z : traceRn (m + 1) | traceBndDist U z < δ},
        ENNReal.ofReal |g z| ^ p.toReal
      ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          (ENNReal.ofReal ((1 + (L : ℝ)) * δ) *
              (traceHausdorffFactor m *
                ∫⁻ z in frontier U ∩ Metric.ball x r, ENNReal.ofReal |g z| ^ p.toReal
                  ∂(traceSurfaceMeasure U))
            + ENNReal.ofReal (((1 + (L : ℝ)) * δ) ^ p.toReal) *
              (((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) *
                ∫⁻ z in U ∩ Metric.ball x r ∩
                  {z : traceRn (m + 1) | traceBndDist U z < (1 + (L : ℝ)) * δ},
                  traceJetDensity p g z)) := by
  classical
  set Δ : ℝ := (1 + (L : ℝ)) * δ with hΔdef
  set τ : ℝ := r / 2 + (2 + (L : ℝ)) * δ with hτdef
  set F : traceRn m → ℝ := fun t => f (bndPoint (n := m) i 0 t.ofLp)
  set T : Set (traceRn m) := (traceGraphParam (m := m) i f) ⁻¹'
    ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) τ)
  set W : traceRn (m + 1) → ℝ := fun z => (fderiv ℝ g z) (traceGraphNormalDir i e)
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := L.coe_nonneg
  have hΔpos : 0 < Δ := by
    rw [hΔdef]
    exact mul_pos (by linarith) hδ0
  have hτle : τ ≤ r := by rw [hτdef]; linarith
  have hτΔr : τ + Δ ≤ r := by rw [hτdef, hΔdef]; linarith
  -- (i) 反向几何包含：边界层含于图板层
  have hsub : U ∩ Metric.ball x (r / 2 + δ) ∩ {z : traceRn (m + 1) | traceBndDist U z < δ}
      ⊆ traceGraphChartParam i e F '' (T ×ˢ Set.Ioo 0 Δ) := by
    refine traceGraphChartParam_image_subset_rev (ρ := r / 2 + δ) (τ := τ) hU hUc hfinv
      hUimage hFimage hL hδ0 ?_ ?_
    · show r / 2 + δ + δ ≤ r
      linarith
    · show r / 2 + δ + (1 + (L : ℝ)) * δ ≤ τ
      rw [hτdef]; linarith
  -- (ii) 图板层落在 `U ∩ ball x r` 内
  have hsubU : traceGraphChartParam i e F '' (T ×ˢ Set.Ioo 0 Δ) ⊆ U ∩ Metric.ball x r :=
    traceGraphChartParam_image_subset' hfinv hUimage hτΔr (subset_refl T)
  -- 可测性
  have hFmeas : Measurable F :=
    (hf.continuous.comp (isometry_bndPoint (n := m) (i := i) (c := 0)).continuous).measurable
  have hTmeas : MeasurableSet T := by
    have hS : MeasurableSet
        ({y : traceRn (m + 1) | y i = f y} ∩ Metric.ball (e x) τ) :=
      (isClosed_eq (by fun_prop : Continuous fun y : traceRn (m + 1) => y i)
        hf.continuous).measurableSet.inter Metric.isOpen_ball.measurableSet
    exact hS.preimage (continuous_traceGraphParam hf.continuous).measurable
  have hWmeas : Measurable W := by
    have hcont : Continuous fun z : traceRn (m + 1) =>
        (fderiv ℝ g z) (traceGraphNormalDir i e) :=
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hcont.measurable
  -- (iii) 板层估计
  obtain ⟨hac, hderiv, hLq⟩ := trace_layer_graphChart_hyp (p := p) (i := i) (e := e)
    (F := F) hg (T := T) (δ := Δ)
  have hlay := trace_layer_graphChart_le_trace (p := p) hp hptop hΔpos hFmeas
    hg.continuous.measurable hWmeas hTmeas hac hderiv hLq
  -- (iv) 边界项
  have hbt : ∫⁻ t in T, ENNReal.ofReal |g (traceGraphChartParam i e F (t, 0))| ^ p.toReal
      ≤ traceHausdorffFactor m * ∫⁻ z in frontier U ∩ Metric.ball x r,
          ENNReal.ofReal |g z| ^ p.toReal ∂(traceSurfaceMeasure U) := by
    have h1 : ∫⁻ t in T, ENNReal.ofReal |g (traceGraphChartParam i e F (t, 0))| ^ p.toReal
        = ∫⁻ t in T, ENNReal.ofReal
            |g (e.symm (traceGraphParam (m := m) i f t))| ^ p.toReal := by
      refine lintegral_congr fun t => ?_
      rw [traceGraphChartParam_zero]
    rw [h1]
    have hbτ := trace_lintegral_chart_ge_surface (U := U) (i := i) (e := e) (r := τ) (f := f)
      (x := x) hf (traceChart_image_frontier_restrict hτle hFimage)
      (h := fun z => ENNReal.ofReal |g z| ^ p.toReal)
      (ENNReal.continuous_rpow_const.measurable.comp
        (Measurable.ennreal_ofReal hg.continuous.measurable.abs))
    refine hbτ.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    exact lintegral_mono_set (Set.inter_subset_inter le_rfl (Metric.ball_subset_ball hτle))
  -- 板层落在 `{d < Δ}` 中（`Δ = (1+L)δ`）：板层点沿法向到其边界投影的距离 < Δ
  have hslab_d : traceGraphChartParam i e F '' (T ×ˢ Set.Ioo 0 Δ)
      ⊆ {z : traceRn (m + 1) | traceBndDist U z < Δ} := by
    rintro z ⟨q, ⟨hqT, hqs⟩, hzq⟩
    obtain ⟨t, s⟩ := q
    simp only [Set.mem_Ioo] at hqs
    obtain ⟨hs0, hsΔ⟩ := hqs
    have hzero_mem : traceGraphChartParam i e F (t, 0) ∈ frontier U := by
      have h1 : traceGraphChartParam i e F (t, 0)
          = e.symm (traceGraphParam (m := m) i f t) := by
        rw [traceGraphChartParam_zero]
      rw [h1]
      have h2 : traceGraphParam (m := m) i f t ∈ e '' (frontier U ∩ Metric.ball x τ) := by
        rw [traceChart_image_frontier_restrict hτle hFimage]
        exact hqT
      obtain ⟨w, hw, hwe⟩ := h2
      rw [← hwe, LinearIsometryEquiv.symm_apply_apply]
      exact hw.1
    have hnotU : traceGraphChartParam i e F (t, 0) ∉ U := by
      rw [← hU.interior_eq]
      exact hzero_mem.2
    have hdist : dist z (traceGraphChartParam i e F (t, 0)) = s := by
      rw [← hzq, traceGraphChartParam_affine, dist_eq_norm]
      have hsub : traceGraphChartParam i e F (t, 0) + s • traceGraphNormalDir i e
          - traceGraphChartParam i e F (t, 0) = s • traceGraphNormalDir i e := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, traceGraphNormalDir_norm, mul_one]
    have hle : traceBndDist U z ≤ dist z (traceGraphChartParam i e F (t, 0)) :=
      Metric.infDist_le_dist_of_mem (s := Uᶜ) (fun h => hnotU h)
    rw [hdist] at hle
    exact lt_of_le_of_lt hle hsΔ
  -- (v) 内部项
  have hgt : ∫⁻ z in traceGraphChartParam i e F '' (T ×ˢ Set.Ioo 0 Δ),
        ENNReal.ofReal |W z| ^ p.toReal
      ≤ ((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) *
          ∫⁻ z in U ∩ Metric.ball x r ∩
            {z : traceRn (m + 1) | traceBndDist U z < (1 + (L : ℝ)) * δ},
            traceJetDensity p g z := by
    have hq1 : (1 : ℝ) ≤ p.toReal := by
      have h1 : (1 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hptop hp
      simpa using h1
    have hCtop : ((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
    calc ∫⁻ z in traceGraphChartParam i e F '' (T ×ˢ Set.Ioo 0 Δ),
          ENNReal.ofReal |W z| ^ p.toReal
        ≤ ∫⁻ z in traceGraphChartParam i e F '' (T ×ˢ Set.Ioo 0 Δ),
            ((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) * traceJetDensity p g z := by
          refine lintegral_mono fun z => ?_
          exact trace_abs_fderiv_apply_rpow_le (traceGraphNormalDir_norm i e).le hq1
      _ = ((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) *
            ∫⁻ z in traceGraphChartParam i e F '' (T ×ˢ Set.Ioo 0 Δ), traceJetDensity p g z :=
          lintegral_const_mul' _ _ hCtop
      _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) *
            ∫⁻ z in U ∩ Metric.ball x r ∩
              {z : traceRn (m + 1) | traceBndDist U z < (1 + (L : ℝ)) * δ},
              traceJetDensity p g z := by
          refine mul_le_mul_of_nonneg_left (lintegral_mono_set ?_) bot_le
          intro z hz
          exact ⟨hsubU hz, hslab_d hz⟩
  -- (vi) 合成
  have hfinal : ∫⁻ z in U ∩ Metric.ball x (r / 2 + δ) ∩
        {z : traceRn (m + 1) | traceBndDist U z < δ}, ENNReal.ofReal |g z| ^ p.toReal
      ≤ ENNReal.ofReal (2 ^ (p.toReal - 1)) *
          (ENNReal.ofReal Δ *
              (traceHausdorffFactor m * ∫⁻ z in frontier U ∩ Metric.ball x r,
                ENNReal.ofReal |g z| ^ p.toReal ∂(traceSurfaceMeasure U))
            + ENNReal.ofReal (Δ ^ p.toReal) *
              (((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) *
                ∫⁻ z in U ∩ Metric.ball x r ∩
                  {z : traceRn (m + 1) | traceBndDist U z < (1 + (L : ℝ)) * δ},
                  traceJetDensity p g z)) := by
    refine (lintegral_mono_set hsub).trans (hlay.trans ?_)
    gcongr
  simpa only [hΔdef] using hfinal

/-! ## 六、有限覆盖上的求和与全局边界层估计 -/

/-- **覆盖的定量形式**：`U` 内且 `d x < δ`（`δ ≤ δ₀`）的点不仅落在某张卡的 `ball x_j r_j`
内，而且 `dist x (x_j) < δ + r_j/2`。 -/
theorem traceChartCover.layer_cover_sharp {U : Set (traceRn n)} (C : traceChartCover U)
    (hU : IsOpen U) (hUc : Uᶜ.Nonempty)
    {x : traceRn n} (hxU : x ∈ U) {δ : ℝ} (hx : traceBndDist U x < δ) :
    ∃ j : C.ι, dist x (C.x j) < δ + C.r j / 2 := by
  classical
  obtain ⟨y, hyUc, hxy⟩ := (Metric.infDist_lt_iff hUc).mp hx
  obtain ⟨y', hy'f, hy'd⟩ := trace_exists_frontier_le_dist hU hxU hyUc
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (C.cover hy'f)
  refine ⟨j, ?_⟩
  have h1 : dist x y' < δ := lt_of_le_of_lt hy'd hxy
  have h3 : dist x (C.x j) ≤ dist x y' + dist y' (C.x j) := dist_triangle _ _ _
  rw [Metric.mem_ball] at hj
  linarith

/-- **边界层的有限覆盖求和**：边界层上的积分被各张卡上「半径 `r_j/2 + δ` 的球 ∩ 边界层」
的积分之和控制（有限并的次可加性）。 -/
theorem trace_lintegral_layer_le_sum {U : Set (traceRn n)} (C : traceChartCover U)
    (hU : IsOpen U) (hUc : Uᶜ.Nonempty)
    {δ : ℝ} {h : traceRn n → ℝ≥0∞} :
    ∫⁻ x in U ∩ {x : traceRn n | traceBndDist U x < δ}, h x
      ≤ ∑ j : C.ι, ∫⁻ x in U ∩ Metric.ball (C.x j) (C.r j / 2 + δ)
          ∩ {x : traceRn n | traceBndDist U x < δ}, h x := by
  classical
  have hcov : U ∩ {x : traceRn n | traceBndDist U x < δ}
      ⊆ ⋃ j : C.ι, (U ∩ Metric.ball (C.x j) (C.r j / 2 + δ)
          ∩ {x : traceRn n | traceBndDist U x < δ}) := by
    rintro x ⟨hxU, hxδ⟩
    obtain ⟨j, hj⟩ := C.layer_cover_sharp hU hUc hxU hxδ
    have hj' : x ∈ Metric.ball (C.x j) (C.r j / 2 + δ) := by
      rw [Metric.mem_ball, add_comm]
      exact hj
    exact Set.mem_iUnion.mpr ⟨j, ⟨⟨hxU, hj'⟩, hxδ⟩⟩
  refine (lintegral_mono_set hcov).trans ?_
  refine (lintegral_iUnion_le (fun j : C.ι => U ∩ Metric.ball (C.x j) (C.r j / 2 + δ)
    ∩ {x : traceRn n | traceBndDist U x < δ}) h).trans ?_
  rw [tsum_fintype]

set_option maxHeartbeats 4000000 in
/-- **全局边界层估计**：`U` 为有界开集、`∂U` 为 `C¹`、`g` 为 `C¹` 函数、`δ > 0` 足够小
（`δ ≤ δ₀` 且对每张卡 `(2+L_j)δ ≤ r_j/4`）。则边界层的 `L^p` 质量被边界迹
`L^p(σ)` 与内部的 jet 和 `L¹` 控制：

`∫_{U∩{d<δ}} |g|^p ≤ Σ_j [ 2^{p-1} ( (1+L_j)δ · c · ∫_{∂U}|g|^p dσ
  + ((1+L_j)δ)^p · (m+1)^{p-1} ∫_{U∩{d<Δ}} Σ_k |∂_k g|^p ) ]`

（`Δ` 是额外的收缩层参数，满足 `(1+L_j)δ ≤ Δ`；与旧版相比内部项限制在**随 δ 收缩**的
边界层 `{d < Δ}` 上，这正是取 `δ^{-p}` 后第二项能趋于零的关键。）

证明：`trace_lintegral_layer_le_sum` 把积分拆到有限覆盖的每一张卡上，
逐卡用 `trace_lintegral_layer_chart_le`，再把每张卡的右端放大到全 `∂U` 与全 `U`。 -/
theorem trace_lintegral_layer_le {m : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {U : Set (traceRn (m + 1))} (C : traceChartCover U)
    (hU : IsOpen U) (hUc : Uᶜ.Nonempty) (L : C.ι → ℝ≥0)
    (hL : ∀ j, LipschitzOnWith (L j) (C.f j)
      (Metric.closedBall (0 : traceRn (m + 1)) (‖C.e j (C.x j)‖ + C.r j)))
    {g : traceRn (m + 1) → ℝ} (hg : ContDiff ℝ 1 g)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδL : ∀ j, (2 + (L j : ℝ)) * δ ≤ C.r j / 4)
    {Δ : ℝ} (hΔ : ∀ j, (1 + (L j : ℝ)) * δ ≤ Δ) :
    ∫⁻ z in U ∩ {z : traceRn (m + 1) | traceBndDist U z < δ},
        ENNReal.ofReal |g z| ^ p.toReal
      ≤ ∑ j : C.ι,
          ENNReal.ofReal (2 ^ (p.toReal - 1)) *
            (ENNReal.ofReal ((1 + (L j : ℝ)) * δ) *
                (traceHausdorffFactor m *
                  ∫⁻ z in frontier U,
                    ENNReal.ofReal |g z| ^ p.toReal ∂(traceSurfaceMeasure U))
              + ENNReal.ofReal (((1 + (L j : ℝ)) * δ) ^ p.toReal) *
                (((m + 1 : ℕ) : ℝ≥0∞) ^ (p.toReal - 1) *
                  ∫⁻ z in U ∩ {z : traceRn (m + 1) | traceBndDist U z < Δ},
                    traceJetDensity p g z)) := by
  classical
  refine (trace_lintegral_layer_le_sum C hU hUc).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  have hBd : ∫⁻ z in frontier U ∩ Metric.ball (C.x j) (C.r j),
        ENNReal.ofReal |g z| ^ p.toReal ∂(traceSurfaceMeasure U)
      ≤ ∫⁻ z in frontier U, ENNReal.ofReal |g z| ^ p.toReal ∂(traceSurfaceMeasure U) :=
    lintegral_mono_set Set.inter_subset_left
  have hInt : ∫⁻ z in U ∩ Metric.ball (C.x j) (C.r j) ∩
        {z : traceRn (m + 1) | traceBndDist U z < (1 + (L j : ℝ)) * δ},
        traceJetDensity p g z
      ≤ ∫⁻ z in U ∩ {z : traceRn (m + 1) | traceBndDist U z < Δ}, traceJetDensity p g z :=
    lintegral_mono_set (fun z hz => ⟨hz.1.1, lt_of_lt_of_le hz.2 (hΔ j)⟩)
  refine (trace_lintegral_layer_chart_le (p := p) hp hptop hU hUc (C.f_contDiff j)
    (C.f_axis j) (C.image_U j) (C.image_frontier j) (hL j) hg hδ0 (hδL j)).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) bot_le
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBd bot_le) bot_le
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInt bot_le) bot_le

end LeanProject.PDE
