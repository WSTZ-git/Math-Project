import MathNote.PDE.Trace.TraceACL
import MathNote.PDE.Trace.TraceLayer2
import MathNote.PDE.Trace.TraceLayer11

/-!
# 迹核刻画 `traceOperatorCore_kernel` 及其下游（自 `Trace.lean` 末尾迁出）

本文件原为 `Trace.lean` 末尾约 500 行。迁移原因：核刻画的 `⇐` 方向需要
`TraceACL.lean` 中的 ACL / 板层估计，而 `Trace.lean → TraceLayer → NormalACL → TraceACL`
的 import 链使 `Trace.lean` 不能引用这些结论；把 `traceOperatorCore_kernel` 及其下游
（`traceOperatorDataOfCore`、`traceOperatorData_nonempty`、`traceOperator`、
`traceBounded`、`memWkp0On_iff_zeroTrace` 等）移到 `TraceACL.lean` 之后即可引用。

import 关系不变（`TraceKernel` 是 `Trace` 的下游）。已核查除 docstring 外没有其他文件
在代码中引用本文件的名字（只有提及）。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal NNReal Pointwise

namespace LeanProject.PDE

variable {n : ℕ}

/-- **核刻画的 `⇒` 方向**（`eq:ch05-证明-包含1`，Evans Step 6）：
`W^{k,p}_0(U) ⊆ ker T_k`。

设 `U` 有界开、`∂U` 为 `C¹`、`1 ≤ p ≤ ∞`（**含 `p = ⊤`**，此时核刻画的 `⇐` 方向不成立，
但 `⇒` 方向仍成立），`T` 是满足 (1)(2) 的迹算子核心。若 `u ∈ W^{k,p}_0(U)`，则
`T_k u` 的各分量在 `∂U` 上 `σ`-a.e. 为零，其中 `σ = ℋ^{n-1}⌊∂U`。

证明只用 (1)(2)（**不用** (3)，也不用任何 Gauss–Green 公式）：沿 `W^{k,p}_0(U)` 定义中的
试验函数列 `uₘ` 取 `L^p(U)` 极限，试验函数的迹为零，再用 `bound` 控制差 `u - uₘ` 的迹。 -/
theorem traceOperatorCore_kernel_forward {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (T : traceOperatorCore p k U)
    (u : traceRn n → ℝ) (hu : MemWkpOn p k U u) (hu0 : MemWkp0On p k U u) :
    ∀ is : MultiIndex n, is.length ≤ k - 1 → T.toFun u is =ᵐ[traceSurfaceMeasure U] 0 := by
  intro is his
  classical
  obtain ⟨-, v, htest, happrox⟩ := hu0
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one h.one_le_p)
  -- 试验函数是 `C^k(Ū)`，其迹为零
  have hzero_m : ∀ m, T.toFun (v m) is =ᵐ[traceSurfaceMeasure U] 0 := by
    intro m
    have hck : traceMemCkUpTo k U (v m) :=
      traceMemCkUpTo_of_contDiff ((htest m).contDiff.of_le (by simp))
    exact (T.eq_of_memCkUpTo _ hck is his).trans
      (trace_iterDeriv_testFunction_ae_eq_zero h.isOpen (htest m) is)
  -- 差的成员性
  have hsub : ∀ m, MemWkpOn p k U (u - v m) := by
    intro m
    have hrw : u + (-1 : ℝ) • v m = u - v m := by
      rw [neg_one_smul, sub_eq_add_neg]
    rw [← hrw]
    exact hu.add ((memWkpOn_of_testFunction (htest m)).const_mul (-1))
  -- 线性分解
  have hsplit : ∀ m, T.toFun u = T.toFun (v m) + T.toFun (u - v m) := by
    intro m
    have hlin := T.map_add (memWkpOn_of_testFunction (htest m)) (hsub m)
    have hcancel : v m + (u - v m) = u := by
      funext x
      simp
    rw [hcancel] at hlin
    exact hlin
  -- 逐 `m` 的界
  obtain ⟨C, hCtop, hCbound⟩ := T.bound
  have hbound : ∀ m, eLpNorm (T.toFun u is) p (traceSurfaceMeasure U) ≤
      C * wkpENorm p k U (u - v m) (hsub m) := by
    intro m
    have hsplit_i : T.toFun u is = T.toFun (v m) is + T.toFun (u - v m) is := by
      rw [hsplit m]
      rfl
    calc eLpNorm (T.toFun u is) p (traceSurfaceMeasure U)
        = eLpNorm (T.toFun (v m) is + T.toFun (u - v m) is) p
            (traceSurfaceMeasure U) := by rw [hsplit_i]
      _ ≤ eLpNorm (T.toFun (v m) is) p (traceSurfaceMeasure U)
            + eLpNorm (T.toFun (u - v m) is) p (traceSurfaceMeasure U) :=
          eLpNorm_add_le h.one_le_p
      _ = eLpNorm (T.toFun (u - v m) is) p (traceSurfaceMeasure U) := by
          rw [eLpNorm_congr_ae (hzero_m m)]
          simp
      _ ≤ traceTupleENorm p k U (T.toFun (u - v m)) := trace_eLpNorm_le_tupleENorm his
      _ ≤ C * wkpENorm p k U (u - v m) (hsub m) := hCbound (u - v m) (hsub m)
  -- 半范数趋于零，取极限
  have hwk : Filter.Tendsto (fun m => wkpENorm p k U (u - v m) (hsub m))
      Filter.atTop (nhds 0) :=
    trace_wkpENorm_tendsto_zero (fun m => (htest m).contDiff) hsub happrox
  have hCtend : Filter.Tendsto (fun m => C * wkpENorm p k U (u - v m) (hsub m))
      Filter.atTop (nhds 0) :=
    trace_tendsto_const_mul_zero hCtop.ne hwk
  have hA : eLpNorm (T.toFun u is) p (traceSurfaceMeasure U) = 0 :=
    trace_eq_zero_of_forall_le_tendsto_zero hbound hCtend
  exact (eLpNorm_eq_zero_iff (p := p) (μ := traceSurfaceMeasure U) hp0).mp hA

/-! ## (1)(2) 唯一决定迹算子：与规范迹 `traceClass` 的对齐（零 `sorry`）

`traceOperatorCore_kernel` 的 `⇐` 方向需要把**抽象假设** `T.toFun u [] =ᵐ 0`（公理 (1)(2)
只约束 `T`，并不指明 `T` 就是规范迹）与**规范迹** `traceClass` 对齐。本节证明：`k = 1` 时
(1)(2)（线性、迹估计、`C¹(Ū)` 上取经典边值）**唯一决定** `T` 在 `W^{1,p}(U)` 上的零阶迹，
即 `T u [] =ᵐ traceClass u`。

于是核刻画的假设 `T u = 0` 等价于「规范迹 `traceClass u = 0`」
（`traceClass_eq_zero_of_toFun_eq_zero`）。这是 `⇐` 方向第一项输入（法向零点 `F 0 = 0`）
的抽象部分：此后剩下的只是**几何/分析**部分（把 `traceClass u = 0` 沿坐标卡法向翻译成
`F 0 = 0`，再做板层估计）。 -/

set_option maxHeartbeats 1000000 in
/-- **迹算子由 (1)(2) 唯一决定（`k = 1`）**：设 `T` 是任一满足 (1)(2) 的迹算子核心
（`traceOperatorCore p 1 U`），`u ∈ W^{1,p}(U)`。则 `T` 在 `u` 上的零阶迹 `σ`-`a.e.`
等于**规范迹** `traceClass G u`（由光滑逼近的 `L^p(∂U;σ)` 极限定义，与 `T` 无关）。

证明：取光滑逼近列 `aₘ = (traceApproxData G hu).1 m`，其各阶经典导数满足
`D^α aₘ → g_α` 于 `L^p(U)`（`|α| ≤ 1`，`g_α` 是 `u` 的弱导数）。于是

* `wkpENorm p 1 U (u - aₘ) → 0`（`trace_wkpENorm_tendsto_zero`）；
* 由 (1) `T (aₘ) [] =ᵐ aₘ`、由线性性 `T u [] = T (u - aₘ) [] + T (aₘ) []`，故 (2) 给出
  `‖T u [] - aₘ‖_{L^p(σ)} ≤ traceTupleENorm (T (u - aₘ)) ≤ C‖u - aₘ‖_{W^{1,p}(U)} → 0`；
* 另一方面 `aₘ|∂U → traceClass u` 于 `L^p(σ)`（`traceLimitOfMem_spec` 与
  `traceClass` 的展开）。

两列都收敛到同一个 `L^p(σ)` 极限，故 `T u [] = traceClass u` `σ`-`a.e.`（最后一步用
`trace_eq_zero_of_forall_le_tendsto_zero`，它把「被一列趋于零的数逐项控制」升级为「等于零」）。 -/
theorem traceOperatorCore_toFun_nil_ae_eq_traceClass [NeZero n] {p : ℝ≥0∞}
    {U : Set (traceRn n)} (G : traceGeo p U) (T : traceOperatorCore p 1 U)
    {u : traceRn n → ℝ} (hu : MemWkpOn p 1 U u) :
    T.toFun u [] =ᵐ[traceSurfaceMeasure U] ⇑(traceClass G u) := by
  classical
  haveI : Fact (1 ≤ p) := ⟨G.one_le_p⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact absurd G.one_le_p (not_le.mpr zero_lt_one)
  obtain ⟨C, hCtop, hC⟩ := T.bound
  set A := traceApproxData G hu with hA
  set g : MultiIndex n → traceRn n → ℝ := A.2 with hg
  have hAcd : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (A.1 m) := fun m => traceApproxData_contDiff G hu m
  have hconv : ∀ α : MultiIndex n, α.length ≤ 1 →
      Tendsto (fun m => eLpNorm (fun x => iterDeriv (A.1 m) α x - g α x) p
        (volume.restrict U)) atTop (nhds 0) := fun α hα => (traceApproxData_jet G hu hα).2
  have hweak : ∀ α : MultiIndex n, α.length ≤ 1 → HasWeakDerivMulti u α (g α) :=
    fun α hα => (traceApproxData_jet G hu hα).1
  have hmemA : ∀ m, MemWkpOn p 1 U (A.1 m) := fun m =>
    memWkpOn_one_of_contDiff_one G.isOpen G.isBounded ((hAcd m).of_le (m := 1) (by simp))
  have hsub : ∀ m, MemWkpOn p 1 U (u - A.1 m) := fun m => hu.sub (hmemA m)
  -- 迹类的 `L^p(σ)` 极限：`traceSmoothLp (A.1 m) → traceClass G u`
  have hcls : traceClass G u = traceLimitOfMem G hu := by
    have hlw : traceLocalW1p p U u := traceLocalW1p_of_memWkpOn hu
    rw [traceClass, dif_pos hlw]
    exact traceLimitOfMem_ae_eq G (Classical.choose_spec hlw).1 hu
      (Classical.choose_spec hlw).2.symm
  have hlim : Tendsto (fun m => traceSmoothLp G.isBounded G.isC1Boundary p (A.1 m)
      ((hAcd m).continuous)) atTop (nhds (traceClass G u)) := by
    rw [hcls]
    exact traceLimitOfMem_spec G hu
  -- 第一步：`T u [] - aₘ` 的 `L^p(σ)` 范数被 `C‖u - aₘ‖_{W^{1,p}}` 控制
  have herr : ∀ m, eLpNorm (fun x => T.toFun u [] x - A.1 m x) p (traceSurfaceMeasure U)
      ≤ C * wkpENorm p 1 U (u - A.1 m) (hsub m) := by
    intro m
    have ham : ContDiff ℝ (↑(⊤ : ℕ∞)) (A.1 m) := hAcd m
    have hTsm : T.toFun (A.1 m) [] =ᵐ[traceSurfaceMeasure U] A.1 m := by
      have hck : traceMemCkUpTo 1 U (A.1 m) :=
        traceMemCkUpTo_of_contDiff (ham.of_le (m := 1) (by simp))
      simpa using T.eq_of_memCkUpTo (A.1 m) hck [] (by simp)
    have hadd : T.toFun u = T.toFun (u - A.1 m) + T.toFun (A.1 m) := by
      conv_lhs => rw [show u = (u - A.1 m) + A.1 m from by
        funext x; show u x = u x - A.1 m x + A.1 m x; ring]
      exact T.map_add (hsub m) (hmemA m)
    have hdiff : (fun x => T.toFun u [] x - A.1 m x)
        =ᵐ[traceSurfaceMeasure U] (fun x => T.toFun (u - A.1 m) [] x) := by
      filter_upwards [hTsm] with x hx
      have hpt : T.toFun u [] x = T.toFun (u - A.1 m) [] x + T.toFun (A.1 m) [] x := by
        have h := congrFun (congrFun hadd []) x
        simpa using h
      rw [hpt, hx]
      ring
    rw [eLpNorm_congr_ae hdiff]
    refine (le_of_eq (traceTupleENorm_one p U (T.toFun (u - A.1 m))).symm).trans ?_
    exact hC (u - A.1 m) (hsub m)
  -- 右端趋于零
  have hwk : Tendsto (fun m => wkpENorm p 1 U (u - A.1 m) (hsub m)) atTop (nhds 0) :=
    trace_wkpENorm_tendsto_zero (k := 1) hAcd hsub
      (fun α hα => ⟨g α, hweak α hα, hconv α hα⟩)
  have hCtend : Tendsto (fun m => C * wkpENorm p 1 U (u - A.1 m) (hsub m)) atTop (nhds 0) :=
    trace_tendsto_const_mul_zero hCtop.ne hwk
  have hterm2 : Tendsto (fun m => eLpNorm (fun x => A.1 m x - ⇑(traceClass G u) x) p
      (traceSurfaceMeasure U)) atTop (nhds 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (p := p) (μ := traceSurfaceMeasure U)
      (f := fun m => traceSmoothLp G.isBounded G.isC1Boundary p (A.1 m) ((hAcd m).continuous))
      (f_lim := traceClass G u)).mp hlim
    have hfun : (fun m => eLpNorm (⇑(traceSmoothLp G.isBounded G.isC1Boundary p (A.1 m)
        ((hAcd m).continuous)) - ⇑(traceClass G u)) p (traceSurfaceMeasure U))
        = fun m => eLpNorm (fun x => A.1 m x - ⇑(traceClass G u) x) p
            (traceSurfaceMeasure U) := by
      funext m
      exact eLpNorm_congr_ae (by
        filter_upwards [traceSmoothLp_coeFn G.isBounded G.isC1Boundary p (A.1 m)
          ((hAcd m).continuous)] with x hx
        simp only [Pi.sub_apply, hx])
    rw [hfun] at h
    exact h
  have hf : Tendsto (fun m => C * wkpENorm p 1 U (u - A.1 m) (hsub m)
      + eLpNorm (fun x => A.1 m x - ⇑(traceClass G u) x) p (traceSurfaceMeasure U))
      atTop (nhds 0) := by
    have h := hCtend.add hterm2
    simpa using h
  -- 逐项比较
  have hle : ∀ m, eLpNorm (fun x => T.toFun u [] x - ⇑(traceClass G u) x) p
      (traceSurfaceMeasure U) ≤ C * wkpENorm p 1 U (u - A.1 m) (hsub m)
        + eLpNorm (fun x => A.1 m x - ⇑(traceClass G u) x) p (traceSurfaceMeasure U) := by
    intro m
    have hflip : eLpNorm (fun x => ⇑(traceClass G u) x - A.1 m x) p (traceSurfaceMeasure U)
        = eLpNorm (fun x => A.1 m x - ⇑(traceClass G u) x) p (traceSurfaceMeasure U) := by
      rw [show (fun x => A.1 m x - ⇑(traceClass G u) x)
          = fun x => -(⇑(traceClass G u) x - A.1 m x) from by funext x; ring]
      exact (eLpNorm_neg _ _ _).symm
    have hstep := eLpNorm_sub_sub_le (p := p) (μ := traceSurfaceMeasure U) G.one_le_p
      (f₁ := fun x => T.toFun u [] x) (f₂ := fun x => ⇑(traceClass G u) x)
      (g := fun x => A.1 m x)
    rw [hflip] at hstep
    exact hstep.trans (add_le_add (herr m) le_rfl)
  -- 结论
  have hfin : eLpNorm (fun x => T.toFun u [] x - ⇑(traceClass G u) x) p
      (traceSurfaceMeasure U) = 0 :=
    trace_eq_zero_of_forall_le_tendsto_zero hle hf
  have hz := (eLpNorm_eq_zero_iff (p := p) (μ := traceSurfaceMeasure U) hp0).mp hfin
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

/-- **核刻画假设 ⇒ 规范迹为零**：若满足 (1)(2) 的迹算子核心 `T` 在 `u ∈ W^{1,p}(U)` 上的
零阶迹 `σ`-`a.e.` 为零（这正是 `traceOperatorCore_kernel` 的 `⇐` 方向的假设在 `k = 1`
、`is = []` 时的内容），则**规范迹** `traceClass G u` 作为 `L^p(∂U;σ)` 的元素等于零。

这是把抽象公理 (1)(2) 与具体构造 `traceClass` 接起来的桥：此后「迹为零」的所有分析
（法向零点、板层估计）都可以在规范迹 `traceClass` 上进行。 -/
theorem traceClass_eq_zero_of_toFun_eq_zero [NeZero n] {p : ℝ≥0∞} {U : Set (traceRn n)}
    (G : traceGeo p U) (T : traceOperatorCore p 1 U) {u : traceRn n → ℝ}
    (hu : MemWkpOn p 1 U u) (h0 : T.toFun u [] =ᵐ[traceSurfaceMeasure U] 0) :
    traceClass G u = 0 := by
  have halign := traceOperatorCore_toFun_nil_ae_eq_traceClass G T hu
  have hzero : ⇑(traceClass G u) =ᵐ[traceSurfaceMeasure U] (0 : traceRn n → ℝ) :=
    halign.symm.trans h0
  refine Lp.ext ?_
  exact hzero.trans (Lp.coeFn_zero (p := p) (μ := traceSurfaceMeasure U) (E := ℝ)).symm

/-! ## 迹算子数据与迹算子（`k = 1`、`p ≠ ⊤`） -/

/-- **公理（核刻画）**：`theorem:ch05-零迹函数` 的 (3)，即
`eq:ch05-一般零迹-核`：`1 ≤ p < ∞` 时
`u ∈ W^{k,p}_0(U) ⟺ T_k u = 0` 于 `∂U` 上 `σ`-`a.e.`。

**本轮进展（2026-11-29）**：`⇒` 方向（`W^{k,p}_0(U) ⊆ ker T_k`）已作为独立定理
`traceOperatorCore_kernel_forward` **无条件证明**（只用 (1)(2)，不用 Gauss–Green，
也不用面积公式）；本定理因此只剩 `⇐` 方向的 `sorry`。

**精确剩余缺口**（`⇐` 方向）：设 `U` 有界开、`∂U` 为 `C¹`、`1 ≤ p < ∞`，
`u ∈ W^{k,p}(U)` 且各 `D^α u`（`|α| ≤ k-1`）的迹为零，要证 `u ∈ W^{k,p}_0(U)`。
这**不是**面积公式或 Gauss–Green 的推论，而是一条独立的「边界层估计」：

* 对 `u ∈ W^{1,p}(U)`、`tr u = 0`，需证 `‖u - ζ_δ u‖_{W^{1,p}(U)} → 0`（`δ → 0`），
  其中 `ζ_δ ∈ C_c^∞(U)` 满足 `ζ_δ ≡ 1` 于 `{dist(·, ∂U) ≥ δ}`、`‖Dζ_δ‖ ≤ C/δ`；
* 因 `|Dζ_δ| ~ 1/δ`，该截断方案的误差估计需要边界层小性
  `δ^{-p}∫_{U ∩ {dist(·,∂U) < δ}} |u|^p → 0`（`δ → 0`）
  （`∫ |u Dζ_δ|^p ≤ C^p δ^{-p}∫_{边界层}|u|^p`，故这一条在该方案下也是必要的）；
* 后者由拉平坐标下的**一元 FTC** 给出：沿法向 `s ↦ u(y, s)`（`u(y,0) = tr u(y) = 0`）有
  `|u(y,s)|^p ≤ s^{p-1}∫_0^s |∂_n u(y,t)|^p dt`，对 `s ∈ (0, δ)` 积分得
  `∫_0^δ |u(y,s)|^p ds ≤ (δ^p/p)∫_0^δ |∂_n u(y,t)|^p dt`；再对 `y ∈ ∂U` 积分，并用
  `traceChartParam` 的保测性把 `(y,s)` 上的积分送回 `U`，即得 `o(δ^p)`
  （右端含 `∫_{边界层}|∇u|^p → 0`，绝对连续性）；
* `k > 1` 时对每个 `|α| ≤ k-1` 把上述估计用于 `D^α u`（其迹为零正是假设）。

已有可复用部件：`traceChartParam`/`measurePreserving_traceChartParam`（保测参数化）、
`trace_param_le_interior_delta`（板厚 `δ` 的单卡内部估计）、`trace_ftc_bound_unit`
（一元 FTC）、`hardySharp_memWkp0On_of_hasCompactSupport`（紧支 `W^{1,p}(U)` 函数属于
`W^{1,p}_0(U)`，把上述逼近接到 `MemWkp0On` 上）。缺的是把这些拼成边界层版本、
以及 `MemWkp0On` 对 `W^{1,p}(U)` 极限封闭的 `ε`-`δ` 刻画。

**本轮评估过、但绕不开上述估计的替代路线**：

1. **Gauss–Green 直接路线**：`V = φ u e_i` 的散度定理需要 `u ∈ C¹`，而
   `BoundaryTools.bnd_domain_divergence` 本身仍 `sorry`；对 `u ∈ W^{1,p}` 须先取
   `C¹(Ū)` 逼近（`k = 1` 时由 `cbApprox_of_traceIsC1Boundary_one` 可得），但取极限需要
   迹在 `L¹(σ)` 中的收敛性，而 `W^{1,p}` 收敛只直接给出 `L^p(σ)` 收敛；此外 `T` 是抽象
   参数，还需先证「(1)(2) 唯一决定 `T`」（`k ≥ 2` 时缺 `C^k(Ū)` 的稠密性）。
2. **零延拓路线**（先证 `ũ = 1_U u ∈ W^{1,p}(ℝ^n)`，再磨光 + Meyers–Serrin +
   截断回 `U`）：零延拓的弱可微性等价于「对跨 `∂U` 的试验函数分部积分时边界项为零」，
   而边界项 `∫_{∂U} tr u · φ ν_i dσ` 要为零恰恰是上面第 1–2 条的边界层/迹估计；
   即使得到了 `ũ`，截断回 `U` 的误差仍需要同一条 `o(δ^p)` 估计。
3. **只用现成迹不等式**（`trace_eLpNorm_frontier_le_energy`、`trace_lintegral_frontier_le_energy`）：
   它们是 `‖tr u‖_{L^p(σ)} ≤ C‖u‖_{W^{1,p}(U)}` 方向，把「边界上的小」转成
   「内部能量的下界」；所需的是相反方向（边界层内的 `L^p` 质量是 `o(δ^p)`），无法替代。

**本轮新增（`TraceLayer.lean`，零 `sorry`，已加入 `Chapter5.lean` 的 import）**：一元板层
估计及其参数化形式已证：

* `trace_layer_one_dim`：`G` 在 `[a, a+δ]` 上绝对连续、`G a = 0` ⟹
  `∫_a^{a+δ} |G|^p ≤ δ^p ∫_a^{a+δ} |G'|^p`（`1 ≤ p < ∞`，常数 `δ^p` 为最优阶）；
* `trace_layer_param_le`：沿保测参数化 `Φ`（取 `Φ := traceChartParam i e`，
  由 `measurePreserving_traceChartParam` 保测）逐法向切片用上式，得到**板层估计**
  `∫_{Φ '' (T ×ˢ (0,δ))} |g|^p ≤ δ^p ∫_{Φ '' (T ×ˢ (0,δ))} |W|^p`，
  其中 `W` 是沿法向 `e.symm eᵢ` 的（弱）方向导数、`T` 是切向参数集；
* `trace_layer_one_dim_contDiff`、`trace_absolutelyContinuousOnInterval_of_contDiff`：
  `C¹` 情形的无条件版本（`C¹` ⟹ 区间上绝对连续）。

因此 `⇐` 方向剩余的**唯一**新输入是：`u ∈ W^{k,p}(U)` 沿拉平坐标法向的 **ACL**
（几乎每条法向线段上 `u` 绝对连续，且其导数等于法向弱导数）。本库目前没有 ACL 理论
（见 `DifferenceQuotient.lean`、`DqwAclCore.lean` 中对 ACL 路线的评估），需要新写
「Sobolev 函数 ⟹ ACL」（粗略路线：磨光逼近 + `∂_i g = 0` 弱 ⟹ `g` 与 `x_i` 无关 +
Fubini 把 `n` 维恒等式化为几乎每条线的一维恒等式 + 一维「弱导数存在 ⟹ 绝对连续」）。
此外还需「(1)(2) 唯一决定 `T`」（`k = 1` 时由 `traceApproxData` 的光滑逼近与
`traceApprox_exists_tendsto` 可得）；有了这两条，截断 `ζ_δ u` + 磨光即可给出
`u ∈ W^{k,p}_0(U)`。
**本轮更新（ACL 已接通，第 1、2 步完成）**：`TraceACL.lean`（零 `sorry`）已把上面
「唯一新输入」的两步补齐：

* `trace_ae_slice_acl_chart`（**第 1 步**，把「`a.e. x`」搬到「`a.e. t`」）：对几乎每个
  切向参数 `t`，切片 `s ↦ u (traceChartParam i e (t, s))` 有绝对连续代表元 `F`，
  `F' =ᵐ G ∘ traceChartParam i e (t, ·)`，其中 `G` 是 `u` 沿坐标卡法向 `e.symm eᵢ`
  的弱导数。中间件：`traceHasWeakDerivDir`（沿任意方向的弱导数）、
  `traceHasWeakDerivDir_of_coord`（坐标弱导数的线性组合）、
  `trace_locallyIntegrable_comp_isometry`、`trace_hasWeakDeriv_comp_isometryEquiv`
  （等距换元下的弱导数，经 `MeasurePreserving.integral_comp` 换元）、
  `trace_ae_pullback` 与 `NormalACL.nacl_ae_of_ae_transCoord`（`a.e.` 的搬运）、
  `trace_sliceAt_eq_chartParam`（`sliceAt` 与 `traceChartParam` 的对接）；
* `trace_layer_chart_le_of_ac`（**第 2 步**，把板层不等式从 `F` 传回 `u`）：
  `TraceLayer.trace_layer_chart_le` 的「绝对连续代表元」版本。因
  `F =ᵐ u ∘ traceChartParam i e (t, ·)`，两者沿切片的 `L^p` 质量（`lintegral`）相同，
  故把 `TraceLayer.trace_layer_one_dim` 用于 `F` 后结论仍对 `u` 本身成立。

于是 `⇐` 方向**唯一**剩余的新分析输入是法向零点 `F 0 = 0`（第 1 步给出的 `F` 只满足
`F =ᵐ u ∘ slice`，`F 0` 的值需要 `u` 在边界上的极限）。它来自迹为零，但必须先把抽象
假设 `T.toFun u is =ᵐ 0` 与规范迹 `traceClass` 对齐——即 (1)(2) 唯一决定 `T`
（`k = 1` 时由 `traceApproxData` + `traceApprox_exists_tendsto` 可得）。此后的机械部分：
`dist` 截断 `ζ_δ`、弱导数 Leibniz 法则、`MemWkp0On` 对 `W^{1,p}` 极限封闭、
以及 `δ^{-p} ∫_{边界层} |u|^p → 0`（常数 `δ^p` 已由 `trace_layer_chart_le_of_ac` 给出）。

**本轮新增（2026-11-29，零 `sorry`）——第 1 项的 `k = 1` 部分已完成**：
`traceOperatorCore_toFun_nil_ae_eq_traceClass`（(1)(2) 唯一决定 `T` 在
`W^{1,p}(U)` 上的零阶迹：`T u [] =ᵐ traceClass u`）与
`traceClass_eq_zero_of_toFun_eq_zero`（核假设 `T u =ᵐ 0` ⇒ 规范迹
`traceClass u = 0`）。因此 `⇐` 方向的**抽象**部分已解决：
此后「迹为零」可以只在规范迹 `traceClass` 上讨论。

**仍阻塞 `⇐` 方向的两条**：

1. **几何/分析的边界层估计**（真正的分析缺口）：需证
   `δ^{-p} ∫_{U ∩ {dist(·,∂U) < δ}} |u|^p → 0`。单卡板层估计
   `TraceACL.trace_layer_chart_le_of_ac`、坐标卡法向的 ACL
   `TraceACL.trace_ae_slice_acl_chart`、一元 FTC `TraceLayer.trace_layer_one_dim` 均已就位，
   仍缺：(0) `MemWkp0On` 对 `W^{k,p}` 极限的封闭已在
   `TraceACL.memWkp0On_of_tendsto` 证明（对角线构造，无几何输入）；(a) `∂U` 的**有限坐标卡覆盖**及其与边界层的包含关系
   `{dist < δ} ⊆ ⋃ 卡片`（需 `∂U` 紧与 Lebesgue 数论证）；(b) 法向零点
   `F 0 = 0` 从 `traceClass u = 0` 经切片极限传递（(1)(2) 对齐只给出
   `L^p(σ)` 意义下的零迹，还需再经 Fubini 沿切片取极限）；
   (c) 截断 `ζ_δ`（`C^∞`、`‖∇ζ_δ‖ ≤ C/δ`、在 `{dist ≥ δ}` 上为 1、
   支撑在 `{dist < 2δ}`）的构造（需黏滞一个基于 `dist(·,∂U)` 的切断）。
2. **`k ≥ 2` 的 (1)(2) 唯一性**：本定理的陈述是一般 `k`，而上面完成的对齐
   只覆盖 `k = 1`。`k ≥ 2` 需要 `C^k(Ū)` 在 `W^{k,p}(U)` 中的**稠密性**
   （本库只有 `k = 1` 的 `cbApprox_of_traceIsC1Boundary_one`），以及「各阶弱导数
   都属于 `W^{1,p}_0` ⇒ `u ∈ W^{k,p}_0`」的升级引理。

**结构约束（重要）**：`TraceLayer.lean`/`NormalACL.lean`/`TraceACL.lean` 都 import 本文件
（`Trace.lean → TraceLayer → NormalACL → TraceACL`），因此本文件**不能**引用
这些文件中的板层估计与 ACL 结论。真正落笔 `⇐` 方向时必须把本文件末尾
（`traceOperatorCore_kernel` 及其下游 `traceOperatorDataOfCore`/`traceOperator`/
`memWkp0On_iff_zeroTrace` 等）移到 `TraceACL.lean` 之后的新文件（例如
`TraceKernel.lean`）并加入 `Chapter5.lean` 的 import；已核查这些名字**没有**被
其他文件引用（只有 docstring 提及），故搬迁安全。（**已完成搬迁**：本定理现位于
`TraceKernel.lean`。）

**本轮陈述修复（`TODO(statement fixed)`）**：原陈述对一般 `k` 断言，但 (1)(2) 唯一决定
`T` 的证明（`traceOperatorCore_toFun_nil_ae_eq_traceClass`）只覆盖 `k = 1`；`k ≥ 2`
需要 `C^k(Ū)` 在 `W^{k,p}(U)` 中的稠密性（本库只有 `k = 1` 版本）与「各阶弱导数都属于
`W^{1,p}_0` ⇒ `u ∈ W^{k,p}_0`」的升级引理。因此把陈述限制到 `k = 1`（唯一实际使用处
`traceOperatorCoreOf`/`traceOperator` 本身就是 `k = 1`），并加假设 `hk : k = 1`。
`k ≥ 2` 的情形留作后续工作。

**本轮完成（结构 + 分析核心）**：

1. **结构搬迁**：本定理及其下游（`traceOperatorDataOfCore`/`traceOperatorData_nonempty`/
   `traceOperator`/`traceBounded`/`memWkp0On_iff_zeroTrace` 等，约 500 行）已从
   `Trace.lean` 末尾迁到本文件（`TraceKernel.lean`，import `TraceACL`），
   已核查除 docstring 提及外没有其他文件在代码中引用这些名字；
2. **陈述限制到 `k = 1`**（`TODO(statement fixed)`，见上）；
3. **带边界值项的板层估计**（`TraceLayer2.lean`，零 `sorry`）：

   * `trace_layer_one_dim_trace_real` / `trace_layer_one_dim_trace`：
     `∫_a^{a+δ} |G|^q ≤ 2^{q-1} (δ |G a|^q + δ^q ∫_a^{a+δ} |G'|^q)`
     （**不要求** `G a = 0`，边界值单独成项）；
   * `trace_layer_param_le_trace`：沿保测参数化 `Φ` 的逐切片版本
     `∫_{Φ '' (T×(0,δ))} |g|^p ≤ 2^{p-1}(δ ∫_T |g(Φ(t,0))|^p + δ^p ∫_{Φ '' (T×(0,δ))} |W|^p)`；
   * `trace_layer_chart_le_trace`：`Φ = traceChartParam i e` 的特例；
4. **迹类为零的定量形式**（`TraceLayer2.trace_traceSmoothLp_tendsto_zero`）：
   `traceClass G u = 0` ⟹ 光滑逼近 `traceApproxData G hu` 的边界值在 `L^p(σ)` 中趋于 `0`。

**`⇐` 方向的精确剩余缺口**（三条，均为真命题，尚未形式化）：

**路线（本轮修正）**：不需要 `u` 本身的「法向零点」`F 0 = 0`（那要求迹的逐点边值，
比 `L^p(σ)` 收敛更强）。改走**光滑逼近 + 截断**路线：

* 取 `a_m := (traceApproxData G hu).1 m`（`C^∞`，各阶 `iterDeriv` 在 `L^p(U)` 中收敛到
  弱导数），由第 4 条得 `ε_m := ‖tr a_m‖_{L^p(σ)} → 0`；
* 取截断 `ζ_m ∈ C_c^∞(U)`：`ζ_m ≡ 1` 于 `{dist(·,∂U) ≥ 2δ_m}`、`tsupport ζ_m ⊆ U`、
  `‖∇ζ_m‖ ≤ C/δ_m`；则 `ζ_m a_m ∈ C_c^∞(U)`，故 `ζ_m a_m ∈ W^{1,p}_0(U)`；
* 取 `δ_m := ε_m + 1/(m+1)`，则 `δ_m → 0`，且
  `δ_m^{1-p} ε_m^p ≤ ε_m → 0`（`p > 1`；`p = 1` 时 `δ_m^0 ε_m = ε_m → 0`）；
* 于是 `‖ζ_m a_m - a_m‖_{W^{1,p}(U)} → 0`，与 `a_m → u` 合成得 `u ∈ W^{1,p}_0(U)`
  （用 `TraceACL.memWkp0On_of_tendsto` 或 `Approximation.exists_testFunction_approx_of_hasCompactSupport`）。

其中的分析核心正是**全局边界层估计**（第 3 条只给了单张坐标卡的原始形式）：

* **(i) 有限拉平覆盖与 Lebesgue 数**：由 `traceHyp.isC1Boundary`（逐点给出
  `i, e, r, f`，`e '' (U ∩ ball x r) = {f < yᵢ} ∩ ball (e x) r`）与
  `trace_isCompact_frontier` 抽有限子覆盖，得 `δ₀ > 0` 使
  `{dist(·,∂U) < δ₀} ⊆ ⋃ⱼ ball (xⱼ) (rⱼ/2)` 且最近边界点落在同一张卡内；
* **(ii) 单卡几何估计**：在 `y = e z` 坐标下（`e` 为线性等距，保测），对卡内光滑 `v`，
  由 `f` 在球上的 Lipschitz 常数 `L` 得包含关系
  `e(U ∩ ball x (r/2) ∩ {dist < δ}) ⊆ {f(y_t) < yᵢ < f(y_t) + (1+L)δ}`
  （因为 `h(y) = yᵢ - f(y_t)` 在 `∂U` 上为零、`|∇h| ≤ 1+L`），再用
  `trace_layer_param_le_trace`（`Φ` 取剪切 `(t,s) ↦ (t, f(t)+s)`，它保测且
  `∂_s (v∘Φ) = ∂ᵢ v ∘ Φ`）得
  `∫_{U ∩ ball x (r/2) ∩ {dist<δ}} |v|^p ≤ C (δ ∫_{∂U} |v|^p dσ + δ^p ∫_{U ∩ {dist<Cδ}} |∇v|^p)`；
  其中边界图上的积分用「投影是 `1`-Lipschitz」把 Lebesgue 测度下界转成 `ℋ^{n-1}` 下界
  （`LipschitzOnWith.hausdorffMeasure_image_le` 施于投影，配合
  `trace_hausdorffMeasure_eq_factor_inv_mul`），从而被 `‖tr v‖^p_{L^p(σ)}` 控制；
* **(iii) 截断构造**：`ζ_δ := ρ_{δ/4} * 1_{A_δ}`，`A_δ := {d > 2δ}`，
  `d := infDist (·) Uᶜ`（`1`-Lipschitz，`{d > 0} = U`），则 `ζ_δ` 光滑、
  `0 ≤ ζ_δ ≤ 1`、`ζ_δ ≡ 1` 于 `{dist ≥ 3δ}`、`tsupport ζ_δ ⊆ {d > 7δ/4} ⊆ U`、
  `‖∇ζ_δ‖ ≤ 4‖∇ρ‖_{L¹}/δ`；
* **(iv) 组装**：`‖u - ζ_m u‖` 的三项分别为
  `‖(1-ζ_m)∇u‖_{L^p(边界层)} → 0`（积分的绝对连续性）、
  `‖ζ_m (∇a_m - ∇u)‖ → 0`（逼近性）、
  `‖a_m ∇ζ_m‖^p ≤ (C/δ_m)^p ∫_{layer}|a_m|^p ≲ C^p (δ_m^{1-p} ε_m^p + ∫_{layer}|∇a_m|^p) → 0`
  （用 (ii) 的层估计与第 4 条）。

以上 (i)–(iv) 是本定理**唯一**剩余的工作；第 3 条已把 (ii) 的一元/参数化核心证完，
第 4 条已把 `traceClass = 0` 的定量内容证完。

**本轮新增（`TraceLayer3.lean`，663 行，零 `sorry`，已加入 `Chapter5.lean` 的 import）**：
第 3 步（截断 `ζ_δ`）与第 1 步（有限覆盖 + Lebesgue 数）已完成：

* `traceBndDist`（`= infDist · Uᶜ`，`1`-Lipschitz，`{d > 0} = U`）及其磨光
  `traceBndDistSmooth`（`C^∞`、`|d_ε - d| ≤ 2ε`、`1`-Lipschitz，
  经抽象核 `traceConv` 陈述以避免展开巨大的磨光核项）；
* `traceCutoff U δ hδ = τ (d_ε/δ - 1)`（`ε = δ/4`、`τ = Real.smoothTransition`）：
  `0 ≤ ζ ≤ 1`、`ζ ≡ 1` 于 `{d ≥ 3δ}`、`ζ ≡ 0` 于 `{d ≤ δ/2}`、`tsupport ζ ⊆ U`、
  `HasCompactSupport`、`‖∇ζ‖ ≤ L_τ/δ`（`L_τ` 为 `τ` 的 Lipschitz 常数，
  由 `exists_deriv_smoothTransition_abs_le` + 一元中值定理给出
  `exists_smoothTransition_lipschitz`）；
* `traceChartCover`（`∂U` 的有限 `C¹` 坐标卡族）、存在性 `trace_exists_chartCover`
  （由 `trace_isCompact_frontier` + `IsCompact.elim_finite_subcover`）、
  Lebesgue 数 `delta₀`（`delta₀_pos`、`delta₀_le : δ₀ ≤ r_j/2`）与覆盖引理
  `layer_cover`（`x ∈ U`、`d x < δ ≤ δ₀` ⟹ `x ∈ ball (x_j) (r_j)`），
  以及所需的几何引理 `trace_exists_frontier_le_dist`
  （开集内一点 `x` 与 `Uᶜ` 一点 `y` 的线段上有边界点 `y'`，`dist x y' ≤ dist x y`）。

**仍缺（第 2 步与最终组装）**：

(a) **单卡层估计**：在 `y = e z` 坐标下把 `U ∩ ball x (r/2) ∩ {d < δ}` 与
    `{f(y_t) < y_i < f(y_t) + (1+L)δ}` 比较，用剪切 `(t,s) ↦ (t, f(t)+s)` 的保测性把
    `TraceLayer2.trace_layer_param_le_trace` 用于**图上**的板层（现有
    `trace_layer_chart_le_trace` 只覆盖超平面上的板层），并把图上的 `ℒ^{n-1}` 积分
    抬成 `ℋ^{n-1}` 下界（「投影 `1`-Lipschitz」：
    `trace_lintegral_frontier_chart_le_uniform` 给出的是相反方向 `σ ≤ C·ℒ`）；
(b) **全局求和 + 组装**：`a_m := (traceApproxData G hu).1 m`、
    `ε_m := ‖tr a_m‖_{L^p(σ)}`（`trace_traceSmoothLp_tendsto_zero`）、
    `δ_m := ε_m + 1/(m+1)`、`v_m := ζ_{δ_m} a_m`，
    用 `hardySharp_memWkp0On_of_hasCompactSupport` 得 `v_m ∈ W^{1,p}_0(U)`，
    再用 `TraceACL.memWkp0On_of_tendsto` 取极限。

**本轮新增（`TraceLayer4.lean`，500 行，零 `sorry`，已加入 `Chapter5.lean` 的 import）**：
第 2 项（`ℒ^{n-1} → ℋ^{n-1}` 的**下界**）已完成；第 1 项的参数化与一半几何部件已完成；
第 3 项所需的测度论引理已完成。

* `traceProjCoord`（去掉第 `i` 个坐标的投影）：`traceProjCoord_lipschitzWith`（`1`-Lipschitz）、
  `traceProjCoord_graphParam`（`π ∘ γ = id`）；
* `trace_map_graphParam_le_hausdorff`：**测度层面的下界** `γ_* ℒ^m ≤ c · ℋ^m`
  （`c = traceHausdorffFactor m`）。证明只用 `π ∘ γ = id`、`π` 的 `1`-Lipschitz 性与
  `trace_hausdorffMeasure_eq_factor_inv_mul`，**不需要** `f` 的导数信息，也不需要 `f`
  沿法向不变；
* `trace_lintegral_graphParam_le_hausdorff`：**积分层面的下界**，对一切可测 `h ≥ 0` 成立
  （比逐点比较强）；
* `trace_lintegral_isometry_image`：等距变换下 `ℋ^d` 的积分不变；
* **`trace_lintegral_chart_ge_surface`（第 2 项的结论）**：
  `∫_{γ⁻¹'(graph ∩ ball)} h (e.symm ∘ γ) dℒ^m ≤ c · ∫_{∂U ∩ ball x r} h dσ`。
  这正是边界项所需的方向；与已有的 `trace_lintegral_frontier_chart_le_uniform`
  （相反方向）合起来给出同一张卡内 `σ` 与图像参数测度的等价；
* **第 1 项的参数化核心**：`traceShear`（`(t,s) ↦ (t, F t + s)`）及其
  `measurePreserving_traceShear`（Tonelli + `measure_preimage_add`）、
  `traceGraphChartParam = traceChartParam i e ∘ traceShear`（保测、双向互逆、可测）、
  `traceGraphChartParam_zero`（`s = 0` 落在边界图像 `e.symm ∘ γ` 上）、
  `trace_layer_graphChart_le_trace`（把 `trace_layer_param_le_trace` 实例化到图上板层）；
* **第 1 项的几何包含（一半）**：`traceGraphChartParam_image_subset`
  （`Φ '' (T × (0,δ)) ⊆ U ∩ ball x r`，需 `δ ≤ r/2`）；
* **第 3 项所需的测度论引理**：`trace_lintegral_antitone_tendsto_zero`
  （递减到零测集的集列上 `∫⁻` 趋于零；由 lintegral 的绝对连续性
  `exists_pos_setLIntegral_lt_of_measure_lt` 与测度的上连续性
  `tendsto_measure_iInter_atTop` 拼成）。

**仍缺（精确清单，按难度排序）**：

1. **第 1 项的反向几何包含**（唯一的硬几何估计）：
   `U ∩ ball x (r/4) ∩ {d < δ} ⊆ Φ '' (T × (0, (1+L)δ))`，其中 `L` 是 `f` 在
   `closedBall 0 (‖e x‖+r)` 上的 Lipschitz 常数（`trace_exists_lipschitzOnWith_closedBall`）、
   `T = γ ⁻¹' ({yᵢ = f y} ∩ ball (e x) (r/2))`、`Φ = traceGraphChartParam i e F`
   （`F t = f (bndPoint i 0 t)`）。核心是**定量比较**
   `|yᵢ - f y| ≤ (1+L) d z`（`y = e z`）：对 `w ∈ ∂U` 用 `e w ∈ {yᵢ = f y}` 得
   `|yᵢ - f y| ≤ |yᵢ - (e w)ᵢ| + L‖e w - y‖ ≤ (1+L) dist(z,w)`，再对 `w` 取下确界；
   其中 `d z = infDist z (frontier U)` 由 `trace_exists_frontier_le_dist` 得到
   （`U` 开时 `{d > 0} = U`，且 `infDist z Uᶜ = infDist z (frontier U)`）。
   有了它，`trace_layer_graphChart_le_trace` 的左端就覆盖整个板层。
2. **第 1 项的光滑性假设**：对 `g ∈ C¹`（应用中 `g = a_m ∈ C^∞`）验证
   `trace_layer_graphChart_le_trace` 的三个假设 `hac`/`hderiv`/`hLq`：
   `s ↦ g (e.symm (γ t + s • e.symm (bndAxisDir i)))` 是 `C¹`（链式法则，
   用 `trace_absolutelyContinuousOnInterval_of_contDiff`），其导数等于
   `fderiv g (Φ(t,s)) (e.symm (bndAxisDir i))`（取作 `W`）；再用
   `(m+1)^{p-1}` 型的等价把它换成 `∑_j |∂_j g|`（与 `trace_param_le_interior_delta`
   的右端一致，便于第 3 项取极限）。
3. **第 3 项的组装**：把单卡估计在 `traceChartCover` 的有限覆盖上求和
   （`traceChartCover.layer_cover`、`delta₀`、`trace_lintegral_le_sum_cover`），得到
   `δ^{-p} ∫_{U ∩ {d<δ}} |a_m|^p ≤ C (δ^{1-p} ε_m^p + ∫_{U ∩ {d<Cδ}} |∇a_m|^p)`
   （`ε_m = ‖tr a_m‖_{L^p(σ)}`，由 `trace_traceSmoothLp_tendsto_zero` 给出 `ε_m → 0`），
   再用 `trace_lintegral_antitone_tendsto_zero` 处理第二项，按 `δ_m := ε_m + 1/(m+1)`
   收紧，最后用 `hardySharp_memWkp0On_of_hasCompactSupport` 得
   `v_m = ζ_{δ_m} a_m ∈ W^{1,p}_0(U)` 并用 `TraceACL.memWkp0On_of_tendsto` 取极限。
4. **`k ≥ 2` 的 (1)(2) 唯一性**（`C^k(Ū)` 在 `W^{k,p}(U)` 中的稠密性）——
   与原陈述限制到 `k = 1` 的说明一致。

**2026-11-29 第三轮（`TraceLayer5.lean`，641 行，零 `sorry`，已加入 `Chapter5.lean` 的 import）**：
上面第 1、2 项与第 3 项的**全部解析/几何输入**已完成：

* **第 1 项（反向几何包含）**：`traceGraphChartParam_image_subset_rev` ——
  `U ∩ ball x ρ ∩ {d<δ} ⊆ Φ '' (T × (1+L)δ)`；核心的定量比较
  `|yᵢ - f y| ≤ (1+L) dist(z,w)` 由最近边界点 `w`（`trace_exists_frontier_le_dist`）、
  坐标差估计（`PiLp.norm_apply_le`）与 `f` 在闭球上的 Lipschitz 性拼成；
* **第 2 项（光滑性验证）**：`traceGraphNormalDir`、`traceGraphChartParam_affine`
  （`Φ(t,s) = Φ(t,0) + s • e.symm eᵢ`）、`trace_deriv_graphChartParam`
  （`deriv (g ∘ Φ(t,·)) s = fderiv g (Φ(t,s)) (e.symm eᵢ)`，由 `trace_deriv_affine_comp`）、
  `trace_layer_graphChart_hyp`（`hac`/`hderiv`/`hLq` 对 `C¹` 的 `g` **自动成立**）；
* **第 3 项的边界层估计（全部）**：`traceChart_image_frontier_restrict`、
  `traceChart_image_U_restrict`（坐标卡半径缩小）、
  `traceGraphChartParam_image_subset'`（板层落在 `U ∩ ball x r` 内，`τ`/`Δ` 参数版）、
  `traceJetDensity`（`Σ_j |∂_j g|^p`）、
  `trace_lintegral_layer_chart_le`（**单卡**边界层估计）、
  `traceChartCover.layer_cover_sharp`（`dist x x_j < δ + r_j/2`，无需 Lebesgue 数）、
  `trace_lintegral_layer_le_sum`（有限覆盖求和）、
  `trace_lintegral_layer_le`（**全局**边界层估计，逐卡常数求和的形式）。

**仍缺（第 3 项的**最后一段**：截断 + 取极限）**：由全局估计得到
`v_m = ζ_{δ_m} a_m`（`δ_m := ε_m + 1/(m+1)`、`ε_m := ‖tr a_m‖_{L^p(σ)}`）满足
`v_m ∈ W^{1,p}_0(U)` 且 `v_m → u` 于 `W^{1,p}(U)`，再用 `TraceACL.memWkp0On_of_tendsto`
收尾。需要两条新管道：

* (a) **乘积法则**：`ζ_δ u ∈ W^{1,p}(U)`。`Product.HasWeakDeriv.mul_left` 与
  `WeakDerivOn.extHasWeakDerivOn.hasWeakDeriv_mul` 已给出**全局**弱导数
  `ζ g_j + (∂_j ζ) u`，还缺两条转换：「`MemWkpOn` ⇒ `U` 上的局部弱导数
  `extHasWeakDerivOn`」与「`MemLp` ⇒ `LocallyIntegrableOn`」；
* (b) **除以 `δ^p` 并取极限**：把 `trace_lintegral_layer_le` 的两端乘以
  `(ofReal (δ^p))⁻¹`（`ENNReal.ofReal_inv_of_pos` + `ENNReal.inv_mul_cancel`），
  第一项用 `δ_m^{1-p} ε_m^p ≤ ε_m → 0`（`p > 1`；`p = 1` 时 ≤ `ε_m`），
  第二项用 `trace_lintegral_antitone_tendsto_zero`。
 -/
theorem traceOperatorCore_kernel {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (T : traceOperatorCore p k U) (hk : k = 1) (hp : p ≠ ⊤)
    (u : traceRn n → ℝ) (hu : MemWkpOn p k U u) :
    (MemWkp0On p k U u ↔
      ∀ is : MultiIndex n, is.length ≤ k - 1 → T.toFun u is =ᵐ[traceSurfaceMeasure U] 0) := by
  constructor
  · intro hu0
    exact traceOperatorCore_kernel_forward h T u hu hu0
  · intro h0
    subst hk
    cases n with
    | zero =>
        exact memWkp0On_of_memWkpOn_zero hu
    | succ m =>
        have hG : traceClass (traceGeo_of_hyp h hp) u = 0 :=
          traceClass_eq_zero_of_toFun_eq_zero (traceGeo_of_hyp h hp) T hu (h0 [] (by simp))
        exact memWkp0On_of_traceClass_eq_zero (traceGeo_of_hyp h hp) hu hG

/-- 由「线性 + 有界」部分与核刻画公理拼出完整的迹算子数据。 -/
def traceOperatorDataOfCore {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (T : traceOperatorCore p k U) (hk : k = 1) :
    traceOperatorData p k U where
  toFun := T.toFun
  congr_ae := T.congr_ae
  map_add := T.map_add
  map_smul := T.map_smul
  bound := T.bound
  eq_of_memCkUpTo := T.eq_of_memCkUpTo
  kernel := fun hp u hu => traceOperatorCore_kernel h T hk hp u hu

/-- 由「线性 + 有界」定理 `traceOperatorCore_nonempty` 选出的核心数据。

这是 `traceOperator` 的**唯一**依赖：`traceOperator_congr_ae`、`traceOperator_add`、
`traceOperator_smul`、`traceOperator_zero`、`traceBounded`、`trace_eq_of_contDiff`
都只用这一条定理，**不**依赖核刻画公理 `traceOperatorCore_kernel`。 -/
noncomputable def traceOperatorCoreOf {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤) : traceOperatorCore p k U :=
  Classical.choice (traceOperatorCore_nonempty h hk hptop)

/-- **迹定理（存在性部分）**：`theorem:ch05-零迹函数`（Evans §5.5，
`theorem:ch05-零迹函数-一般`）。

在 `k = 1`、`p ≠ ⊤` 下，设 `U ⊆ ℝⁿ` 有界开且 `∂U` 是 `C¹` 的，则在边界曲面测度
`σ = ℋ^{n-1}⌊∂U` 下存在满足 (1)(2)(3) 的迹算子 `T_k`。

**本轮状态**：(1)(2) 已由 `traceOperatorCore_nonempty` **无条件证明**；(3) 的 `⇒` 方向
（`W^{k,p}_0(U) ⊆ ker T_k`）已由 `traceOperatorCore_kernel_forward` **无条件证明**，
(3) 的 `⇐` 方向已由 `TraceLayer7`–`TraceLayer11`
（截断 `ζ_δ u` 与全局边界层估计）**无条件证明**（`memWkp0On_of_traceClass_eq_zero`）。 -/
theorem traceOperatorData_nonempty {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤) :
    Nonempty (traceOperatorData p k U) :=
  ⟨traceOperatorDataOfCore h (traceOperatorCoreOf h hk hptop) hk⟩

/-- 由迹定理选出的迹算子数据（`traceOperatorData_nonempty` 的 `Classical.choice`）。 -/
noncomputable def traceOperatorDataOf {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤) : traceOperatorData p k U :=
  traceOperatorDataOfCore h (traceOperatorCoreOf h hk hptop) hk

/-- **迹算子 `T_k`**（`theorem:ch05-零迹函数`）。

`traceOperator h hk hptop u is` 是 `u` 沿多指标 `is` 的弱导数在 `∂U` 上的迹
（`σ = ℋ^{n-1}⌊∂U`）；作为 `∂U` 上的 `L^p(σ)` 函数它只在 `σ`-a.e. 意义下确定。
按 Evans 的记法 `T_k u = (T u, T(D^{e₁}u), …) = (D^α u|_{∂U})_{|α|≤k-1}`。 -/
noncomputable def traceOperator {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤) :
    (traceRn n → ℝ) → MultiIndex n → traceRn n → ℝ :=
  (traceOperatorCoreOf h hk hptop).toFun

/-! ## 迹算子的性质（`k = 1`、`p ≠ ⊤`）

下面的性质按依赖关系分两组：

* `traceOperator_congr_ae`、`traceOperator_congr_ae_apply`、`traceOperator_add`、
  `traceOperator_smul`、`traceOperator_zero`、`traceBounded`、`trace_eq_of_contDiff`
  只依赖**「线性 + 有界」定理** `traceOperatorCore_nonempty`（经 `traceOperatorCoreOf`）；
* `memWkp0On_iff_zeroTrace`、`traceOperator_eq_zero_of_memWkp0On`、
  `trace_memWkp0On_of_zeroTrace` 额外依赖核刻画公理 `traceOperatorCore_kernel`。 -/

/-- 迹算子只依赖 `a.e.` 等价类（因此是 `W^{k,p}(U)` 上良定义的算子）。 -/
theorem traceOperator_congr_ae {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤) {u v : traceRn n → ℝ}
    (huv : u =ᵐ[volume.restrict U] v) :
    traceOperator h hk hptop u = traceOperator h hk hptop v :=
  (traceOperatorCoreOf h hk hptop).congr_ae huv

/-- 迹算子只依赖 `a.e.` 等价类（逐分量版本）。 -/
theorem traceOperator_congr_ae_apply {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤) {u v : traceRn n → ℝ}
    (huv : u =ᵐ[volume.restrict U] v) (is : MultiIndex n) :
    traceOperator h hk hptop u is =ᵐ[traceSurfaceMeasure U]
      traceOperator h hk hptop v is := by
  rw [traceOperator_congr_ae h hk hptop huv]

/-- 迹算子的线性性（加法）。 -/
theorem traceOperator_add {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤)
    {u v : traceRn n → ℝ} (hu : MemWkpOn p k U u) (hv : MemWkpOn p k U v) :
    traceOperator h hk hptop (u + v) = traceOperator h hk hptop u + traceOperator h hk hptop v :=
  (traceOperatorCoreOf h hk hptop).map_add hu hv

/-- 迹算子的线性性（数乘）。 -/
theorem traceOperator_smul {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤) (c : ℝ) {u : traceRn n → ℝ}
    (hu : MemWkpOn p k U u) :
    traceOperator h hk hptop (c • u) = c • traceOperator h hk hptop u :=
  (traceOperatorCoreOf h hk hptop).map_smul c hu

/-- 零函数的迹为零。 -/
theorem traceOperator_zero {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤) :
    traceOperator h hk hptop (0 : traceRn n → ℝ) = 0 := by
  have h0 := traceOperator_smul h hk hptop (0 : ℝ) (memWkpOn_zero p k U)
  simpa using h0

/-- **(2) 迹估计**（`eq:ch05-一般零迹-迹估计`）：

存在只依赖于 `n, k, p, U` 的常数 `C`，使得对每个 `u ∈ W^{k,p}(U)`，
`‖T_k u‖ ≤ C‖u‖_{W^{k,p}(U)}`。 -/
theorem traceBounded {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u : traceRn n → ℝ) (hu : MemWkpOn p k U u),
      traceTupleENorm p k U (traceOperator h hk hptop u) ≤ C * wkpENorm p k U u hu :=
  (traceOperatorCoreOf h hk hptop).bound

/-- **(1)**：`u ∈ C^k(Ū)` 时，迹算子与经典的逐点边值一致
（`theorem:ch05-零迹函数` (1)，`eq:ch05-证明-Ck一致`）：

`T_k u = (D^α u|_{∂U})_{|α|≤k-1}`，两边都理解为 `∂U` 上 `σ`-a.e. 相等。 -/
theorem trace_eq_of_contDiff {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤) {u : traceRn n → ℝ}
    (hu : traceMemCkUpTo k U u) {is : MultiIndex n} (his : is.length ≤ k - 1) :
    traceOperator h hk hptop u is =ᵐ[traceSurfaceMeasure U] iterDeriv u is :=
  (traceOperatorCoreOf h hk hptop).eq_of_memCkUpTo u hu is his

/-- **(3) 核刻画**（`theorem:ch05-零迹函数` (3)，`eq:ch05-一般零迹-核`）：

`1 ≤ p < ∞` 时，`u ∈ W^{k,p}_0(U)` 当且仅当它的迹 `T_k u` 在 `∂U` 上 `σ`-a.e. 为零。

其中 `⇒` 方向不依赖核刻画公理，可直接由 `traceOperatorCore_kernel_forward` 得到
（见 `traceOperator_eq_zero_of_memWkp0On` 的新证明）；只有 `⇐` 方向用到该公理。 -/
theorem memWkp0On_iff_zeroTrace {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤)
    {u : traceRn n → ℝ} (hu : MemWkpOn p k U u) :
    MemWkp0On p k U u ↔
      ∀ is : MultiIndex n, is.length ≤ k - 1 →
        traceOperator h hk hptop u is =ᵐ[traceSurfaceMeasure U] 0 :=
  traceOperatorCore_kernel h (traceOperatorCoreOf h hk hptop) hk hptop u hu

/-- `W^{k,p}_0(U) ⊆ ker T_k`（`eq:ch05-证明-包含1`，Step 6）。 -/
theorem traceOperator_eq_zero_of_memWkp0On {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤) {u : traceRn n → ℝ}
    (hu : MemWkp0On p k U u) :
    ∀ is : MultiIndex n, is.length ≤ k - 1 →
      traceOperator h hk hptop u is =ᵐ[traceSurfaceMeasure U] 0 :=
  traceOperatorCore_kernel_forward h (traceOperatorCoreOf h hk hptop) u
    hu.toMemWkpOn hu

/-- `ker T_k ⊆ W^{k,p}_0(U)`（`eq:ch05-证明-包含2`，Step 7）。 -/
theorem trace_memWkp0On_of_zeroTrace {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤)
    {u : traceRn n → ℝ} (hu : MemWkpOn p k U u)
    (h0 : ∀ is : MultiIndex n, is.length ≤ k - 1 →
      traceOperator h hk hptop u is =ᵐ[traceSurfaceMeasure U] 0) :
    MemWkp0On p k U u :=
  (memWkp0On_iff_zeroTrace h hk hptop hu).mpr h0

end LeanProject.PDE

