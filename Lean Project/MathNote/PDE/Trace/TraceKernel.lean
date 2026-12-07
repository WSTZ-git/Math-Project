import MathNote.PDE.Trace.TraceACL
import MathNote.PDE.Trace.TraceLayer2
import MathNote.PDE.Trace.TraceLayer11

/-!
# 迹核刻画 `traceOperatorCore_kernel` 及其下游（自 `Trace.lean` 末尾迁出）

本文件原为 `Trace.lean` 末尾的一段。迁移原因：核刻画的 `⇐` 方向需要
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

/-! ## (1)(2) 唯一决定迹算子：与规范迹 `traceClass` 的对齐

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

/-- **(3) 核刻画**：`theorem:ch05-零迹函数-一般` 的 (3)，即 `eq:ch05-一般零迹-核`：
`1 ≤ p < ∞` 时 `u ∈ W^{k,p}_0(U) ⟺ T_k u = 0` 于 `∂U` 上 `σ`-`a.e.`。

两个方向都已证明，且都不用 Gauss–Green、不用面积公式：

* `⇒`（`W^{k,p}_0(U) ⊆ ker T_k`）：`traceOperatorCore_kernel_forward`（本文件开头）；
* `⇐`（`ker T_k ⊆ W^{k,p}_0(U)`）：先由 (1)(2) 唯一决定 `T`
  （`traceOperatorCore_toFun_nil_ae_eq_traceClass`），把假设化为规范迹 `traceClass` 为零
  （`traceClass_eq_zero_of_toFun_eq_zero`），再走「光滑逼近 + 截断 `ζ_δ u` + 全局边界层
  估计 + 取极限」：拉平覆盖与层估计见 `TraceLayer.lean`–`TraceLayer11.lean`，收尾的
  `memWkp0On_of_traceClass_eq_zero` 在 `TraceLayer11.lean`。

**编码层登记**：本定理及其下游（`traceOperatorDataOfCore`/`traceOperator`/
`traceBounded`/`memWkp0On_iff_zeroTrace` 等）从 `Trace.lean` 末尾迁到本文件
（import `TraceACL`），以解开 `Trace.lean → TraceLayer → NormalACL → TraceACL` 的
import 环；搬迁后无其他文件在代码中引用旧位置的名字。

TODO(statement fixed): 陈述限制到 `k = 1`、`p ≠ ⊤`。`k ≥ 2` 的同一核刻画在
`Ch05/S05r_End.lean` 的 `memWkp0On_iff_traceOperator_eq_zero` 中给出，那里的输入是
任一 `T : traceOperatorCore p k U`、`IsCkBoundary U k` 与笔记 Step 2 引用的曲面面积公式
（`SurfaceAreaFormula`）；`p = ⊤` 的核刻画按笔记本身不成立
（反例见 `remark:ch05-pinfty零迹反例`）。 -/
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

/-- **迹定理（存在性部分）**：`theorem:ch05-零迹函数-一般`（Evans §5.5，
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

/-- **迹算子 `T_k`**（`theorem:ch05-零迹函数-一般`）。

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
（`theorem:ch05-零迹函数-一般` (1)，`eq:ch05-证明-Ck一致`）：

`T_k u = (D^α u|_{∂U})_{|α|≤k-1}`，两边都理解为 `∂U` 上 `σ`-a.e. 相等。 -/
theorem trace_eq_of_contDiff {p : ℝ≥0∞} {k : ℕ} {U : Set (traceRn n)}
    (h : traceHyp p k U) (hk : k = 1) (hptop : p ≠ ⊤) {u : traceRn n → ℝ}
    (hu : traceMemCkUpTo k U u) {is : MultiIndex n} (his : is.length ≤ k - 1) :
    traceOperator h hk hptop u is =ᵐ[traceSurfaceMeasure U] iterDeriv u is :=
  (traceOperatorCoreOf h hk hptop).eq_of_memCkUpTo u hu is his

/-- **(3) 核刻画**（`theorem:ch05-零迹函数-一般` (3)，`eq:ch05-一般零迹-核`）：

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

