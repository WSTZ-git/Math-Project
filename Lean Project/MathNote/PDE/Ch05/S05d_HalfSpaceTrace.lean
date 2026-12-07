import MathNote.PDE.Ch05.S05c_ZeroTraceK

/-!
# §5.5 半空间迹算子 `T_m^+` 与 (iii)`⊇` 的 Step 7 归纳

对应 LaTeX：`contents/Chapter-05/section-05.tex`

* 第 327–349 行：`X_m := \overline{C^m_c(\overline{ℝⁿ₊})}^{W^{m,p}(ℝⁿ₊)}` 与半空间迹算子
  `T_m^+ v := (D^α v(·,0))_{|α|≤m-1}`，估计 `eq:ch05-证明-半空间迹估计`
  `‖T_m^+ v‖ ≤ C_m^+ ‖v‖_{W^{m,p}(ℝⁿ₊)}`；
* 第 641–666 行：Step 7 的归纳（`eq:ch05-证明-高阶零迹`）。

## 编码约定

`C^m_c(\overline{ℝⁿ₊})` 中的函数在 Lean 里取「整体 `C^∞`、紧支撑」的函数的**限制**：
半空间上的 `C^m_c` 函数经 Whitney 扩张可写成这种限制，故两种描述给出同一个闭包。
逼近序列取 `C^∞_c(ℝⁿ)`，便于直接套用库内的半空间迹不等式 `traceHalfSpaceEstimate`
（它要求 `C^∞`）。

`T_m^+` 落在 `∏_{|α|≤m-1} L^p({xᵢ = 0}; ℋⁿ⁻¹)`，逐分量由逼近序列的边界迹在
`L^p` 中的极限给出（`tmPlus`）。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 3200000
set_option linter.unusedVariables false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 若干工具 -/

/-- **光滑函数的 `W^{1,p}` 半范数就是经典导数的 `Lᵖ` 之和**。 -/
theorem wkpENorm_one_eq_sum_of_contDiff {p : ℝ≥0∞} {U : Set (traceRn n)}
    {g : traceRn n → ℝ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (h : MemWkpOn p 1 U g) :
    wkpENorm p 1 U g h
      = ∑ t ∈ listsUpTo (n := n) 1, eLpNorm (iterDeriv g t) p (volume.restrict U) := by
  have h1 : wkpENorm p 1 U g h
      = ∑ t ∈ (listsUpTo (n := n) 1).attach,
          eLpNorm (iterDeriv g t.1) p (volume.restrict U) := by
    rw [wkpENorm]
    exact Finset.sum_congr rfl (fun t _ => eLpNorm_congr_ae (ae_restrict_of_ae
      ((Classical.choose_spec (h t.1 (mem_listsUpTo.mp t.2))).1.ae_eq
        (hasWeakDerivMulti_iterDeriv hg t.1))))
  rw [h1]
  exact Finset.sum_attach (s := listsUpTo (n := n) 1)
    (f := fun t => eLpNorm (iterDeriv g t) p (volume.restrict U))

/-- **迭代导数对减法线性**（不依赖 `Trace.lean` 中的 `[NeZero n]` 分节）。 -/
theorem iterDeriv_sub' {u v : traceRn n → ℝ} (is : MultiIndex n)
    (hu : ContDiff ℝ (↑(⊤ : ℕ∞)) u) (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) :
    iterDeriv (u - v) is = fun x => iterDeriv u is x - iterDeriv v is x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      funext x
      simp only [iterDeriv_cons, ih]
      change (fderiv ℝ ((iterDeriv u is) - (iterDeriv v is)) x) (EuclideanSpace.single i 1)
        = (fderiv ℝ (iterDeriv u is) x) (EuclideanSpace.single i 1)
          - (fderiv ℝ (iterDeriv v is) x) (EuclideanSpace.single i 1)
      rw [fderiv_sub ((contDiff_iterDeriv hu is).differentiable (by simp)).differentiableAt
        ((contDiff_iterDeriv hv is).differentiable (by simp)).differentiableAt]
      rfl

/-- `eLpNorm (f - g) ≤ eLpNorm (f - h) + eLpNorm (g - h)`。 -/
theorem eLpNorm_sub_le_add_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) {μ : Measure (traceRn n)}
    {f g h : traceRn n → ℝ} :
    eLpNorm (f - g) p μ ≤ eLpNorm (f - h) p μ + eLpNorm (g - h) p μ := by
  have heq : (f - g) = (f - h) + (-(g - h)) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  rw [heq]
  exact (eLpNorm_add_le hp1).trans_eq (by rw [eLpNorm_neg])

/-- 有限个趋于零的序列之和趋于零。 -/
theorem tendsto_finset_sum_zero {ι ι' : Type*} {l : Filter ι'} (s : Finset ι)
    {f : ι' → ι → ℝ≥0∞} (h : ∀ i ∈ s, Tendsto (fun j => f j i) l (nhds 0)) :
    Tendsto (fun j => ∑ i ∈ s, f j i) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      have h1 : Tendsto (fun j => f j a) l (nhds 0) := h a (Finset.mem_insert_self a s)
      have h2 : Tendsto (fun j => ∑ i ∈ s, f j i) l (nhds 0) :=
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using h1.add h2

/-- **有限常数倍的极限**：`c < ⊤`、`f j → 0` 时 `c * f j → 0`。 -/
theorem tendsto_const_mul_zero {ι : Type*} {l : Filter ι} {c : ℝ≥0∞} (hc : c < ⊤)
    {f : ι → ℝ≥0∞} (hf : Tendsto f l (nhds 0)) :
    Tendsto (fun j => c * f j) l (nhds 0) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, c ≤ N := by
    refine ⟨⌈c.toNNReal⌉₊, ?_⟩
    rw [← ENNReal.coe_toNNReal hc.ne]
    exact_mod_cast Nat.le_ceil c.toNNReal
  have hNt : Tendsto (fun j => (N : ℝ≥0∞) * f j) l (nhds 0) := by
    have hEq : (fun j => (N : ℝ≥0∞) * f j) = fun j => ∑ _k ∈ Finset.range N, f j := by
      funext j
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hEq]
    exact tendsto_finset_sum_zero _ (fun k _ => hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hNt
    (fun j => bot_le) (fun j => ?_)
  gcongr

/-! ## 2. 半空间迹估计：逐多指标形式 -/

/-- **半空间迹估计（`C^∞_c` 形式，逐多指标）**：
存在常数 `C`，使对一切 `m ≥ 1`、`|is| ≤ m-1` 与 `C^∞` 紧支撑的 `φ`，

`‖D^{is}φ|_{xᵢ=0}‖_{Lᵖ} ≤ C ∑_{|γ|≤m} ‖D^γφ‖_{Lᵖ(ℝⁿ₊)}`。

这是笔记第 331–336 行的 `C^∞_c` 版本（原文对 `v ∈ C^m_c` 写，Lean 侧用 `C^∞_c`
逼近序列，见文件头说明）。 -/
theorem exists_traceHalfSpace_bound {p : ℝ≥0∞} (hp1 : 1 ≤ p) (i : Fin n) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (is : MultiIndex n), is.length ≤ m - 1 →
      ∀ (φ : traceRn n → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
        eLpNorm (iterDeriv φ is) p (traceHyperplaneMeasure i)
          ≤ C * ∑ γ ∈ listsUpTo (n := n) m,
              eLpNorm (iterDeriv φ γ) p (volume.restrict (traceHalfSpaceAt i)) := by
  classical
  obtain ⟨C₀, hC₀top, hC₀⟩ := traceHalfSpaceEstimate (n := n) hp1 i
  refine ⟨C₀ * ((listsUpTo (n := n) 1).card : ℝ≥0∞), ENNReal.mul_lt_top hC₀top
    (ENNReal.natCast_lt_top _), ?_⟩
  intro m hm is his φ hφ hc
  have hφis : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv φ is) := contDiff_iterDeriv hφ is
  have hcis : HasCompactSupport (iterDeriv φ is) := hasCompactSupport_iterDeriv hc is
  have hW : MemWkpOn p 1 (traceHalfSpaceAt i) (iterDeriv φ is) :=
    memWkpOn_of_contDiff_of_hasCompactSupport hφis hcis p 1 _
  -- 第一步：`Trace.traceHalfSpaceEstimate` + 半范数的显式形式
  have hstep1 : eLpNorm (iterDeriv φ is) p (traceHyperplaneMeasure i)
      ≤ C₀ * ∑ t ∈ listsUpTo (n := n) 1,
          eLpNorm (iterDeriv (iterDeriv φ is) t) p
            (volume.restrict (traceHalfSpaceAt i)) := by
    have h := hC₀ _ hφis hcis
    rw [wkpENorm_one_eq_sum_of_contDiff hφis hW] at h
    exact h
  -- 第二步：`D^t D^{is}φ = D^{t ++ is}φ`，并换成 `W^{m,p}` 半范数
  have hstep2 : ∑ t ∈ listsUpTo (n := n) 1,
        eLpNorm (iterDeriv (iterDeriv φ is) t) p
          (volume.restrict (traceHalfSpaceAt i))
      ≤ ((listsUpTo (n := n) 1).card : ℝ≥0∞) *
          ∑ γ ∈ listsUpTo (n := n) m,
            eLpNorm (iterDeriv φ γ) p (volume.restrict (traceHalfSpaceAt i)) := by
    have hterm : ∀ t ∈ listsUpTo (n := n) 1,
        eLpNorm (iterDeriv (iterDeriv φ is) t) p
          (volume.restrict (traceHalfSpaceAt i))
          ≤ ∑ γ ∈ listsUpTo (n := n) m,
              eLpNorm (iterDeriv φ γ) p (volume.restrict (traceHalfSpaceAt i)) := by
      intro t ht
      rw [← otherSpaces.iterDeriv_append φ t is]
      have hlen : (t ++ is).length ≤ m := by
        rw [List.length_append]
        have ht1 : t.length ≤ 1 := mem_listsUpTo.mp ht
        omega
      exact Finset.single_le_sum (f := fun γ => eLpNorm (iterDeriv φ γ) p
        (volume.restrict (traceHalfSpaceAt i))) (fun _ _ => by positivity)
        (mem_listsUpTo.mpr hlen)
    calc ∑ t ∈ listsUpTo (n := n) 1,
          eLpNorm (iterDeriv (iterDeriv φ is) t) p (volume.restrict (traceHalfSpaceAt i))
        ≤ ∑ _t ∈ listsUpTo (n := n) 1,
            ∑ γ ∈ listsUpTo (n := n) m,
              eLpNorm (iterDeriv φ γ) p (volume.restrict (traceHalfSpaceAt i)) :=
          Finset.sum_le_sum hterm
      _ = ((listsUpTo (n := n) 1).card : ℝ≥0∞) *
            ∑ γ ∈ listsUpTo (n := n) m,
              eLpNorm (iterDeriv φ γ) p (volume.restrict (traceHalfSpaceAt i)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc eLpNorm (iterDeriv φ is) p (traceHyperplaneMeasure i)
      ≤ C₀ * ∑ t ∈ listsUpTo (n := n) 1,
          eLpNorm (iterDeriv (iterDeriv φ is) t) p (volume.restrict (traceHalfSpaceAt i)) :=
        hstep1
    _ ≤ C₀ * (((listsUpTo (n := n) 1).card : ℝ≥0∞) *
          ∑ γ ∈ listsUpTo (n := n) m,
            eLpNorm (iterDeriv φ γ) p (volume.restrict (traceHalfSpaceAt i))) := by
        gcongr
    _ = C₀ * ((listsUpTo (n := n) 1).card : ℝ≥0∞) *
          ∑ γ ∈ listsUpTo (n := n) m,
            eLpNorm (iterDeriv φ γ) p (volume.restrict (traceHalfSpaceAt i)) := by
        rw [mul_assoc]

/-- 迹估计中的常数（`exists_traceHalfSpace_bound` 的 `Classical.choose`）。 -/
noncomputable def traceConst (p : ℝ≥0∞) (hp1 : 1 ≤ p) (i : Fin n) : ℝ≥0∞ :=
  Classical.choose (exists_traceHalfSpace_bound (n := n) hp1 i)

theorem traceConst_lt_top {p : ℝ≥0∞} (hp1 : 1 ≤ p) (i : Fin n) :
    traceConst p hp1 i < ⊤ :=
  (Classical.choose_spec (exists_traceHalfSpace_bound (n := n) hp1 i)).1

/-- **迹估计**（`eq:ch05-证明-半空间迹估计`）：逐多指标形式。 -/
theorem eLpNorm_iterDeriv_le_traceConst {p : ℝ≥0∞} (hp1 : 1 ≤ p) (i : Fin n)
    {m : ℕ} (hm : 1 ≤ m) {is : MultiIndex n} (his : is.length ≤ m - 1) {φ : traceRn n → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) :
    eLpNorm (iterDeriv φ is) p (traceHyperplaneMeasure i)
      ≤ traceConst p hp1 i * ∑ γ ∈ listsUpTo (n := n) m,
          eLpNorm (iterDeriv φ γ) p (volume.restrict (traceHalfSpaceAt i)) :=
  (Classical.choose_spec (exists_traceHalfSpace_bound (n := n) hp1 i)).2 m hm is his φ hφ hc

/-- 光滑紧支撑函数的 `W^{m,p}` 半范数和有限。 -/
theorem sum_eLpNorm_iterDeriv_lt_top {p : ℝ≥0∞} {m : ℕ} {i : Fin n}
    {φ : traceRn n → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) :
    ∑ γ ∈ listsUpTo (n := n) m,
        eLpNorm (iterDeriv φ γ) p (volume.restrict (traceHalfSpaceAt i)) < ⊤ := by
  refine ENNReal.sum_lt_top.mpr (fun γ _ => ?_)
  exact ((contDiff_iterDeriv hφ γ).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_iterDeriv hc γ)).mono_measure Measure.restrict_le_self

/-- **光滑紧支撑函数的边界迹属于 `L^p(∂)`。** -/
theorem memLp_iterDeriv_traceHyperplane {p : ℝ≥0∞} (hp1 : 1 ≤ p) (i : Fin n)
    {m : ℕ} (hm : 1 ≤ m) {is : MultiIndex n} (his : is.length ≤ m - 1) {φ : traceRn n → ℝ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) :
    MemLp (iterDeriv φ is) p (traceHyperplaneMeasure i) :=
  lt_of_le_of_lt (eLpNorm_iterDeriv_le_traceConst hp1 i hm his hφ hc)
    (ENNReal.mul_lt_top (traceConst_lt_top hp1 i)
      (sum_eLpNorm_iterDeriv_lt_top hφ hc))

/-! ## 3. `X_m` -/

/-- **`X_m` 的逼近序列**：`φ_j ∈ C^∞_c(ℝⁿ)`，其各阶导数在 `L^p(ℝⁿ₊)` 中收敛到
`v` 的对应弱导数（`eq:ch05-证明-vim收敛` 的抽象形式）。 -/
def XmAdmissible (p : ℝ≥0∞) (m : ℕ) (i : Fin n) (v : traceRn n → ℝ)
    (φ : ℕ → traceRn n → ℝ) : Prop :=
  (∀ j, ContDiff ℝ (↑(⊤ : ℕ∞)) (φ j) ∧ HasCompactSupport (φ j)) ∧
    ∀ is : MultiIndex n, is.length ≤ m → ∃ g : traceRn n → ℝ,
      HasWeakDerivMulti v is g ∧
        Tendsto (fun j => eLpNorm (fun x => iterDeriv (φ j) is x - g x) p
          (volume.restrict (traceHalfSpaceAt i))) atTop (nhds 0)

/-- **`X_m := \overline{C^m_c(\overline{ℝⁿ₊})}^{W^{m,p}(ℝⁿ₊)}`**（笔记第 329 行）。 -/
def MemXm (p : ℝ≥0∞) (m : ℕ) (i : Fin n) (v : traceRn n → ℝ) : Prop :=
  MemWkpOn p m (traceHalfSpaceAt i) v ∧ ∃ φ, XmAdmissible p m i v φ

theorem MemXm.mem {p : ℝ≥0∞} {m : ℕ} {i : Fin n} {v : traceRn n → ℝ}
    (h : MemXm p m i v) : MemWkpOn p m (traceHalfSpaceAt i) v := h.1

theorem MemXm.exists_seq {p : ℝ≥0∞} {m : ℕ} {i : Fin n} {v : traceRn n → ℝ}
    (h : MemXm p m i v) : ∃ φ, XmAdmissible p m i v φ := h.2

/-- **admissible 序列的导数在 `L^p(ℝⁿ₊)` 中收敛到 `cbJet`**。 -/
theorem XmAdmissible.tendsto_cbJet {p : ℝ≥0∞} {m : ℕ} {i : Fin n} {v : traceRn n → ℝ}
    {φ : ℕ → traceRn n → ℝ} (hφ : XmAdmissible p m i v φ)
    (hv : MemWkpOn p m (traceHalfSpaceAt i) v) {is : MultiIndex n} (his : is.length ≤ m) :
    Tendsto (fun j => eLpNorm (fun x => iterDeriv (φ j) is x - cbJet hv is x) p
      (volume.restrict (traceHalfSpaceAt i))) atTop (nhds 0) := by
  obtain ⟨g, hg, hlim⟩ := hφ.2 is his
  have hae : g =ᵐ[volume] cbJet hv is := hg.ae_eq (cbJet_spec hv his)
  refine hlim.congr (fun j => eLpNorm_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae hae] with x hx
  rw [hx]

/-! ## 4. 迹算子 `T_m^+` -/

/-- **两个光滑函数的迹之差被 `W^{m,p}` 半范数控制**（`eq:ch05-证明-半空间迹估计` 的差形式）。 -/
theorem eLpNorm_iterDeriv_sub_le_traceConst {p : ℝ≥0∞} (hp1 : 1 ≤ p) (i : Fin n)
    {m : ℕ} (hm : 1 ≤ m) {is : MultiIndex n} (his : is.length ≤ m - 1)
    {φ ψ : traceRn n → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hcφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hcψ : HasCompactSupport ψ) :
    eLpNorm (fun x => iterDeriv φ is x - iterDeriv ψ is x) p (traceHyperplaneMeasure i)
      ≤ traceConst p hp1 i * ∑ γ ∈ listsUpTo (n := n) m,
          eLpNorm (fun x => iterDeriv φ γ x - iterDeriv ψ γ x) p
            (volume.restrict (traceHalfSpaceAt i)) := by
  have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (φ - ψ) := hφ.sub hψ
  have hcs : HasCompactSupport (φ - ψ) := hcφ.sub hcψ
  have h := eLpNorm_iterDeriv_le_traceConst hp1 i hm his hcd hcs
  rw [iterDeriv_sub' is hφ hψ] at h
  refine h.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl (fun γ _ => by rw [iterDeriv_sub' γ hφ hψ])

/-- 两个 admissible 序列的迹之差在 `L^p(∂)` 中趋于零（**`T_m^+` 与逼近序列无关**）。 -/
theorem tendsto_eLpNorm_iterDeriv_sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ} (hm : 1 ≤ m)
    {i : Fin n} {v : traceRn n → ℝ} (hv : MemWkpOn p m (traceHalfSpaceAt i) v)
    {φ ψ : ℕ → traceRn n → ℝ} (hφ : XmAdmissible p m i v φ) (hψ : XmAdmissible p m i v ψ)
    {is : MultiIndex n} (his : is.length ≤ m - 1) :
    Tendsto (fun j => eLpNorm (fun x => iterDeriv (φ j) is x - iterDeriv (ψ j) is x) p
      (traceHyperplaneMeasure i)) atTop (nhds 0) := by
  classical
  have hterm : ∀ γ ∈ listsUpTo (n := n) m,
      Tendsto (fun j => eLpNorm (fun x => iterDeriv (φ j) γ x - iterDeriv (ψ j) γ x) p
        (volume.restrict (traceHalfSpaceAt i))) atTop (nhds 0) := by
    intro γ hγ
    have hlen : γ.length ≤ m := mem_listsUpTo.mp hγ
    have h1 := hφ.tendsto_cbJet hv hlen
    have h2 := hψ.tendsto_cbJet hv hlen
    have hsum := h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hsum) (fun j => bot_le) (fun j => ?_)
    exact eLpNorm_sub_le_add_sub hp1
  have hsum0 : Tendsto (fun j => ∑ γ ∈ listsUpTo (n := n) m,
      eLpNorm (fun x => iterDeriv (φ j) γ x - iterDeriv (ψ j) γ x) p
        (volume.restrict (traceHalfSpaceAt i))) atTop (nhds 0) :=
    tendsto_finset_sum_zero _ hterm
  have hupper : Tendsto (fun j => traceConst p hp1 i * ∑ γ ∈ listsUpTo (n := n) m,
      eLpNorm (fun x => iterDeriv (φ j) γ x - iterDeriv (ψ j) γ x) p
        (volume.restrict (traceHalfSpaceAt i))) atTop (nhds 0) := by
    exact tendsto_const_mul_zero (traceConst_lt_top hp1 i) hsum0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun j => bot_le) (fun j => ?_)
  exact eLpNorm_iterDeriv_sub_le_traceConst hp1 i hm his (hφ.1 j).1 (hφ.1 j).2
    (hψ.1 j).1 (hψ.1 j).2

/-! ## 5. `T_m^+ v = 0` -/

/-- **`T_m^+ v = 0`**（`eq:ch05-证明-高阶零迹` 的假设）：`v` 的**任一** `C^∞_c` 逼近序列的
各阶边界迹在 `L^p({xᵢ = 0})` 中趋于 `0`。

由 `tendsto_eLpNorm_iterDeriv_sub`（迹估计的差形式）与三角不等式，该性质与逼近序列的
选取无关；它正是笔记中「`T_m^+ v = 0`」的内容（`T_m^+` 到 `X_m` 的有界延拓由
`eLpNorm_iterDeriv_le_traceConst` 的 Cauchy 估计与 `L^p` 完备性给出）。 -/
def TmPlusZero (p : ℝ≥0∞) (m : ℕ) (i : Fin n) (v : traceRn n → ℝ) : Prop :=
  ∀ (φ : ℕ → traceRn n → ℝ), XmAdmissible p m i v φ →
    ∀ is : MultiIndex n, is.length ≤ m - 1 →
      Tendsto (fun j => eLpNorm (iterDeriv (φ j) is) p (traceHyperplaneMeasure i)) atTop (nhds 0)

/-- **`T_m^+` 与逼近序列无关**：若沿某一 admissible 序列边界迹趋于零，则沿任一序列亦然。 -/
theorem tmPlusZero_of_exists {p : ℝ≥0∞} (hp1 : 1 ≤ p) {m : ℕ} (hm : 1 ≤ m)
    {i : Fin n} {v : traceRn n → ℝ} {hv : MemWkpOn p m (traceHalfSpaceAt i) v}
    {φ : ℕ → traceRn n → ℝ} (hφ : XmAdmissible p m i v φ)
    (h0 : ∀ is : MultiIndex n, is.length ≤ m - 1 →
      Tendsto (fun j => eLpNorm (iterDeriv (φ j) is) p (traceHyperplaneMeasure i)) atTop (nhds 0)) :
    TmPlusZero p m i v := by
  intro ψ hψ is his
  have h1 := h0 is his
  have h2 := tendsto_eLpNorm_iterDeriv_sub hp1 hm hv hψ hφ his
  have hsum := h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hsum) (fun j => bot_le) (fun j => ?_)
  calc eLpNorm (iterDeriv (ψ j) is) p (traceHyperplaneMeasure i)
      = eLpNorm (fun x => (iterDeriv (ψ j) is x - iterDeriv (φ j) is x)
          + iterDeriv (φ j) is x) p (traceHyperplaneMeasure i) :=
        eLpNorm_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
    _ ≤ eLpNorm (fun x => iterDeriv (ψ j) is x - iterDeriv (φ j) is x) p (traceHyperplaneMeasure i)
          + eLpNorm (iterDeriv (φ j) is) p (traceHyperplaneMeasure i) := eLpNorm_add_le hp1
    _ = eLpNorm (iterDeriv (φ j) is) p (traceHyperplaneMeasure i)
          + eLpNorm (fun x => iterDeriv (ψ j) is x - iterDeriv (φ j) is x) p (traceHyperplaneMeasure i) :=
        add_comm _ _

/-- **`T_m^+ v = 0` **⇒** `T_1^+ v = 0`**（取 `is = []`，笔记第 645 行）。 -/
theorem TmPlusZero.nil {p : ℝ≥0∞} {m : ℕ} {i : Fin n} {v : traceRn n → ℝ}
    (h : TmPlusZero p m i v) {φ : ℕ → traceRn n → ℝ} (hφ : XmAdmissible p m i v φ) :
    Tendsto (fun j => eLpNorm (φ j) p (traceHyperplaneMeasure i)) atTop (nhds 0) := by
  have h0 := h φ hφ ([] : MultiIndex n) (by simp)
  simpa using h0

end LeanProject.PDE
