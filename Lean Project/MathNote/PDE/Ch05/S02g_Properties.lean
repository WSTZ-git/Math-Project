import MathNote.PDE.Ch05.S02_WeakDeriv
import MathNote.PDE.Ch05.S02b_WkpByParts
import MathNote.PDE.WeakDeriv.WeakDerivPerm

/-!
# §2 环境 13：弱导数的性质 (1)(2)(3)

对应 LaTeX：`contents/Chapter-05/section-02.tex:707-807`，
`\label{theorem:ch05-弱导数性质}`：

> 固定正整数 `k` 与 `1 ≤ p ≤ ∞`，设 `U ⊆ ℝⁿ` 是非空开集，`u, v ∈ W^{k,p}(U)`，`|α| ≤ k`。则
> (1) `D^α u ∈ W^{k-|α|,p}(U)`，且对一切 `|α|+|β| ≤ k`，
>     `D^β(D^α u) = D^α(D^β u) = D^{α+β}u`；
> (2) 对每个 `λ, μ ∈ ℝ`，`λu + μv ∈ W^{k,p}(U)`，且
>     `D^α(λu+μv) = λ D^α u + μ D^α v`；
> (3) 若 `V` 为 `U` 的开子集，则 `u ∈ W^{k,p}(V)`。

## 载体与代表元

`W^{k,p}(U)` 的元素只由 a.e. 等价类确定，而笔记把 `D^α u` 当作函数使用。
本文件沿用上一轮环境 12 的取法：对 `hu : MemWkp p k U u`，用
`wkpLocRep p k U u hu α`（`S02_WeakDeriv.lean`）作为 `D^α u` 的代表
（`Classical.choose` 自 `hu` 的迭代弱导数见证）。于是

* `D^α u ∈ W^{k-|α|,p}(U)` 是对 `wkpLocRep … α` 陈述的；
* `D^β(D^α u)` 的代表是 `wkpLocRep … (β ++ α)`（见 `wkpLocRepShift`）；
* `D^α(D^β u)` 的代表是 `wkpLocRep … (α ++ β)`；
* 两者相等只能要求 `=ᵐ[volume.restrict U]`（笔记的 a.e. 类相等，
  与 `S02_WeakDeriv.lean` 偏离 A2 的约定一致）。

`D^β(D^αu) = D^α(D^βu)` 这一步正是弱导数可交换性：由
`HasWeakDerivByParts.comm`（`WeakDeriv/WeakDerivPerm.lean`，光滑试验函数的
Clairaut 定理）把积分恒等式的多指标列表置换，再用弱导数唯一性
（环境 7）升级为 a.e. 相等。
-/

set_option maxHeartbeats 2000000

open MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、`D^α u` 的取定代表元的基本性质 -/

/-- `wkpLocRep p k U u hu α` 确实是 `u` 的 `α` 阶迭代弱导数（`|α| ≤ k`）。 -/
theorem wkpLocRep_spec {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp p k U u) {α : MultiIndex n}
    (hα : α.length ≤ k) :
    extHasWeakDerivMultiOn u α (wkpLocRep p k U u hu α) U := by
  rw [wkpLocRep, dite_eq_left hα]
  exact (Classical.choose_spec (hu.2 α hα)).1

/-- `wkpLocRep p k U u hu α` 属于 `L^p(U)`（`|α| ≤ k`）。 -/
theorem wkpLocRep_memLp {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp p k U u) {α : MultiIndex n}
    (hα : α.length ≤ k) :
    MemLp (wkpLocRep p k U u hu α) p (volume.restrict U) := by
  rw [wkpLocRep, dite_eq_left hα]
  exact (Classical.choose_spec (hu.2 α hα)).2

/-- `wkpLocRep p k U u hu α` 在 `U` 上局部可积（`1 ≤ p`、`|α| ≤ k`）。 -/
theorem wkpLocRep_locallyIntegrableOn {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkp p k U u) (hp : 1 ≤ p) {α : MultiIndex n} (hα : α.length ≤ k) :
    LocallyIntegrableOn (wkpLocRep p k U u hu α) U :=
  ext_locallyIntegrableOn_of_memLp (wkpLocRep_memLp hu hα) hp

/-- wkpLocRep p k U u hu 在 α = [] 时就是 u（迭代弱导数的 [] 阶要求函数相等）。 -/
@[simp] theorem wkpLocRep_nil {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp p k U u) :
    wkpLocRep p k U u hu ([] : MultiIndex n) = u :=
  wkpLocRep_spec (α := ([] : MultiIndex n)) hu (by simp)

/-- **`D^α u` 的代表族**：`β ↦ D^{β++α}u`。它给出 `D^α u` 在 `W^{k-|α|,p}` 中的
迭代弱导数（`β` 是作用在 `D^α u` 上的多指标）。 -/
noncomputable def wkpLocRepShift {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkp p k U u) (α : MultiIndex n) : MultiIndex n →
      EuclideanSpace ℝ (Fin n) → ℝ :=
  fun β => wkpLocRep p k U u hu (β ++ α)

/-- 代表族的展开式（定义性等式）：`D^β(D^α u)` 的代表是 `D^{β++α}u`。 -/
@[simp] theorem wkpLocRepShift_apply {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkp p k U u) (α β : MultiIndex n) :
    wkpLocRepShift hu α β = wkpLocRep p k U u hu (β ++ α) := rfl

/-- **相邻两阶代表元的局部弱导数关系**。 -/
theorem wkpLocRep_step {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp p k U u) {α : MultiIndex n}
    (i : Fin n) (hα : (i :: α).length ≤ k) :
    extHasWeakDerivOn (wkpLocRep p k U u hu α) (wkpLocRep p k U u hu (i :: α)) U i := by
  obtain ⟨h', hh', hg'⟩ := wkpLocRep_spec hu (α := i :: α) hα
  refine extHasWeakDerivOn.congr_of_integral_eq (fun φ hφ hc hsub => ?_) hg'
  exact extHasWeakDerivMultiOn.integral_eq hh'
    (wkpLocRep_spec hu (α := α) (Nat.le_of_succ_le hα)) φ hφ hc hsub

/-! ## 二、环境 13 (1)：`D^α u ∈ W^{k-|α|,p}` 与可交换性 -/

/-- **`theorem:ch05-弱导数性质` (1)**（`section-02.tex:710`，
`\label{theorem:ch05-弱导数性质-1}`）：

`D^α u ∈ W^{k-|α|,p}(U)`；且对一切 `|α|+|β| ≤ k`，
`D^β(D^α u) = D^α(D^β u) = D^{α+β}u`（a.e.，代表元取法见文件头）。

第一部分的证明：`D^β(D^α u)` 的代表取 `D^{β++α}u`（`wkpLocRepShift`），
相邻两阶由 `wkpLocRep_step` 连接，逐阶 `L^p` 归属来自 `hu`。
第二部分：把 `β++α` 阶与 `α++β` 阶的两条积分恒等式用
`HasWeakDerivByParts.comm` 对齐，再用弱导数唯一性（环境 7）得 a.e. 相等。 -/
theorem weakDeriv_property_one {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hp : 1 ≤ p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp p k U u) {α : MultiIndex n}
    (hα : α.length ≤ k) :
    MemWkp p (k - α.length) U (wkpLocRep p k U u hu α) ∧
      ∀ β : MultiIndex n, α.length + β.length ≤ k →
        wkpLocRep p k U u hu (β ++ α) =ᵐ[volume.restrict U]
          wkpLocRep p k U u hu (α ++ β) := by
  classical
  constructor
  · -- ── `D^α u ∈ W^{k-|α|,p}(U)`：用代表族 `β ↦ D^{β++α}u` 造迭代弱导数
    have hmem : extMemWkpOnLoc p (k - α.length) U (wkpLocRep p k U u hu α) := by
      intro β hβ
      have hlen : (β ++ α).length ≤ k := by
        rw [List.length_append]
        omega
      -- ── 对 `β` 归纳：`D^β(D^α u) = D^{β++α}u`
      have hchain : ∀ (γ : MultiIndex n), γ.length + α.length ≤ k →
          extHasWeakDerivMultiOn (wkpLocRep p k U u hu α) γ
            (wkpLocRep p k U u hu (γ ++ α)) U := by
        intro γ
        induction γ with
        | nil =>
            intro _
            show wkpLocRep p k U u hu ([] ++ α) = wkpLocRep p k U u hu α
            rfl
        | cons i γ ih =>
            intro hγ
            have hγ' : γ.length + α.length ≤ k := by
              simp only [List.length_cons] at hγ
              omega
            refine ⟨wkpLocRep p k U u hu (γ ++ α), ih hγ', ?_⟩
            have hstep : extHasWeakDerivOn (wkpLocRep p k U u hu (γ ++ α))
                (wkpLocRep p k U u hu (i :: (γ ++ α))) U i := by
              have hγ2 : (i :: γ).length + α.length ≤ k := hγ
              have h := wkpLocRep_step hu i (α := γ ++ α) (by
                simp only [List.length_cons, List.length_append] at hγ2 ⊢
                omega)
              rwa [show i :: (γ ++ α) = (i :: γ) ++ α from rfl] at h
            exact hstep
      exact ⟨wkpLocRep p k U u hu (β ++ α),
        hchain β ((Nat.le_sub_iff_add_le hα).mp hβ), wkpLocRep_memLp hu hlen⟩
    exact ⟨wkpLocRep_locallyIntegrableOn hu hp hα, hmem⟩
  · -- ── 可交换性：`D^{β++α}u = D^{α++β}u`
    intro β hβ
    have hlen1 : (β ++ α).length ≤ k := by rw [List.length_append]; omega
    have hlen2 : (α ++ β).length ≤ k := by rw [List.length_append]; omega
    -- `β++α` 阶的积分恒等式
    have hbp1 : HasWeakDerivByParts u (wkpLocRep p k U u hu (β ++ α)) (β ++ α) U :=
      extHasWeakDerivMultiOn.integral_byParts _ _ (wkpLocRep_spec hu hlen1)
    -- 置换到 `α++β` 阶
    have hbp2 : HasWeakDerivByParts u (wkpLocRep p k U u hu (β ++ α)) (α ++ β) U := by
      intro φ hφ hc hsub
      have hfun : iterDeriv φ ((α ++ β).reverse) = iterDeriv φ ((β ++ α).reverse) := by
        rw [List.reverse_append, List.reverse_append]
        exact iterDeriv_append_comm hφ β.reverse α.reverse
      have hlen : (α ++ β).length = (β ++ α).length := by
        rw [List.length_append, List.length_append, Nat.add_comm]
      rw [hfun, hlen]
      exact hbp1 φ hφ hc hsub
    -- `α++β` 阶的积分恒等式
    have hbp3 : HasWeakDerivByParts u (wkpLocRep p k U u hu (α ++ β)) (α ++ β) U :=
      extHasWeakDerivMultiOn.integral_byParts _ _ (wkpLocRep_spec hu hlen2)
    -- 两个代表都局部可积，用弱导数唯一性
    have hLI1 : MemLloc U (wkpLocRep p k U u hu (β ++ α)) :=
      wkpLocRep_locallyIntegrableOn hu hp hlen1
    have hLI2 : MemLloc U (wkpLocRep p k U u hu (α ++ β)) :=
      wkpLocRep_locallyIntegrableOn hu hp hlen2
    -- 差是零分布，由变分法基本原理得 a.e. 相等（环境 7 的证明在同一处展开）
    have hzero : (fun x => wkpLocRep p k U u hu (β ++ α) x
        - wkpLocRep p k U u hu (α ++ β) x) =ᵐ[volume.restrict U] 0 := by
      refine ext_ae_eq_zero_of_forall_integral_mul_eq_zero hU (hLI1.sub hLI2) ?_
      intro φ hφ hc hsub
      have e1 := hbp2 φ hφ hc hsub
      have e2 := hbp3 φ hφ hc hsub
      have hsign : ((-1 : ℝ) ^ (α ++ β).length) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hI1 : Integrable (fun x => wkpLocRep p k U u hu (β ++ α) x * φ x) :=
        ext_integrable_mul_of_locallyIntegrableOn hLI1 hφ hc hsub
      have hI2 : Integrable (fun x => wkpLocRep p k U u hu (α ++ β) x * φ x) :=
        ext_integrable_mul_of_locallyIntegrableOn hLI2 hφ hc hsub
      have hpt : (fun x => (wkpLocRep p k U u hu (β ++ α) x
            - wkpLocRep p k U u hu (α ++ β) x) * φ x)
          = fun x => wkpLocRep p k U u hu (β ++ α) x * φ x
            - wkpLocRep p k U u hu (α ++ β) x * φ x := by
        funext x; ring
      rw [hpt, integral_sub hI1 hI2]
      have hkey : ((-1 : ℝ) ^ (α ++ β).length)
            * ∫ x, wkpLocRep p k U u hu (β ++ α) x * φ x
          = ((-1 : ℝ) ^ (α ++ β).length)
            * ∫ x, wkpLocRep p k U u hu (α ++ β) x * φ x := by
        rw [← e1, e2]
      exact sub_eq_zero.mpr (mul_left_cancel₀ hsign hkey)
    filter_upwards [hzero] with x hx
    have hx' : wkpLocRep p k U u hu (β ++ α) x - wkpLocRep p k U u hu (α ++ β) x = 0 := hx
    linarith

/-! ## 三、环境 13 (2)：线性性 -/

/-- **`theorem:ch05-弱导数性质` (2)**（`section-02.tex:712`，
`\label{theorem:ch05-弱导数性质-2}`）：

`λu + μv ∈ W^{k,p}(U)`，且 `D^α(λu+μv) = λ D^αu + μ D^αv`（`|α| ≤ k`）。

后一式在代表元层面的确切含义是：`λ D^αu + μ D^αv`（由 `wkpLocRep` 取代表）
是 `λu+μv` 的 `α` 阶弱导数（`extHasWeakDerivMultiOn`）。 -/
theorem weakDeriv_property_two {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hp : 1 ≤ p)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp p k U u) (hv : MemWkp p k U v)
    (a b : ℝ) :
    MemWkp p k U (a • u + b • v) ∧
      ∀ (α : MultiIndex n), α.length ≤ k →
        extHasWeakDerivMultiOn (a • u + b • v) α
          (a • wkpLocRep p k U u hu α + b • wkpLocRep p k U v hv α) U := by
  classical
  have hLIu : ∀ (α : MultiIndex n), α.length ≤ k →
      LocallyIntegrableOn (wkpLocRep p k U u hu α) U :=
    fun α hα => wkpLocRep_locallyIntegrableOn hu hp hα
  have hLIv : ∀ (α : MultiIndex n), α.length ≤ k →
      LocallyIntegrableOn (wkpLocRep p k U v hv α) U :=
    fun α hα => wkpLocRep_locallyIntegrableOn hv hp hα
  -- ── 逐多指标归纳：`λ D^αu + μ D^αv` 是 `λu+μv` 的 `α` 阶弱导数
  have hlin : ∀ (α : MultiIndex n), α.length ≤ k →
      extHasWeakDerivMultiOn (a • u + b • v) α
        (a • wkpLocRep p k U u hu α + b • wkpLocRep p k U v hv α) U := by
    intro α
    induction α with
    | nil =>
        intro _
        show a • wkpLocRep p k U u hu ([] : MultiIndex n)
          + b • wkpLocRep p k U v hv [] = a • u + b • v
        rw [wkpLocRep_nil hu, wkpLocRep_nil hv]
    | cons i α ih =>
        intro hα
        have hα' : α.length ≤ k := Nat.le_of_succ_le hα
        refine ⟨a • wkpLocRep p k U u hu α + b • wkpLocRep p k U v hv α, ih hα', ?_⟩
        -- `D^αu`、`D^αv` 的单步弱导数
        have h1 := wkpLocRep_step (hu := hu) i hα
        have h2 := wkpLocRep_step (hu := hv) i hα
        have hsum := extHasWeakDerivOn.add
          ((hLIu α hα').smul a) ((hLIv α hα').smul b)
          ((hLIu (i :: α) hα).smul a) ((hLIv (i :: α) hα).smul b)
          (extHasWeakDerivOn.const_mul a (hLIu α hα') (hLIu (i :: α) hα) h1)
          (extHasWeakDerivOn.const_mul b (hLIv α hα') (hLIv (i :: α) hα) h2)
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsum
  refine ⟨?_, hlin⟩
  -- ── `λu+μv ∈ W^{k,p}(U)`
  have h := MemWkp.linear_combination hp hu hv a b
  exact h

/-! ## 四、环境 13 (3)：限制到开子集 -/

/-- **`theorem:ch05-弱导数性质` (3)**（`section-02.tex:714`，
`\label{theorem:ch05-弱导数性质-3}`）：

若 `V` 为 `U` 的开子集，则 `u ∈ W^{k,p}(V)`（弱导数关系限制在 `V` 上仍成立）。 -/
theorem weakDeriv_property_three {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) (hVU : V ⊆ U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkp p k U u) :
    MemWkp p k V u :=
  ⟨hu.1.mono_set hVU, extMemWkpOnLoc.mono (le_refl k) hVU hu.2⟩

end LeanProject.PDE
