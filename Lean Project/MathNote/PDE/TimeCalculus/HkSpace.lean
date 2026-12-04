import MathNote.PDE.TimeCalculus.HmSpaceClosed
import MathNote.PDE.TimeCalculus.BetterSpaceMapAux

/-!
# 非零迹 bundled `H^k(Ω)`（Evans §5.9 定理 4 的硬前置）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`）。

`HmSpace.lean` 造出的是 **零迹** 的 bundled `H^m_0(Ω)`（载体 `MemWkp0On`，即
`C_c^∞(Ω)` 在 `W^{m,2}` 中的闭包）。但 Evans 定理 4（`betterSpaceMap`）的假设是
`u ∈ L²(0,T;H^{m+2}(U))`、`u' ∈ L²(0,T;H^m(U))`，其中 `H^k` **非零迹**；它的证明
要对每个 `|α| = m+1` 的 `D^α u ∈ L²(0,T;H^1(Ω))` 用非零迹三元组
`H^1 ⊂ L² ⊂ H^{-1}`。本库原先没有非零迹的 bundled `H^k`，这是定理 4 与定理 3
（在 `H^1_0` 上）的本质差别。

本文按 `HmSpace.lean` 的构造手法补上非零迹版本，只把载体谓词从 `MemWkp0On`
换成 `MemHkOn`（即 `MemWkpOn 2 k`，不要求零迹）：

* `HkSubmodule Ω k = {u | MemHkOn k Ω u}`（对加法、数乘、零封闭，由
  `MemWkpOn.add`/`const_mul`/`memWkpOn_zero` 得）；
* 像映射 `hkImgFun : u ↦ (⟦D^α u⟧)_{|α|≤k} ∈ HmHilb Ω k`（与 `wkpENorm` 用同一组
  `Classical.choose` 代表）；
* 子模 `hkSub Ω k = range (hkImgLinear Ω k)`，其**拓扑闭包** `hkClosedSub Ω k`
  自动完备（`Submodule.topologicalClosure.completeSpace`），得到
  `HkHilb Ω k = ↥(hkClosedSub Ω k)`，带 `CompleteSpace`、`InnerProductSpace ℝ`；
* 典范映射 `hkMkC : HkSubmodule Ω k → HkHilb Ω k` 是**等距**（`hkMkC_norm`），
  其范数是 ℓ² 形式 `(Σ_{|α|≤k} ‖D^α u‖²_{L²})^{1/2}`；
* 与 Evans 的**求和形式** `hmENorm` 的双向比较
  （`hk_hmENorm_toReal_eq_sum`、`hk_norm_le_hmENorm_toReal`、
  `hk_hmENorm_toReal_le_card_mul_norm`）；
* **截断链** `hkToPrev : HkHilb Ω (k+1) →L[ℝ] HkHilb Ω k`，算子范数 `≤ 1`
  （丢掉 `|α| = k+1` 的坐标），这是 Gelfand 三元组
  `H^{k+1} ⊂ H^k ⊂ (H^{k+1})*` 的第一条腿。

**为什么不需要证 `hkSub` 的闭性**：零迹时 `HmSpaceClosed.lean` 证过 `hmzSub` 闭
（用到 `MemWkp0On` 自带的试验函数逼近列）；非零迹时没有这样的逼近列，故与
`HmSpace.lean` 的主构造一样直接取**拓扑闭包**作完备空间，闭性由
`isClosed_closure` 免费得到。
-/

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces


set_option maxHeartbeats 1000000

/-! ## 一、载体：非零迹的 `H^k(Ω)` 子模 -/

/-- **`H^k(Ω)` 作为函数空间的子模**（非零迹；`k = 0` 时即 `L²(Ω)` 的代表）。

与 `HmSubmodule` 的唯一差别是载体谓词为 `MemHkOn`（= `MemWkpOn 2 k`），
不要求 `C_c^∞` 逼近。 -/
abbrev HkSubmodule (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := {u | MemHkOn k Ω u}
  add_mem' := fun {u v} hu hv => MemWkpOn.add hu hv
  zero_mem' := memWkpOn_zero 2 k Ω
  smul_mem' := fun c {u} hu => MemWkpOn.const_mul hu c

/-- 成员关系：`u ∈ HkSubmodule Ω k ↔ MemHkOn k Ω u`。 -/
theorem hk_mem_HkSubmodule_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    u ∈ HkSubmodule Ω k ↔ MemHkOn k Ω u := Iff.rfl

/-! ## 二、像映射与范数公式 -/

/-- 多指标 `α`（`|α| ≤ k`）对应的弱导数代表的 `L²` 类。

代表由 `Classical.choose` 从 `MemWkpOn` 的存在性中取出，与 `wkpENorm` 用的是同一组。 -/
noncomputable def hkDerivLp (Ω : Set (EuclideanSpace ℝ (Fin n))) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHkOn k Ω u)
    (α : ↥(listsUpTo (n := n) k)) : L2 Ω :=
  (Classical.choose_spec (hu.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2.toLp
    (Classical.choose (hu.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)))

/-- 多指标 `α` 处弱导数代表的 `L²` 半范数（`ℝ≥0∞` 值），与 `hkDerivLp` 取同一代表。 -/
noncomputable def hkDerivENorm (Ω : Set (EuclideanSpace ℝ (Fin n))) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHkOn k Ω u)
    (α : ↥(listsUpTo (n := n) k)) : ℝ≥0∞ :=
  eLpNorm (Classical.choose (hu.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))) 2 (volume.restrict Ω)

/-- `hkDerivENorm` 有限。 -/
theorem hkDerivENorm_ne_top {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHkOn k Ω u)
    (α : ↥(listsUpTo (n := n) k)) : hkDerivENorm Ω hu α ≠ ⊤ :=
  ((Classical.choose_spec (hu.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2.eLpNorm_lt_top).ne

/-- **像映射**：`u ↦ (⟦D^α u⟧)_{|α| ≤ k} : H^k(Ω) → ∏_{|α|≤k} L²(Ω)`。 -/
noncomputable def hkImgFun (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemHkOn k Ω u) : HmHilb Ω k :=
  WithLp.toLp 2 (fun α : ↥(listsUpTo (n := n) k) => hkDerivLp Ω hu α)

/-- `hkImgFun` 在坐标 `α` 处的值就是 `⟦D^α u⟧`。 -/
@[simp]
theorem hkImgFun_apply {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHkOn k Ω u)
    (α : ↥(listsUpTo (n := n) k)) :
    hkImgFun Ω k u hu α = hkDerivLp Ω hu α := by
  simp [hkImgFun]

/-- `hkImgFun` 与成员性证明无关（`MemHkOn` 是 `Prop`）。 -/
theorem hkImgFun_irrel {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h1 h2 : MemHkOn k Ω u) :
    hkImgFun Ω k u h1 = hkImgFun Ω k u h2 := by
  simp only [hkImgFun]

/-- **`hkImgFun` 保持加法**（逐坐标用多指标弱导数的 a.e. 唯一性）。 -/
theorem hkImgFun_add {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHkOn k Ω u)
    (hv : MemHkOn k Ω v) (huv : MemHkOn k Ω (u + v)) :
    hkImgFun Ω k (u + v) huv = hkImgFun Ω k u hu + hkImgFun Ω k v hv := by
  refine PiLp.ext (fun α => ?_)
  rw [hkImgFun_apply, PiLp.add_apply, hkImgFun_apply, hkImgFun_apply]
  simp only [hkDerivLp]
  have hα : α.1.length ≤ k := mem_listsUpTo.mp α.2
  have h1 : HasWeakDerivMulti (u + v) α.1
      (Classical.choose (huv.toMemWkpOn α.1 hα)) :=
    (Classical.choose_spec (huv.toMemWkpOn α.1 hα)).1
  have h2 : HasWeakDerivMulti u α.1 (Classical.choose (hu.toMemWkpOn α.1 hα)) :=
    (Classical.choose_spec (hu.toMemWkpOn α.1 hα)).1
  have h3 : HasWeakDerivMulti v α.1 (Classical.choose (hv.toMemWkpOn α.1 hα)) :=
    (Classical.choose_spec (hv.toMemWkpOn α.1 hα)).1
  have hsum : HasWeakDerivMulti (u + v) α.1
      (Classical.choose (hu.toMemWkpOn α.1 hα) + Classical.choose (hv.toMemWkpOn α.1 hα)) :=
    h2.add h3
  have hae := h1.ae_eq hsum
  rw [show (Classical.choose_spec (huv.toMemWkpOn α.1 hα)).2.toLp
        (Classical.choose (huv.toMemWkpOn α.1 hα))
      = ((Classical.choose_spec (hu.toMemWkpOn α.1 hα)).2.add
          (Classical.choose_spec (hv.toMemWkpOn α.1 hα)).2).toLp
          (Classical.choose (hu.toMemWkpOn α.1 hα) + Classical.choose (hv.toMemWkpOn α.1 hα))
      from MemLp.toLp_congr _ _ (ae_restrict_of_ae hae)]
  exact MemLp.toLp_add _ _

/-- **`hkImgFun` 保持数乘**。 -/
theorem hkImgFun_smul {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (c : ℝ) (hu : MemHkOn k Ω u)
    (hcu : MemHkOn k Ω (c • u)) :
    hkImgFun Ω k (c • u) hcu = c • hkImgFun Ω k u hu := by
  refine PiLp.ext (fun α => ?_)
  rw [hkImgFun_apply, PiLp.smul_apply, hkImgFun_apply]
  simp only [hkDerivLp]
  have hα : α.1.length ≤ k := mem_listsUpTo.mp α.2
  have h1 : HasWeakDerivMulti (c • u) α.1
      (Classical.choose (hcu.toMemWkpOn α.1 hα)) :=
    (Classical.choose_spec (hcu.toMemWkpOn α.1 hα)).1
  have h2 : HasWeakDerivMulti u α.1 (Classical.choose (hu.toMemWkpOn α.1 hα)) :=
    (Classical.choose_spec (hu.toMemWkpOn α.1 hα)).1
  have hae : Classical.choose (hcu.toMemWkpOn α.1 hα)
      =ᵐ[volume] c • Classical.choose (hu.toMemWkpOn α.1 hα) :=
    h1.ae_eq (HasWeakDerivMulti.const_mul c h2)
  rw [show (Classical.choose_spec (hcu.toMemWkpOn α.1 hα)).2.toLp
        (Classical.choose (hcu.toMemWkpOn α.1 hα))
      = ((Classical.choose_spec (hu.toMemWkpOn α.1 hα)).2.const_smul c).toLp
          (c • Classical.choose (hu.toMemWkpOn α.1 hα))
      from MemLp.toLp_congr _ _ (ae_restrict_of_ae hae)]
  exact MemLp.toLp_const_smul c _

/-- **`H^k(Ω)` 的像映射作为线性映射**。 -/
noncomputable def hkImgLinear (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    HkSubmodule Ω k →ₗ[ℝ] HmHilb Ω k where
  toFun p := hkImgFun Ω k p.1 p.2
  map_add' p q := hkImgFun_add (u := p.1) (v := q.1) p.2 q.2 (p + q).2
  map_smul' c p := hkImgFun_smul (u := p.1) c p.2 (c • p).2

/-- `H^k(Ω)` 在 ℓ² 乘积空间中的像，作为子模。 -/
noncomputable def hkSub (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    Submodule ℝ (HmHilb Ω k) :=
  LinearMap.range (hkImgLinear Ω k)

/-- 成员关系：`x ∈ hkSub Ω k` 当且仅当它是某个 `p : HkSubmodule Ω k` 的像。 -/
theorem hkSub_mem_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ} {x : HmHilb Ω k} :
    x ∈ hkSub Ω k ↔ ∃ p : HkSubmodule Ω k, hkImgFun Ω k p.1 p.2 = x :=
  Iff.rfl

/-- **像本身（模去 a.e. 等价）**。 -/
abbrev HkSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Type := ↥(hkSub Ω k)

/-- **典范映射** `H^k(Ω) → HkSpace Ω k`。 -/
noncomputable def hkMk (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (p : HkSubmodule Ω k) : HkSpace Ω k :=
  ⟨hkImgFun Ω k p.1 p.2, hkSub_mem_iff.mpr ⟨p, rfl⟩⟩

/-- `hkMk` 的底层元素就是 `hkImgFun p`。 -/
@[simp]
theorem hkMk_coe {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ} (p : HkSubmodule Ω k) :
    (hkMk Ω k p : HmHilb Ω k) = hkImgFun Ω k p.1 p.2 := rfl

/-- **范数公式（ℓ² 形式）**：`‖hkImgFun u‖ = (Σ_{|α|≤k} ‖D^α u‖²_{L²})^{1/2}`。 -/
theorem hk_norm_imgFun {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHkOn k Ω u) :
    ‖hkImgFun Ω k u hu‖ =
      Real.sqrt (∑ α : ↥(listsUpTo (n := n) k), ‖hkDerivLp Ω hu α‖ ^ 2) := by
  rw [hkImgFun, PiLp.norm_eq_of_L2]

/-- 单个坐标的范数就是对应弱导数代表的 `L²` 半范数（`ℝ` 值）。 -/
theorem hk_norm_derivLp {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHkOn k Ω u)
    (α : ↥(listsUpTo (n := n) k)) :
    ‖hkDerivLp Ω hu α‖ = (hkDerivENorm Ω hu α).toReal :=
  Lp.norm_toLp _ _

/-- **范数公式**：`hkMk p` 的范数是各阶弱导数 `L²` 半范数平方和的平方根。 -/
theorem hkMk_norm {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    (p : HkSubmodule Ω k) :
    ‖hkMk Ω k p‖ =
      Real.sqrt (∑ α : ↥(listsUpTo (n := n) k), (hkDerivENorm Ω p.2 α).toReal ^ 2) := by
  have hp : MemHkOn k Ω p.1 := p.2
  have h : ‖hkMk Ω k p‖ = ‖hkImgFun Ω k p.1 hp‖ := rfl
  rw [h, hk_norm_imgFun hp]
  exact congrArg Real.sqrt (Finset.sum_congr rfl (fun α _ => by rw [hk_norm_derivLp hp]))

/-- `hkMk` 保持加法。 -/
theorem hkMk_add {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    (p q : HkSubmodule Ω k) : hkMk Ω k (p + q) = hkMk Ω k p + hkMk Ω k q := by
  apply Subtype.ext
  show hkImgFun Ω k (p + q).1 (p + q).2
    = hkImgFun Ω k p.1 p.2 + hkImgFun Ω k q.1 q.2
  exact hkImgFun_add (u := p.1) (v := q.1) p.2 q.2 (p + q).2

/-! ## 三、完备化：`hkSub Ω k` 的拓扑闭包

与 `HmSpace.lean` 的三、四节相同：闭包自动是闭子模，因而自动完备。
非零迹时**不需要**证 `hkSub` 本身闭（那正是零迹情形的额外工作）。 -/

/-- `H^k(Ω)` 的像在 `HmHilb Ω k` 中的拓扑闭包。 -/
noncomputable def hkClosedSub (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    Submodule ℝ (HmHilb Ω k) :=
  (hkSub Ω k).topologicalClosure

/-- **完备的 bundled `H^k(Ω)`**（像的闭包）。 -/
abbrev HkHilb (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) : Type := ↥(hkClosedSub Ω k)

/-- `hkClosedSub Ω k` 是闭子模。 -/
theorem hkClosedSub_isClosed (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    IsClosed ((hkClosedSub Ω k : Submodule ℝ (HmHilb Ω k)) : Set (HmHilb Ω k)) :=
  isClosed_closure

/-- **完备性**：`HkHilb Ω k` 完备（`HmHilb Ω k` 完备，闭子集完备）。 -/
instance hkClosedSub_completeSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    CompleteSpace (HkHilb Ω k) :=
  Submodule.topologicalClosure.completeSpace (hkSub Ω k)

/-- 像含于其闭包。 -/
theorem hkSub_le_closedSub (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    hkSub Ω k ≤ hkClosedSub Ω k :=
  Submodule.le_topologicalClosure _

/-- `HkSubmodule Ω k` 映入完备化空间。 -/
noncomputable def hkMkC (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (p : HkSubmodule Ω k) : HkHilb Ω k :=
  ⟨hkImgFun Ω k p.1 p.2, hkSub_le_closedSub Ω k (hkSub_mem_iff.mpr ⟨p, rfl⟩)⟩

/-- `hkMkC` 的底层元素是 `hkImgFun p`。 -/
@[simp]
theorem hkMkC_coe {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ} (p : HkSubmodule Ω k) :
    (hkMkC Ω k p : HmHilb Ω k) = hkImgFun Ω k p.1 p.2 := rfl

/-- **等距**：映入完备化空间时范数不变。 -/
theorem hkMkC_norm {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ} (p : HkSubmodule Ω k) :
    ‖hkMkC Ω k p‖ =
      Real.sqrt (∑ α : ↥(listsUpTo (n := n) k), (hkDerivENorm Ω p.2 α).toReal ^ 2) :=
  hkMk_norm p

/-- `hkMkC` 保持加法。 -/
theorem hkMkC_add {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    (p q : HkSubmodule Ω k) : hkMkC Ω k (p + q) = hkMkC Ω k p + hkMkC Ω k q := by
  apply Subtype.ext
  show hkImgFun Ω k (p + q).1 (p + q).2
    = hkImgFun Ω k p.1 p.2 + hkImgFun Ω k q.1 q.2
  exact hkImgFun_add (u := p.1) (v := q.1) p.2 q.2 (p + q).2

/-- `hkMkC` 把零映到零。 -/
theorem hkMkC_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    hkMkC Ω k (0 : HkSubmodule Ω k) = 0 := by
  apply Subtype.ext
  have hzero : MemHkOn k Ω (0 : EuclideanSpace ℝ (Fin n) → ℝ) := memWkpOn_zero 2 k Ω
  change hkImgFun Ω k (0 : EuclideanSpace ℝ (Fin n) → ℝ) hzero = 0
  refine PiLp.ext (fun α => ?_)
  rw [hkImgFun_apply, PiLp.zero_apply]
  simp only [hkDerivLp]
  have hα : α.1.length ≤ k := mem_listsUpTo.mp α.2
  have h0 : MemLp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ω) := by simp
  have h1 : HasWeakDerivMulti (0 : EuclideanSpace ℝ (Fin n) → ℝ) α.1
      (Classical.choose (hzero.toMemWkpOn α.1 hα)) :=
    (Classical.choose_spec (hzero.toMemWkpOn α.1 hα)).1
  have hae : Classical.choose (hzero.toMemWkpOn α.1 hα) =ᵐ[volume] 0 :=
    h1.ae_eq (hasWeakDerivMulti_zero α.1)
  rw [show (Classical.choose_spec (hzero.toMemWkpOn α.1 hα)).2.toLp
        (Classical.choose (hzero.toMemWkpOn α.1 hα))
      = h0.toLp 0 from MemLp.toLp_congr _ _ (ae_restrict_of_ae hae)]
  exact MemLp.toLp_zero h0

/-! ### 实例核验

下列 `example` 证明 `HkHilb Ω k` 确实带齐 Lions–Magenes 所需的实例
（内积空间 + 完备 + 范数空间）。 -/

noncomputable example (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    NormedAddCommGroup (HkHilb Ω k) := inferInstance

noncomputable example (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    InnerProductSpace ℝ (HkHilb Ω k) := inferInstance

noncomputable example (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    CompleteSpace (HkHilb Ω k) := inferInstance

noncomputable example (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    NormedSpace ℝ (HkHilb Ω k) := inferInstance

/-! ## 四、与 Evans 的求和形式 `hmENorm` 的比较

`hmENorm Ω k u` 是**求和**形式 `Σ_{|α|≤k} ‖D^α u‖_{L²}`，而 `hkMk` 的范数是
**ℓ²** 形式 `(Σ ‖D^α u‖²)^{1/2}`。两者只差常数 `card (listsUpTo k)`，
本节给出双向估计，供把 bundled 空间上的估计翻译回 `betterSpaceMap` 的陈述。 -/

/-- **`hmENorm` 的逐项展开**（非零迹版本）：在成员处，
`(hmENorm Ω k u).toReal = Σ_α (hkDerivENorm Ω h α).toReal`。 -/
theorem hk_hmENorm_toReal_eq_sum {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHkOn k Ω u) :
    (hmENorm Ω k u).toReal =
      ∑ α : ↥(listsUpTo (n := n) k), (hkDerivENorm Ω hu α).toReal :=
  hmENorm_toReal_eq_sum_eLpNorm hu
    (fun α => Classical.choose (hu.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)))
    (fun α => (Classical.choose_spec (hu.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1)
    (fun α => (Classical.choose_spec (hu.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2)

/-- **ℓ² 形式被求和形式控制**：`‖hkMkC p‖ ≤ (hmENorm Ω k p.1).toReal`。 -/
theorem hk_norm_le_hmENorm_toReal {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    (p : HkSubmodule Ω k) :
    ‖hkMkC Ω k p‖ ≤ (hmENorm Ω k p.1).toReal := by
  set a : ↥(listsUpTo (n := n) k) → ℝ := fun α => (hkDerivENorm Ω p.2 α).toReal with ha
  have ha0 : ∀ α, 0 ≤ a α := fun _ => ENNReal.toReal_nonneg
  have hnorm : ‖hkMkC Ω k p‖ = Real.sqrt (∑ α, a α ^ 2) := by
    rw [hkMkC_norm]
  rw [hnorm, hk_hmENorm_toReal_eq_sum p.2]
  have hsq : (∑ α : ↥(listsUpTo (n := n) k), a α) ^ 2
      = ∑ α : ↥(listsUpTo (n := n) k),
          ∑ β : ↥(listsUpTo (n := n) k), a α * a β := by
    rw [sq, Finset.sum_mul_sum]
  calc Real.sqrt (∑ α, a α ^ 2) ≤ Real.sqrt ((∑ α, a α) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [hsq]
        refine Finset.sum_le_sum (fun α _ => ?_)
        calc a α ^ 2 = a α * a α := by ring
          _ ≤ ∑ β, a α * a β :=
              Finset.single_le_sum (f := fun β => a α * a β)
                (fun β _ => mul_nonneg (ha0 α) (ha0 β)) (Finset.mem_univ α)
    _ = ∑ α, a α := Real.sqrt_sq (Finset.sum_nonneg (fun α _ => ha0 α))

/-- **求和形式被 ℓ² 形式控制**：`(hmENorm Ω k p.1).toReal ≤ N · ‖hkMkC p‖`，
`N = card (listsUpTo k)`。 -/
theorem hk_hmENorm_toReal_le_card_mul_norm {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    (p : HkSubmodule Ω k) :
    (hmENorm Ω k p.1).toReal ≤
      ((listsUpTo (n := n) k).card : ℝ) * ‖hkMkC Ω k p‖ := by
  rw [hk_hmENorm_toReal_eq_sum p.2]
  have hterm : ∀ α : ↥(listsUpTo (n := n) k),
      (hkDerivENorm Ω p.2 α).toReal ≤ ‖hkMkC Ω k p‖ := by
    intro α
    rw [← hk_norm_derivLp p.2]
    exact PiLp.norm_apply_le _ α
  calc ∑ α : ↥(listsUpTo (n := n) k), (hkDerivENorm Ω p.2 α).toReal
      ≤ ∑ _α : ↥(listsUpTo (n := n) k), ‖hkMkC Ω k p‖ :=
        Finset.sum_le_sum (fun α _ => hterm α)
    _ = ((listsUpTo (n := n) k).card : ℝ) * ‖hkMkC Ω k p‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-! ## 五、截断链 `H^k(Ω) → H^{k-1}(Ω)`

`|α| ≤ k-1` 的坐标是 `|α| ≤ k` 的坐标的子集，故截断（丢掉 `|α| = k` 的坐标）
是范数 `≤ 1` 的线性映射。`HmSpace.lean` 已把截断算子
`hmzRestrictLin : HmHilb Ω (k+1) →ₗ HmHilb Ω k` 及其压缩性做得与载体无关，
本节只需验证它把 `hkSub`/`hkClosedSub` 送到下一层。 -/

/-- **截断把 `H^{k+1}(Ω)` 的像送入 `H^k(Ω)` 的像**。 -/
theorem hkRestrictLin_mem_sub {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {x : HmHilb Ω (k + 1)} (hx : x ∈ hkSub Ω (k + 1)) :
    hmzRestrictLin Ω k x ∈ hkSub Ω k := by
  obtain ⟨p, rfl⟩ := hx
  have hp' : MemHkOn k Ω p.1 := MemHkOn_mono (Nat.le_succ k) p.2
  refine ⟨⟨p.1, hp'⟩, ?_⟩
  refine PiLp.ext (fun α => ?_)
  show hkImgFun Ω k p.1 hp' α
    = hmzRestrictLin Ω k (hkImgFun Ω (k + 1) p.1 p.2) α
  rw [hmzRestrictLin_apply, hkImgFun_apply, hkImgFun_apply]
  rfl

/-- **截断把完备化空间送进完备化空间**（闭集的原像论证）。 -/
theorem hkRestrictCLM_mem_closedSub {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {x : HmHilb Ω (k + 1)} (hx : x ∈ hkClosedSub Ω (k + 1)) :
    hmzRestrictCLM Ω k x ∈ hkClosedSub Ω k := by
  have hpre : IsClosed ((hmzRestrictCLM Ω k) ⁻¹'
      ((hkClosedSub Ω k : Submodule ℝ (HmHilb Ω k)) : Set (HmHilb Ω k))) :=
    (hkClosedSub_isClosed Ω k).preimage (hmzRestrictCLM Ω k).continuous
  have hsub : ((hkSub Ω (k + 1) : Submodule ℝ (HmHilb Ω (k + 1))) : Set (HmHilb Ω (k + 1)))
      ⊆ (hmzRestrictCLM Ω k) ⁻¹'
          ((hkClosedSub Ω k : Submodule ℝ (HmHilb Ω k)) : Set (HmHilb Ω k)) := by
    intro y hy
    change hmzRestrictCLM Ω k y ∈ hkClosedSub Ω k
    rw [hmzRestrictCLM_apply]
    exact hkSub_le_closedSub Ω k (hkRestrictLin_mem_sub hy)
  exact closure_minimal hsub hpre hx

/-- **截断嵌入** `HkHilb Ω (k+1) →L[ℝ] HkHilb Ω k`：完备化空间之间的连续线性映射，
算子范数 `≤ 1`。这是 Gelfand 三元组 `H^{k+1} ⊂ H^k` 的包含映射。 -/
noncomputable def hkToPrev (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    HkHilb Ω (k + 1) →L[ℝ] HkHilb Ω k :=
  ((hmzRestrictCLM Ω k).comp (Submodule.subtypeL (hkClosedSub Ω (k + 1)))).codRestrict
    (hkClosedSub Ω k) (fun x => hkRestrictCLM_mem_closedSub x.2)

/-- `hkToPrev` 的底层映射是截断算子。 -/
theorem hkToPrev_coe {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    (x : HkHilb Ω (k + 1)) :
    (hkToPrev Ω k x : HmHilb Ω k) = hmzRestrictLin Ω k (x : HmHilb Ω (k + 1)) := rfl

/-- **`hkToPrev` 是压缩的**（逐点）。 -/
theorem hk_norm_toPrev_le {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    (x : HkHilb Ω (k + 1)) : ‖hkToPrev Ω k x‖ ≤ ‖x‖ := by
  calc ‖hkToPrev Ω k x‖ = ‖hmzRestrictLin Ω k (x : HmHilb Ω (k + 1))‖ := rfl
    _ ≤ ‖(x : HmHilb Ω (k + 1))‖ := hmz_norm_restrictLin_le Ω k _
    _ = ‖x‖ := rfl

/-- **`hkToPrev` 的算子范数 `≤ 1`**。 -/
theorem hk_norm_toPrev_le_one (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    ‖hkToPrev Ω k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1)
  intro x
  simpa using hk_norm_toPrev_le (Ω := Ω) (k := k) x

/-- `hkToPrev` 在稠密子空间 `HkSubmodule` 上就是「降阶」。 -/
theorem hkToPrev_mkC {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    (p : HkSubmodule Ω (k + 1)) :
    hkToPrev Ω k (hkMkC Ω (k + 1) p)
      = hkMkC Ω k ⟨p.1, MemWkpOn.mono (Nat.le_succ k) p.2⟩ := by
  apply Subtype.ext
  have hp' : MemHkOn k Ω p.1 := MemHkOn_mono (Nat.le_succ k) p.2
  refine PiLp.ext (fun α => ?_)
  change hmzRestrictLin Ω k (hkImgFun Ω (k + 1) p.1 p.2) α = hkImgFun Ω k p.1 hp' α
  rw [hmzRestrictLin_apply, hkImgFun_apply, hkImgFun_apply]
  rfl

end otherSpaces

end LeanProject.PDE
