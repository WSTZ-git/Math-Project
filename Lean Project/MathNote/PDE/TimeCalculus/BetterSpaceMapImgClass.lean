import MathNote.PDE.TimeCalculus.BetterSpaceMapHmENormClass

/-!
# `betterSpaceMap` 装配层（续 6）：类层 `hVcompat` 的辅助砖（c）

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

## 用途

装配层把 `hVcompat` 类层化之后，需要两条搬运引理（lead 核定的 `hae` 两条腿）：

* **c（本文件）**：`HasWeakDerivMulti g α f` + `f ∈ L²(Ω)` ⟹
  `hmzImgFun Ω m g hg` 的第 `α` 坐标就是 **`toLp f`**（`f` 的 `L²` 类）。
  这是把「函数层弱导数」换成「`HmHilb` 坐标」的桥，`b` 与 `hae` 都复用它。
* **c₂（下一步）**：由 `hmzImgFun Ω m g hg α = toLp f` 反推
  `f =ᵐ[volume.restrict Ω] Classical.choose (hg'.toMemWkpOn α.1 …)`（`hg'` 是
  **另一个** `MemWkp0On` 证明，故需 `hmzImgFun_irrel` / `HasWeakDerivMulti.ae_eq` 换代表）。

## 关于 c 的假设（lead 提醒已确认）

`HasWeakDerivMulti g α f` **不含** `f` 的可积性（它只是「`f` 是 `g` 的 `α` 阶弱导数」），
所以 c 的右边 `MemLp.toLp f hf` 必须把 **`MemLp f 2 (volume.restrict Ω)` 作为显式假设**。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-- **c**：`f` 是 `g` 的 `α` 阶弱导数、且 `f ∈ L²(Ω)` 时，`hmzImgFun Ω m g hg` 的 `α`
坐标正是 `f` 的 `L²` 类 `memLp.toLp f`。

证明：`hmzImgFun_apply` + `hmzDerivLp` 把左边展开成内部代表 `Classical.choose (…)` 的
`toLp`；该代表与 `f` 都是 `g` 的 `α` 阶弱导数，由 `HasWeakDerivMulti.ae_eq` 在
`volume` 上 a.e. 相等（进而在 `volume.restrict Ω` 上），故 `MemLp.toLp_congr` 给出
两个 `L²` 类相等。 -/
theorem hmzImgFun_apply_eq_toLp {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g f : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemWkp0On 2 m Ω g)
    {α : ↥(listsUpTo (n := n) m)} (h : HasWeakDerivMulti g α.1 f)
    (hf : MemLp f 2 (volume.restrict Ω)) :
    hmzImgFun Ω m g hg α = MemLp.toLp f hf := by
  classical
  rw [hmzImgFun_apply, hmzDerivLp]
  refine MemLp.toLp_congr
    (Classical.choose_spec (hg.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2 hf ?_
  exact ae_restrict_of_ae (HasWeakDerivMulti.ae_eq
    (Classical.choose_spec (hg.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1 h)

/-- **c₂**：由 `hmzImgFun Ω m g hg` 的 `α` 坐标等于 `toLp f`，反推
`f =ᵐ[volume.restrict Ω] Classical.choose (hg'.toMemWkpOn α.1 …)`。

注意 `hg'` 可以是**另一个** `MemWkp0On` 证明（两个不同证明的
`Classical.choose` 代表只能 a.e. 相等），故需第二条腿 `HasWeakDerivMulti.ae_eq`。

两条腿（方向如 lead 所言，且 **不靠 `toLp` 单射性**）：

1. `choose (hg…) =ᵐ coeFn (toLp (choose (hg…)))`（`MemLp.coeFn_toLp` 的 `.symm`）
   `= coeFn (toLp f)`（`hx` 经 `hmzImgFun_apply` + `hmzDerivLp` 展开后得到的函数相等）
   `=ᵐ f`（`MemLp.coeFn_toLp` 正向）；
2. `choose (hg'…) =ᵐ choose (hg…)`（两者都是 `g` 的 `α` 阶弱导数，
   `HasWeakDerivMulti.ae_eq` + `ae_restrict_of_ae`）。 -/
theorem ae_eq_choose_of_hmzImgFun_eq {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g f : EuclideanSpace ℝ (Fin n) → ℝ} (hg hg' : MemWkp0On 2 m Ω g)
    {α : ↥(listsUpTo (n := n) m)} (hf : MemLp f 2 (volume.restrict Ω))
    (hx : hmzImgFun Ω m g hg α = MemLp.toLp f hf) :
    f =ᵐ[volume.restrict Ω]
      Classical.choose (hg'.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)) := by
  classical
  -- (1) `choose (hg…) =ᵐ f`
  have h1 : Classical.choose (hg.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))
      =ᵐ[volume.restrict Ω] f := by
    have hcoe : ((Classical.choose_spec (hg.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2.toLp
          (Classical.choose (hg.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))) :
            EuclideanSpace ℝ (Fin n) → ℝ)
        = (MemLp.toLp f hf : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [← hx, hmzImgFun_apply, hmzDerivLp]
    calc Classical.choose (hg.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))
        =ᵐ[volume.restrict Ω]
          ((Classical.choose_spec (hg.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2.toLp
            (Classical.choose (hg.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))) :
              EuclideanSpace ℝ (Fin n) → ℝ) := (MemLp.coeFn_toLp _).symm
      _ =ᵐ[volume.restrict Ω] (MemLp.toLp f hf : EuclideanSpace ℝ (Fin n) → ℝ) :=
          Eventually.of_forall fun x => congrFun hcoe x
      _ =ᵐ[volume.restrict Ω] f := MemLp.coeFn_toLp hf
  -- (2) 两个 `choose` 的 a.e. 互换
  have h2 : Classical.choose (hg'.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))
      =ᵐ[volume.restrict Ω] Classical.choose (hg.toMemWkpOn α.1 (mem_listsUpTo.mp α.2)) :=
    ae_restrict_of_ae (HasWeakDerivMulti.ae_eq
      (Classical.choose_spec (hg'.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1
      (Classical.choose_spec (hg.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1)
  exact (h2.symm.trans h1).symm

/-- **b（参数化）**：若 `ut t ∈ W^{m+1}_0(Ω)`、其各阶弱导数是 `V α t`、
且每个 `V α t` 属 `L²(Ω)`，则 `ut t` 在 `HmHilb Ω (m+1)` 中的像就是
`WithLp.toLp 2 (fun α => V α t)`。

**参数化的意义**：本定理不引用 `ut` 的构造、也不引用装配层的 `Good` 谓词
（只吃 `hut0`/`hderiv`/`hVlp` 三条），故可在本文件独立验证；装配层那边只需「接线」。

证明：`hmzImgFun_apply_eq_toLp`（c）逐坐标给 `hmzImgFun … α = toLp (V α t)`，
再 `Lp.toLp_coeFn` 消去 `toLp`；最后 `WithLp.ofLp_injective` 把坐标相等提升为
`HmHilb` 元素相等。 -/
theorem hmzImgFun_ut_eq {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {V : ↥(listsUpTo (n := n) (m + 1)) → ℝ → L2 Ω}
    {ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    (hut0 : MemWkp0On 2 (m + 1) Ω (ut t))
    (hderiv : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      HasWeakDerivMulti (ut t) α.1 ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ))
    (hVlp : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      MemLp ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ω)) :
    hmzImgFun Ω (m + 1) (ut t) hut0 = WithLp.toLp 2 (fun α => V α t) := by
  classical
  have hcoord : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      hmzImgFun Ω (m + 1) (ut t) hut0 α = V α t := by
    intro α
    rw [hmzImgFun_apply_eq_toLp hut0 (hderiv α) (hVlp α), Lp.toLp_coeFn]
  refine WithLp.ofLp_injective 2 ?_
  simp only [hmzImgFun, WithLp.ofLp_toLp]
  funext α
  exact hcoord α

set_option maxHeartbeats 1000000 in
/-- **b′（a.e. 形式）**：`hderiv` 只需给出「弱导数的某个代表与 `V α t` 在 `Ω` 上
a.e. 相等」，结论与 `hmzImgFun_ut_eq` 相同。

理由：`hmzImgFun_apply_eq_toLp` 只把 `toLp` 换到具体代表上，而 `toLp` 只依赖
`L²(Ω)` 类，故代表换成 `g` 再用 `MemLp.toLp_congr` 与 `V α t` 对齐即可。 -/
theorem hmzImgFun_ut_eq_of_ae {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {V : ↥(listsUpTo (n := n) (m + 1)) → ℝ → L2 Ω}
    {ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    (hut0 : MemWkp0On 2 (m + 1) Ω (ut t))
    (hderiv : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, HasWeakDerivMulti (ut t) α.1 g ∧
        g =ᵐ[volume.restrict Ω] ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ))
    (hVlp : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      MemLp ((V α t : L2 Ω) : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict Ω)) :
    hmzImgFun Ω (m + 1) (ut t) hut0 = WithLp.toLp 2 (fun α => V α t) := by
  classical
  have hcoord : ∀ α : ↥(listsUpTo (n := n) (m + 1)),
      hmzImgFun Ω (m + 1) (ut t) hut0 α = V α t := by
    intro α
    obtain ⟨g, hg, hgae⟩ := hderiv α
    have hgLp : MemLp g 2 (volume.restrict Ω) :=
      MemLp.ae_eq (ae_restrict_of_ae (HasWeakDerivMulti.ae_eq
        (Classical.choose_spec (hut0.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).1 hg))
        (Classical.choose_spec (hut0.toMemWkpOn α.1 (mem_listsUpTo.mp α.2))).2
    rw [hmzImgFun_apply_eq_toLp hut0 hg hgLp, ← Lp.toLp_coeFn (V α t) (Lp.memLp (V α t))]
    exact MemLp.toLp_congr hgLp (Lp.memLp (V α t)) hgae
  refine WithLp.ofLp_injective 2 ?_
  simp only [hmzImgFun, WithLp.ofLp_toLp]
  funext α
  exact hcoord α

end otherSpaces

end LeanProject.PDE
