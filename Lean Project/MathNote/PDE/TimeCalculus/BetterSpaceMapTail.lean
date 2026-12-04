import MathNote.PDE.TimeCalculus.BetterSpaceMapDerivIdentity

/-!
# `betterSpaceMap` 第 3 步（砖②）：把配对从 `v` 搬到 `D^{α.tail}v` 上

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

`BetterSpaceMapDerivIdentity.hasWeakDerivTime_iterDeriv_raw`（第 1–2 步）给出

`∫_t φ'(t)·∫_Ω (D^αu(t))·w = -(-1)^{|α|} ∫_t φ(t)·∫_Ω v(t)·(D^{α.reverse}w)`。

本文件（第 3 步）把右端内层的配对**从 `v` 搬到 `v` 的弱导数上**：

`∫_Ω v(t)·(D^{α.reverse}w) = (-1)^m · ∫_Ω (D^{α.tail}v(t))·(∂_{α.head}w)`，

其中 `|α| = m+1`，`α.reverse = α.reverse.dropLast ++ [α.reverse.getLast] = α.tail.reverse ++ [α.head]`
（桥梁是 `List.dropLast_reverse`，README 陷阱 67）。于是

`-(-1)^{m+1}·(-1)^m = -(-1)^{2m+1} = +1`，

第 1–3 步合起来是

`∫_t φ'(t)·∫_Ω (D^αu(t))·w = ∫_t φ(t)·weakPairingH1Zero Ω (D^{α.tail}v(t)) (α.head) w`。

**右端已不是函数配对 `∫_Ω v_t·w` 而是泛函值** `weakPairingH1Zero`（砖③ 的 `H^{-1}` 载体），
这正是第 4 步（检验类从 `C_c^∞(Ω)` 扩到 `H^1_0(Ω)`）要处理的对象；见
`BetterSpaceMapFunctional.lean`。

次序约定（README 陷阱 8、67）：`iterDeriv` 的首元最外层；砖②
（`integral_mul_iterDeriv_eq`）把多指标拆成 `β ++ [i]`，取
`β := α.reverse.dropLast`、`i := α.reverse.getLast = α.head`，则 `β.reverse = α.tail`
（`List.dropLast_reverse` 一次给出 `α.reverse.dropLast = α.tail.reverse`）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-! ## 一、`List` 指标桥与固定证明项 -/

/-- **拆解桥**：`α.reverse = α.reverse.dropLast ++ [α.reverse.getLast]`。 -/
theorem dropLast_append_getLast_reverse {α : MultiIndex n} (h : α.reverse ≠ []) :
    α.reverse.dropLast ++ [α.reverse.getLast h] = α.reverse :=
  List.dropLast_append_getLast h

/-- **反转桥**：`(α.reverse.dropLast).reverse = α.tail`。

这是 README 陷阱 67 记的那条唯一可靠的桥梁：`List.dropLast_reverse` 给出
`α.reverse.dropLast = α.tail.reverse`，再反转一次（`List.reverse_reverse`）即得。
**不要**把 `α.tail` 写成 `α.dropLast`，两者在 `|α| ≥ 2` 时不同。 -/
theorem reverse_dropLast_reverse {α : MultiIndex n} :
    α.reverse.dropLast.reverse = α.tail := by
  rw [List.dropLast_reverse, List.reverse_reverse]

/-- `|α.reverse.dropLast| = m`（`|α| = m+1` 时）。 -/
theorem length_reverse_dropLast {α : MultiIndex n} {m : ℕ} (hα : α.length = m + 1) :
    α.reverse.dropLast.length = m := by
  rw [List.length_dropLast, List.length_reverse, hα]
  omega

/-- `|α| = m+1` 时 `α ≠ []`。作为**固定的证明项**使用，避免 `rw` 因证明项句法差异失配。 -/
theorem ne_nil_of_length_eq_succ {α : MultiIndex n} {m : ℕ} (hα : α.length = m + 1) :
    α ≠ [] := by
  intro h
  rw [h] at hα
  simp at hα

/-- **`α.tail` 作为 `listsUpTo m` 的元素**（`|α| = m+1` 时）。

`hmzDerivRep Ω m v (tailIdx hα) t` 就是 `D^{α.tail}v(t)` 的总函数代表。 -/
def tailIdx {α : MultiIndex n} {m : ℕ} (hα : α.length = m + 1) :
    ↥(listsUpTo (n := n) m) :=
  ⟨α.tail, mem_listsUpTo.mpr (by rw [List.length_tail, hα]; omega)⟩

/-! ## 二、试验函数上的 `weakPairingH1Zero`（砖③ 的展开） -/

/-- **砖③ 的展开**：对试验函数 `ψ ∈ C_c^∞(Ω)`，泛函值 `weakPairingH1Zero Ω g i ψ`
就是积分 `∫_Ω g·∂ᵢψ`。

证明：`weakPairingH1Zero_apply` 给出它等于 `∫_Ω g·(choose 的 ∂ᵢψ 代表)`，
而该代表与 `iterDeriv ψ [i]` 只差一个零测集（弱导数的 a.e. 唯一性
`HasWeakDerivMulti.ae_eq` + `hasWeakDerivMulti_iterDeriv`），再用
`integral_mul_congr_ae_restrict` 搬运。**不需要** `g ∈ L²`（两侧都是全函数积分）。 -/
theorem weakPairingH1Zero_eq_integral_iterDeriv
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hc : HasCompactSupport ψ) :
    weakPairingH1Zero Ω g i ψ = ∫ x in Ω, g x * iterDeriv ψ [i] x := by
  have hψw : MemWkpOn 2 1 Ω ψ := memWkpOn_of_contDiff_of_hasCompactSupport hψ hc 2 1 Ω
  have hch : HasWeakDerivMulti ψ [i] (Classical.choose (hψw [i] (length_singleton_le_one i))) :=
    (Classical.choose_spec (hψw [i] (length_singleton_le_one i))).1
  have hiter : HasWeakDerivMulti ψ [i] (iterDeriv ψ [i]) := hasWeakDerivMulti_iterDeriv hψ [i]
  have heq : Classical.choose (hψw [i] (length_singleton_le_one i))
      =ᵐ[volume.restrict Ω] iterDeriv ψ [i] :=
    ae_restrict_of_ae (hch.ae_eq hiter)
  rw [weakPairingH1Zero_apply hψw, integral_mul_congr_ae_restrict heq]

/-! ## 三、空间层砖②（单个时刻，弱导数代表作为显式参数） -/

/-- **第 3 步（空间层）**：`|α| = m+1`、`g` 是 `v` 的 `α.tail` 阶弱导数、
`ψ ∈ C_c^∞(Ω)` 时

`∫_Ω v·(D^{α.reverse}ψ) = (-1)^m · ∫_Ω g·(∂_{α.head}ψ)`。

即「把 `|α|-1 = m` 个导数搬到 `v` 上，只剩一阶导数 `∂_{α.head}ψ` 在试验函数上」。
证明：对 `v` 用砖②（`integral_mul_iterDeriv_eq`），多指标取
`β := α.reverse.dropLast`、`i := α.reverse.getLast`，再用两条 `List` 桥
（`dropLast_append_getLast_reverse`、`reverse_dropLast_reverse`、`List.getLast_reverse`）
把 `β ++ [i]` 认成 `α.reverse`、`β.reverse` 认成 `α.tail`、`i` 认成 `α.head`；
两端的全空间积分再换成 `Ω` 上的积分（被积函数的支撑含于 `Ω`）。 -/
theorem integral_mul_iterDeriv_reverse_eq {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v g : EuclideanSpace ℝ (Fin n) → ℝ}
    {α : MultiIndex n} (hα : α.length = m + 1) (hαne : α ≠ [])
    (hg : HasWeakDerivMulti v α.tail g)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ Ω) :
    ∫ x in Ω, v x * iterDeriv ψ α.reverse x
      = (-1 : ℝ) ^ m * ∫ x in Ω, g x * iterDeriv ψ [α.head hαne] x := by
  classical
  have hne : α.reverse ≠ [] := by simpa using hαne
  -- 弱导数的指标转换（`HasWeakDerivMulti` 的指标不是依赖参数，可安全改写）
  have hg' : HasWeakDerivMulti v α.reverse.dropLast.reverse g := by
    rw [reverse_dropLast_reverse]
    exact hg
  -- 砖②，多指标取 `β := α.reverse.dropLast`、`i := α.reverse.getLast`
  have hbr := integral_mul_iterDeriv_eq (β := α.reverse.dropLast)
    (i := α.reverse.getLast hne) hg' hψ hc hsub
  rw [dropLast_append_getLast_reverse hne] at hbr
  rw [List.getLast_reverse] at hbr
  -- 左端：全空间积分 ⟹ `Ω` 上的积分（`D^{α.reverse}ψ` 的支撑含于 `Ω`）
  have h1 : ∫ x, v x * iterDeriv ψ α.reverse x
      = ∫ x in Ω, v x * iterDeriv ψ α.reverse x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport
        (fun h => hx ((tsupport_iterDeriv_subset' α.reverse).trans hsub h)), mul_zero]).symm
  have hiter : tsupport (iterDeriv ψ [α.head hαne]) ⊆ Ω :=
    (tsupport_iterDeriv_subset' [α.head hαne]).trans hsub
  have h2 : ∫ x, g x * iterDeriv ψ [α.head hαne] x
      = ∫ x in Ω, g x * iterDeriv ψ [α.head hαne] x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hiter h)), mul_zero]).symm
  rw [h1, h2, show α.reverse.dropLast.length = m from length_reverse_dropLast hα] at hbr
  exact hbr

/-! ## 四、时间层砖②（与第 1–2 步合成） -/

/-- **第 1–3 步合成**：`α : ↥(listsUpTo (m+2))`、`|α| = m+1` 时

`∫_t φ'(t)·∫_Ω (D^αu(t))·w = ∫_t φ(t)·weakPairingH1Zero Ω (D^{α.tail}v(t)) (α.head) w`。

右端的内层配对是 `D^{α.tail}v(t)`（`v` 的 `m` 阶弱导数，取值于 `L²`）与
`∂_{α.head}w` 的 `H^{-1}`-型配对，**不再**是函数配对 `∫_Ω v_t·w`；
把 `w` 从 `C_c^∞` 扩到 `H^1_0` 需要单独的延拓（见 `BetterSpaceMapFunctional.lean`）。

证明：`hasWeakDerivTime_iterDeriv_raw` 给出第 1–2 步；对 a.e. `t` 用空间层砖②
（`hv.1` 给 a.e. `v t ∈ W^{m,2}_0 ⊆ W^{m,2}`，弱导数代表取总函数 `hmzDerivRep`），
再用 `weakPairingH1Zero_eq_integral_iterDeriv` 把积分形式换成泛函形式；
最后合并符号 `-(-1)^{m+1}·(-1)^m = +1`。 -/
theorem hasWeakDerivTime_iterDeriv_tail {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemL2HmZeroTime Ω T (m + 2) u)
    (hv : MemL2HmZeroTime Ω T m v)
    (hderiv : HasWeakDerivTimeAgainst Ω T u v)
    (α : ↥(listsUpTo (n := n) (m + 2))) (hα : α.1.length = m + 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hcφ : HasCompactSupport φ)
    (hsubφ : Function.support φ ⊆ Set.Ioo 0 T)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : TestFunction Ω w) :
    (∫ t in Set.Ioo 0 T, deriv φ t *
        (∫ x in Ω, hmzDerivRep Ω (m + 2) u α t x * w x)) =
      ∫ t in Set.Ioo 0 T, φ t *
        weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hα) t)
          (α.1.head (ne_nil_of_length_eq_succ hα)) w := by
  classical
  have hαne : α.1 ≠ [] := ne_nil_of_length_eq_succ hα
  -- 第 1–2 步（把 `|α|` 换成 `m+1`）
  have hraw := hasWeakDerivTime_iterDeriv_raw hu hderiv α hφ hcφ hsubφ hw
  rw [hα] at hraw
  -- 积分形式的内层配对（`P t := ∫_Ω (D^{α.tail}v(t))·∂_{α.head}w`）
  set P : ℝ → ℝ := fun t =>
    ∫ x in Ω, hmzDerivRep Ω m v (tailIdx hα) t x *
      iterDeriv w [α.1.head hαne] x with hP
  -- 符号：`(-1)^{m+1} * (-1)^m = -1`
  have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -1 := by
    rw [← pow_add]
    exact (show Odd (m + 1 + m) from ⟨m, by ring⟩).neg_one_pow
  -- a.e. `t`：空间层砖②
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (∫ x in Ω, v t x * iterDeriv w α.1.reverse x) = (-1 : ℝ) ^ m * P t := by
    filter_upwards [hv.1] with t hvt
    have hmemHk : MemHkOn m Ω (v t) := hvt.toMemWkpOn
    have hg : HasWeakDerivMulti (v t) α.1.tail
        (hmzDerivRep Ω m v (tailIdx hα) t) := by
      rw [hmzDerivRep_of_mem (tailIdx hα) hmemHk]
      exact (Classical.choose_spec
        (hmemHk.toMemWkpOn (tailIdx hα).1 (mem_listsUpTo.mp (tailIdx hα).2))).1
    have hbr := integral_mul_iterDeriv_reverse_eq hα hαne hg hw.contDiff
      hw.hasCompactSupport hw.tsupport_subset
    show (∫ x in Ω, v t x * iterDeriv w α.1.reverse x)
      = (-1 : ℝ) ^ m * ∫ x in Ω, hmzDerivRep Ω m v (tailIdx hα) t x *
          iterDeriv w [α.1.head hαne] x
    exact hbr
  -- 把 a.e. 等式代进时间积分
  have hstep : (∫ t in Set.Ioo 0 T, φ t *
        (∫ x in Ω, v t x * iterDeriv w α.1.reverse x))
      = ∫ t in Set.Ioo 0 T, φ t * ((-1 : ℝ) ^ m * P t) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [ht]
  -- 符号常数提出
  have hfac : (∫ t in Set.Ioo 0 T, φ t * ((-1 : ℝ) ^ m * P t))
      = (-1 : ℝ) ^ m * ∫ t in Set.Ioo 0 T, φ t * P t := by
    rw [← integral_const_mul]
    congr 1
    funext t
    ring
  -- 积分形式 ⟹ 泛函形式（逐 `t` 的砖③ 展开）
  have hbridge : (∫ t in Set.Ioo 0 T, φ t * P t)
      = ∫ t in Set.Ioo 0 T, φ t *
          weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hα) t)
            (α.1.head hαne) w := by
    refine integral_congr_ae ?_
    refine Eventually.of_forall fun t => ?_
    show φ t * (∫ x in Ω, hmzDerivRep Ω m v (tailIdx hα) t x *
        iterDeriv w [α.1.head hαne] x)
      = φ t * weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hα) t)
          (α.1.head hαne) w
    rw [weakPairingH1Zero_eq_integral_iterDeriv (i := α.1.head hαne)
      hw.contDiff hw.hasCompactSupport]
  calc (∫ t in Set.Ioo 0 T, deriv φ t *
        (∫ x in Ω, hmzDerivRep Ω (m + 2) u α t x * w x))
      = -((-1 : ℝ) ^ (m + 1) *
          ∫ t in Set.Ioo 0 T, φ t *
            (∫ x in Ω, v t x * iterDeriv w α.1.reverse x)) := hraw
    _ = -((-1 : ℝ) ^ (m + 1) *
          ∫ t in Set.Ioo 0 T, φ t * ((-1 : ℝ) ^ m * P t)) := by rw [hstep]
    _ = -((-1 : ℝ) ^ (m + 1) *
          ((-1 : ℝ) ^ m * ∫ t in Set.Ioo 0 T, φ t * P t)) := by rw [hfac]
    _ = -(((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m) *
          ∫ t in Set.Ioo 0 T, φ t * P t) := by ring
    _ = -((-1 : ℝ) * ∫ t in Set.Ioo 0 T, φ t * P t) := by rw [hsign]
    _ = -((-1 : ℝ) * ∫ t in Set.Ioo 0 T, φ t *
          weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hα) t)
            (α.1.head hαne) w) := by rw [hbridge]
    _ = ∫ t in Set.Ioo 0 T, φ t *
          weakPairingH1Zero Ω (hmzDerivRep Ω m v (tailIdx hα) t)
            (α.1.head hαne) w := by ring

end otherSpaces

end LeanProject.PDE
