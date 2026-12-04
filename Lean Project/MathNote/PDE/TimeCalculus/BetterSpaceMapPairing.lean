import MathNote.PDE.TimeCalculus.OtherSpaces
import MathNote.PDE.WeakDeriv.Ch05Def

/-!
# `betterSpaceMap` 的配对砖：`C_c^∞` 配对界与 `H^1_0` 延拓

对应 LaTeX：`Chapter-05/section-09.tex`（`theorem:ch05-更好空间映射`，Evans §5.9 定理 4）。

`betterSpaceMap` 的 Lions–Magenes 路线要逐多指标 `|α| = m+1` 把 `D^α u` 视为取值于
`L²(Ω)` 的时间函数，其时间弱导数落在 `H^{-1}(Ω)` 中。对试验函数 `ψ ∈ C_c^∞(Ω)`，该
`H^{-1}` 元素由 `⟨G_α, ψ⟩ = (-1)^{m+1} ∫_Ω v · D^α ψ` 给出（`v = u'`）。本文件交付这条
路线所需的三块**独立**砖：

* **砖①**（`exists_extHasWeakDerivMultiOn`、`hasWeakDerivByParts_of_memWkpOn`）：
  `MemWkpOn` 给的是**全空间**迭代弱导数 `HasWeakDerivMulti`
  （`WeakDeriv/Sobolev.lean:34`，用全空间分部积分定义），而开集上的积分恒等式
  `extHasWeakDerivMultiOn.integral_byParts`（`WeakDeriv/Ch05Def.lean:98`）需要开集**局部**
  版本的迭代弱导数。桥 `extHasWeakDerivMultiOn.of_hasWeakDerivMulti`
  （`WeakDeriv/WeakDerivOn.lean:350`）已经证过（对 `tsupport ψ ⊆ Ω` 的试验函数，
  `∫_Ω v ψ = ∫ v ψ`，全空间恒等式直接给出局部恒等式）；本节把这座桥包装成
  `MemWkpOn` 接口，并给出配对所需的阶数索引 `α.reverse.tail = α.dropLast.reverse`
  （长度 `|α| - 1`，`List.tail_reverse`）。

* **砖②**（`integral_mul_iterDeriv_eq`、`abs_integral_mul_iterDeriv_le`）：对 `v` 的
  `β` 阶弱导数 `g` 与试验函数 `ψ`，
  `∫ v · D^{β ++ [i]}ψ = (-1)^{|β|} ∫ g · ∂ᵢψ`，进而
  `|∫ v · D^{β ++ [i]}ψ| ≤ ‖g‖_{L²} · ‖∂ᵢψ‖_{L²}`。
  即「把 `β` 个导数搬到 `v` 上，只剩一阶导数在 `ψ` 上」，再用 Cauchy–Schwarz。

* **砖③**（`weakPairingH1Zero_memHneg1` 等）：把砖②的配对延拓到 `H^1_0(Ω)` 并证明线性性，
  得到 `MemHneg1 Ω`（连续线性泛函）元素。零迹情形下 `C_c^∞(Ω)` 在 `H^1_0(Ω)` 中稠密
  （`MemWkp0On` 的定义自带逼近列），这正是延拓的红利；非零迹时同一条路不通。

## 次序约定（README 陷阱 8）

库的 `iterDeriv φ is` 把 `is` 的**首元**当最外层，而 `HasWeakDerivByParts u g is Ω`
陈述里配的是 `iterDeriv φ is.reverse`（分部积分把「最外层被求导方向」与「最内层试验函数
导数」配对）。本文件因此把 `α` 拆成 `β ++ [i]` 而不是 `i :: β`：末元 `i` 是被搬到 `v`
上的那一个，`β` 保持原次序出现，`is := β.reverse` 使 `is.reverse = β`
（`List.reverse_reverse`），从而 `iterDeriv ψ (β ++ [i]) = iterDeriv (∂ᵢψ) β`
（`iterDeriv_append_single`）与 `byParts` 的 `iterDeriv (∂ᵢψ) is.reverse` 逐字对上。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

namespace otherSpaces

/-! ## 砖①：`MemWkpOn` 的全空间迭代弱导数 → 开集局部迭代弱导数 -/

/-- **砖①（全局版）**：`v ∈ W^{k,p}(Ω)` 的 `α` 阶弱导数的「尾部反转」形式。

`MemWkpOn p k Ω v` 是逐多指标给出的**全空间**弱导数；对任意 `|α| ≤ k`，取
`is := α.reverse.tail`（即 `α.dropLast.reverse`，长度 `|α| - 1`），也有全空间迭代弱导数
`HasWeakDerivMulti v is g` 且 `g ∈ Lᵖ(Ω)`。

存在性直接来自 `MemWkpOn` 的定义；唯一需要核对的是阶数
`|α.reverse.tail| = |α| - 1 ≤ k`。 -/
theorem exists_hasWeakDerivMulti_reverse_tail {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemWkpOn p k Ω v) {α : MultiIndex n} (hα : α.length ≤ k) :
    ∃ g, HasWeakDerivMulti v α.reverse.tail g ∧ MemLp g p (volume.restrict Ω) :=
  hv _ (by rw [List.length_tail, List.length_reverse]; omega)

/-- **砖①（局部版，主形式）**：`MemWkpOn p k Ω v` 的每个 `|is| ≤ k` 阶全空间迭代弱导数
同时也是开集 `Ω` 上的**局部**迭代弱导数，且保持 `Lᵖ(Ω)` 归属。

这就是所需的桥 `HasWeakDerivMulti → extHasWeakDerivMultiOn`：`HasWeakDeriv` 的定义
（`WeakDeriv/WeakDeriv.lean:42`）对**一切**光滑紧支撑试验函数给出全空间积分恒等式，
限制到 `tsupport ψ ⊆ Ω` 的子族即得 `extHasWeakDerivOn`；逐层归纳即得迭代版本，
已由 `extHasWeakDerivMultiOn.of_hasWeakDerivMulti`（`WeakDeriv/WeakDerivOn.lean:350`）
证过，本节只是把它包装进 `MemWkpOn` 的存在性陈述。 -/
theorem exists_extHasWeakDerivMultiOn {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemWkpOn p k Ω v) {is : MultiIndex n} (his : is.length ≤ k) :
    ∃ g, extHasWeakDerivMultiOn v is g Ω ∧ MemLp g p (volume.restrict Ω) := by
  obtain ⟨g, hg, hl⟩ := hv is his
  exact ⟨g, extHasWeakDerivMultiOn.of_hasWeakDerivMulti hg, hl⟩

/-- **砖①（尾部反转版）**：`exists_extHasWeakDerivMultiOn` 在 `is := α.reverse.tail` 处。 -/
theorem exists_extHasWeakDerivMultiOn_reverse_tail {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemWkpOn p k Ω v) {α : MultiIndex n} (hα : α.length ≤ k) :
    ∃ g, extHasWeakDerivMultiOn v α.reverse.tail g Ω ∧ MemLp g p (volume.restrict Ω) :=
  exists_extHasWeakDerivMultiOn hv (by rw [List.length_tail, List.length_reverse]; omega)

/-- **砖①（可直接配对的形式）**：`MemWkpOn` 的弱导数满足笔记的积分恒等式
`HasWeakDerivByParts`（`WeakDeriv/Ch05Def.lean:52`）。

这是砖②的直接入口：`HasWeakDerivByParts v g is Ω` 对一切 `φ ∈ C_c^∞(Ω)` 给出
`∫ v · D^{is}φ = (-1)^{|is|} ∫ g · φ`（其中 `D^{is}φ = iterDeriv φ is.reverse`）。 -/
theorem hasWeakDerivByParts_of_memWkpOn {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemWkpOn p k Ω v) {is : MultiIndex n} (his : is.length ≤ k) :
    ∃ g, HasWeakDerivByParts v g is Ω ∧ MemLp g p (volume.restrict Ω) := by
  obtain ⟨g, hg, hl⟩ := exists_extHasWeakDerivMultiOn hv his
  exact ⟨g, extHasWeakDerivMultiOn.integral_byParts is g hg, hl⟩

/-! ## 砖②：`C_c^∞` 试验函数的配对界 -/

/-- 受限测度上的 **Cauchy–Schwarz 积分估计**（`L²` 版）：
`|∫ f φ| ≤ ‖f‖_{L²} ‖φ‖_{L²}`。

证明：`|∫ f φ| ≤ ∫ ‖f φ‖ = ∫ ‖f‖‖φ‖`，对后者的两个非负因子用 Hölder
（`integral_mul_le_Lp_mul_Lq_of_nonneg`，指数对 `(2,2)`），再用
`lpNorm_eq_integral_norm_rpow_toReal` 把 `(∫ ‖·‖²)^{1/2}` 认成 `lpNorm · 2`。 -/
theorem abs_integral_mul_le_lpNorm_two {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f φ : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 μ) (hφ : MemLp φ 2 μ) :
    |∫ x, f x * φ x ∂μ| ≤ lpNorm f 2 μ * lpNorm φ 2 μ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    exact ⟨by norm_num, by norm_num⟩
  have h1 : |∫ x, f x * φ x ∂μ| ≤ ∫ x, ‖f x * φ x‖ ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x * φ x)
  have h2 : ∫ x, ‖f x * φ x‖ ∂μ = ∫ x, ‖f x‖ * ‖φ x‖ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [norm_mul]
  rw [h2] at h1
  have h3 : ∫ x, ‖f x‖ * ‖φ x‖ ∂μ
      ≤ (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫ x, ‖φ x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
      (Eventually.of_forall fun x => norm_nonneg (f x))
      (Eventually.of_forall fun x => norm_nonneg (φ x))
      (by simpa using hf.norm) (by simpa using hφ.norm)
  have key : (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫ x, ‖φ x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
      = lpNorm f 2 μ * lpNorm φ 2 μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by simp)
        hf.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by simp)
        hφ.aestronglyMeasurable]
    norm_num
  linarith

/-- **砖②（配对恒等式）**：`β` 个导数从试验函数搬到 `v` 上。

设 `g = D^β v`（弱导数意义下，次序取 `β.reverse` 以配合库的 `byParts` 约定），
`ψ` 是 `C_c^∞(Ω)` 试验函数，则
`∫ v · D^{β ++ [i]}ψ = (-1)^{|β|} ∫ g · ∂ᵢψ`。

证明：`iterDeriv ψ (β ++ [i]) = iterDeriv (∂ᵢψ) β`（`iterDeriv_append_single`），
再对 `is := β.reverse` 用 `extHasWeakDerivMultiOn.integral_byParts`
（`is.reverse = β`，`List.reverse_reverse`），试验函数取 `∂ᵢψ`。 -/
theorem integral_mul_iterDeriv_eq {β : MultiIndex n} {i : Fin n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : HasWeakDerivMulti v β.reverse g)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ Ω) :
    ∫ x, v x * iterDeriv ψ (β ++ [i]) x
      = (-1 : ℝ) ^ β.length * ∫ x, g x * iterDeriv ψ [i] x := by
  have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv ψ [i]) := contDiff_iterDeriv hψ [i]
  have hψc : HasCompactSupport (iterDeriv ψ [i]) := hasCompactSupport_iterDeriv hc [i]
  have hψs : tsupport (iterDeriv ψ [i]) ⊆ Ω := (tsupport_iterDeriv_subset' [i]).trans hsub
  have hbp : ∫ x, v x * iterDeriv (iterDeriv ψ [i]) β x
      = (-1 : ℝ) ^ β.length * ∫ x, g x * iterDeriv ψ [i] x := by
    have h0 := extHasWeakDerivMultiOn.integral_byParts β.reverse g
      (extHasWeakDerivMultiOn.of_hasWeakDerivMulti hv) (iterDeriv ψ [i]) hψcd hψc hψs
    simpa only [List.reverse_reverse, List.length_reverse] using h0
  rw [iterDeriv_append_single]
  exact hbp

/-- **砖②（配对界，`C_c^∞` 版）**：

`|∫_Ω v · D^{β ++ [i]}ψ| ≤ ‖D^β v‖_{L²(Ω)} · ‖∂ᵢψ‖_{L²(Ω)}`。

这是把 `H^m` 尺度的导数搬到 `v` 上、只留一阶导数在试验函数上之后，用
Cauchy–Schwarz（`abs_integral_mul_le_lpNorm_two`）得到的；符号 `(-1)^{|β|}` 的绝对值
为 `1`，不进入估计。注意右端第二个因子是**一阶**导数的 `L²` 范数——这正是
`H^1` 尺度。 -/
theorem abs_integral_mul_iterDeriv_le {β : MultiIndex n} {i : Fin n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : HasWeakDerivMulti v β.reverse g)
    (hg : MemLp g 2 (volume.restrict Ω))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ Ω) :
    |∫ x, v x * iterDeriv ψ (β ++ [i]) x| ≤
      (eLpNorm g 2 (volume.restrict Ω)).toReal *
        (eLpNorm (iterDeriv ψ [i]) 2 (volume.restrict Ω)).toReal := by
  have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv ψ [i]) := contDiff_iterDeriv hψ [i]
  have hψc : HasCompactSupport (iterDeriv ψ [i]) := hasCompactSupport_iterDeriv hc [i]
  have hψs : tsupport (iterDeriv ψ [i]) ⊆ Ω := (tsupport_iterDeriv_subset' [i]).trans hsub
  -- 把全空间积分换成 `Ω` 上的积分（`∂ᵢψ` 的支撑在 `Ω` 内）
  have hconv : ∫ x, g x * iterDeriv ψ [i] x
      = ∫ x in Ω, g x * iterDeriv ψ [i] x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψs h)), mul_zero]).symm
  have hmem : MemLp (iterDeriv ψ [i]) 2 (volume.restrict Ω) :=
    (hψcd.continuous.memLp_of_hasCompactSupport hψc).mono_measure Measure.restrict_le_self
  rw [integral_mul_iterDeriv_eq hv hψ hc hsub, hconv, abs_mul]
  have hsign : |(-1 : ℝ) ^ β.length| = 1 := by
    rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [hsign, one_mul]
  exact abs_integral_mul_le_lpNorm_two hg hmem

/-- **砖②（`W^{m,2}` 半范数版）**：`MemWkpOn 2 m Ω v` 直接给出
`|∫ v · D^{β ++ [i]}ψ| ≤ ‖v‖_{W^{m,2}} · ‖∂ᵢψ‖_{L²}`（`|β| = m`）。

弱导数的 `Classical.choose` 代表与 `g` 只差一个零测集（`HasWeakDerivMulti.ae_eq`），
故 `‖g‖_{L²} ≤ wkpENorm 2 m Ω v`（`Finset.single_le_sum`）。 -/
theorem abs_integral_mul_iterDeriv_le_wkpENorm {m : ℕ} {β : MultiIndex n} {i : Fin n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemWkpOn 2 m Ω v) (hβ : β.length = m)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ Ω) :
    |∫ x, v x * iterDeriv ψ (β ++ [i]) x| ≤
      (wkpENorm 2 m Ω v hv).toReal *
        (eLpNorm (iterDeriv ψ [i]) 2 (volume.restrict Ω)).toReal := by
  obtain ⟨g, hg, hgl⟩ := hv β.reverse (by rw [List.length_reverse, hβ])
  refine le_trans (abs_integral_mul_iterDeriv_le hg hgl hψ hc hsub) ?_
  have hgle : eLpNorm g 2 (volume.restrict Ω) ≤ wkpENorm 2 m Ω v hv := by
    rw [wkpENorm]
    set isb : ↥(listsUpTo (n := n) m) :=
      ⟨β.reverse, mem_listsUpTo.mpr (by rw [List.length_reverse, hβ])⟩
    have hsingle := Finset.single_le_sum
      (f := fun is : ↥(listsUpTo (n := n) m) =>
        eLpNorm (Classical.choose (hv is.1 (mem_listsUpTo.mp is.2))) 2 (volume.restrict Ω))
      (fun is _ => bot_le) (Finset.mem_attach _ isb)
    have hbc : HasWeakDerivMulti v isb.1
        (Classical.choose (hv isb.1 (mem_listsUpTo.mp isb.2))) :=
      (Classical.choose_spec (hv isb.1 (mem_listsUpTo.mp isb.2))).1
    have heq : g =ᵐ[volume.restrict Ω]
        Classical.choose (hv isb.1 (mem_listsUpTo.mp isb.2)) :=
      ae_restrict_of_ae (hg.ae_eq hbc)
    rw [eLpNorm_congr_ae heq]
    exact hsingle
  have htop : wkpENorm 2 m Ω v hv ≠ ⊤ := ne_of_lt (wkpENorm_lt_top hv)
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono htop hgle) ENNReal.toReal_nonneg

/-! ## 砖③：延拓到 `H^1_0` 与线性性 -/

/-- `[i]` 的长度为 `1`；作为**固定的证明项**使用，避免 `rw` 因 `by simp` 生成的
证明项的句法差异而失配。 -/
theorem length_singleton_le_one (i : Fin n) : ([i] : MultiIndex n).length ≤ 1 := by simp

/-- **砖③的载体**：`H^1_0(Ω)` 上的配对 `w ↦ ∫_Ω g · ∂ᵢw`。

`∂ᵢw` 取 `MemWkpOn 2 1 Ω w` 中 `Classical.choose` 给出的弱导数代表（`[i]` 阶）；
`w ∉ W^{1,2}(Ω)` 时取 `0`。由弱导数的 a.e. 唯一性（`HasWeakDerivMulti.ae_eq`），
取法与证明项无关（至多差一个零测集），故下面关于它的命题都只依赖 `w` 的 a.e. 类。

数学上这是 Lions–Magenes 论证中 `H^{-1}(Ω)` 元素 `G_α(t)` 的载体：砖②给出
`(-1)^{m+1} ∫_Ω v · D^αψ = -∫_Ω g · ∂ᵢψ`（`g = D^{α.dropLast}v`，`ψ` 为试验函数），
而 `-weakPairingH1Zero Ω g i ψ` 正是同一配对在 `H^1_0` 上的延拓。 -/
noncomputable def weakPairingH1Zero (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ := by
  classical
  exact if h : MemWkpOn 2 1 Ω w then
    ∫ x in Ω, g x * Classical.choose (h [i] (length_singleton_le_one i)) x
  else 0

/-- 成员情形下的展开。 -/
theorem weakPairingH1Zero_apply {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkpOn 2 1 Ω w) :
    weakPairingH1Zero Ω g i w
      = ∫ x in Ω, g x * Classical.choose (hw [i] (length_singleton_le_one i)) x := by
  rw [weakPairingH1Zero, dite_eq_left hw]

/-- 在 `volume.restrict Ω` 上 a.e. 相等的两个函数，与同一函数的**乘积积分**相同。

（「`∫_Ω` 减 `∫_Ω`」的括号陷阱见 README 陷阱 1/21；这里两侧都写全括号。） -/
theorem integral_mul_congr_ae_restrict {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g a b : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : a =ᵐ[volume.restrict Ω] b) :
    ∫ x in Ω, g x * a x = ∫ x in Ω, g x * b x := by
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- **砖③（线性性：加法）**：配对在 `H^1_0(Ω)` 上可加。

证明：两个逼近代表的「和」仍是 `D^[i]` 的弱导数（`HasWeakDerivMulti.add`），
由弱导数的 a.e. 唯一性与 `Classical.choose` 的代表比对，再拆积分
（Hölder 保证两两乘积可积）。 -/
theorem weakPairingH1Zero_add {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hg : MemLp g 2 (volume.restrict Ω))
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemWkpOn 2 1 Ω u) (hv : MemWkpOn 2 1 Ω v) :
    weakPairingH1Zero Ω g i (u + v) = weakPairingH1Zero Ω g i u + weakPairingH1Zero Ω g i v := by
  obtain ⟨gu, hgu, hgu_mem⟩ := hu [i] (length_singleton_le_one i)
  obtain ⟨gv, hgv, hgv_mem⟩ := hv [i] (length_singleton_le_one i)
  obtain ⟨guv, hguv, _⟩ := (hu.add hv) [i] (length_singleton_le_one i)
  have hsum : HasWeakDerivMulti (u + v) [i] (gu + gv) := hgu.add hgv
  have hcu : Classical.choose (hu [i] (length_singleton_le_one i))
      =ᵐ[volume.restrict Ω] gu :=
    ae_restrict_of_ae ((Classical.choose_spec (hu [i] (length_singleton_le_one i))).1.ae_eq hgu)
  have hcv : Classical.choose (hv [i] (length_singleton_le_one i))
      =ᵐ[volume.restrict Ω] gv :=
    ae_restrict_of_ae ((Classical.choose_spec (hv [i] (length_singleton_le_one i))).1.ae_eq hgv)
  have hcuv : Classical.choose ((hu.add hv) [i] (length_singleton_le_one i))
      =ᵐ[volume.restrict Ω] guv :=
    ae_restrict_of_ae
      ((Classical.choose_spec ((hu.add hv) [i] (length_singleton_le_one i))).1.ae_eq hguv)
  have h1 : Integrable (fun x => g x * gu x) (volume.restrict Ω) :=
    hg.integrable_mul hgu_mem
  have h2 : Integrable (fun x => g x * gv x) (volume.restrict Ω) :=
    hg.integrable_mul hgv_mem
  have hsplit : ∫ x in Ω, g x * (gu + gv) x
      = (∫ x in Ω, g x * gu x) + ∫ x in Ω, g x * gv x := by
    have hpt : (fun x => g x * (gu + gv) x) = fun x => g x * gu x + g x * gv x := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [hpt, integral_add h1 h2]
  rw [weakPairingH1Zero_apply (hu.add hv), weakPairingH1Zero_apply hu,
    weakPairingH1Zero_apply hv, integral_mul_congr_ae_restrict hcu,
    integral_mul_congr_ae_restrict hcv, integral_mul_congr_ae_restrict hcuv,
    integral_mul_congr_ae_restrict (ae_restrict_of_ae (hguv.ae_eq hsum)), hsplit]

/-- **砖③（线性性：数乘）**：配对在 `H^1_0(Ω)` 上齐次。 -/
theorem weakPairingH1Zero_smul {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn 2 1 Ω u) :
    weakPairingH1Zero Ω g i (c • u) = c * weakPairingH1Zero Ω g i u := by
  obtain ⟨gu, hgu, _⟩ := hu [i] (length_singleton_le_one i)
  obtain ⟨gcu, _⟩ := (hu.const_mul c) [i] (length_singleton_le_one i)
  have hsum : HasWeakDerivMulti (c • u) [i] (c • gu) := hgu.const_mul c
  have hcu : Classical.choose (hu [i] (length_singleton_le_one i))
      =ᵐ[volume.restrict Ω] gu :=
    ae_restrict_of_ae ((Classical.choose_spec (hu [i] (length_singleton_le_one i))).1.ae_eq hgu)
  have hcgu : Classical.choose ((hu.const_mul c) [i] (length_singleton_le_one i))
      =ᵐ[volume.restrict Ω] (c • gu) :=
    ae_restrict_of_ae
      ((Classical.choose_spec ((hu.const_mul c) [i] (length_singleton_le_one i))).1.ae_eq hsum)
  have hpt : (fun x => g x * (c • gu) x) = fun x => c * (g x * gu x) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hsplit : ∫ x in Ω, g x * (c • gu) x = c * ∫ x in Ω, g x * gu x := by
    rw [hpt, integral_const_mul]
  rw [weakPairingH1Zero_apply (hu.const_mul c), weakPairingH1Zero_apply hu,
    integral_mul_congr_ae_restrict hcu, integral_mul_congr_ae_restrict hcgu, hsplit]

/-- **砖③（连续性的定量形式）**：`|⟨G, w⟩| ≤ ‖g‖_{L²(Ω)} ‖w‖_{H^1}`。

左因子是 Cauchy–Schwarz 里的 `‖g‖_{L²}`，右因子是**一阶**弱导数代表的 `L²` 范数，
它不超过 `wkpENorm 2 1 Ω w`（半范数求和中的单项）。这就是「配对在 `‖w‖_{H^1}` 下
连续」的精确内容；单独取用时无需经过 `MemHneg1`。 -/
theorem abs_weakPairingH1Zero_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hg : MemLp g 2 (volume.restrict Ω))
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkpOn 2 1 Ω w) :
    |weakPairingH1Zero Ω g i w| ≤
      (eLpNorm g 2 (volume.restrict Ω)).toReal * (wkpENorm 2 1 Ω w hw).toReal := by
  have hmem : MemLp (Classical.choose (hw [i] (length_singleton_le_one i))) 2
      (volume.restrict Ω) :=
    (Classical.choose_spec (hw [i] (length_singleton_le_one i))).2
  rw [weakPairingH1Zero_apply hw]
  refine le_trans (abs_integral_mul_le_lpNorm_two hg hmem) ?_
  have hle : eLpNorm (Classical.choose (hw [i] (length_singleton_le_one i))) 2
        (volume.restrict Ω) ≤ wkpENorm 2 1 Ω w hw := by
    rw [wkpENorm]
    set isb : ↥(listsUpTo (n := n) 1) := ⟨[i], mem_listsUpTo.mpr (by simp)⟩
    have hsingle := Finset.single_le_sum
      (f := fun is : ↥(listsUpTo (n := n) 1) =>
        eLpNorm (Classical.choose (hw is.1 (mem_listsUpTo.mp is.2))) 2 (volume.restrict Ω))
      (fun is _ => bot_le) (Finset.mem_attach _ isb)
    have hbc : HasWeakDerivMulti w isb.1
        (Classical.choose (hw isb.1 (mem_listsUpTo.mp isb.2))) :=
      (Classical.choose_spec (hw isb.1 (mem_listsUpTo.mp isb.2))).1
    have hbc' : HasWeakDerivMulti w [i]
        (Classical.choose (hw [i] (length_singleton_le_one i))) :=
      (Classical.choose_spec (hw [i] (length_singleton_le_one i))).1
    have heq : Classical.choose (hw [i] (length_singleton_le_one i))
        =ᵐ[volume.restrict Ω]
          Classical.choose (hw isb.1 (mem_listsUpTo.mp isb.2)) :=
      ae_restrict_of_ae (hbc'.ae_eq hbc)
    rw [eLpNorm_congr_ae heq]
    exact hsingle
  have htop : wkpENorm 2 1 Ω w hw ≠ ⊤ := ne_of_lt (wkpENorm_lt_top hw)
  have hG : (0 : ℝ) ≤ (eLpNorm g 2 (volume.restrict Ω)).toReal := ENNReal.toReal_nonneg
  simpa only [lpNorm] using
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono htop hle) hG

/-- **砖③（`H^1_0` 成员情形的纯不等式形式）**：
对 `w ∈ H^1_0(Ω)`，`|⟨G, w⟩| ≤ ‖g‖_{L²} ‖w‖_{H^1}`。

这是下游（逐 `α` 套三元组定理）直接可用的形式，不经过 `MemHneg1`。 -/
theorem abs_weakPairingH1Zero_le_of_memWkp0On {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hg : MemLp g 2 (volume.restrict Ω))
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkp0On 2 1 Ω w) :
    |weakPairingH1Zero Ω g i w| ≤
      (eLpNorm g 2 (volume.restrict Ω)).toReal *
        (wkpENorm 2 1 Ω w hw.toMemWkpOn).toReal :=
  abs_weakPairingH1Zero_le hg hw.toMemWkpOn

/-- **砖③（主结论）：配对是 `H^1_0(Ω)` 上的连续线性泛函**，即 `MemHneg1 Ω` 元素，
常数取 `‖g‖_{L²(Ω)}`。

这就是 Lions–Magenes 论证所需的 `G_α(t) ∈ H^{-1}(Ω)`：砖②把 `m+1` 阶导数搬到 `v` 上
后只剩一阶导数在试验函数上，Cauchy–Schwarz 给出 `H^1` 尺度的界，
`MemWkp0On` 自带的 `C_c^∞` 逼近列使配对可以从试验函数延拓到整个 `H^1_0(Ω)`。
（若下游只需要不等式，直接用 `abs_weakPairingH1Zero_le_of_memWkp0On` 即可。） -/
theorem weakPairingH1Zero_memHneg1 {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n}
    (hg : MemLp g 2 (volume.restrict Ω)) :
    MemHneg1 Ω (weakPairingH1Zero Ω g i) :=
  ⟨fun _ _ hu hv => weakPairingH1Zero_add hg hu.toMemWkpOn hv.toMemWkpOn,
    fun c _ hu => weakPairingH1Zero_smul c hu.toMemWkpOn,
    ⟨(eLpNorm g 2 (volume.restrict Ω)).toReal, ENNReal.toReal_nonneg,
      fun _ hu => abs_weakPairingH1Zero_le hg hu.toMemWkpOn⟩⟩

/-! ## 砖②+③ 合并：`H^m` 尺度的配对界 -/

/-- **`wkpENorm` 求和中任一项都被半范数控制**（含 `Classical.choose` 代表的比对）。

`wkpENorm 2 m Ω v` 是各项 `eLpNorm (choose ...)` 之和；任取 `|is| ≤ m`，
`eLpNorm (Classical.choose (hv is his)) ≤ wkpENorm 2 m Ω v hv`。
`Classical.choose` 代表与 `wkpENorm` 里用的代表可能取法不同，但由弱导数的 a.e.
唯一性（`HasWeakDerivMulti.ae_eq`）它们的 `eLpNorm` 相等。 -/
theorem eLpNorm_chosen_le_wkpENorm {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemWkpOn 2 m Ω v)
    {is : MultiIndex n} (his : is.length ≤ m) :
    eLpNorm (Classical.choose (hv is his)) 2 (volume.restrict Ω) ≤ wkpENorm 2 m Ω v hv := by
  rw [wkpENorm]
  set isb : ↥(listsUpTo (n := n) m) := ⟨is, mem_listsUpTo.mpr his⟩
  have hsingle := Finset.single_le_sum
    (f := fun is : ↥(listsUpTo (n := n) m) =>
      eLpNorm (Classical.choose (hv is.1 (mem_listsUpTo.mp is.2))) 2 (volume.restrict Ω))
    (fun is _ => bot_le) (Finset.mem_attach _ isb)
  have hbc : HasWeakDerivMulti v isb.1
      (Classical.choose (hv isb.1 (mem_listsUpTo.mp isb.2))) :=
    (Classical.choose_spec (hv isb.1 (mem_listsUpTo.mp isb.2))).1
  have hbc' : HasWeakDerivMulti v is (Classical.choose (hv is his)) :=
    (Classical.choose_spec (hv is his)).1
  have heq : Classical.choose (hv is his) =ᵐ[volume.restrict Ω]
      Classical.choose (hv isb.1 (mem_listsUpTo.mp isb.2)) :=
    ae_restrict_of_ae (hbc'.ae_eq hbc)
  rw [eLpNorm_congr_ae heq]
  exact hsingle

/-- **砖②+③ 合并（`H^m` 尺度的配对界）**：对 `|β| = m`、`w ∈ H^1_0(Ω)`，
`|⟨G_{β,i}, w⟩| ≤ ‖v‖_{H^m} ‖w‖_{H^1}`，其中 `G` 由 `g = D^β v` 的弱导数代表给出。

这是 `betterSpaceMap` 的 Lions–Magenes 步骤真正需要的估计：把 `m` 阶导数搬到 `v` 上
（砖②）之后只剩一阶导数在 `w` 上（砖③），常数是 `‖v‖_{H^m}`（`wkpENorm 2 m`）。 -/
theorem abs_weakPairingH1Zero_le_wkpENorm {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemWkpOn 2 m Ω v)
    {β : MultiIndex n} (hβ : β.length = m) {i : Fin n}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkpOn 2 1 Ω w) :
    |weakPairingH1Zero Ω
        (Classical.choose (hv β.reverse (by rw [List.length_reverse, hβ]))) i w|
      ≤ (wkpENorm 2 m Ω v hv).toReal * (wkpENorm 2 1 Ω w hw).toReal := by
  have hmem : MemLp (Classical.choose (hv β.reverse (by rw [List.length_reverse, hβ]))) 2
      (volume.restrict Ω) :=
    (Classical.choose_spec (hv β.reverse (by rw [List.length_reverse, hβ]))).2
  refine le_trans (abs_weakPairingH1Zero_le hmem hw) ?_
  have hle := eLpNorm_chosen_le_wkpENorm hv (is := β.reverse)
    (by rw [List.length_reverse, hβ])
  have hW : (0 : ℝ) ≤ (wkpENorm 2 1 Ω w hw).toReal := ENNReal.toReal_nonneg
  exact mul_le_mul_of_nonneg_right
    (ENNReal.toReal_mono (ne_of_lt (wkpENorm_lt_top hv)) hle) hW

/-- **砖②+③ 合并（`H^1_0` 成员形式）**：同上，但 `w` 的成员性用 `MemWkp0On` 给出。 -/
theorem abs_weakPairingH1Zero_le_wkpENorm_of_memWkp0On {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemWkpOn 2 m Ω v)
    {β : MultiIndex n} (hβ : β.length = m) {i : Fin n}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : MemWkp0On 2 1 Ω w) :
    |weakPairingH1Zero Ω
        (Classical.choose (hv β.reverse (by rw [List.length_reverse, hβ]))) i w|
      ≤ (wkpENorm 2 m Ω v hv).toReal * (wkpENorm 2 1 Ω w hw.toMemWkpOn).toReal :=
  abs_weakPairingH1Zero_le_wkpENorm hv hβ hw.toMemWkpOn

/-! ## 砖③（续）：与砖②原始积分定义的相容性 -/

/-- **砖③（相容性）：`H^1_0` 配对在试验函数上等于 `G_α` 的原始积分定义**。

设 `v ∈ H^m(Ω)`、`|β| = m`、`g = D^β v`（`MemWkpOn` 的代表），`ψ ∈ C_c^∞(Ω)`。则

`∫_Ω v · D^{β ++ [i]}ψ = (-1)^m ∫_Ω g · ∂ᵢψ = (-1)^m · weakPairingH1Zero Ω g i ψ`。

即 `G_α`（`α = β ++ [i]`，`|α| = m+1`）在 `C_c^∞(Ω)` 上等于 `-weakPairingH1Zero`：
`(-1)^{m+1} ∫ v · D^αψ = -weakPairingH1Zero Ω g i ψ`。这是「延拓」的精确含义：
砖③的连续性（`abs_weakPairingH1Zero_le`）加上本条，就把恒等式从试验函数
经 `MemWkp0On` 自带的 `C_c^∞` 逼近列搬到整个 `H^1_0(Ω)`。 -/
theorem integral_iterDeriv_eq_wkpENorm_mul_weakPairing {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemWkpOn 2 m Ω v) {β : MultiIndex n} (hβ : β.length = m) {i : Fin n}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hc : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Ω) :
    ∫ x, v x * iterDeriv ψ (β ++ [i]) x
      = (-1 : ℝ) ^ m *
        weakPairingH1Zero Ω
          (Classical.choose (hv β.reverse (by rw [List.length_reverse, hβ]))) i ψ := by
  have hg : HasWeakDerivMulti v β.reverse
      (Classical.choose (hv β.reverse (by rw [List.length_reverse, hβ]))) :=
    (Classical.choose_spec (hv β.reverse (by rw [List.length_reverse, hβ]))).1
  have hψw : MemWkpOn 2 1 Ω ψ := memWkpOn_of_contDiff_of_hasCompactSupport hψ hc 2 1 Ω
  have hch : HasWeakDerivMulti ψ [i]
      (Classical.choose (hψw [i] (length_singleton_le_one i))) :=
    (Classical.choose_spec (hψw [i] (length_singleton_le_one i))).1
  have hiter : HasWeakDerivMulti ψ [i] (iterDeriv ψ [i]) :=
    hasWeakDerivMulti_iterDeriv hψ [i]
  have heq : Classical.choose (hψw [i] (length_singleton_le_one i))
      =ᵐ[volume.restrict Ω] iterDeriv ψ [i] :=
    ae_restrict_of_ae (hch.ae_eq hiter)
  -- 全空间积分与 `Ω` 上积分一致（`∂ᵢψ` 的支撑在 `Ω` 内）
  have hconv : ∫ x in Ω,
        Classical.choose (hv β.reverse (by rw [List.length_reverse, hβ])) x *
          iterDeriv ψ [i] x
      = ∫ x, Classical.choose (hv β.reverse (by rw [List.length_reverse, hβ])) x *
          iterDeriv ψ [i] x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport
        (fun h => hx ((tsupport_iterDeriv_subset' [i]).trans hsub h)), mul_zero]
  rw [integral_mul_iterDeriv_eq hg hψ hc hsub]
  have hpow : (-1 : ℝ) ^ β.length = (-1) ^ m := by rw [hβ]
  rw [hpow, weakPairingH1Zero_apply hψw, integral_mul_congr_ae_restrict heq, hconv]


end otherSpaces

end LeanProject.PDE
