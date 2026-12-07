import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.Approximation.CompositionWkp
import MathNote.PDE.Extension.ExtensionBricks
import MathNote.PDE.WeakDeriv.Ch05Def
import MathNote.PDE.WeakDeriv.WkpNorm
import MathNote.PDE.WeakDeriv.WkpNormLoc

/-!
# §4 载体桥：`extMemWkpOnLoc`（笔记载体）与 `MemWkpOn`（全空间载体）的互译

对应 LaTeX：`contents/Chapter-05/section-04.tex`，`theorem:ch05-扩张定理`（第 2749–3171 行）
的前置基础设施（**不是**笔记里的某一条定理，而是笔记与库的载体差异的桥）。

## 为什么需要这座桥

笔记的 `W^{k,p}(U)`（`section-02.tex:191`，`definition:ch05-弱偏导数`）是

> $U$ 上的函数 + 以 $C_c^\infty(U)$ 为检验函数的弱导数，

库中与之**逐字对应**的载体是

```lean
extMemWkpOnLoc p k Ω u   -- WeakDeriv/WeakDerivOn.lean:364
```

即「对每个 `|is| ≤ k` 存在 `extHasWeakDerivMultiOn u is g Ω`（检验函数 `tsupport φ ⊆ Ω`）
且 `g ∈ Lᵖ(Ω)`」。

而库里几乎全部现成机器——半空间反射 `exists_reflectHalfSpace_memWkp`、
定量反射估计 `ext_exists_reflectHalfSpace_memWkp_norm`、
扩张 `extension_exists`、单位分解、差商——都建在

```lean
MemWkpOn p k Ω u         -- 全空间弱导数（检验函数取遍 C_c^∞(ℝⁿ)）
```

上。二者**不等价**：`MemWkpOn` 对边界附近的函数严格更强
（`extMemWkpOnLoc.of_memWkpOn` 只给一个方向，反例见
`WeakDeriv/LocalDerivAppend.lean` 文件头与 `Extension/Extension.lean`）。

本文件给出**反向**（局部 ⟹ 全空间）在函数具紧支撑时的完整证明，
即「笔记载体 + 紧支撑 ⟹ 全空间载体」的桥。

## 桥的陈述与用法

主定理 `extMemWkpOnLoc_iff_memWkpOn_of_tsupport_subset`：

```lean
(hΩ : IsOpen Ω) (hp : 1 ≤ p) (hc : HasCompactSupport u) (hu : tsupport u ⊆ Ω) :
    extMemWkpOnLoc p k Ω u ↔ MemWkpOn p k Set.univ u
```

**如何在笔记载体上陈述定理、再用桥把证明转给现有机器**（本文件示范的标准流程）：

1. **按笔记陈述**：主定理的假设写成 `extMemWkpOnLoc p k U u`（笔记的 $u\in W^{k,p}(U)$），
   不用 `MemWkpOn`。这样陈述层与笔记一致（FIDELITY §一）。
2. **切割**：笔记 `theorem:ch05-扩张定理` 的证明第一步就是单位分解
   `u = Σ_i ζ_i u`（第 2627 行起）。每一片 `ζ_i u` 都**具紧支撑**且
   `tsupport (ζ_i u) ⊆ tsupport ζ_i ⊆` 该片对应的拉平开集 `⊆ U`。
   于是每一片都满足桥的假设。
3. **过桥**：对每片用 `extMemWkpOnLoc.memWkpOn_of_hasCompactSupport`
   得到 `MemWkpOn p k Set.univ (ζ_i u)`，此后该片的所有估计（反射、复合、
   差商、Fourier）都可以直接调用建在 `MemWkpOn` 上的现成机器。
4. **回来**：最终结论若需要回到笔记载体，用 `extMemWkpOnLoc.of_memWkpOn`
   （反方向，无需任何额外假设）。
5. **范数**：`wkpENormLoc`（局部载体）与 `wkpENorm`（全空间载体）在紧支撑情形下
   一致，见 §6 的 `ext_wkpENormLoc_eq_wkpENorm`（`Ω` 开、`1 ≤ p`，不需要紧支撑）。

注意：桥的**紧支撑**假设不可省。若 `tsupport u ⊆ Ω` 但 `u` 不紧支撑，
则不存在 `θ ∈ C_c^∞(Ω)` 使 `θ ≡ 1` 于 `tsupport u`，本文件的截断论证失效
（第 3 节 `ext_hasWeakDerivByParts_mul_cutoff` 依赖一个**固定**的截断函数）。
扩张定理的证明正好逐片使用（每片紧支撑），故桥的假设恰好够用。

## 证明路线（与笔记的对应）

笔记没有这条命题；它是 Leis 型「弱导数只依赖区域的内部」的标准论证，
路线如下（见各节 docstring）：

1. 取 `V` 开、`tsupport u ⊆ V`、`closure V ⊆ Ω`，及 `ζ ∈ C_c^∞(Ω)`、`0 ≤ ζ ≤ 1`、
   `ζ ≡ 1` 于 `V`（§1，`exists_smoothPartitionOfUnity_compact`）。
2. 对每个 `|is| ≤ k` 取笔记意义下的局部弱导数 `g_is`，令 `G_is := ζ · g_is`
   （延拓到全空间）。
3. **关键引理**：`ζ ≡ 1` 于 `u` 的支撑所在的**开**集 `V`，故对一切 `x`，
   `u x ≠ 0 → x ∈ V → ζ =ᶠ[𝓝 x] 1`，于是 `iterDeriv (ζφ) t x = iterDeriv φ t x`
   （§2，`ext_iterDeriv_mul_of_eventuallyEq_one`）。由此
   `u · D^{is}(ζφ) = u · D^{is}φ` **逐点**成立，故笔记的积分恒等式可以把
   检验函数 `φ ∈ C_c^∞(ℝⁿ)` 换成 `ζφ ∈ C_c^∞(Ω)`（§3）。
4. 于是 `G_is` 满足**全空间**的笔记积分恒等式（`HasWeakDerivByParts`）。
   取 `is` 与 `i :: is` 两条恒等式、把后者的检验函数取成 `ψ`、前者的取成 `∂ᵢψ`，
   即得 `∫ G_is · ∂ᵢψ = -∫ G_{i::is} · ψ`，即 `HasWeakDeriv G_is G_{i::is} i`（§4）。
5. 沿 `is` 归纳即得 `HasWeakDerivMulti u is G_is`（§5）。

**这条路线不需要多重指标的 Leibniz 公式**：第 3 步只比较 `ζφ` 与 `φ` 的
迭代导数在 `u` 的支撑上的取值，而那里 `ζ ≡ 1` 于一个邻域（`V` 开），
故两者的所有导数逐点相等。这正是把「截断 `ζφ`」与「笔记的积分恒等式」
对齐的技术核心。

## 环境清单

| 内容 | Lean 声明 | 状态 |
|---|---|---|
| 局部 `Lᵖ` ⟹ 局部可积（`1 ≤ p`） | `ext_locallyIntegrableOn_of_memLp_restrict` | ✅ |
| 截断不增 `Lᵖ` 范数 | `ext_memLp_mul_of_memLp_restrict_of_tsupport_subset` | ✅ |
| 截断函数在开集上与 `1` 同芽 ⟹ 迭代导数相等 | `ext_iterDeriv_mul_of_eventuallyEq_one` | ✅ |
| 截断后满足笔记的全空间积分恒等式 | `ext_hasWeakDerivByParts_mul_cutoff` | ✅ |
| 两条积分恒等式给出一步弱导数 | `ext_hasWeakDeriv_of_byParts_pair` | ✅ |
| **载体桥（局部 ⟹ 全空间，紧支撑）** | `extMemWkpOnLoc.memWkpOn_of_hasCompactSupport` | ✅ |
| **载体桥（等价形式）** | `extMemWkpOnLoc_iff_memWkpOn_of_tsupport_subset` | ✅ |
| 载体桥（`k = 1` 显式版） | `extMemWkpOnLoc_one_memWkpOn` | ✅ |
| 两种载体的半范数一致 | `ext_wkpENormLoc_eq_wkpENorm`（§6） | ✅ |
| **半空间定量反射（笔记载体）** | `ext_exists_reflectHalfSpace_loc_norm`（在 `S04_Extension.lean` 末尾，用本例的桥接通 S04 的定量反射） | ✅ |
| `wkpENorm` 与证明项无关 | `ext_wkpENorm_proof_irrel`（§6） | ✅ |

## 偏离清单

1. **⚠（陈述层，桥本身）** 用户最初给的陈述
   `extMemWkpOnLoc p k Ω u ↔ MemWkpOn p k univ u`（只假设 `tsupport u ⊆ Ω`）
   **为假**（对 `p = 0`）或不可证（对一般 `p`，见下），本文件改用
   「`1 ≤ p` + `HasCompactSupport u`」的最小修正版：
   * `p = 0` 反例：取 `Ω = (-1,1)`、`u(x) = 1/|x|`、`g = 0`。`u` 在 `0` 附近不可积，
     故 `∫ u ∂ᵢφ = 0`（Lean 的 Bochner 积分对不可积函数取 `0`）与 `∫ g φ = 0` 相等，
     即 `extHasWeakDerivOn u 0 Ω i` 成立；而 `HasWeakDeriv u 0 i` 的定义**内建**
     `LocallyIntegrable u volume`，故 `MemWkpOn 0 1 univ u` 为假。
   * 紧支撑不可省：桥的证明要对**一切** `|is| ≤ k` 使用**同一个**截断函数 `ζ`，
     它必须紧支撑且 `ζ ≡ 1` 于 `tsupport u`；这只在 `tsupport u` 紧时可能。
     扩张定理的证明逐片使用（每片紧支撑），故不影响 §4 的组装。
2. **（陈述层，非偏离）** 笔记第 5 章不出现本命题；本文件是载体基础设施，
   不改变任何笔记定理的陈述。

## 本文件不负责的部分（`theorem:ch05-扩张定理` 的剩余缺口）

桥 + 半范数互换 + `S04_Extension.lean` 的半空间定量反射已把「第 2 步（半空间反射）」
在笔记载体上接通。`theorem:ch05-扩张定理` 的**一般有界 `C¹` 区域**仍需（按依赖序）：

1. 局部载体的截断定量估计：`extMemWkpOnLoc p 1 Ω u`、`θ ∈ C_c^∞(Ω)` ⟹
   `extMemWkpOnLoc p 1 Ω (θu)` 且 `wkpENormLoc … (θu) ≤ C(θ) · wkpENormLoc … u`
   （原料：`extHasWeakDerivOn.mul_local_halfspace` 型乘积法则 + `eLpNorm` 次可加性）。~120–180 行。
2. 全空间载体截断的定量版（内部片）：`ext_memWkpOn_truncation`（`Extension.lean:4317`）
   目前只有归属；需补 `‖θu‖ ≤ C sup|θ| ‖u‖`。~80–120 行。
3. `ext_halfspace_target_wkp`（`WeakDerivOn.lean:1823`）的定量版：坐标拉回 `u∘Ψ^{-1}`
   的 `Lᵖ` 界与 `‖u∘Ψ^{-1}‖ ≤ C ‖u‖`（`ext_eLpNorm_comp_le` 已有）。~200–300 行。
4. 拉平片到半空间的载体对接：`ext_exists_halfspaceOn_reflection_memWkp`（局部载体、
   **开**半空间）与 `ext_exists_reflectHalfSpace_loc_norm`（本文件桥接的版本）之间
   只差「`tsupport χ ∩ H` 的处理」与 `χ` 的 `L^∞` 界。~100–150 行。
5. 各片常数打包 + 逐片组装（`extJetENorm_sum_le` + `ext_wkpENorm_proof_irrel` 已在手）。~150–250 行。

合计 **~650–1000 行**。剩余缺口全部在「定量估计」而非「载体」上：载体层已闭合。
-/

open MeasureTheory
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 可积性与范数工具 -/

/-- **局部 `Lᵖ` ⟹ 局部可积**：`1 ≤ p` 时 `MemLp f p (volume.restrict Ω)` 蕴含
`f` 在 `Ω` 上局部可积。 -/
theorem ext_locallyIntegrableOn_of_memLp_restrict {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f p (volume.restrict Ω)) : LocallyIntegrableOn f Ω volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable hp)

/-- **截断不增 `Lᵖ` 范数**：`f ∈ Lᵖ(Ω)`、`θ` 光滑紧支撑、`tsupport θ ⊆ Ω`、`0 ≤ θ ≤ 1`，
则 `θ·f ∈ Lᵖ(ℝⁿ)`，且范数不超过 `‖f‖_{Lᵖ(Ω)}`。

证明：`θ·f` 的支撑含于 `tsupport θ ⊆ Ω`，逐点 `|θ f| ≤ |f|`，
再对限制测度用单调性。 -/
theorem ext_memLp_mul_of_memLp_restrict_of_tsupport_subset {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f p (volume.restrict Ω)) (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθs : tsupport θ ⊆ Ω) (hθ0 : ∀ x, 0 ≤ θ x) (hθ1 : ∀ x, θ x ≤ 1) :
    MemLp (fun x => θ x * f x) p volume := by
  have hK : MeasurableSet (tsupport θ) := (isClosed_tsupport θ).measurableSet
  have hind : (fun x => θ x * f x) = (tsupport θ).indicator (fun x => θ x * f x) := by
    funext x
    by_cases hx : x ∈ tsupport θ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  rw [hind, memLp_indicator_iff_restrict hK.nullMeasurableSet]
  have hf' : MemLp f p (volume.restrict (tsupport θ)) :=
    hf.mono_measure (Measure.restrict_mono hθs le_rfl)
  refine MemLp.of_le hf' (hθ.continuous.aestronglyMeasurable.mul hf'.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  calc |θ x| * |f x| ≤ 1 * |f x| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_of_nonneg (hθ0 x)]
        exact hθ1 x
    _ = |f x| := one_mul _

/-! ## 2. 截断函数在开集上的芽：迭代导数不变 -/

/-- **截断函数在 `1` 的一个邻域内与 `1` 同芽时，迭代导数不受截断影响**：
若 `θ =ᶠ[𝓝 x] 1`，则 `iterDeriv (θ·φ) t x = iterDeriv φ t x`（对一切多指标 `t`）。

证明：`θ =ᶠ 1` 给出 `θ·φ =ᶠ φ`，再用 `ms_iterDeriv_congr`（`iterDeriv` 只依赖芽）。 -/
theorem ext_iterDeriv_mul_of_eventuallyEq_one {θ φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : θ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)))
    (t : MultiIndex n) :
    iterDeriv (fun y => θ y * φ y) t x = iterDeriv φ t x := by
  have heq : (fun y => θ y * φ y) =ᶠ[𝓝 x] φ := by
    filter_upwards [h] with y hy
    rw [hy, one_mul]
  exact ms_iterDeriv_congr heq t

/-! ## 3. 截断后的笔记积分恒等式（全空间版）

笔记的 `definition:ch05-弱偏导数` 的恒等式只对 `φ ∈ C_c^∞(Ω)` 成立。
本节证明：当 `u` 的支撑落在 `ζ ≡ 1` 的开集内时，把检验函数 `φ ∈ C_c^∞(ℝⁿ)`
换成 `ζφ ∈ C_c^∞(Ω)` 不改变恒等式的左端，于是 `ζ·g`（`g` 是局部弱导数）
满足**全空间**的同一恒等式。 -/

/-- **截断后满足笔记的全空间积分恒等式**。

设 `h : extHasWeakDerivMultiOn u is g Ω`（`g` 是 `u` 在 `Ω` 上 `is` 阶的局部弱导数），
`ζ` 光滑紧支撑、`tsupport ζ ⊆ Ω`、`ζ ≡ 1` 于开集 `V`，且 `u` 的支撑含于 `V`。
则 `x ↦ ζ x * g x` 满足**全空间**的积分恒等式
`∫ u · D^{is}φ = (-1)^{|is|} ∫ (ζ g) · φ`（`φ ∈ C_c^∞(ℝⁿ)` 任意）。

证明：记 `ψ := ζφ ∈ C_c^∞(Ω)`，对 `ψ` 用局部恒等式；再逐点比较
`u · D^{is}ψ` 与 `u · D^{is}φ`：`u x ≠ 0` 时 `x ∈ V`，而 `V` 开、`ζ ≡ 1` 于 `V`，
故 `ζ =ᶠ[𝓝 x] 1`，由 §2 得两迭代导数相等；`u x = 0` 时两边都是 `0`。 -/
theorem ext_hasWeakDerivByParts_mul_cutoff {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {is : MultiIndex n}
    (h : extHasWeakDerivMultiOn u is g Ω)
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (hζs : tsupport ζ ⊆ Ω)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V) (hζV : ∀ x ∈ V, ζ x = 1)
    (huV : ∀ x, u x ≠ 0 → x ∈ V) :
    HasWeakDerivByParts u (fun x => ζ x * g x) is Set.univ := by
  intro φ hφ hc _
  have hψcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ζ x * φ x) := hζ.mul hφ
  have hψc : HasCompactSupport (fun x => ζ x * φ x) := hζc.mul_right
  have hψs : tsupport (fun x => ζ x * φ x) ⊆ Ω :=
    (tsupport_mul_subset_left).trans hζs
  have hbp0 := extHasWeakDerivMultiOn.integral_byParts is g h
  have hbp := hbp0 (fun x => ζ x * φ x) hψcd hψc hψs
  -- 逐点：`u · D^{is}(ζφ) = u · D^{is}φ`
  have hpt : ∀ x, u x * iterDeriv (fun y => ζ y * φ y) is.reverse x
      = u x * iterDeriv φ is.reverse x := by
    intro x
    by_cases hx : u x = 0
    · rw [hx, zero_mul, zero_mul]
    · have hxV : x ∈ V := huV x hx
      have hev : ζ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
        filter_upwards [hVo.mem_nhds hxV] with y hy
        exact hζV y hy
      rw [ext_iterDeriv_mul_of_eventuallyEq_one hev is.reverse]
  have hcongr1 : ∫ x, u x * iterDeriv (fun y => ζ y * φ y) is.reverse x
      = ∫ x, u x * iterDeriv φ is.reverse x :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  calc ∫ x, u x * iterDeriv φ is.reverse x
      = ∫ x, u x * iterDeriv (fun y => ζ y * φ y) is.reverse x := hcongr1.symm
    _ = (-1 : ℝ) ^ is.length * ∫ x, g x * (ζ x * φ x) := hbp
    _ = (-1 : ℝ) ^ is.length * ∫ x, (ζ x * g x) * φ x := by
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

/-! ## 4. 两条积分恒等式拼出一步弱导数

`∫ u · D^{is}(∂ᵢψ) = (-1)^{|is|} ∫ g_is · ∂ᵢψ`（`is` 阶恒等式用在 `∂ᵢψ` 上）与
`∫ u · D^{i::is}ψ = (-1)^{|is|+1} ∫ g_{i::is} · ψ`（`i::is` 阶恒等式用在 `ψ` 上）
的左端相同（`iterDeriv ψ (i::is).reverse = iterDeriv (∂ᵢψ) is.reverse`，
见 `iterDeriv_append_single`），故 `∫ g_is ∂ᵢψ = -∫ g_{i::is} ψ`。 -/

/-- **由两条笔记积分恒等式得到一步弱导数**。 -/
theorem ext_hasWeakDeriv_of_byParts_pair {u g h : EuclideanSpace ℝ (Fin n) → ℝ}
    {is : MultiIndex n} {i : Fin n}
    (hLIg : LocallyIntegrable g volume) (hLIh : LocallyIntegrable h volume)
    (h1 : HasWeakDerivByParts u g is Set.univ)
    (h2 : HasWeakDerivByParts u h (i :: is) Set.univ) :
    HasWeakDeriv g h i := by
  refine ⟨hLIg, hLIh, ?_⟩
  intro ψ hψ hc
  -- `∂ᵢψ` 仍是 `C_c^∞`
  set dψ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1) with hdψ
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) dψ := ext_contDiff_fderiv_apply hψ _
  have hdc : HasCompactSupport dψ := hasCompactSupport_fderiv_apply hc _
  have e1 := h1 dψ hd hdc (Set.subset_univ _)
  have e2 := h2 ψ hψ hc (Set.subset_univ _)
  -- `iterDeriv ψ (i :: is).reverse = iterDeriv dψ is.reverse`
  have hrev : iterDeriv ψ (i :: is).reverse = iterDeriv dψ is.reverse := by
    rw [List.reverse_cons, iterDeriv_append_single]
    rfl
  rw [hrev] at e2
  -- 符号：`(-1)^{|i::is|} = (-1)^{|is|} * (-1)`
  have hsign : (-1 : ℝ) ^ ((i :: is).length) = (-1 : ℝ) ^ is.length * (-1) := by
    rw [List.length_cons, pow_succ]
  have key : (-1 : ℝ) ^ is.length *
        ∫ x, g x * dψ x
      = (-1 : ℝ) ^ is.length * (-(∫ x, h x * ψ x)) := by
    calc (-1 : ℝ) ^ is.length * ∫ x, g x * dψ x
        = ∫ x, u x * iterDeriv dψ is.reverse x := e1.symm
      _ = (-1 : ℝ) ^ ((i :: is).length) * ∫ x, h x * ψ x := e2
      _ = (-1 : ℝ) ^ is.length * (-1) * ∫ x, h x * ψ x := by rw [hsign]
      _ = (-1 : ℝ) ^ is.length * (-(∫ x, h x * ψ x)) := by ring
  have hne : (-1 : ℝ) ^ is.length ≠ 0 := pow_ne_zero _ (by norm_num)
  have := mul_left_cancel₀ hne key
  simpa [hdψ] using this

/-! ## 5. 载体桥（局部 ⟹ 全空间，紧支撑） -/

/-- **载体桥（主定理）**：`u` 紧支撑、`tsupport u ⊆ Ω`、`u ∈ W^{k,p}(Ω)`（笔记载体，
局部弱导数）⟹ `u ∈ W^{k,p}(ℝⁿ)`（全空间载体）。

证明见文件头「证明路线」；逐条对应：
* 第 1 步：`exists_smoothPartitionOfUnity_compact` 给出 `V`、`ζ`；
* 第 2 步：`hJ` 是 `Classical.choose` 取定的局部弱导数族，`G is = ζ · hJ is`；
* 第 3 步：`ext_hasWeakDerivByParts_mul_cutoff`；
* 第 4 步：`ext_hasWeakDeriv_of_byParts_pair`；
* 第 5 步：沿 `is` 归纳。 -/
theorem extMemWkpOnLoc.memWkpOn_of_hasCompactSupport {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hp : 1 ≤ p) (h : extMemWkpOnLoc p k Ω u)
    (hc : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    MemWkpOn p k Set.univ u := by
  classical
  -- ── 第 1 步：`V` 开、`tsupport u ⊆ V`、`ζ ∈ C_c^∞(Ω)`、`0 ≤ ζ ≤ 1`、`ζ ≡ 1` 于 `V`
  obtain ⟨V, hVo, hKV, -, ζ, hζcd, hζc, hζs, hζ0, hζle, hζV⟩ :=
    exists_smoothPartitionOfUnity_compact hΩ hc.isCompact hsub
  have huV : ∀ x : EuclideanSpace ℝ (Fin n), u x ≠ 0 → x ∈ V := by
    intro x hx
    exact hKV (subset_tsupport u (Function.mem_support.mpr hx))
  -- ── 第 2 步：取定局部弱导数族，并截断成全空间函数
  set hJ : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun is =>
    if his : is.length ≤ k then Classical.choose (h is his) else 0 with hJdef
  have hJspec : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      extHasWeakDerivMultiOn u is (hJ is) Ω ∧ MemLp (hJ is) p (volume.restrict Ω) := by
    intro is his
    have hval : hJ is = Classical.choose (h is his) := by
      simp only [hJdef]
      exact dite_eq_left his
    rw [hval]
    exact Classical.choose_spec (h is his)
  set G : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ := fun is x => ζ x * hJ is x
    with hGdef
  -- ── 第 3 步：`G is` 满足全空间积分恒等式
  have hbp : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      HasWeakDerivByParts u (G is) is Set.univ := by
    intro is his
    exact ext_hasWeakDerivByParts_mul_cutoff (hJspec is his).1 hζcd hζc hζs hVo hζV huV
  -- `G is` 全局局部可积（用于 `HasWeakDeriv` 的定义）
  have hLI : ∀ (is : MultiIndex n) (his : is.length ≤ k), LocallyIntegrable (G is) volume := by
    intro is his
    exact ext_locallyIntegrable_mul_of_locallyIntegrableOn
      (ext_locallyIntegrableOn_of_memLp_restrict hp (hJspec is his).2) hζcd hζs
  -- ── 第 4 步：相邻两层互为弱导数
  have hstep : ∀ (i : Fin n) (is : MultiIndex n), (i :: is).length ≤ k →
      HasWeakDeriv (G is) (G (i :: is)) i := by
    intro i is his
    have hlen : is.length ≤ k := by
      simp only [List.length_cons] at his
      omega
    exact ext_hasWeakDeriv_of_byParts_pair (hLI is hlen) (hLI (i :: is) his)
      (hbp is hlen) (hbp (i :: is) his)
  -- ── 第 5 步：沿 `is` 归纳
  have hGnil : G [] = u := by
    funext x
    have h0 : hJ [] = u := (hJspec [] (Nat.zero_le k)).1
    show ζ x * hJ [] x = u x
    rw [h0]
    by_cases hx : u x = 0
    · rw [hx, mul_zero]
    · rw [hζV x (huV x hx), one_mul]
  have hmulti : ∀ is : MultiIndex n, is.length ≤ k → HasWeakDerivMulti u is (G is) := by
    intro is
    induction is with
    | nil => intro _; exact hGnil
    | cons i is ih =>
        intro his
        have hlen : is.length ≤ k := by
          simp only [List.length_cons] at his
          omega
        exact ⟨G is, ih hlen, hstep i is his⟩
  -- ── 组装
  intro is his
  refine ⟨G is, hmulti is his, ?_⟩
  rw [Measure.restrict_univ]
  exact ext_memLp_mul_of_memLp_restrict_of_tsupport_subset (hJspec is his).2 hζcd hζs hζ0 hζle

/-- **载体桥（等价形式）**：紧支撑且 `tsupport u ⊆ Ω` 时，
笔记载体 `extMemWkpOnLoc p k Ω` 与全空间载体 `MemWkpOn p k univ` 等价（`1 ≤ p`）。

* `⟸`：`MemWkpOn p k univ u → MemWkpOn p k Ω u`（`MemWkpOn.mono_set`）→
  `extMemWkpOnLoc p k Ω u`（`extMemWkpOnLoc.of_memWkpOn`），不需要紧支撑；
* `⟹`：主定理 `extMemWkpOnLoc.memWkpOn_of_hasCompactSupport`。 -/
theorem extMemWkpOnLoc_iff_memWkpOn_of_tsupport_subset {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hp : 1 ≤ p) (hc : HasCompactSupport u) (hu : tsupport u ⊆ Ω) :
    extMemWkpOnLoc p k Ω u ↔ MemWkpOn p k Set.univ u :=
  ⟨fun h => h.memWkpOn_of_hasCompactSupport hΩ hp hc hu,
    fun h => extMemWkpOnLoc.of_memWkpOn (MemWkpOn.mono_set (Set.subset_univ Ω) h)⟩

/-- **载体桥（`k = 1` 显式版）**：这是 §4 扩张定理组装时实际要用的形状
（`k = 1`、`1 ≤ p < ∞`）。由 `k` 任意的主定理取 `k = 1` 得到。 -/
theorem extMemWkpOnLoc_one_memWkpOn {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hp : 1 ≤ p) (h : extMemWkpOnLoc p 1 Ω u)
    (hc : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    MemWkpOn p 1 Set.univ u :=
  h.memWkpOn_of_hasCompactSupport hΩ hp hc hsub

/-! ## 6. 两种载体的半范数一致（定量组装的最后一块桥）

`wkpENorm`（全空间载体）用 `Classical.choose` 取弱导数代表，`wkpENormLoc`（笔记载体）
用射流 `extWkpJetOf`。本节证明二者在同一个 `Ω` 上给出**同一个数**（`Ω` 开、`1 ≤ p`）。

这补上了 §4 扩张定理定量组装的第 1 条缺口的 (b) 半：
反射估计 `ext_exists_reflectHalfSpace_memWkp_norm` 的陈述用 `wkpENorm`，
而 `theorem:ch05-扩张定理` 的结论用 `wkpENormLoc`，两者必须能互换。 -/

/-- **由全空间载体造射流**（与 `extWkpJetOf` 平行）。

`MemWkpOn p k Ω u` 的每个多指标取定一个弱导数代表；相邻两阶的相容性用分布唯一性
`extHasWeakDerivMultiOn.integral_eq` 把「`(i::is)` 阶见证的中间函数」换成 `[]` 阶
选择的代表，与 `extWkpJetOf` 的构造逐行相同。 -/
noncomputable def extWkpJetOfMemWkp {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn p k Ω u) : ExtWkpJet p k Ω u where
  jet is := if his : is.length ≤ k then Classical.choose (h is his) else 0
  nil := by
    have h0 : ([] : MultiIndex n).length ≤ k := Nat.zero_le k
    rw [dite_eq_left h0]
    exact (Classical.choose_spec (h [] h0)).1
  memLp is his := by
    rw [dite_eq_left his]
    exact (Classical.choose_spec (h is his)).2
  step is i hle := by
    have hle' : is.length ≤ k := Nat.le_of_succ_le hle
    rw [dite_eq_left hle', dite_eq_left hle]
    obtain ⟨h', hh', hg'⟩ := (Classical.choose_spec (h (i :: is) hle)).1
    exact extHasWeakDerivOn.congr_of_integral_eq
      (fun φ hφ hc hsub =>
        extHasWeakDerivMultiOn.integral_eq
          (extHasWeakDerivMultiOn.of_hasWeakDerivMulti hh')
          (extHasWeakDerivMultiOn.of_hasWeakDerivMulti
            (Classical.choose_spec (h is hle')).1) φ hφ hc hsub)
      (extHasWeakDerivOn.of_hasWeakDeriv hg')

/-- **两种载体的半范数一致**：`Ω` 开、`1 ≤ p` 时，局部载体 `extMemWkpOnLoc p k Ω u`
与全空间载体 `MemWkpOn p k Ω u` 给出的 `W^{k,p}(Ω)` 半范数相同。

证明：两边分别是两个射流的半范数；`ExtWkpJet.eq_jet` 说同一 `u` 的两个射流逐阶在
`Ω` 上 a.e. 相等；`extJetENorm_eq_wkpENorm` 把 `wkpENorm` 换成全空间载体射流的半范数；
最后逐项用 `eLpNorm_congr_ae`。 -/
theorem ext_wkpENormLoc_eq_wkpENorm {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : extMemWkpOnLoc p k Ω u) (h₂ : MemWkpOn p k Ω u) :
    wkpENormLoc p k Ω u h₁ = wkpENorm p k Ω u h₂ := by
  classical
  have heq : ∀ is : MultiIndex n, is.length ≤ k →
      (extWkpJetOf h₁).jet is =ᵐ[volume.restrict Ω]
        (extWkpJetOfMemWkp h₂).jet is :=
    ExtWkpJet.eq_jet hΩ hp _ _
  have hG : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      HasWeakDerivMulti u is ((extWkpJetOfMemWkp h₂).jet is) := by
    intro is his
    have hval : (extWkpJetOfMemWkp h₂).jet is = Classical.choose (h₂ is his) :=
      dite_eq_left his
    rw [hval]
    exact (Classical.choose_spec (h₂ is his)).1
  have hR : wkpENorm p k Ω u h₂ = extJetENorm p k Ω (extWkpJetOfMemWkp h₂).jet :=
    extJetENorm_eq_wkpENorm hG h₂
  rw [hR]
  have hL : wkpENormLoc p k Ω u h₁
      = ∑ is ∈ listsUpTo (n := n) k,
          eLpNorm ((extWkpJetOf h₁).jet is) p (volume.restrict Ω) := rfl
  rw [hL]
  rw [show extJetENorm p k Ω (extWkpJetOfMemWkp h₂).jet
      = ∑ is ∈ listsUpTo (n := n) k,
          eLpNorm ((extWkpJetOfMemWkp h₂).jet is) p (volume.restrict Ω)
      from Finset.sum_attach (s := listsUpTo (n := n) k)
        (f := fun is => eLpNorm ((extWkpJetOfMemWkp h₂).jet is) p (volume.restrict Ω))]
  exact Finset.sum_congr rfl (fun is his => eLpNorm_congr_ae (heq is (mem_listsUpTo.mp his)))


/-- **`wkpENorm` 与证明项无关**：同一个 `MemWkpOn p k Ω u` 命题的两个证明给出**同一个**
半范数。这是把 `wkpENorm` 当作「真正的半范数」使用的前提（它的定义用 `Classical.choose`
取代表，表面上依赖证明项）。

证明：取定 `h₁` 的逐多指标见证族 `G := (extWkpJetOfMemWkp h₁).jet`；由
`extJetENorm_eq_wkpENorm`，两个证明给出的半范数都等于 `G` 的射流半范数。 -/
theorem ext_wkpENorm_proof_irrel {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ h₂ : MemWkpOn p k Ω u) :
    wkpENorm p k Ω u h₁ = wkpENorm p k Ω u h₂ := by
  classical
  have hG : ∀ (is : MultiIndex n) (his : is.length ≤ k),
      HasWeakDerivMulti u is ((extWkpJetOfMemWkp h₁).jet is) := by
    intro is his
    have hval : (extWkpJetOfMemWkp h₁).jet is = Classical.choose (h₁ is his) :=
      dite_eq_left his
    rw [hval]
    exact (Classical.choose_spec (h₁ is his)).1
  rw [extJetENorm_eq_wkpENorm hG h₁]

end LeanProject.PDE
