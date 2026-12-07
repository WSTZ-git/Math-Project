import MathNote.PDE.WeakDeriv.LipschitzOnRep
import MathNote.PDE.WeakDeriv.CkLipschitzRep
import MathNote.PDE.WeakDeriv.WkinftyNorm
import MathNote.PDE.WeakDeriv.WeakDerivOnCongr
import MathNote.PDE.Extension.Extension
import MathNote.PDE.DifferenceQuotient.DifferenceQuotient

/-!
# `W^{1,∞}` / `W^{k,∞}` 刻画系列：补齐 `⟹`（代表元）方向

对应 LaTeX：`Chapter-05/section-04.tex` 的五条刻画型结论

* `theorem:ch05-W1infty局部刻画`（:918）
* `corollary:ch05-Lipschitz-W1infty`（:1011）
* `corollary:ch05-Wkinfty代表元`（:1107）
* `theorem:ch05-W1infty刻画`（:2919）
* `corollary:ch05-Wkinfty刻画`（:3079）

## 五条定理的 Lean 现状与本文件补上的部分

前一轮（`Archive/audit-ch05-sec03-04.md` §4.15–4.17、§4.22–4.23）只证了
「Lipschitz / `C^{k-1,1}` ⟹ `W^{k,∞}`」这半个方向，`⟹`（代表元）方向缺组装。
本文件补齐该方向所需的**全部组装件**（分析内核早已在
`WeakDeriv/LipschitzOnRep.lean` 与 `WeakDeriv/CkLipschitzRep.lean` 内证毕）：

1. `memWkpOn_to_extMemWkpOnLoc`：**层桥**。全空间弱导数层 `MemWkpOn` 推出局部层
   `extMemWkpOnLoc`（反之不真，见 `WeakDeriv/WeakDerivOn.lean` 的说明）。
   本文件按审计报告的点名给出该桥的专名（内核即 `extMemWkpOnLoc.of_memWkpOn`）。
2. `extMemWkpOnLoc_exists_lipschitzOn_rep_ball`：`theorem:ch05-W1infty局部刻画` 的 **(2)**
   的精确陈述：存在弱导数族 `g` 与**同一**代表元 `ṽ`，`ṽ =ᵐ u` 于 `U`、局部 Lipschitz，
   且对任意闭球 `B` 与凸开集 `W`，`B ⊆ W`、`closure W ⋐ U` 时
   `Lip(ṽ|_B) ≤ ∑ᵢ ‖Dᵢu‖_{L^∞(W)}`。
3. `extMemWkpOnLoc_one_of_lipschitzOn_le`：`corollary:ch05-Lipschitz-W1infty` 的定量版：
   `U` 上 `L`-Lipschitz 的 `u` 属于 `W^{1,∞}`（局部层），且**每个**坐标弱导数满足
   `‖Dᵢu‖_{L^∞(U)} ≤ L`（即 `‖Df‖_{L^∞(U)} ≤ L` 的坐标形式）。
4. `memWkpOn_exists_iterDeriv_locallyLipschitzOn`：`corollary:ch05-Wkinfty代表元` 与
   `corollary:ch05-Wkinfty刻画` 的 `⟹` 方向（`k` 阶，全空间弱导数层）：
   `u ∈ W^{k,∞}(U)` ⟹ 存在代表元 `ṽ`，其 `|α| ≤ k-1` 阶迭代导数在 `U` 上局部 Lipschitz。
5. `W1infty_exists_lipschitzOn_rep`：把 1–3 组装成 `theorem:ch05-W1infty刻画` 的
   `⟹` 方向的完整形式（代表元存在 + 唯一性 + 闭球上的 Lipschitz 常数估计）。

## `W^{1,∞}` 的层选择

`theorem:ch05-W1infty刻画` / `corollary:ch05-Lipschitz-W1infty` 的 `W^{1,∞}(U)` 在本库有
两种编码：

* **局部层** `extMemWkpOnLoc ⊤ 1 U u`：弱导数是 `U` 上的局部恒等式（试验函数支集落在 `U` 内），
  对应 Evans 的 `W^{1,∞}(U)`；`L^∞` 范数取 `volume.restrict U`；
* **全空间层** `MemWkpOn ⊤ 1 U u`：弱导数是对**全空间** `C_c^∞(ℝⁿ)` 的恒等式，严格更强
  （零延拓型间断函数不满足它，见 `Extension/Extension.lean` 记录的反例）。

故本文件的**代表元存在性**结论用局部层（与 Evans 语义一致），而对 `MemWkpOn` 只做
「降到局部层」（第 1 条）；`corollary:ch05-Wkinfty刻画` 的 `⟹` 仍以 `MemWkpOn` 为假设，
因为该定理的 `⟸`（`memWkpOn_of_ck_lipschitz`）正是 `MemWkpOn` 层，二者可以对接。

## 已补的一块范数不等式

`eLpNorm_le_cLipNorm_one`：`u =ᵐ ṽ` 于开集 `U` 时 `‖u‖_{L^∞(U)} ≤ cLipNorm 1 U ṽ`，
即双侧范数不等式中「左向不等式的 `C` 范数部分」（`k = 1`）。

## 仍缺的部分（如实记录）

`corollary:ch05-Wkinfty代表元`、`theorem:ch05-W1infty刻画`、`corollary:ch05-Wkinfty刻画`
的**双侧范数不等式**

```
C^{-1} ‖ṽ‖_{C^{k-1,1}(U̅)} ≤ ‖u‖_{W^{k,∞}(U)} ≤ C ‖ṽ‖_{C^{k-1,1}(U̅)}
```

本文件**未**证，缺的是两处（`WeakDeriv/WkinftyNorm.lean` 文件头已定位为同一处）：

* 「代表元的经典导数 = 弱导数，`U` 上 a.e.」这条桥（`iterDeriv ṽ α =ᵐ jet α`）；
* `supNormOn`（真上确界）与 `eLpNorm ⊤`（本质上确界）在 `U` 开、函数连续时的对接，
  以及 `holderSeminorm U 1` 对 `‖Dᵢu‖_{L^∞}` 的控制。

另需注意：`cLipNorm` 用**真上确界**定义 `C^{k-1,1}(U̅)` 半范数，故其与 `wkpENorm` 的双侧
不等式**只可能对凸 `U`** 成立（非凸 `U` 上「差商上确界」可被跨分支的跳跃放大，
而 `‖Du‖_{L^∞}` 不变），这正是 Evans 对 `corollary:ch05-Wkinfty代表元` 假设 `U` 凸的原因。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

set_option linter.style.haveILetI false

variable {n : ℕ}

/-! ## 1. 层桥：`MemWkpOn ⟹ extMemWkpOnLoc` -/

/-- **层桥**：全空间弱导数层推出局部弱导数层。

内核是 `extMemWkpOnLoc.of_memWkpOn`（`WeakDeriv/WeakDerivOn.lean`）：把
`HasWeakDerivMulti` 逐方向降为 `extHasWeakDerivMultiOn`（
`extHasWeakDerivMultiOn.of_hasWeakDerivMulti`，只在支集含于 `U` 的试验函数上验证），
`L^p` 归属不变。反向一般不真（`MemWkpOn` 要求对全空间试验函数的恒等式）。

本定理按审计报告（`Archive/audit-ch05-sec03-04.md` §4.15 的组装缺口 (a)）给出专名，
供 `theorem:ch05-W1infty局部刻画`、`corollary:ch05-Wkinfty代表元` 的下游引用。 -/
theorem memWkpOn_to_extMemWkpOnLoc {p : ℝ≥0∞} {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn p k Ω u) : extMemWkpOnLoc p k Ω u :=
  extMemWkpOnLoc.of_memWkpOn h

/-! ## 2. `theorem:ch05-W1infty局部刻画` 的 (2)：代表元 + 闭球上的 Lipschitz 常数 -/

/-- **`theorem:ch05-W1infty局部刻画` 的 (2)**（`section-04.tex:918`）：

设 `U ⊆ ℝⁿ` 开、`u ∈ W^{1,∞}_{loc}(U)`（局部层 `extMemWkpOnLoc ⊤ 1 U u`）。则存在
`u` 的一阶弱导数族 `g = (Dᵢu)`（各在 `L^∞(U)` 内）与**同一**函数 `ṽ : ℝⁿ → ℝ`，使

* `ṽ =ᵐ u` 于 `U`（`ṽ` 是 `u` 的代表元）；
* `ṽ` 在 `U` 上局部 Lipschitz 连续；
* 对任意开集 `W`、任意闭球 `B = closedBall c r`（`r > 0`），只要
  `B ⊆ W`、`W` 凸开、`closure W` 紧且 `closure W ⊆ U`，就有

  `Lip(ṽ|_B) ≤ ∑ᵢ ‖Dᵢu‖_{L^∞(W)}`

  （`L^∞` 范数取 `volume.restrict W`）。这正是 Evans 的
  `Lip(f̃|_B) ≤ ‖Df‖_{L^∞(W)}`（`B ⊂⊂ W ⊂⊂ U`）的坐标形式：本库没有「梯度的算子范数」
  这个函数，弱导数按坐标方向给出，故常数为 `∑ᵢ`（坐标加权估计
  `|ṽ x - ṽ y| ≤ ∑ᵢ Lᵢ|xᵢ - yᵢ|` 强于 `(∑ᵢ Lᵢ)‖x - y‖`）。

证明：直接调用局部层主定理 `extMemWkpOnLoc_exists_lipschitzOn_rep`
（`WeakDeriv/LipschitzOnRep.lean`，已证），末项用 `LipschitzOnWith.mono` 收到闭球 `B` 上。 -/
theorem extMemWkpOnLoc_exists_lipschitzOn_rep_ball
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : extMemWkpOnLoc ⊤ 1 U u) :
    ∃ (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i, extHasWeakDerivOn u (g i) U i) ∧
      (∀ i, MemLp (g i) ⊤ (volume.restrict U)) ∧
      LocallyLipschitzOn U v ∧
      v =ᵐ[volume.restrict U] u ∧
      (∀ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
          (W : Set (EuclideanSpace ℝ (Fin n))),
        0 < r → IsOpen W → Convex ℝ W → IsCompact (closure W) → closure W ⊆ U →
        Metric.closedBall c r ⊆ W →
        LipschitzOnWith
          (∑ i, ⟨(eLpNorm (g i) ⊤ (volume.restrict W)).toReal, ENNReal.toReal_nonneg⟩)
          v (Metric.closedBall c r)) := by
  obtain ⟨g, v, hw, hmem, hloc, hae, hW⟩ := extMemWkpOnLoc_exists_lipschitzOn_rep hUo hu
  exact ⟨g, v, hw, hmem, hloc, hae,
    fun c r W _ hWo hWc hWk hWU hB => (hW W hWo hWc hWk hWU).mono hB⟩

/-! ## 3. `corollary:ch05-Lipschitz-W1infty` 的定量形式 -/

/-- **`corollary:ch05-Lipschitz-W1infty`**（`section-04.tex:1011`）的定量形式：

设 `U ⊆ ℝⁿ` 开、**有界**，`u : ℝⁿ → ℝ` 在 `U` 上 `L`-Lipschitz
（`LipschitzOnWith L u U`）。则存在一阶弱导数族 `g = (Dᵢu)`，使

* `u ∈ W^{1,∞}(U)`（局部层 `extMemWkpOnLoc ⊤ 1 U u`，且 `u ∈ L^∞(U)`）；
* 每个 `i` 上 `Dᵢu` 在 `U` 上本质有界，且**精确**满足
  `‖Dᵢu‖_{L^∞(U)} ≤ L`，

即 `‖Df‖_{L^∞(U)} ≤ L`（坐标形式；`‖Df‖` 的坐标上界 `≤ ∑ᵢ L = nL`，
但这里对每个方向都给出同一个 `L`）。

证明：`LipschitzOnWith.extend_real` 把 `u|_U` 延拓为全空间 `L`-Lipschitz 的 `V`；
`V` 连续故 `fderiv V` 的算子范数 `≤ L`（`norm_fderiv_le_of_lipschitz`），于是候选弱导数
`gᵢ = (fderiv V)·eᵢ` 逐点被 `L` 控制；`V` 的（全空间）弱导数由
`hasWeakDeriv_fderiv_of_lipschitzOn` 给出，再沿 `u =ᵐ V` 于 `U` 搬到 `u` 上
（`extHasWeakDerivOn.congrOn`）。`u ∈ L^∞(U)` 由「`U` 有界 + `L`-Lipschitz」给出。

注意 `U` 有界不可省：`U = (0,∞)`、`u x = x²` 在 `U` 上局部（甚至整体在紧集上）Lipschitz，
但 `u ∉ L^∞(U)`、`D u = 2x ∉ L^∞(U)`，故不属于本库编码的 `extMemWkpOnLoc ⊤ 1 U u`。
Evans 的该推论同样假设 `U` 有界。 -/
theorem extMemWkpOnLoc_one_of_lipschitzOn_le
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0} (hlip : LipschitzOnWith L u U) :
    ∃ (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      extMemWkpOnLoc ⊤ 1 U u ∧
      MemLp u ⊤ (volume.restrict U) ∧
      (∀ i, extHasWeakDerivOn u (g i) U i) ∧
      (∀ i, MemLp (g i) ⊤ (volume.restrict U)) ∧
      (∀ i, eLpNorm (g i) ⊤ (volume.restrict U) ≤ ENNReal.ofReal (L : ℝ)) := by
  classical
  -- (1) 延拓成全空间 `L`-Lipschitz 函数
  haveI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa using hUb.measure_lt_top⟩
  obtain ⟨V, hVLip, hVeq⟩ := hlip.extend_real
  have huV : u =ᵐ[volume.restrict U] V := hVeq.aeEq_restrict hUo.measurableSet
  -- (2) `V` 在 `U` 上有界，故 `MemLp V ⊤`、`MemLp u ⊤`
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hUb
  have hbound : ∀ x ∈ U, ‖V x‖ ≤ ‖V 0‖ + (L : ℝ) * R := by
    intro x hx
    have h1 : dist (V x) (V 0) ≤ (L : ℝ) * dist x 0 := hVLip.dist_le_mul x 0
    have h2 : dist x 0 ≤ R := by simpa using hR hx
    have h3 : ‖V x‖ ≤ ‖V 0‖ + ‖V x - V 0‖ := by
      have := norm_add_le (V 0) (V x - V 0)
      rwa [add_sub_cancel] at this
    have h4 : ‖V x - V 0‖ = dist (V x) (V 0) := by rw [Real.dist_eq, Real.norm_eq_abs]
    have h5 : dist x 0 = ‖x‖ := dist_zero_right x
    nlinarith [h1, h4, h5, L.2]
  have hVLp : MemLp V ⊤ (volume.restrict U) := by
    refine MemLp.of_bound hVLip.continuous.aestronglyMeasurable (‖V 0‖ + (L : ℝ) * R) ?_
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    exact hbound x hx
  have huLp : MemLp u ⊤ (volume.restrict U) := MemLp.ae_eq huV.symm hVLp
  -- (3) 候选弱导数 `gᵢ = (fderiv V)·eᵢ`
  have hweak : ∀ i : Fin n,
      extHasWeakDerivOn u (fun x => (fderiv ℝ V x) (EuclideanSpace.single i 1)) U i := by
    intro i
    refine extHasWeakDerivOn.congrOn (u₁ := V)
      (g₁ := fun x => (fderiv ℝ V x) (EuclideanSpace.single i 1)) hUo huV.symm
      (EventuallyEq.rfl) ?_
    exact extHasWeakDerivOn.of_hasWeakDeriv
      (hasWeakDeriv_fderiv_of_lipschitzOn (lipOn_locallyLip_of_lipschitzWith hVLip) i)
  -- (4) `L^∞` 界：逐点 `‖(fderiv V x)·eᵢ‖ ≤ ‖fderiv V x‖ ≤ L`
  have hbdd : ∀ i : Fin n,
      ∀ᵐ x ∂(volume.restrict U),
        ‖(fderiv ℝ V x) (EuclideanSpace.single i 1)‖ ≤ (L : ℝ) := by
    intro i
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x _
    calc ‖(fderiv ℝ V x) (EuclideanSpace.single i 1)‖
        ≤ ‖fderiv ℝ V x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ V x‖ := by rw [PiLp.norm_single, norm_one, mul_one]
      _ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hVLip
  have hnorm : ∀ i : Fin n,
      eLpNorm (fun x => (fderiv ℝ V x) (EuclideanSpace.single i 1)) ⊤
        (volume.restrict U) ≤ ENNReal.ofReal (L : ℝ) := by
    intro i
    rw [eLpNorm_exponent_top
      (measurable_fderiv_apply_const ℝ V (EuclideanSpace.single i 1)).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (hbdd i)
  have hmemLp : ∀ i : Fin n,
      MemLp (fun x => (fderiv ℝ V x) (EuclideanSpace.single i 1)) ⊤
        (volume.restrict U) := by
    intro i
    rw [memLp_iff]
    exact lt_of_le_of_lt (hnorm i) ENNReal.ofReal_lt_top
  exact ⟨fun i x => (fderiv ℝ V x) (EuclideanSpace.single i 1),
    extMemWkpOnLoc_one huLp (fun i => ⟨_, hweak i, hmemLp i⟩),
    huLp, hweak, hmemLp, hnorm⟩

/-! ## 4. `corollary:ch05-Wkinfty代表元` / `corollary:ch05-Wkinfty刻画` 的 `⟹` 方向 -/

/-- **`corollary:ch05-Wkinfty代表元` 与 `corollary:ch05-Wkinfty刻画` 的 `⟹` 方向**：

设 `U ⊆ ℝⁿ` 开、`k ≥ 1`，`u ∈ W^{k,∞}(U)`（全空间弱导数层 `MemWkpOn ⊤ k U u`）。
则存在 `u` 的代表元 `ṽ : ℝⁿ → ℝ`，`ṽ =ᵐ u` 于 `U`，使对每个多重指标 `α`
（`|α| ≤ k - 1`），`iterDeriv ṽ α` 在 `U` 上**局部 Lipschitz** 连续。
即 `ṽ` 是 `u` 的 `C^{k-1,1}` 代表元（逐阶表述）。

证明：层桥 `memWkpOn_to_extMemWkpOnLoc` 降到局部层，再用
`extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn`（`WeakDeriv/CkLipschitzRep.lean`，
已证）；后者的分析内核是「相干弱导数族 + 线段公式 + 有限维 telescoping」，
把各阶局部 Lipschitz 代表元拼成同一函数的迭代导数。

与 `⟸`（`memWkpOn_of_ck_lipschitz`，`Extension/Extension.lean`）合起来，
`corollary:ch05-Wkinfty代表元` 的**代表元存在性**部分，两个方向各自都有已证定理：
本文件给 `⟹`（`MemWkpOn` 层 ⟹ `U` 上局部 Lipschitz 代表元），`memWkpOn_of_ck_lipschitz` 给 `⟸`（全空间 a.e. 相等的 `C^{k-1,1}` 函数 ⟹ `MemWkpOn`）。
两者的编码不完全相同（`=ᵐ[volume.restrict U]` 对 `=ᵐ[volume]`、`LocallyLipschitzOn U` 对
全空间 `LocallyLip`），故**不能**直接合成一条 `↔`；补齐该合成需要 `U` 外的
Whitney 型 `C^{k-1,1}` 延拓（`WeakDeriv/WkinftyNorm.lean` 文件头已记录此缺口）。 -/
theorem memWkpOn_exists_iterDeriv_locallyLipschitzOn [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) {k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn ⊤ k U u) :
    ∃ vtilde : EuclideanSpace ℝ (Fin n) → ℝ,
      vtilde =ᵐ[volume.restrict U] u ∧
      (∀ α : MultiIndex n, α.length ≤ k - 1 → LocallyLipschitzOn U (iterDeriv vtilde α)) := by
  obtain ⟨v, hvae, hloc, -⟩ :=
    extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn hUo hk
      (memWkpOn_to_extMemWkpOnLoc hu)
  exact ⟨v, hvae, hloc⟩

/-! ## 5. 代表元的唯一性 -/

/-- **连续代表元在开集上的唯一性**：两个在 `U` 上局部 Lipschitz（从而连续）的函数，
若在 `U` 上 a.e. 相等，则在 `U` 上**处处**相等。

由 `Measure.eqOn_open_of_ae_eq`（连续函数在开集上 a.e. 相等 ⟹ 处处相等）得到。
这是 `theorem:ch05-W1infty刻画` 中「每个等价类含有**唯一**的 `C^{0,1}(U̅)` 代表元」
的唯一性一半（`U` 开、函数在 `U` 上连续即足够）。 -/
theorem eqOn_of_locallyLipschitzOn_ae_eq {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) {v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : LocallyLipschitzOn U v) (hw : LocallyLipschitzOn U w)
    (hae : v =ᵐ[volume.restrict U] w) : Set.EqOn v w U :=
  MeasureTheory.Measure.eqOn_open_of_ae_eq hae hUo hv.continuousOn hw.continuousOn

/-! ## 6. `theorem:ch05-W1infty刻画` 的 `⟹` 方向（代表元 + 唯一性 + 常数估计） -/

/-- **`theorem:ch05-W1infty刻画` 的 `⟹` 方向**（`section-04.tex:2919`）：

设 `U ⊆ ℝⁿ` 有界开、`u ∈ W^{1,∞}(U)`（全空间弱导数层 `MemWkpOn ⊤ 1 U u`）。则存在
`u` 的代表元 `ṽ`，使

* `ṽ =ᵐ u` 于 `U`，且 `ṽ` 在 `U` 上局部 Lipschitz（即 `ṽ ∈ C^{0,1}(U)`）；
* `ṽ` 在 `U` 的上连续代表元中是**唯一**的（`U` 上在 `U` 上局部 Lipschitz 且 a.e. 相等
  的函数必与 `ṽ` 在 `U` 上处处相等）；
* 存在一阶弱导数族 `g = (Dᵢu)`（各在 `L^∞(U)` 内），使对任意凸开 `W`、`closure W` 紧、
  `closure W ⊆ U`，有 `Lip(ṽ|_W) ≤ ∑ᵢ ‖Dᵢu‖_{L^∞(W)}`。

证明：层桥 + `extMemWkpOnLoc_exists_lipschitzOn_rep`（代表元与常数估计）+
`eqOn_of_locallyLipschitzOn_ae_eq`（唯一性）。LaTeX 中的 `∂U ∈ C¹` 假设对本方向**不需要**
（它只在 Evans 的证明里用于把 `u` 延拓后取磨光；本库的 ACL/局部层证法不需要边界正则性），
故此处保留该参数以对齐陈述但不使用。

**仍缺**：`C^{k-1,1}` 范数与 `‖·‖_{W^{1,∞}}` 的双侧不等式（见文件头「仍缺的部分」）。 -/
theorem W1infty_exists_lipschitzOn_rep [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (_hUb : Bornology.IsBounded U) (_hC1 : IsC1Boundary U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn ⊤ 1 U u) :
    ∃ (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      v =ᵐ[volume.restrict U] u ∧
      LocallyLipschitzOn U v ∧
      (∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
        w =ᵐ[volume.restrict U] u → LocallyLipschitzOn U w → Set.EqOn w v U) ∧
      (∀ i, extHasWeakDerivOn u (g i) U i) ∧
      (∀ i, MemLp (g i) ⊤ (volume.restrict U)) ∧
      (∀ (W : Set (EuclideanSpace ℝ (Fin n))),
        IsOpen W → Convex ℝ W → IsCompact (closure W) → closure W ⊆ U →
        LipschitzOnWith
          (∑ i, ⟨(eLpNorm (g i) ⊤ (volume.restrict W)).toReal, ENNReal.toReal_nonneg⟩)
          v W) := by
  obtain ⟨g, v, hw, hmem, hloc, hae, hW⟩ :=
    extMemWkpOnLoc_exists_lipschitzOn_rep hUo (memWkpOn_to_extMemWkpOnLoc hu)
  refine ⟨g, v, hae, hloc, ?_, hw, hmem, hW⟩
  intro w hwae hwloc
  exact eqOn_of_locallyLipschitzOn_ae_eq hUo hwloc hloc (hwae.trans hae.symm)

/-! ## 7. 范数等价的一块：`‖u‖_{L^∞(U)} ≤ cLipNorm 1 U ṽ` -/

/-- **范数等价的一块**：若 `u =ᵐ ṽ` 于开集 `U`，则 `‖u‖_{L^∞(U)} ≤ cLipNorm 1 U ṽ`。

其中 `cLipNorm 1 U ṽ = supNormOn U ṽ + holderSeminorm U 1 ṽ`
（`supNormOn` 是 `U` 上的**真上确界** `sup_{x∈U}|ṽ x|`，`WeakDeriv/WkinftyNorm.lean`），
而 `eLpNorm u ⊤ (volume.restrict U)` 是**本质上确界**。利用 `U` 开时
「`x ∈ U` 处 `|ṽ|` 的每个值都被 `supNormOn` 控制」得
`∀ᵐ x ∂(volume.restrict U), ‖u x‖ₑ ≤ supNormOn U ṽ`，再取 `eLpNormEssSup` 的上界
（`eLpNormEssSup_le_of_ae_eNorm_bound`）。

这是 `theorem:ch05-W1infty刻画` / `corollary:ch05-Wkinfty代表元` 的双侧范数不等式
`C^{-1}‖ṽ‖_{C^{k-1,1}} ≤ ‖u‖_{W^{k,∞}} ≤ C‖ṽ‖_{C^{k-1,1}}` 中
**左向不等式**的 `C` 范数部分（`k = 1`）。其余三块（`holderSeminorm` 对
`‖Dᵢu‖_{L^∞}` 的控制、以及反方向的两块）仍缺，见文件头「仍缺的部分」。 -/
theorem eLpNorm_le_cLipNorm_one {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hae : u =ᵐ[volume.restrict U] v)
    (hv : AEStronglyMeasurable v (volume.restrict U)) :
    eLpNorm u ⊤ (volume.restrict U) ≤ cLipNorm 1 U v := by
  have hu : AEStronglyMeasurable u (volume.restrict U) := hv.congr hae.symm
  rw [eLpNorm_exponent_top hu]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [hae, ae_restrict_mem hUo.measurableSet] with x hx hxU
  rw [hx]
  have hsum : supNormOn U v ≤ ∑ α ∈ listsUpTo (n := n) (1 - 1), supNormOn U (iterDeriv v α) := by
    have hmem : ([] : MultiIndex n) ∈ listsUpTo (n := n) (1 - 1) := mem_listsUpTo.mpr (by simp)
    have h1 := Finset.single_le_sum (f := fun α : MultiIndex n => supNormOn U (iterDeriv v α))
      (fun _ _ => zero_le) hmem
    simpa using h1
  calc ‖v x‖ₑ = ENNReal.ofReal |v x| := by rw [Real.eNorm_eq_ofReal_abs]
    _ ≤ supNormOn U v := le_iSup (fun y : U => ENNReal.ofReal |v y|) ⟨x, hxU⟩
    _ ≤ ∑ α ∈ listsUpTo (n := n) (1 - 1), supNormOn U (iterDeriv v α) := hsum
    _ ≤ cLipNorm 1 U v := by
        rw [cLipNorm_def]
        exact le_add_right le_rfl

end LeanProject.PDE
