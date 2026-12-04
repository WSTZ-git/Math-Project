import MathNote.PDE.DifferenceQuotient.DqwW1pRiesz
import MathNote.PDE.DifferenceQuotient.DqwAC2

/-!
# `memW1p_of_diffQuot_bounded` 收尾所需的两块砖（本轮，零 `sorry`）

本文件承接 `DqwW1pRiesz.lean` / `DqwW1pRiesz2.lean`，为
`DifferenceQuotientW1p.memW1p_of_diffQuot_bounded` 的**最后一步**准备两块已核验的砖：

* `dqw_local_diffQuot_bound`：把定理假设（`u` 在 `U ∩ (U - h eᵢ)` 上的差商 `Lᵖ` 界）
  转移到**零延拓** `ũ = U.indicator u` 在一个「沿 `eᵢ` 方向离边界有正距离」的集 `V` 上。
  这一步是必须的：`hC` 只约束 `u`，而后续所有 Fatou / 逐线论证都作用在 `ũ`
  （全空间函数）上；
* `dqw_eLpNorm_ae_limit_le`：**Fatou 步**。若 `f k → g` a.e. 且 `‖f k‖_{Lᵖ} ≤ C`
  对**一切** `k` 成立，则 `‖g‖_{Lᵖ} ≤ C`（对一切指数 `p`，由 Mathlib 的
  `MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto` 得到）。这正面回答了路线图第 3 步：
  `Lᵖ` 界**不需要**对偶、不需要极大函数、也不需要弱紧性，且常数**精确**为 `C`。

## 与前一文件的关系

`DqwW1pRiesz.dqw_abs_integral_deriv_le` 给出泛函界
`|∫ u ∂ᵢφ| ≤ C ‖φ‖_{L^{p'}}`（`φ ∈ C_c^∞(U)`）。本文件的两块砖与它**互不依赖**，
分别服务于两条不同的收尾路线：

| 路线 | 需要的最后一块 |
|---|---|
| 弱紧 / 表示路线 | `(L^{p'}(U))* ≃ L^p(U)`（Mathlib v4.36 无） |
| ACL / Fatou 路线 | **差商沿 a.e. 直线的 a.e. 收敛**（见下方「剩余缺口」） |

## 剩余缺口（本轮结论，精确陈述）

设 `h : ℕ → ℝ`，`h k ≠ 0`，`h k → 0`，`1 < p`，`U` 开，`u ∈ Lᵖ(volume.restrict U)`，
且差商 `Lᵖ` 界成立。**唯一**还缺的是：

> 存在 `g : ℝⁿ → ℝ` 使 `diffQuot i (h k) u → g` a.e.（在 `U` 的每个相对紧子集上）。

一旦有了它，收尾是纯机械的：
1. `dqw_local_diffQuot_bound` 把界搬到 `ũ = U.indicator u` 上；
2. `dqw_eLpNorm_ae_limit_le` 给出 `‖g‖_{Lᵖ(V)} ≤ C`（每个 `V ⋐ U`），
   再由单调收敛得 `‖g‖_{Lᵖ(U)} ≤ C`（常数精确）；
3. 配对极限（a.e. 收敛 + 一致 `Lᵖ` 界 + 有界试验函数）给出 `∫ ũ ∂ᵢφ = -∫ g φ`，
   即弱导数恒等式。第 3 步**不需要** `Lᵖ` 强收敛（后者一般不成立），
   只需「一致 `Lᵖ` 界 + a.e. 收敛 ⟹ 与**有界**函数的配对收敛」，
   其证明为截断 + Markov + Hölder，与 `p` 的范围无关。

而上述缺口的实质内容是：对 a.e. 基点 `y`，一维切片 `v y t = ũ (bndPoint i t y)` 满足
`sup_k ‖D^{h k} v y‖_{Lᵖ(-N,N)} < ∞`。由 Fubini 只能得到
`∫_y ‖D^{h k} v y‖^p ≤ C^p`（每个**固定** `k`），而 `sup_k` 与 `∫_y` 不可交换
（见 `DqwAclCore.lean` 模块 docstring 第三节 (A)）。`DifferenceQuotientW1p.lean`
模块 docstring 第 4.4 节给出的补救是「磨光 + liminf」：
`L(y) := liminf_{ε→0} ‖∂ᵢ u^ε (·,y)‖^p_{Lᵖ}` 满足 `∫ L ≤ C^p`，故 `L(y) < ∞`
对 a.e. `y`，且 `sup_k ‖D^{h k} v y‖_{Lᵖ} ≤ L(y)^{1/p}`。该论证尚未形式化
（需要「磨光与差商交换」+「磨光 `Lᵖ` 压缩性」+ 对角线子列 + `(y,t)` 联合可测性）。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 1. 差商界从 `u` 转移到零延拓 `ũ = U.indicator u` -/

/-- **差商界的局部转移**。

设 `V ⊆ U` 可测，且 `V` 沿 `eᵢ` 方向平移 `|h| < δ` 后仍落在 `U` 内（`δ ≤ 1`）。
则对 `x ∈ V` 有 `ũ x = u x` 与 `ũ (x + h eᵢ) = u (x + h eᵢ)`，故两个差商在 `V` 上相同，
于是 `‖D^h ũ‖_{Lᵖ(V)} = ‖D^h u‖_{Lᵖ(V)} ≤ ‖D^h u‖_{Lᵖ(U ∩ (U - h eᵢ))} ≤ C`。 -/
theorem dqw_local_diffQuot_bound {U : Set (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} {u : EuclideanSpace ℝ (Fin n) → ℝ} {i : Fin n} {C : ℝ}
    (hC : ∀ h : ℝ, h ≠ 0 → |h| < 1 →
      eLpNorm (diffQuot i h u) p (volume.restrict (U ∩ {x | translate i h x ∈ U}))
        ≤ ENNReal.ofReal C)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVU : V ⊆ U) (hVmeas : MeasurableSet V) {δ : ℝ}
    (hδ1 : δ ≤ 1) (hδ : ∀ h : ℝ, |h| < δ → ∀ x ∈ V, translate i h x ∈ U) :
    ∀ h : ℝ, h ≠ 0 → |h| < δ →
      eLpNorm (diffQuot i h (U.indicator u)) p (volume.restrict V) ≤ ENNReal.ofReal C := by
  intro h hh hhδ
  have hh1 : |h| < 1 := lt_of_lt_of_le hhδ hδ1
  -- 在 `V` 上两个差商逐点相同
  have hEqOn : ∀ x ∈ V, diffQuot i h (U.indicator u) x = diffQuot i h u x := by
    intro x hx
    have hxU : x ∈ U := hVU hx
    have hxU' : translate i h x ∈ U := hδ h hhδ x hx
    have e1 : U.indicator u x = u x := Set.indicator_of_mem hxU u
    have e2 : U.indicator u (translate i h x) = u (translate i h x) :=
      Set.indicator_of_mem hxU' u
    simp only [diffQuot, e1, e2]
  -- `V ⊆ U ∩ (U - h eᵢ)`
  have hVsub : V ⊆ U ∩ {x | translate i h x ∈ U} := by
    intro x hx
    exact ⟨hVU hx, hδ h hhδ x hx⟩
  have hae : diffQuot i h (U.indicator u) =ᵐ[volume.restrict V] diffQuot i h u := by
    filter_upwards [MeasureTheory.ae_restrict_mem hVmeas] with x hx
    exact hEqOn x hx
  calc eLpNorm (diffQuot i h (U.indicator u)) p (volume.restrict V)
      = eLpNorm (diffQuot i h u) p (volume.restrict V) := eLpNorm_congr_ae hae
    _ ≤ eLpNorm (diffQuot i h u) p (volume.restrict (U ∩ {x | translate i h x ∈ U})) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hVsub le_rfl)
    _ ≤ ENNReal.ofReal C := hC h hh hh1

/-! ## 2. Fatou 步：a.e. 极限的 `Lᵖ` 界（常数精确） -/

/-- **Fatou 步**（路线图第 3 步）。

若 `f k → g` 几乎处处，且 `‖f k‖_{Lᵖ(μ)} ≤ C` 对**一切** `k` 成立，则
`‖g‖_{Lᵖ(μ)} ≤ C`。对一切指数 `p`（含 `p = ⊤`）成立。

这是 `MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto` 的直接应用；此处把它显式写成
「一致界 + a.e. 收敛 ⟹ 极限的界」，以标明本路线的定量内容**与对偶无关**。 -/
theorem dqw_eLpNorm_ae_limit_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {C : ℝ≥0∞} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hb : ∀ k, eLpNorm (f k) p μ ≤ C)
    (hg : AEStronglyMeasurable g μ)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (nhds (g x))) :
    eLpNorm g p μ ≤ C :=
  MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Filter.Eventually.of_forall hb) hf hg hfg

end LeanProject.PDE
