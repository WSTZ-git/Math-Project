import Mathlib
import MathNote.PDE.Holder.HolderNorm
import MathNote.PDE.Holder.Ch05HolderExamples

/-!
# 第 5 章 §1 Hölder 空间（逐句忠实形式化）

对应 LaTeX：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-01.tex`
（476 行）。本文件按 `FIDELITY.md` 的七条硬约束：每个 `\begin{...}` 环境翻成一个 Lean 声明，
证明按笔记的分步一一对应。

## 环境清单（LaTeX 顺序）

| # | LaTeX 行 | 环境 | Lean | 状态 |
|---|---|---|---|---|
| 1 | 8–22 | `definition`（`C(U)`、`C(\overline U)`、`C^k(U)`、`C^k(\overline U)`、`C^\infty(U)`、`C^\infty(\overline U)`） | `MemCU`、`MemCkU`、`MemCinftyU`；`C(\overline U)`/`C^k(\overline U)`/`C^\infty(\overline U)` 用已有的 `MemCclosure`/`MemCkClosure`/`MemCinftyClosure`；末句「唯一连续延拓」= `MemCkClosure.existsUnique_continuousOn_extension` | 逐字对应 |
| 2 | 23–64 | `remark` + 内嵌 `proof` | `cauchySeq_comp_of_uniformContinuousOnBdd`、`exists_tendsto_comp_of_uniformContinuousOnBdd`、`tendsto_comp_unique_of_uniformContinuousOnBdd`（证法一）、`existsUnique_boundaryLimit`、`continuous_boundaryExtension` | 逐步对应 |
| 3 | 66–73 | `definition`（`align:ch05-holder`） | `HolderOn`（已有） | 逐字对应 |
| 4 | 74–76 | `remark` | — | 说明性，无数学内容 |
| 5 | 78–100 | `remark`（连续模） | `continuityModulus`、`continuityModulus_mono`、`continuityModulus_tendsto_zero_iff`、`continuityModulus_le_of_holderOn` | 对应 |
| 6 | 101–107 | `remark`（为何 `0<γ≤1`） | `holderOn_exponent_gt_one_eq_const`（(i)） | (i) 对应；(ii) 说明性 |
| 7 | 109–129 | `examples:例在gamma上的例子` | `rpow_add_le_add_rpow`、`abs_rpow_holderOn`、`abs_rpow_quotient_zero`、`abs_rpow_not_differentiableAt_zero` | (a)(b)(c) 全部完成（(c) = `abs_rpow_not_memCkClosure_one`） |
| 8 | 130–135 | `remark` | — | 与 #6 重复，归并说明 |
| 9 | 137–178 | `examples`（`\|x\|^γ sin(1/x)`） | `gammaSinE_key`（**四情形逐一**）、`gammaSinE_holderOn`；(a)(b) 引用 `Ch05HolderExamples` | (c) 完整；(a)(b) 引用（偏离 A4） |
| 10 | 179–192 | `remark` | — | 说明性 |
| 11 | 194–216 | `definition:ch05-holder范数` | `supNormOn`、`holderSeminorm`、`ckGammaNorm`（已有） | 逐字对应 |
| 12 | 217–251 | `remark` + `proof`（低阶导数自动 Hölder） | `lipschitzOn_ball_of_length_eq`、`lipschitzOn_ball_of_length_lt`、`exists_lipschitzOn_ball_of_length_lt`、`exists_holderOn_ball_of_length_lt` | 完成（⚠A3 局部形式、⚠B1 MVT 打包） |
| 13 | 253–290 | `examples`（半范数 = 1、= 2） | `holderOn_unitInterval_id`、`holderSeminorm_unitInterval_id`、`holderOn_unitInterval_sqrt_add`、`holderSeminorm_unitInterval_sqrt_add`（已有） | 对应 |
| 14 | 299–310 | `remark` | — | 说明性 |
| 15 | 312–317 | `definition:ch05-Ckgamma` | `MemCkGamma`（已有） | 逐字对应 |
| 16 | 318–338 | `remark` | — | 说明性 |
| 17 | 340–468 | `theorem:ch05-holder空间Banach` + `proof` | Step 1–4：`MemCkGamma.add`、`MemCkGamma.const_mul`、`MemCkGamma.step2_positive`、`MemCkGamma.step3_homogeneous`、`MemCkGamma.step4_triangle`、`MemCkGamma.norm_axioms`；Step 5–8：`MemCkGamma.step5_uniform`、`MemCkGamma.step6_deriv`、`MemCkGamma.step7_holder`、`MemCkGamma.banach_of_cauchy` | Step 1–8 全部完成 |

## 偏离清单

见文件末尾（5 条陈述层 A、4 条路线替换/跳步 B、3 条缺口 C；其中 C1、C2 已在本轮补齐，C3 为口径说明）。**没有任何笔记陈述为假**。
-/



open MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators

set_option maxHeartbeats 1600000

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 环境 1：`definition`（LaTeX 行 8–22）

`U ⊂ ℝⁿ` 开集，`k ∈ ℕ`。定义 `C(U)`、`C(\overline U)`、`C^k(U)`、`C^k(\overline U)`、
`C^\infty(U)`、`C^\infty(\overline U)`。

笔记最后一句话断言：`u ∈ C^k(\overline U)` 时每个 `D^α u`（`|α| ≤ k`）可**唯一地连续延拓**到
`\overline U`；笔记注明「证明见注」，故其 Lean 版本放在环境 2 之后
（`MemCkClosure.existsUnique_continuousOn_extension`），此处只登记定义。 -/

/-- `C(U) := {u : U → ℝ | u 连续}`（LaTeX: `section-01.tex:13`）。

`U` 上的连续性用 `ContinuousOn u U` 表示；函数取 `Euclid n → ℝ`（全空间定义、只约束 `U` 上取值），
这是 Lean 中表示「`U` 上的函数」的标准做法。 -/
def MemCU (U : Set (Euclid n)) (u : Euclid n → ℝ) : Prop :=
  ContinuousOn u U

/-- `C^k(U) := {u : U → ℝ | u 为 k 次连续可微函数}`（LaTeX: `section-01.tex:15`）。 -/
def MemCkU (k : ℕ) (U : Set (Euclid n)) (u : Euclid n → ℝ) : Prop :=
  ContDiffOn ℝ (k : ℕ∞) u U

/-- `C^\infty(U) := {u : U → ℝ | u 无穷次可微} = ⋂_{k=0}^∞ C^k(U)`（LaTeX: `section-01.tex:18`）。 -/
def MemCinftyU (U : Set (Euclid n)) (u : Euclid n → ℝ) : Prop :=
  ∀ k : ℕ, MemCkU k U u

/-- `C^\infty(U)` 与 `⋂_k C^k(U)` 的等式（LaTeX: `section-01.tex:18` 中的 `=`）。 -/
theorem memCinftyU_iff (U : Set (Euclid n)) (u : Euclid n → ℝ) :
    MemCinftyU U u ↔ ∀ k : ℕ, MemCkU k U u := Iff.rfl

/-- `C^\infty(\overline U) = ⋂_{k=0}^∞ C^k(\overline U)`（LaTeX: `section-01.tex:19`）。 -/
theorem memCinftyClosure_iff (U : Set (Euclid n)) (u : Euclid n → ℝ) :
    MemCinftyClosure U u ↔ ∀ k : ℕ, MemCkClosure k U u := Iff.rfl

/-- `C^k(U) ⊆ C^{k'}(U)`（`k' ≤ k`）。 -/
theorem MemCkU.mono {k k' : ℕ} {U : Set (Euclid n)} {u : Euclid n → ℝ} (hk : k' ≤ k)
    (h : MemCkU k U u) : MemCkU k' U u :=
  h.of_le (by exact_mod_cast hk)

/-- `C^\infty(U) ⊆ C^k(U)`。 -/
theorem MemCinftyU.toMemCkU {k : ℕ} {U : Set (Euclid n)} {u : Euclid n → ℝ}
    (h : MemCinftyU U u) : MemCkU k U u := h k

/-- `C(\overline U) ⊆ C(U)`（`section-01.tex:14` 中 `C(\overline U)` 定义的 `u ∈ C(U)` 部分）。 -/
theorem MemCclosure.toMemCU {U : Set (Euclid n)} {u : Euclid n → ℝ} (h : MemCclosure U u) :
    MemCU U u := h.1

/-- `C^k(\overline U) ⊆ C^k(U)`（`section-01.tex:16` 中 `C^k(\overline U)` 定义的 `u ∈ C^k(U)` 部分）。 -/
theorem MemCkClosure.toMemCkU {k : ℕ} {U : Set (Euclid n)} {u : Euclid n → ℝ}
    (h : MemCkClosure k U u) : MemCkU k U u := h.1

/-- `C^\infty(\overline U) ⊆ C^\infty(U)`（`section-01.tex:18-19` 的相容性）。 -/
theorem MemCinftyClosure.toMemCinftyU {U : Set (Euclid n)} {u : Euclid n → ℝ}
    (h : MemCinftyClosure U u) : MemCinftyU U u :=
  fun k => (h k).1

/-! ## 环境 2：`remark` + `proof`（LaTeX 行 23–64）

笔记的数学内容：设 `f` 在开集 `U` 上一致连续（本工程用 `UniformContinuousOnBdd`：「在每个有界
子集上一致连续」），`x₀ ∈ ∂U`，`{x_n}, {y_n} ⊂ U` 且都收敛到 `x₀`。要证
`lim f(x_n) = lim f(y_n)`。

按笔记的**证法一**分三段：
1. `{f(x_n)}` 是 Cauchy 列（一致连续 + `{x_n}` Cauchy）；
2. 由 `ℝ` 完备，`{f(x_n)}`、`{f(y_n)}` 都收敛，记极限 `A, B`；
3. `|f(x_n) - f(y_n)| < ε`（`n` 充分大）后取极限，得 `|A - B| ≤ ε`，故 `A = B`。 -/

/-- **证法一第 1 段**：`{x_n}` 收敛到 `x₀` 时 `{f(x_n)}` 是 Cauchy 列。
（LaTeX: `section-01.tex:47`「首先说明极限的存在性 …… 这说明 `{f(x_n)}` 是 `ℝ` 中的 Cauchy 列」。）

笔记先把序列限制在 `U' = B(x₀,ε) ∩ U`（有界）上；这里取 `R = max ‖x₀‖ 0 + 1`，
由 `x_n → x₀` 知序列最终落在 `ball 0 R` 内，于是可用 `U ∩ ball 0 R` 上的一致连续性。 -/
theorem cauchySeq_comp_of_uniformContinuousOnBdd {U : Set (Euclid n)} {f : Euclid n → ℝ}
    (hf : UniformContinuousOnBdd U f) {x : ℕ → Euclid n} (hxU : ∀ k, x k ∈ U) {x₀ : Euclid n}
    (hx : Tendsto x atTop (𝓝 x₀)) : CauchySeq fun k => f (x k) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  -- 笔记第 43 行：取 `U'` 有界，`{x_n}` 最终落在其中。`R` 就是这个有界半径。
  have hR0 : (0 : ℝ) ≤ max ‖x₀‖ 0 + 1 := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := hf (max ‖x₀‖ 0 + 1) hR0 ε hε
  -- `x_n` 最终进入 `ball 0 R`（`R > ‖x₀‖`）
  have hRpos : (0 : ℝ) < max ‖x₀‖ 0 + 1 - ‖x₀‖ := by
    have h := le_max_left ‖x₀‖ (0 : ℝ)
    linarith
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hx (max ‖x₀‖ 0 + 1 - ‖x₀‖) hRpos
  -- `x_n → x₀` 故 `{x_n}` 是 Cauchy 列：用 `δ/2`
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx (δ / 2) (by linarith)
  refine ⟨max N₀ N₁, fun m hm k hk => ?_⟩
  have hnorm : ∀ j ≥ max N₀ N₁, ‖x j‖ < max ‖x₀‖ 0 + 1 := by
    intro j hj
    have h1 := hN₀ j (le_trans (le_max_left _ _) hj)
    rw [dist_eq_norm] at h1
    have h2 : ‖x j‖ ≤ ‖x j - x₀‖ + ‖x₀‖ := by
      have := norm_add_le (x j - x₀) x₀
      simpa using this
    linarith
  have hm0 : x m ∈ U ∩ Metric.ball (0 : Euclid n) (max ‖x₀‖ 0 + 1) :=
    ⟨hxU m, by rw [Metric.mem_ball, dist_zero_right]; exact hnorm m hm⟩
  have hk0 : x k ∈ U ∩ Metric.ball (0 : Euclid n) (max ‖x₀‖ 0 + 1) :=
    ⟨hxU k, by rw [Metric.mem_ball, dist_zero_right]; exact hnorm k hk⟩
  -- 笔记第 47 行：`{x_n}` Cauchy 给 `|x_m - x_k| < δ`，一致连续给像的估计
  have hdist : dist (x m) (x k) < δ := by
    have h1 := hN₁ m (le_trans (le_max_right _ _) hm)
    have h2 := hN₁ k (le_trans (le_max_right _ _) hk)
    calc dist (x m) (x k) ≤ dist (x m) x₀ + dist x₀ (x k) := dist_triangle _ _ _
      _ = dist (x m) x₀ + dist (x k) x₀ := by rw [dist_comm x₀]
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := by ring
  exact hδ' (x m) hm0 (x k) hk0 hdist

/-- **证法一第 2 段**：`{f(x_n)}` 收敛（`ℝ` 完备）。（LaTeX: `section-01.tex:47`
「由 `ℝ` 的完备性，`{f(x_n)}` 必然收敛」。） -/
theorem exists_tendsto_comp_of_uniformContinuousOnBdd {U : Set (Euclid n)} {f : Euclid n → ℝ}
    (hf : UniformContinuousOnBdd U f) {x : ℕ → Euclid n} (hxU : ∀ k, x k ∈ U) {x₀ : Euclid n}
    (hx : Tendsto x atTop (𝓝 x₀)) :
    ∃ L : ℝ, Tendsto (fun k => f (x k)) atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete (cauchySeq_comp_of_uniformContinuousOnBdd hf hxU hx)

/-- **证法一第 3 段**：两条逼近列的像有相同极限。（LaTeX: `section-01.tex:50-55`
「接着证明 `A = B` …… 由极限的保序性得到 `|A - B| ≤ ε`，由于 `ε > 0` 是任意的，所以 `A = B`」。） -/
theorem tendsto_comp_unique_of_uniformContinuousOnBdd {U : Set (Euclid n)} {f : Euclid n → ℝ}
    (hf : UniformContinuousOnBdd U f) {x₀ : Euclid n} {x y : ℕ → Euclid n}
    (hxU : ∀ k, x k ∈ U) (hyU : ∀ k, y k ∈ U) (hx : Tendsto x atTop (𝓝 x₀))
    (hy : Tendsto y atTop (𝓝 x₀)) {A B : ℝ}
    (hA : Tendsto (fun k => f (x k)) atTop (𝓝 A))
    (hB : Tendsto (fun k => f (y k)) atTop (𝓝 B)) : A = B := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  -- 笔记第 51 行：一致连续给 `δ`，两列都进 `U'`
  have hR0 : (0 : ℝ) ≤ max ‖x₀‖ 0 + 1 := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := hf (max ‖x₀‖ 0 + 1) hR0 ε hε
  have hRpos : (0 : ℝ) < max ‖x₀‖ 0 + 1 - ‖x₀‖ := by
    have h := le_max_left ‖x₀‖ (0 : ℝ)
    linarith
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hx (max ‖x₀‖ 0 + 1 - ‖x₀‖) hRpos
  obtain ⟨N₀', hN₀'⟩ := Metric.tendsto_atTop.mp hy (max ‖x₀‖ 0 + 1 - ‖x₀‖) hRpos
  -- `|x_n - y_n| → 0`（笔记第 51 行）
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx (δ / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hy (δ / 2) (by linarith)
  -- 笔记第 53–55 行：`|f(x_n) - f(y_n)| < ε`，再取保序性
  have hev : ∀ᶠ k in atTop, dist (f (x k)) (f (y k)) ≤ ε := by
    filter_upwards [Filter.eventually_ge_atTop (max N₀ (max N₀' (max N₁ N₂)))] with k hk
    have hk0 := hN₀ k (le_trans (le_max_left _ _) hk)
    have hk0' := hN₀' k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))
    have hk1 := hN₁ k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
    have hk2 := hN₂ k (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))
    have hnorm : ∀ j ≥ max N₀ (max N₀' (max N₁ N₂)), ‖x j‖ < max ‖x₀‖ 0 + 1 ∧
        ‖y j‖ < max ‖x₀‖ 0 + 1 := by
      intro j hj
      constructor
      · have h1 := hN₀ j (le_trans (le_max_left _ _) hj)
        rw [dist_eq_norm] at h1
        have h2 : ‖x j‖ ≤ ‖x j - x₀‖ + ‖x₀‖ := by
          have := norm_add_le (x j - x₀) x₀
          simpa using this
        linarith
      · have h1 := hN₀' j (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hj))
        rw [dist_eq_norm] at h1
        have h2 : ‖y j‖ ≤ ‖y j - x₀‖ + ‖x₀‖ := by
          have := norm_add_le (y j - x₀) x₀
          simpa using this
        linarith
    obtain ⟨hxR, hyR⟩ := hnorm k hk
    have hdist : dist (x k) (y k) < δ := by
      calc dist (x k) (y k) ≤ dist (x k) x₀ + dist x₀ (y k) := dist_triangle _ _ _
        _ = dist (x k) x₀ + dist (y k) x₀ := by rw [dist_comm x₀]
        _ < δ / 2 + δ / 2 := add_lt_add hk1 hk2
        _ = δ := by ring
    exact le_of_lt (hδ' (x k) ⟨hxU k, by rw [Metric.mem_ball, dist_zero_right]; exact hxR⟩
      (y k) ⟨hyU k, by rw [Metric.mem_ball, dist_zero_right]; exact hyR⟩ hdist)
  have hlim : Tendsto (fun k => dist (f (x k)) (f (y k))) atTop (𝓝 (dist A B)) := hA.dist hB
  exact le_of_tendsto hlim hev

/-- **边界值良定义**（LaTeX: `section-01.tex:41`「设 `f ∈ C(\overline U)`，`x₀ ∈ ∂U`。若
`{x_n}, {y_n} ⊂ U` 且 `x_n → x₀`，`y_n → x₀`，要证 `lim f(x_n) = lim f(y_n)`」）。

结论写成「存在唯一的 `L`，使得**所有**在 `U` 内逼近 `x₀` 的序列的像都收敛到 `L`」，
这正是笔记第 39 行「这个定义不依赖于点列的选择」的展开：`x₀` 处的边界值 `f(x₀) := L`。 -/
theorem existsUnique_boundaryLimit {U : Set (Euclid n)} {f : Euclid n → ℝ}
    (hf : UniformContinuousOnBdd U f) {x₀ : Euclid n} (hx₀ : x₀ ∈ closure U) :
    ∃! L : ℝ, ∀ (x : ℕ → Euclid n), (∀ k, x k ∈ U) → Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun k => f (x k)) atTop (𝓝 L) := by
  -- 由 `x₀ ∈ closure U` 取一条在 `U` 内逼近 `x₀` 的序列（笔记第 28 行「在 `U` 内找一个点列」）
  obtain ⟨x, hxU, hx⟩ := mem_closure_iff_seq_limit.1 hx₀
  obtain ⟨L, hL⟩ := exists_tendsto_comp_of_uniformContinuousOnBdd hf hxU hx
  refine ⟨L, fun y hyU hy => ?_, ?_⟩
  · -- 任意另一条序列：先取它的极限，再与 `x` 比对（笔记第 41 行的对称形式）
    obtain ⟨L', hL'⟩ := exists_tendsto_comp_of_uniformContinuousOnBdd hf hyU hy
    have hEq : L' = L :=
      tendsto_comp_unique_of_uniformContinuousOnBdd hf hyU hxU hy hx hL' hL
    rwa [← hEq]
  · intro L' hL'
    exact tendsto_nhds_unique (hL' x hxU hx) hL

/-- **边界延拓函数**：`F(y) := lim_{z → y, z ∈ U} f(z)`（LaTeX: `section-01.tex:35-37`
`f(x₀) := lim_{n→∞} f(x_n)`）。 -/
noncomputable def boundaryExtension {U : Set (Euclid n)} {f : Euclid n → ℝ}
    (hf : UniformContinuousOnBdd U f) (y : closure U) : ℝ :=
  Classical.choose (existsUnique_boundaryLimit hf y.2)

/-- `boundaryExtension` 的定义性质：沿任何在 `U` 内逼近 `y` 的序列取值，极限都是它。 -/
theorem boundaryExtension_spec {U : Set (Euclid n)} {f : Euclid n → ℝ}
    (hf : UniformContinuousOnBdd U f) (y : closure U) (x : ℕ → Euclid n)
    (hxU : ∀ k, x k ∈ U) (hx : Tendsto x atTop (𝓝 (y : Euclid n))) :
    Tendsto (fun k => f (x k)) atTop (𝓝 (boundaryExtension hf y)) :=
  (Classical.choose_spec (existsUnique_boundaryLimit hf y.2)).1 x hxU hx

/-- **`F` 在 `U` 上等于 `f`**：`F` 是 `f` 的延拓。 -/
theorem boundaryExtension_agree {U : Set (Euclid n)} {f : Euclid n → ℝ}
    (hf : UniformContinuousOnBdd U f) {x : Euclid n} (hx : x ∈ U) :
    boundaryExtension hf ⟨x, subset_closure hx⟩ = f x :=
  tendsto_nhds_unique
    (boundaryExtension_spec hf ⟨x, subset_closure hx⟩ (fun _ => x) (fun _ => hx)
      tendsto_const_nhds)
    tendsto_const_nhds

/-- **逼近引理**：`y ∈ closure U`、`η > 0` 时存在 `w ∈ U` 既靠近 `y`、又使 `f(w)` 靠近 `F(y)`。

这是笔记「先取点列再取极限」的手续（LaTeX: `section-01.tex:34-37`）。 -/
theorem exists_approx_boundaryExtension {U : Set (Euclid n)} {f : Euclid n → ℝ}
    (hf : UniformContinuousOnBdd U f) (y : closure U) {η : ℝ} (hη : 0 < η) :
    ∃ w ∈ U, dist w (y : Euclid n) < η ∧ dist (f w) (boundaryExtension hf y) < η := by
  obtain ⟨x, hxU, hx⟩ := mem_closure_iff_seq_limit.1 y.2
  have h1 : Tendsto (fun k => f (x k)) atTop (𝓝 (boundaryExtension hf y)) :=
    boundaryExtension_spec hf y x hxU hx
  have h2 : ∀ᶠ k in atTop, dist (f (x k)) (boundaryExtension hf y) < η :=
    Filter.eventually_atTop.mpr (Metric.tendsto_atTop.1 h1 η hη)
  have h3 : ∀ᶠ k in atTop, dist (x k) (y : Euclid n) < η :=
    Filter.eventually_atTop.mpr (Metric.tendsto_atTop.1 hx η hη)
  obtain ⟨k, hk2, hk3⟩ := (h2.and h3).exists
  exact ⟨x k, hxU k, hk3, hk2⟩

/-- **延拓的连续性**：`F` 在 `\overline U` 上连续。

笔记未单独证这一步（只证了边界值良定义），但 `C(\overline U)` 的写法要求 `F` 连续；这里补上
`ε/3` 论证：`|F(z) - F(y)| ≤ |F(z) - f(w_z)| + |f(w_z) - f(w_y)| + |f(w_y) - F(y)|`，
中间项由一致连续性控制。 -/
theorem continuous_boundaryExtension {U : Set (Euclid n)} {f : Euclid n → ℝ}
    (hf : UniformContinuousOnBdd U f) : Continuous (boundaryExtension hf) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  have hε3 : 0 < ε / 3 := by linarith
  -- 一致连续性的作用范围：`U ∩ ball 0 R`，`R = ‖y‖ + 2`
  have hR0 : (0 : ℝ) ≤ ‖(y : Euclid n)‖ + 2 := by positivity
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := hf (‖(y : Euclid n)‖ + 2) hR0 (ε / 3) hε3
  -- `η`：逼近精度
  set η : ℝ := min (min (δ₀ / 4) (ε / 3)) 1 with hηdef
  have hη : 0 < η := lt_min (lt_min (by linarith) hε3) one_pos
  have hη_le_δ : η ≤ δ₀ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη_le_ε : η ≤ ε / 3 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη_le_one : η ≤ 1 := min_le_right _ _
  refine ⟨min (δ₀ / 4) (min (ε / 3) 1), lt_min (by linarith) (lt_min hε3 one_pos),
    fun z hz => ?_⟩
  -- 子类型上的距离换成全空间距离
  have hzy : dist (z : Euclid n) (y : Euclid n) < min (δ₀ / 4) (min (ε / 3) 1) := by
    simpa [Subtype.dist_eq] using hz
  have hz1 : dist (z : Euclid n) (y : Euclid n) < δ₀ / 4 := lt_of_lt_of_le hzy (min_le_left _ _)
  have hz2 : dist (z : Euclid n) (y : Euclid n) < 1 :=
    lt_of_lt_of_le hzy (le_trans (min_le_right _ _) (min_le_right _ _))
  -- 两个逼近点
  obtain ⟨wz, hwzU, hwzz, hwzf⟩ := exists_approx_boundaryExtension hf z hη
  obtain ⟨wy, hwyU, hwyy, hwyf⟩ := exists_approx_boundaryExtension hf y hη
  -- 都在 `U ∩ ball 0 R` 内
  have hzR : ‖(z : Euclid n)‖ < ‖(y : Euclid n)‖ + 1 := by
    rw [dist_eq_norm] at hz2
    have h2 : ‖(z : Euclid n)‖ ≤ ‖(y : Euclid n)‖ + ‖(z : Euclid n) - (y : Euclid n)‖ := by
      have := norm_add_le (y : Euclid n) ((z : Euclid n) - (y : Euclid n))
      simpa using this
    linarith
  have hwzR : ‖wz‖ < ‖(y : Euclid n)‖ + 2 := by
    have h1 : ‖wz - (z : Euclid n)‖ < 1 := by
      have := lt_of_lt_of_le hwzz hη_le_one
      rwa [dist_eq_norm] at this
    have h2 : ‖wz‖ ≤ ‖(z : Euclid n)‖ + ‖wz - (z : Euclid n)‖ := by
      have := norm_add_le (z : Euclid n) (wz - (z : Euclid n))
      simpa using this
    linarith
  have hwyR : ‖wy‖ < ‖(y : Euclid n)‖ + 2 := by
    have h1 : ‖wy - (y : Euclid n)‖ < 1 := by
      have := lt_of_lt_of_le hwyy hη_le_one
      rwa [dist_eq_norm] at this
    have h2 : ‖wy‖ ≤ ‖(y : Euclid n)‖ + ‖wy - (y : Euclid n)‖ := by
      have := norm_add_le (y : Euclid n) (wy - (y : Euclid n))
      simpa using this
    linarith
  -- 中间项
  have hmid : dist (f wz) (f wy) < ε / 3 := by
    refine hδ₀' wz ⟨hwzU, by rw [Metric.mem_ball, dist_zero_right]; exact hwzR⟩
      wy ⟨hwyU, by rw [Metric.mem_ball, dist_zero_right]; exact hwyR⟩ ?_
    have h1 : dist wz (z : Euclid n) < δ₀ / 4 := lt_of_lt_of_le hwzz hη_le_δ
    have h2 : dist (y : Euclid n) wy < δ₀ / 4 := by
      rw [dist_comm]; exact lt_of_lt_of_le hwyy hη_le_δ
    have h3 : dist wz wy ≤ dist wz (z : Euclid n) + dist (z : Euclid n) wy :=
      dist_triangle _ _ _
    have h4 : dist (z : Euclid n) wy ≤ dist (z : Euclid n) (y : Euclid n) + dist (y : Euclid n) wy :=
      dist_triangle _ _ _
    linarith
  calc dist (boundaryExtension hf z) (boundaryExtension hf y)
      ≤ dist (boundaryExtension hf z) (f wz) + dist (f wz) (f wy)
          + dist (f wy) (boundaryExtension hf y) := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have h1 : dist (boundaryExtension hf z) (f wz) < ε / 3 := by
          rw [dist_comm]; exact lt_of_lt_of_le hwzf hη_le_ε
        have h3 : dist (f wy) (boundaryExtension hf y) < ε / 3 := lt_of_lt_of_le hwyf hη_le_ε
        linarith
    _ = ε := by ring

/-- **连续延拓的唯一性**：两条在 `\overline U` 上连续、且在 `U` 上与 `f` 一致的函数相等。 -/
theorem continuous_extension_unique {U : Set (Euclid n)}
    {F G : closure U → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x (hx : x ∈ U), F ⟨x, subset_closure hx⟩ = G ⟨x, subset_closure hx⟩) : F = G := by
  -- `{y | F y = G y}` 闭，且包含 `U` 在 `closure U` 中的像；后者稠密
  have hclosed : IsClosed {y : closure U | F y = G y} := isClosed_eq hF hG
  have hdense : closure {y : closure U | (y : Euclid n) ∈ U} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hzU, hzy⟩ := Metric.mem_closure_iff.1 y.2 ε hε
    exact ⟨⟨z, subset_closure hzU⟩, hzU, by simpa only [Subtype.dist_eq] using hzy⟩
  have hsub : {y : closure U | (y : Euclid n) ∈ U} ⊆ {y : closure U | F y = G y} := by
    intro y hy
    exact h y hy
  have huniv : {y : closure U | F y = G y} = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    have hy : y ∈ closure {y : closure U | (y : Euclid n) ∈ U} := by rw [hdense]; trivial
    exact hclosed.closure_subset_iff.mpr hsub hy
  funext y
  have hy : y ∈ {y : closure U | F y = G y} := by rw [huniv]; trivial
  exact hy

/-- **环境 1 末句**：`u ∈ C^k(\overline U)` 时，`D^α u`（`|α| ≤ k`）可**唯一地连续延拓**到
`\overline U`（LaTeX: `section-01.tex:21`「那么 `D^α u` 对每一个满足 `|α| ≤ k` 的多重指标 `α`，
可以唯一地连续延拓到 `\overline U`（证明见注）」）。

「证明见注」对应环境 2 的 `remark`：一致连续 ⟹ 边界值良定义。这里把环境 2 的结论组装成
「存在唯一的连续延拓」。 -/
theorem MemCkClosure.existsUnique_continuousOn_extension {k : ℕ} {U : Set (Euclid n)}
    {u : Euclid n → ℝ} (h : MemCkClosure k U u) {α : MultiIndex n} (hα : α.length ≤ k) :
    ∃! F : closure U → ℝ, Continuous F ∧
      ∀ x (hx : x ∈ U), F ⟨x, subset_closure hx⟩ = iterDeriv u α x := by
  have huc : UniformContinuousOnBdd U (iterDeriv u α) := h.2 α hα
  refine ⟨boundaryExtension huc, ⟨continuous_boundaryExtension huc, ?_⟩, ?_⟩
  · intro x hx
    exact boundaryExtension_agree huc hx
  · intro G hG
    refine continuous_extension_unique hG.1 (continuous_boundaryExtension huc) ?_
    intro x hx
    rw [boundaryExtension_agree huc hx]
    exact hG.2 x hx
/-! ## 环境 3：`definition`（LaTeX 行 66–73，`\label{align:ch05-holder}`）

> 设 `U ⊂ ℝⁿ` 为开集，函数 `u : U → ℝ`，若存在 `0 < γ ≤ 1`，`C ∈ ℝ`，使得
> `|u(x) - u(y)| ≤ C|x-y|^γ`（`x,y ∈ U`）成立，则称 `u` 为**以 `γ` 为指数的 Hölder 连续函数**。

Lean 用已有的 `HolderOn U γ u`（`Holder/Holder.lean:67`）：
`∃ C, 0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ C * ‖x - y‖ ^ γ`。

⚠ 与笔记不一致（陈述层，见「偏离清单」第 1 条）：笔记写 `C ∈ ℝ`，Lean 写 `0 ≤ C`。
两者等价：若 `C < 0`，由 `‖x-y‖^γ ≥ 0` 知 `x ≠ y` 时 `|u x - u y| ≤ C‖x-y‖^γ ≤ 0`，
故 `u` 在 `U` 上为常数，此时取 `C = 0` 亦成立。 -/

/-- `HolderOn U γ u` 的定义展开（LaTeX: `align:ch05-holder`，`section-01.tex:68-71`）。 -/
theorem holderOn_iff (U : Set (Euclid n)) (γ : ℝ) (u : Euclid n → ℝ) :
    HolderOn U γ u ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ C * ‖x - y‖ ^ γ :=
  Iff.rfl

/-! ## 环境 4：`remark`（LaTeX 行 74–76）

原文：这个定义可以追溯到对函数光滑性的精细分级需求；Lipschitz 连续（`γ = 1`）通过导数有界性
限制振荡速度，是很强的条件；而 PDO 中很多函数（如 `u(x) = √x` 在 `0` 附近）导数无界但函数本身
连续得很好。为了定量刻画介于「连续」与「Lipschitz 连续」之间的分数阶光滑性，引入 Hölder 连续。

**无数学内容**（不含定义、断言或需要证明的命题），故无 Lean 声明。 -/

/-! ## 环境 5：`remark`（LaTeX 行 78–100）：连续模

笔记定义连续模 `ω_u(δ) := sup{|u(x) - u(y)| : x,y ∈ U, |x-y| ≤ δ}`，并断言三件事：
1. `ω_u(δ)` 关于 `δ` 单调不减；
2. `δ → 0⁺` 时 `ω_u(δ) → 0` 当且仅当 `u` 一致连续；
3. 若 `|u(x)-u(y)| ≤ C|x-y|^γ`，则 `ω_u(δ) ≤ Cδ^γ`。 -/

/-- **连续模** `ω_u(δ) := sup_{x,y ∈ U, ‖x-y‖ ≤ δ} |u(x) - u(y)|`（LaTeX: `section-01.tex:81`）。

取 `ℝ≥0∞` 值：`U` 为空或 `δ < 0` 时上确界为 `0`，无需附加非空假设。 -/
noncomputable def continuityModulus (U : Set (Euclid n)) (u : Euclid n → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {r : ℝ | ∃ x ∈ U, ∃ y ∈ U, ‖x - y‖ ≤ δ ∧ r = |u x - u y|})

/-- `ω_u` 定义里的单项不超过上确界（LaTeX: `section-01.tex:81`）。 -/
theorem le_continuityModulus {U : Set (Euclid n)} {u : Euclid n → ℝ} {δ : ℝ} {x y : Euclid n}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : ‖x - y‖ ≤ δ) :
    ENNReal.ofReal |u x - u y| ≤ continuityModulus U u δ :=
  le_sSup ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩

/-- **1. `ω_u` 单调不减**（LaTeX: `section-01.tex:83`「显然，`ω_u(δ)` 关于 `δ` 单调不减」）。 -/
theorem continuityModulus_mono {U : Set (Euclid n)} {u : Euclid n → ℝ} {δ₁ δ₂ : ℝ}
    (h : δ₁ ≤ δ₂) : continuityModulus U u δ₁ ≤ continuityModulus U u δ₂ := by
  refine sSup_le_sSup ?_
  rintro r ⟨a, ⟨x, hx, y, hy, hxy, ha⟩, hr⟩
  exact ⟨a, ⟨x, hx, y, hy, le_trans hxy h, ha⟩, hr⟩

/-- **2a. `u` 一致连续 ⟹ `ω_u(δ) → 0`**（LaTeX: `section-01.tex:83`「当 `δ → 0⁺` 时，
`ω_u(δ) → 0` 当且仅当函数 `u` 是一致连续的」，此为其 `⟸` 方向）。 -/
theorem tendsto_continuityModulus_zero_of_uniformContinuousOn {U : Set (Euclid n)}
    {u : Euclid n → ℝ} (huc : UniformContinuousOn u U) :
    Tendsto (continuityModulus U u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact absurd hb (not_lt.mpr (by simp))
  · intro b hb
    rcases eq_or_ne b ⊤ with rfl | hbne
    · -- `b = ⊤`：只需 `ω_u(δ)` 最终有限。`u` 一致连续 ⟹ 小尺度下的波动 ≤ 1。
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ₀, hδ₀, hδ₀'⟩ := huc 1 one_pos
      refine eventually_nhdsWithin_iff.mpr ?_
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ₀ / 2, by linarith, fun δ hδ hδpos => ?_⟩
      have hle : continuityModulus U u δ ≤ ENNReal.ofReal 1 := by
        refine sSup_le ?_
        rintro r ⟨a, ⟨x, hx, y, hy, hxy, ha⟩, rfl⟩
        rw [ha]
        have h2 : δ < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδpos] at hδ
          linarith
        have hdist : dist x y < δ₀ := by
          rw [dist_eq_norm]; linarith
        have hlt : dist (u x) (u y) < 1 := hδ₀' x hx y hy hdist
        rw [Real.dist_eq] at hlt
        exact ENNReal.ofReal_le_ofReal hlt.le
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    · -- `b ≠ ⊤`：用 `b/2` 作一致连续性的 `ε`
      have hb0 : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hbne
      have hbeq : ENNReal.ofReal b.toReal = b := ENNReal.ofReal_toReal hbne
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ₀, hδ₀, hδ₀'⟩ := huc (b.toReal / 2) (by linarith)
      refine eventually_nhdsWithin_iff.mpr ?_
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ₀ / 2, by linarith, fun δ hδ hδpos => ?_⟩
      have hle : continuityModulus U u δ ≤ ENNReal.ofReal (b.toReal / 2) := by
        refine sSup_le ?_
        rintro r ⟨a, ⟨x, hx, y, hy, hxy, ha⟩, rfl⟩
        rw [ha]
        have h2 : δ < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδpos] at hδ
          linarith
        have hdist : dist x y < δ₀ := by
          rw [dist_eq_norm]; linarith
        have hlt : dist (u x) (u y) < b.toReal / 2 := hδ₀' x hx y hy hdist
        rw [Real.dist_eq] at hlt
        exact ENNReal.ofReal_le_ofReal hlt.le
      rw [← hbeq]
      exact lt_of_le_of_lt hle (ENNReal.ofReal_lt_ofReal_iff hb0 |>.mpr (by linarith))

/-- **2b. `ω_u(δ) → 0` ⟹ `u` 一致连续**（LaTeX: `section-01.tex:83` 的 `⟹` 方向）。 -/
theorem uniformContinuousOn_of_tendsto_continuityModulus {U : Set (Euclid n)}
    {u : Euclid n → ℝ}
    (h : Tendsto (continuityModulus U u) (𝓝[>] (0 : ℝ)) (𝓝 0)) : UniformContinuousOn u U := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), continuityModulus U u δ < ENNReal.ofReal ε :=
    h.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr hε))
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.eventually_nhds_iff.mp hev
  have hpos : (0 : ℝ) < min (δ₀ / 2) 1 := lt_min (by linarith) one_pos
  refine ⟨min (δ₀ / 2) 1, hpos, fun x hx y hy hxy => ?_⟩
  have hω : continuityModulus U u (min (δ₀ / 2) 1) < ENNReal.ofReal ε := by
    refine hδ₀' ?_ (Set.mem_Ioi.mpr hpos)
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    have hle := min_le_left (δ₀ / 2) (1 : ℝ)
    linarith
  have hdist : ‖x - y‖ ≤ min (δ₀ / 2) 1 := le_of_lt (by rwa [dist_eq_norm] at hxy)
  have hle : ENNReal.ofReal |u x - u y| ≤ continuityModulus U u (min (δ₀ / 2) 1) :=
    le_continuityModulus hx hy hdist
  have hlt : ENNReal.ofReal |u x - u y| < ENNReal.ofReal ε := lt_of_le_of_lt hle hω
  have : |u x - u y| < ε := (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt
  rwa [Real.dist_eq]

/-- **2. 连续模收敛的等价刻画**（LaTeX: `section-01.tex:83`「当 `δ → 0⁺` 时，`ω_u(δ) → 0`
当且仅当函数 `u` 是一致连续的」）。 -/
theorem continuityModulus_tendsto_zero_iff {U : Set (Euclid n)} {u : Euclid n → ℝ} :
    Tendsto (continuityModulus U u) (𝓝[>] (0 : ℝ)) (𝓝 0) ↔ UniformContinuousOn u U :=
  ⟨uniformContinuousOn_of_tendsto_continuityModulus,
    tendsto_continuityModulus_zero_of_uniformContinuousOn⟩

/-- **3. `ω_u(δ) ≤ Cδ^γ`**（LaTeX: `section-01.tex:85-88`
「因为对于任意 `|x-y| ≤ δ`，都有 `|u(x)-u(y)| ≤ Cδ^γ`。所以，取上确界立刻得到 `ω_u(δ) ≤ Cδ^γ`」）。 -/
theorem continuityModulus_le_of_holderOn {U : Set (Euclid n)} {γ C : ℝ} (hC : 0 ≤ C)
    (hγ : 0 ≤ γ) {u : Euclid n → ℝ}
    (hb : ∀ x ∈ U, ∀ y ∈ U, |u x - u y| ≤ C * ‖x - y‖ ^ γ) {δ : ℝ} (hδ : 0 ≤ δ) :
    continuityModulus U u δ ≤ ENNReal.ofReal (C * δ ^ γ) := by
  refine sSup_le ?_
  rintro r ⟨a, ⟨x, hx, y, hy, hxy, ha⟩, rfl⟩
  rw [ha]
  refine ENNReal.ofReal_le_ofReal ?_
  calc |u x - u y| ≤ C * ‖x - y‖ ^ γ := hb x hx y hy
    _ ≤ C * δ ^ γ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxy hγ) hC

/-! ## 环境 6：`remark`（LaTeX 行 101–107）：为何要求 `0 < γ ≤ 1`

**(i) 为何要求 `γ ≤ 1`。** 如果 `γ > 1`，在凸集 `U` 上，由中值定理或积分估计可推出 `u` 的导数
处处为零，从而 `u` 必为常数函数。

**(ii) 为何要求 `γ > 0`。** 如果 `γ ≤ 0`，则 `|x-y| → 0` 时右端不趋于零（`γ<0` 时趋于无穷，
`γ=0` 时为常数界），不等式对局部连续性没有任何限制。**（说明性，无数学声明。）** -/

/-- **`γ > 1` 时导数处处为零**（LaTeX: `section-01.tex:104`「由中值定理或积分估计，可以推出 `u`
的导数处处为零」）。

证明即笔记的「积分估计」：`|u(x+h) - u(x)| / ‖h‖ ≤ C‖h‖^{γ-1} → 0`（`γ-1 > 0`），
故 `fderiv u x = 0`。 -/
theorem holderOn_hasFDerivAt_zero_of_one_lt {U : Set (Euclid n)} (hU : IsOpen U) {γ : ℝ}
    (hγ : 1 < γ) {u : Euclid n → ℝ} (h : HolderOn U γ u) {x : Euclid n} (hx : x ∈ U) :
    HasFDerivAt u (0 : Euclid n →L[ℝ] ℝ) x := by
  obtain ⟨C, hC, hb⟩ := h
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  -- 第一步：`‖u(x+h) - u x‖ ≤ C‖h‖^γ`（`h` 小时 `x+h ∈ U`）
  have hbig : (fun h : Euclid n => u (x + h) - u x) =O[𝓝 (0 : Euclid n)]
      (fun h : Euclid n => ‖h‖ ^ γ) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
    refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun h hh => ?_⟩
    have hxh : x + h ∈ U := by
      refine hεU ?_
      rw [Metric.mem_ball, dist_eq_norm]
      simpa using hh
    have h1 := hb (x + h) hxh x hx
    rw [add_sub_cancel_left] at h1
    calc ‖u (x + h) - u x‖ = |u (x + h) - u x| := Real.norm_eq_abs _
      _ ≤ C * ‖h‖ ^ γ := h1
      _ = C * ‖‖h‖ ^ γ‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) γ)]
  -- 第二步：`‖h‖^γ = o(‖h‖)`（`γ > 1`）
  have hlit : (fun h : Euclid n => ‖h‖ ^ γ) =o[𝓝 (0 : Euclid n)] (fun h : Euclid n => h) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    -- `‖h‖^(γ-1) → 0`，故最终 `‖h‖^(γ-1) ≤ c`
    have hcont : ContinuousAt (fun t : ℝ => t ^ (γ - 1)) 0 :=
      Real.continuousAt_rpow_const 0 (γ - 1) (Or.inr (by linarith))
    have hgo : Tendsto (fun h : Euclid n => ‖h‖ ^ (γ - 1)) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : Euclid n => ‖h‖) (𝓝 (0 : Euclid n)) (𝓝 0) :=
        tendsto_norm_zero
      have h2 := hcont.tendsto.comp h1
      simpa [Function.comp_def, Real.zero_rpow (by linarith : γ - 1 ≠ 0)] using h2
    have hev : ∀ᶠ h : Euclid n in 𝓝 0, ‖h‖ ^ (γ - 1) ≤ c :=
      (tendsto_order.1 hgo).2 c hc |>.mono fun h hh => le_of_lt hh
    filter_upwards [hev] with h hh
    -- 分 `‖h‖ = 0` 与 `‖h‖ > 0`
    rcases eq_or_lt_of_le (norm_nonneg h) with h0 | h0
    · rw [← h0, Real.zero_rpow (by linarith : γ ≠ 0)]
      simp
    · have hsplit : ‖h‖ ^ γ = ‖h‖ * ‖h‖ ^ (γ - 1) := by
        rw [show γ = (γ - 1) + 1 by ring, Real.rpow_add_one h0.ne']
        ring_nf
      have hnn : 0 ≤ ‖h‖ * ‖h‖ ^ (γ - 1) :=
        mul_nonneg (norm_nonneg h) (Real.rpow_nonneg (norm_nonneg h) (γ - 1))
      rw [hsplit, Real.norm_eq_abs, abs_of_nonneg hnn]
      calc ‖h‖ * ‖h‖ ^ (γ - 1) ≤ ‖h‖ * c := mul_le_mul_of_nonneg_left hh (norm_nonneg h)
        _ = c * ‖h‖ := by ring
  simpa only [zero_apply, sub_zero] using hbig.trans_isLittleO hlit

/-- **`γ > 1` 时 `u` 在凸开集上为常数**（LaTeX: `section-01.tex:104`「从而 `u` 必为常数函数。
这样一来，空间将退化为只包含常数函数」）。 -/
theorem holderOn_exponent_gt_one_eq_const {U : Set (Euclid n)} (hU : IsOpen U) (hUc : Convex ℝ U)
    {γ : ℝ} (hγ : 1 < γ) {u : Euclid n → ℝ} (h : HolderOn U γ u) :
    ∃ c : ℝ, ∀ x ∈ U, u x = c := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    have hderiv : ∀ y ∈ U, HasFDerivAt u (0 : Euclid n →L[ℝ] ℝ) y :=
      fun y hy => holderOn_hasFDerivAt_zero_of_one_lt hU hγ h hy
    refine ⟨u x₀, fun x hx => ?_⟩
    have hdiff : DifferentiableOn ℝ u U :=
      fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt
    have hf' : ∀ y ∈ U, fderivWithin ℝ u U y = 0 := by
      intro y hy
      rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hy) (hderiv y hy).differentiableAt,
        (hderiv y hy).fderiv]
    exact hUc.is_const_of_fderivWithin_eq_zero hdiff hf' hx hx₀
/-! ## 环境 7：`examples`（LaTeX 行 109–129，`\label{examples:例在gamma上的例子}`）

> 考虑定义在 `U = (-1,1)` 上的一元函数 `u(x) = |x|^γ`，`0 < γ < 1`。考察它在原点附近的行为。
> 首先检验 Hölder 连续性 …… 因此 `u ∈ C^{0,γ}(\overline U)`。其次看可微性：`x>0` 时
> `u'(x) = γx^{γ-1} \to +∞`（`x \to 0^+`），故在原点不可微，于是 `u ∉ C^1(\overline U)`。

笔记用的关键不等式（`\label{eq:ch05-幂函数Holder估计}`，`section-01.tex` 第 117–119 行）：
`|u(x)-u(y)| = ||x|^γ - |y|^γ| ≤ ||x|-|y||^γ ≤ |x-y|^γ`，
其来源是 `t^γ` 的上凸性给出的 `(a+b)^γ ≤ a^γ + b^γ`（`a ≥ b ≥ 0` 时 `a^γ - b^γ ≤ (a-b)^γ`）。 -/

/-- `(-1,1) ⊂ ℝ¹`（LaTeX: `section-01.tex:110` 的 `U = (-1,1)`）。 -/
def negOneOneU : Set (Euclid 1) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 1}

/-- `negOneOneU` 的成员判定。 -/
theorem mem_negOneOneU {x : Euclid 1} : x ∈ negOneOneU ↔ -1 < x 0 ∧ x 0 < 1 := Iff.rfl

/-- `negOneOneU` 是开集（`U ⊂ ℝⁿ` 为开集的要求）。 -/
theorem negOneOneU_eq_ball : negOneOneU = Metric.ball (0 : Euclid 1) 1 := by
  ext x
  rw [mem_negOneOneU, Metric.mem_ball, dist_zero_right, euclid_one_norm_eq_abs, abs_lt]

theorem isOpen_negOneOneU : IsOpen negOneOneU := by
  rw [negOneOneU_eq_ball]; exact Metric.isOpen_ball

/-- `negOneOneU` 是凸集（环境 12 与 `γ > 1` 的讨论要用）。 -/
theorem convex_negOneOneU : Convex ℝ negOneOneU := by
  rw [negOneOneU_eq_ball]; exact convex_ball _ _

/-- **`(a+b)^γ ≤ a^γ + b^γ`**（`0 < γ ≤ 1`，`a,b ≥ 0`）：笔记第 116 行
「注意到 `f(x)=t^γ` 是上凸函数，故对 `∀ a ≥ b ≥ 0`，有 `(a+b)^γ ≤ a^γ + b^γ`」。

证明：设 `u = a/(a+b)`、`v = b/(a+b)`，则 `u,v ∈ [0,1]`、`u+v = 1`；由 `0<γ≤1` 知
`t ≤ t^γ`（`t ∈ [0,1]`），故 `1 = u+v ≤ u^γ+v^γ`，两边乘 `(a+b)^γ` 即得。 -/
theorem rpow_add_le_add_rpow {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ γ ≤ a ^ γ + b ^ γ := by
  have hsum : 0 ≤ a + b := add_nonneg ha hb
  rcases eq_or_lt_of_le hsum with h | h
  · have ha0 : a = 0 := le_antisymm (by linarith) ha
    have hb0 : b = 0 := le_antisymm (by linarith) hb
    simp [ha0, hb0, Real.zero_rpow hγ0.ne']
  -- `t ∈ [0,1] ⟹ t ≤ t^γ`
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ t ^ γ := by
    intro t ht0 ht1
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · rw [← h0, Real.zero_rpow hγ0.ne']
    · have hle := Real.rpow_le_rpow_of_exponent_ge (y := 1) (z := γ) h0 ht1 hγ1
      rwa [Real.rpow_one] at hle
  have hu : a / (a + b) ≤ 1 := (div_le_one h).mpr (by linarith)
  have hv : b / (a + b) ≤ 1 := (div_le_one h).mpr (by linarith)
  have hu0 : 0 ≤ a / (a + b) := by positivity
  have hv0 : 0 ≤ b / (a + b) := by positivity
  have hkey := add_le_add (key _ hu0 hu) (key _ hv0 hv)
  have hsum1 : a / (a + b) + b / (a + b) = 1 := by
    rw [← add_div, div_self h.ne']
  have hone : (1 : ℝ) ≤ (a / (a + b)) ^ γ + (b / (a + b)) ^ γ := by
    rw [← hsum1]; exact hkey
  have hmul : (a + b) ^ γ * 1 ≤
      (a + b) ^ γ * ((a / (a + b)) ^ γ + (b / (a + b)) ^ γ) :=
    mul_le_mul_of_nonneg_left hone (Real.rpow_nonneg h.le γ)
  rw [mul_one] at hmul
  have e1 : (a + b) ^ γ * (a / (a + b)) ^ γ = a ^ γ := by
    rw [← Real.mul_rpow h.le hu0]
    congr 1
    field_simp
  have e2 : (a + b) ^ γ * (b / (a + b)) ^ γ = b ^ γ := by
    rw [← Real.mul_rpow h.le hv0]
    congr 1
    field_simp
  calc (a + b) ^ γ ≤ (a + b) ^ γ * ((a / (a + b)) ^ γ + (b / (a + b)) ^ γ) := hmul
    _ = (a + b) ^ γ * (a / (a + b)) ^ γ + (a + b) ^ γ * (b / (a + b)) ^ γ := by ring
    _ = a ^ γ + b ^ γ := by rw [e1, e2]

/-- **`a^γ - b^γ ≤ (a-b)^γ`**（`0 < γ ≤ 1`，`a ≥ b ≥ 0`）：笔记第 116 行。 -/
theorem rpow_sub_le_rpow_sub {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {a b : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) : a ^ γ - b ^ γ ≤ (a - b) ^ γ := by
  have h := rpow_add_le_add_rpow hγ0 hγ1 (by linarith : (0 : ℝ) ≤ a - b) hb
  rw [sub_add_cancel] at h
  linarith

/-! `||x|^γ - |y|^γ| ≤ |x-y|^γ`（`0 < γ ≤ 1`）：笔记
`\label{eq:ch05-幂函数Holder估计}`（`section-01.tex` 第 117–119 行）。
该不等式已在本工程 `WeakDeriv/Ch05Gamma.lean:58` 以同名 `abs_rpow_sub_abs_rpow_le` 证明，
证明路线与本笔记一致（由 `rpow_sub_le_rpow_sub` 得到），故此处直接引用。 -/

/-- 原点处的差商恒为 `1`：`|u(x)-u(0)|/|x-0|^γ = 1`（LaTeX: `section-01.tex:114`）。 -/
theorem abs_rpow_quotient_zero {γ : ℝ} (hγ0 : 0 < γ) {t : ℝ} (ht : t ≠ 0) :
    |(|t| ^ γ - |(0 : ℝ)| ^ γ)| / |t - 0| ^ γ = 1 := by
  have hpos : 0 < (|t| ^ γ) := Real.rpow_pos_of_pos (abs_pos.mpr ht) γ
  rw [abs_zero, Real.zero_rpow hγ0.ne', sub_zero, sub_zero,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) γ), div_self hpos.ne']

/-- **`u(x) = |x|^γ` 在 `U = (-1,1)` 上满足 Hölder 条件**（LaTeX: `section-01.tex:117-120`
「因此，该函数在整个 `U` 上满足 Hölder 连续条件，属于 `C^{0,γ}(\overline U)`」）。 -/
theorem abs_rpow_holderOn {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    HolderOn negOneOneU γ (fun x : Euclid 1 => |x 0| ^ γ) := by
  refine ⟨1, zero_le_one, fun x _ y _ => ?_⟩
  have h := abs_rpow_sub_abs_rpow_le hγ0 hγ1 (x 0) (y 0)
  rw [euclid_one_norm_eq_abs]
  have hsub : (x - y : Euclid 1) 0 = x 0 - y 0 := rfl
  rw [hsub]
  calc |(fun x : Euclid 1 => |x 0| ^ γ) x - (fun x : Euclid 1 => |x 0| ^ γ) y|
      ≤ |x 0 - y 0| ^ γ := h
    _ = 1 * |x 0 - y 0| ^ γ := by ring

/-- **`u(x) = |x|^γ` 在原点不可微**（LaTeX: `section-01.tex:122-126`
「这意味着该函数在 `x=0` 处的导数趋于无穷大，因此它在原点不可微」）。

`t > 0` 时差商 `t⁻¹(|t|^γ - |0|^γ) = t^{γ-1} → +∞`（`γ-1<0`），与可微性要求的有限极限矛盾。 -/
theorem abs_rpow_not_differentiableAt_zero {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ¬ DifferentiableAt ℝ (fun t : ℝ => |t| ^ γ) 0 := by
  intro hdiff
  set c : ℝ := fderiv ℝ (fun t : ℝ => |t| ^ γ) 0 1 with hc
  have hderiv : HasDerivAt (fun t : ℝ => |t| ^ γ) c 0 := by
    have h := hdiff.hasFDerivAt.hasDerivAt
    simpa [hc] using h
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • (|0 + t| ^ γ - |(0 : ℝ)| ^ γ))
      (𝓝[>] (0 : ℝ)) (𝓝 c) := hderiv.tendsto_slope_zero_right
  have hEq : (fun t : ℝ => t⁻¹ • (|0 + t| ^ γ - |(0 : ℝ)| ^ γ)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t => t ^ (γ - 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    rw [zero_add, abs_zero, Real.zero_rpow hγ0.ne', sub_zero, abs_of_pos ht0, smul_eq_mul]
    have hexp : t ^ (γ - 1) = t⁻¹ * t ^ γ := by
      rw [Real.rpow_sub ht0 γ 1, Real.rpow_one, div_eq_inv_mul]
    rw [hexp]
  have hslope' : Tendsto (fun t : ℝ => t ^ (γ - 1)) (𝓝[>] (0 : ℝ)) (𝓝 c) :=
    hslope.congr' hEq
  have htop : Tendsto (fun t : ℝ => t ^ (γ - 1)) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  exact (not_tendsto_nhds_of_tendsto_atTop htop c) hslope'

/-! ## 环境 8：`remark`（LaTeX 行 130–135）

原文与**环境 6**（行 101–107）内容重复：「至于为什么要求 `0<γ≤1`，原因如下：(i) 为什么 `γ ≤ 1`
…… (ii) 为什么 `γ > 0` ……」。

两者是同一段论述的两个版本（环境 6 更简，环境 8 多了 `γ = 2` 的例子）。**无新的数学内容**，
故不重复给出 Lean 声明；`γ > 1 ⟹ u 为常数` 已在环境 6 的
`holderOn_exponent_gt_one_eq_const` 中形式化，(ii) 为说明性论述。 -/
/-! ## 环境 9：`examples`（LaTeX 行 137–178）：`u(x) = |x|^γ sin(1/x)`

> 考虑 `U = (-1,1)` 上的函数 `u(x) = |x|^γ sin(1/x)`（`x ≠ 0`），补充定义 `u(0) = 0`，`0 < γ < 1`。
> 原文证三件事：**(a)** 在 `0` 连续（行 140–144）；**(b)** 在 `0` 不可微（行 146–150）；
> **(c)** `u ∈ C^{0,γ/2}(\overline U)`（行 152–177）。

(a)(b) 已在本工程 `Holder/Ch05HolderExamples.lean` 按同一路线证明（`gammaSin_continuousAt_zero`
用夹逼；`gammaSin_not_differentiableAt` 用差商沿 `t_k = 1/(π/2+2πk)` 发散），此处不再重复。

(c) **分了四种情形**，Lean 也分四支：
* 情形一（行 153–156）：`h := |x-y| ≥ 1`；
* 情形二（行 157–160）：`0 < h < 1` 且 `|x| ≤ 2h` 或 `|y| ≤ 2h`；
* 情形三（行 161–168）：`2h < |x| < |y|` 且 `x ≤ √h`；
* 情形四（行 169–176）：`2h < |x| < |y|` 且 `x > √h`（拆项 + `|\sin a - \sin b| ≤ |a-b|`
  + `x^{γ-2} < h^{(γ-2)/2}`）。 -/

/-- `u(x) = |x|^γ sin(1/x)`（`Euclid 1` 版，`u(0) = 0`）。LaTeX: `section-01.tex:138`。

Lean 的 `1/0 = 0`、`Real.sin 0 = 0`，故 `x = 0` 处该表达式自动取 `0`，与原文的补充定义一致。 -/
noncomputable def gammaSinE (γ : ℝ) (x : Euclid 1) : ℝ := |x 0| ^ γ * Real.sin (1 / x 0)

/-- `(√h)^γ = h^{γ/2}`（`h ≥ 0`）。 -/
theorem sqrt_rpow_eq_rpow_half {h γ : ℝ} (hh : 0 ≤ h) :
    (Real.sqrt h) ^ γ = h ^ (γ / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh]
  ring_nf

/-- `0 < h ≤ 1`、`γ > 0` 时 `h^γ ≤ h^{γ/2}`（情形二、三、四反复用到）。 -/
theorem rpow_le_rpow_half {h γ : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hγ : 0 < γ) :
    h ^ γ ≤ h ^ (γ / 2) :=
  Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by linarith)

/-- **环境 9 (c) 的主估计**（LaTeX: `section-01.tex:152-177`），带假设 `|x| ≤ |y|`
（原文「不妨设 `|x| < |y|`」），四个情形按原文顺序逐一处理。 -/
theorem gammaSinE_key {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {x y : Euclid 1}
    (hx : x ∈ negOneOneU) (hy : y ∈ negOneOneU) (hxy : |x 0| ≤ |y 0|) :
    |gammaSinE γ x - gammaSinE γ y| ≤ (2 ^ γ + 3 ^ γ) * ‖x - y‖ ^ (γ / 2) := by
  have hxa : -1 < x 0 ∧ x 0 < 1 := mem_negOneOneU.mp hx
  have hyb : -1 < y 0 ∧ y 0 < 1 := mem_negOneOneU.mp hy
  have ha0 : 0 ≤ |x 0| := abs_nonneg _
  have hb0 : 0 ≤ |y 0| := abs_nonneg _
  have ha1 : |x 0| < 1 := abs_lt.mpr ⟨hxa.1, hxa.2⟩
  have hb1 : |y 0| < 1 := abs_lt.mpr ⟨hyb.1, hyb.2⟩
  have hh0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hnorm : ‖x - y‖ = |x 0 - y 0| := euclid_one_norm_eq_abs _
  have hγ2 : 0 < γ / 2 := by linarith
  -- 基本估计 `|u x - u y| ≤ a^γ + b^γ`（三角不等式 + `|sin| ≤ 1`）
  have hbasic : |gammaSinE γ x - gammaSinE γ y| ≤ |x 0| ^ γ + |y 0| ^ γ := by
    have h : |gammaSinE γ x - gammaSinE γ y|
        = |(|x 0| ^ γ * Real.sin (1 / x 0)) - (|y 0| ^ γ * Real.sin (1 / y 0))| := rfl
    rw [h]
    calc |(|x 0| ^ γ * Real.sin (1 / x 0)) - (|y 0| ^ γ * Real.sin (1 / y 0))|
        ≤ |(|x 0| ^ γ * Real.sin (1 / x 0))| + |(|y 0| ^ γ * Real.sin (1 / y 0))| :=
          abs_sub _ _
      _ = |x 0| ^ γ * |Real.sin (1 / x 0)| + |y 0| ^ γ * |Real.sin (1 / y 0)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ha0 γ),
            abs_of_nonneg (Real.rpow_nonneg hb0 γ)]
      _ ≤ |x 0| ^ γ * 1 + |y 0| ^ γ * 1 := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.rpow_nonneg ha0 γ)
          · exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.rpow_nonneg hb0 γ)
      _ = |x 0| ^ γ + |y 0| ^ γ := by ring
  have hba : |y 0| - |x 0| ≤ ‖x - y‖ := by
    rw [hnorm, abs_sub_comm (x 0) (y 0)]
    have := abs_abs_sub_abs_le_abs_sub (y 0) (x 0)
    rwa [abs_of_nonneg (sub_nonneg.mpr hxy)] at this
  have hC2 : (2 : ℝ) ≤ 2 ^ γ + 3 ^ γ := by
    have h1 : (1 : ℝ) ≤ 2 ^ γ := Real.one_le_rpow (by norm_num) hγ0.le
    have h2 : (1 : ℝ) ≤ 3 ^ γ := Real.one_le_rpow (by norm_num) hγ0.le
    linarith
  rcases eq_or_lt_of_le hh0 with hzero | hpos
  · -- `h = 0` 即 `x = y`，两边为 `0`
    have hxyeq : x = y := by
      have h : ‖x - y‖ = 0 := hzero.symm
      exact sub_eq_zero.mp (norm_eq_zero.mp h)
    subst hxyeq
    simp [Real.zero_rpow (ne_of_gt hγ2)]
  by_cases hcase1 : 1 ≤ ‖x - y‖
  · -- ── 情形一（行 153–156）：`h ≥ 1`，`|u x - u y| ≤ 2 ≤ 2h^{γ/2}`
    calc |gammaSinE γ x - gammaSinE γ y| ≤ |x 0| ^ γ + |y 0| ^ γ := hbasic
      _ ≤ 1 + 1 := by
          refine add_le_add ?_ ?_
          · exact Real.rpow_le_one ha0 ha1.le hγ0.le
          · exact Real.rpow_le_one hb0 hb1.le hγ0.le
      _ = 2 * 1 := by ring
      _ ≤ 2 * ‖x - y‖ ^ (γ / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Real.one_le_rpow hcase1 hγ2.le
      _ ≤ (2 ^ γ + 3 ^ γ) * ‖x - y‖ ^ (γ / 2) :=
          mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hh0 _)
  have hhalf : ‖x - y‖ ^ γ ≤ ‖x - y‖ ^ (γ / 2) :=
    rpow_le_rpow_half hpos (le_of_lt (not_le.mp hcase1)) hγ0
  by_cases hcase2 : |x 0| ≤ 2 * ‖x - y‖
  · -- ── 情形二（行 157–160）：`|x| ≤ 2h`；由 `|x| ≤ |y|` 这也覆盖 `|y| ≤ 2h`
    have hb3h : |y 0| ≤ 3 * ‖x - y‖ := by linarith
    have hpowa : |x 0| ^ γ ≤ 2 ^ γ * ‖x - y‖ ^ γ := by
      have h1 : |x 0| ^ γ ≤ (2 * ‖x - y‖) ^ γ :=
        Real.rpow_le_rpow ha0 hcase2 hγ0.le
      rwa [Real.mul_rpow (by norm_num) hh0] at h1
    have hpowb : |y 0| ^ γ ≤ 3 ^ γ * ‖x - y‖ ^ γ := by
      have h1 : |y 0| ^ γ ≤ (3 * ‖x - y‖) ^ γ := Real.rpow_le_rpow hb0 hb3h hγ0.le
      rwa [Real.mul_rpow (by norm_num) hh0] at h1
    calc |gammaSinE γ x - gammaSinE γ y| ≤ |x 0| ^ γ + |y 0| ^ γ := hbasic
      _ ≤ 2 ^ γ * ‖x - y‖ ^ γ + 3 ^ γ * ‖x - y‖ ^ γ := add_le_add hpowa hpowb
      _ = (2 ^ γ + 3 ^ γ) * ‖x - y‖ ^ γ := by ring
      _ ≤ (2 ^ γ + 3 ^ γ) * ‖x - y‖ ^ (γ / 2) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
  by_cases hcase3 : |x 0| ≤ Real.sqrt ‖x - y‖
  · -- ── 情形三（行 161–168）：`|x| ≤ √h`，故 `|y| ≤ |x| + h ≤ √h + h ≤ 2√h`
    have hle_sqrt : ‖x - y‖ ≤ Real.sqrt ‖x - y‖ := by
      rw [Real.le_sqrt hh0 hh0]
      nlinarith
    have hb2s : |y 0| ≤ 2 * Real.sqrt ‖x - y‖ := by linarith
    have hpowa : |x 0| ^ γ ≤ ‖x - y‖ ^ (γ / 2) := by
      have h1 : |x 0| ^ γ ≤ (Real.sqrt ‖x - y‖) ^ γ :=
        Real.rpow_le_rpow ha0 hcase3 hγ0.le
      rwa [sqrt_rpow_eq_rpow_half hh0] at h1
    have hpowb : |y 0| ^ γ ≤ 2 ^ γ * ‖x - y‖ ^ (γ / 2) := by
      have h1 : |y 0| ^ γ ≤ (2 * Real.sqrt ‖x - y‖) ^ γ :=
        Real.rpow_le_rpow hb0 hb2s hγ0.le
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _),
        sqrt_rpow_eq_rpow_half hh0] at h1
      linarith
    calc |gammaSinE γ x - gammaSinE γ y| ≤ |x 0| ^ γ + |y 0| ^ γ := hbasic
      _ ≤ ‖x - y‖ ^ (γ / 2) + 2 ^ γ * ‖x - y‖ ^ (γ / 2) := add_le_add hpowa hpowb
      _ = (1 + 2 ^ γ) * ‖x - y‖ ^ (γ / 2) := by ring
      _ ≤ (2 ^ γ + 3 ^ γ) * ‖x - y‖ ^ (γ / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hh0 _)
          have h3 : (1 : ℝ) ≤ 3 ^ γ := Real.one_le_rpow (by norm_num) hγ0.le
          linarith
  · -- ── 情形四（行 169–176）：`√h < |x| < |y|`，拆项
    have ha2h : 2 * ‖x - y‖ < |x 0| := lt_of_not_ge hcase2
    have hsqrt_lt : Real.sqrt ‖x - y‖ < |x 0| := lt_of_not_ge hcase3
    have hxne : x 0 ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at ha2h
      linarith
    have hyne : y 0 ≠ 0 := by
      intro h0
      have h1 : |x 0| ≤ 0 := by rw [h0, abs_zero] at hxy; exact hxy
      exact hxne (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
    have hxa0 : (0 : ℝ) < |x 0| := abs_pos.mpr hxne
    -- `|1/x - 1/y| ≤ h/|x|²`
    have hdiff : |1 / x 0 - 1 / y 0| ≤ ‖x - y‖ / |x 0| ^ 2 := by
      have h1 : 1 / x 0 - 1 / y 0 = (y 0 - x 0) / (x 0 * y 0) := by field_simp
      rw [h1, abs_div, abs_mul, hnorm, abs_sub_comm (x 0) (y 0)]
      refine div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hxa0 2) ?_
      nlinarith [mul_le_mul_of_nonneg_left hxy ha0, abs_nonneg (x 0)]
    have hdecomp : gammaSinE γ x - gammaSinE γ y
        = (|x 0| ^ γ - |y 0| ^ γ) * Real.sin (1 / y 0)
          + |x 0| ^ γ * (Real.sin (1 / x 0) - Real.sin (1 / y 0)) := by
      simp only [gammaSinE]; ring
    have hstep1 : |gammaSinE γ x - gammaSinE γ y|
        ≤ |(|x 0| ^ γ - |y 0| ^ γ)| * 1
          + |x 0| ^ γ * |Real.sin (1 / x 0) - Real.sin (1 / y 0)| := by
      rw [hdecomp]
      refine le_trans (abs_add_le _ _) ?_
      refine add_le_add ?_ ?_
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ha0 γ)]
    have hstep2 : |(|x 0| ^ γ - |y 0| ^ γ)| * 1
          + |x 0| ^ γ * |Real.sin (1 / x 0) - Real.sin (1 / y 0)|
        ≤ ‖x - y‖ ^ γ + |x 0| ^ γ * |1 / x 0 - 1 / y 0| := by
      refine add_le_add ?_ ?_
      · rw [mul_one, hnorm, abs_sub_comm (x 0) (y 0),
          abs_sub_comm (|x 0| ^ γ) (|y 0| ^ γ)]
        exact abs_rpow_sub_abs_rpow_le hγ0 hγ1.le (y 0) (x 0)
      · exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _)
          (Real.rpow_nonneg ha0 γ)
    have hA : |x 0| ^ γ / |x 0| ^ 2 = |x 0| ^ (γ - 2) := by
      rw [Real.rpow_sub hxa0 γ 2]
      simp
    have hstep3 : |x 0| ^ γ * (‖x - y‖ / |x 0| ^ 2) = |x 0| ^ (γ - 2) * ‖x - y‖ := by
      calc |x 0| ^ γ * (‖x - y‖ / |x 0| ^ 2) = (|x 0| ^ γ / |x 0| ^ 2) * ‖x - y‖ := by ring
        _ = |x 0| ^ (γ - 2) * ‖x - y‖ := by rw [hA]
    have hstep4 : |x 0| ^ (γ - 2) * ‖x - y‖ ≤ ‖x - y‖ ^ (γ / 2) := by
      have hcomp : |x 0| ^ (γ - 2) ≤ ‖x - y‖ ^ ((γ - 2) / 2) := by
        have h1 : |x 0| ^ (γ - 2) ≤ (Real.sqrt ‖x - y‖) ^ (γ - 2) :=
          le_of_lt (Real.rpow_lt_rpow_of_neg (Real.sqrt_pos.mpr hpos) hsqrt_lt (by linarith))
        rwa [sqrt_rpow_eq_rpow_half hh0] at h1
      calc |x 0| ^ (γ - 2) * ‖x - y‖ ≤ ‖x - y‖ ^ ((γ - 2) / 2) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right hcomp hh0
        _ = ‖x - y‖ ^ (γ / 2) := by
            rw [← Real.rpow_add_one hpos.ne']
            congr 1
            ring
    calc |gammaSinE γ x - gammaSinE γ y|
        ≤ |(|x 0| ^ γ - |y 0| ^ γ)| * 1
          + |x 0| ^ γ * |Real.sin (1 / x 0) - Real.sin (1 / y 0)| := hstep1
      _ ≤ ‖x - y‖ ^ γ + |x 0| ^ γ * |1 / x 0 - 1 / y 0| := hstep2
      _ ≤ ‖x - y‖ ^ γ + |x 0| ^ γ * (‖x - y‖ / |x 0| ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg ha0 γ))
      _ = ‖x - y‖ ^ γ + |x 0| ^ (γ - 2) * ‖x - y‖ := by rw [hstep3]
      _ ≤ ‖x - y‖ ^ (γ / 2) + ‖x - y‖ ^ (γ / 2) := add_le_add hhalf hstep4
      _ = 2 * ‖x - y‖ ^ (γ / 2) := by ring
      _ ≤ (2 ^ γ + 3 ^ γ) * ‖x - y‖ ^ (γ / 2) :=
          mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hh0 _)

/-- **`u ∈ C^{0,γ/2}(\overline U)`**（LaTeX: `section-01.tex:177`「综上，
`|x|^γ sin(1/x) ∈ C^{0,γ/2}(\overline U)`」）。

原文「对 `∀ x,y ∈ U`，不妨设 `|x|<|y|`」：Lean 用 `le_total` 把两种次序归约到
`gammaSinE_key`（`|x| ≤ |y|`）。 -/
theorem gammaSinE_holderOn {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    HolderOn negOneOneU (γ / 2) (gammaSinE γ) := by
  refine ⟨2 ^ γ + 3 ^ γ, by positivity, fun x hx y hy => ?_⟩
  rcases le_total |x 0| |y 0| with hle | hle
  · exact gammaSinE_key hγ0 hγ1 hx hy hle
  · rw [abs_sub_comm (gammaSinE γ x) (gammaSinE γ y), norm_sub_rev]
    exact gammaSinE_key hγ0 hγ1 hy hx hle

/-! ## 环境 10：`remark`（LaTeX 行 179–192）

原文对该例作说明：(i) Hölder 指数刻画导数震荡 —— `u` 在 `|x|^γ` 的「包络线」内无限次穿越 `x` 轴，
频率由 `sin(1/x)` 引起、振幅由 `|x|^γ` 压制，虽不可微但震荡被 `γ` 精确控制（附图 `figure:图11111`，
图片略）；(ii) `0<γ<1` 是「连续」与「可微」之间的精细刻度。

**无新的数学断言**（是连续性与环境 9 (c) 的文字复述），故无 Lean 声明。 -/
/-! ## 环境 11：`definition`（LaTeX 行 194–216，`\label{definition:ch05-holder范数}`）

> 设 `U ⊂ ℝⁿ` 为开集。
> **(i)** `u ∈ C(\overline U)` 的一致范数 `‖u‖_{C(\overline U)} := sup_{x∈U}|u(x)|`；
> **(ii)** `u` 为 Hölder 连续时，`γ` 阶 Hölder 半范数
> `[u]_{C^{0,γ}(\overline U)} := sup_{x≠y}|u(x)-u(y)|/|x-y|^γ`，Hölder 范数
> `‖u‖_{C^{0,γ}} := ‖u‖_{C(\overline U)} + [u]_{C^{0,γ}}`；
> **(iii)** `u ∈ C^k(\overline U)` 且各 `|α| = k` 的 `D^α u` 都 Hölder 连续时，
> `‖u‖_{C^{k,γ}(\overline U)} := Σ_{|α|≤k}‖D^α u‖_{C(\overline U)} + Σ_{|α|=k}[D^α u]_{C^{0,γ}}`。

Lean 用已有的 `supNormOn`（(i)）、`holderSeminorm`（(ii) 前半）、`ckGammaNorm`（(iii)）。 -/

/-- (ii) 的 Hölder 范数 `‖u‖_{C^{0,γ}} = ‖u‖_{C(\overline U)} + [u]_{C^{0,γ}}`
（LaTeX: `section-01.tex:208`）。 -/
noncomputable def holderNorm (U : Set (Euclid n)) (γ : ℝ) (u : Euclid n → ℝ) : ℝ≥0∞ :=
  supNormOn U u + holderSeminorm U γ u

/-- `‖u‖_{C^{k,γ}}` 的定义展开（LaTeX: `section-01.tex:213`）。 -/
theorem ckGammaNorm_eq_sum (k : ℕ) (γ : ℝ) (U : Set (Euclid n)) (u : Euclid n → ℝ) :
    ckGammaNorm k γ U u =
      (∑ α ∈ listsUpTo (n := n) k, supNormOn U (iterDeriv u α)) +
        (∑ α ∈ (listsUpTo (n := n) k).filter (fun α => α.length = k),
          holderSeminorm U γ (iterDeriv u α)) := rfl

/-! ## 环境 12：`remark` + `proof`（LaTeX 行 217–251）：低阶导数自动 Hölder

笔记的证明：
* **`|β| = k-1`**：任取 `x₀ ∈ U`，取凸球 `V` 使 `\overline V ⊂ U`；
  `M := max_{|α|=k} sup_{z∈V}|D^α u(z)| < ∞`；对 `x,y ∈ V` 用**微积分基本定理**
  `D^β u(x) - D^β u(y) = ∫₀¹ (d/dt)D^β u(y+t(x-y)) dt` 与**链式法则**
  `(d/dt)D^β u(y+t(x-y)) = Σ_{|α|=k} D^α u(y+t(x-y))·(x-y)`，
  得 `|D^β u(x) - D^β u(y)| ≤ C·M·|x-y|`；再取 `diam V ≤ 1` 得 `γ` 阶 Hölder；
* **`|β| < k`**：对 `j = k-1, k-2, …, 1` 归纳重复上述论证。

Lean 说明：`Convex.norm_image_sub_le_of_norm_fderiv_le` 就是「微积分基本定理 + 链式法则」沿
线段的打包形式（mathlib 的实现正是 `HasDerivAt` 的 FTC 与复合求导），`norm_fderiv_iterDeriv_le`
给出链式法则所需的 `‖fderiv‖ ≤ Σ_i |D^{i::β} u|`。 -/

/-- **基础情形 `|β| = k-1`：`D^β u` 在凸球上 Lipschitz**（LaTeX: `section-01.tex:225-244`）。

给定 `r > 0` 使 `closedBall x₀ r ⊆ U`（笔记第 226 行「存在一个以 `x₀` 为中心的凸球
`V ⊂ \overline V ⊂ U`」），常数是 `M = Σ_i sup_{z∈V}|D^{i::β}u(z)|`（笔记第 228 行的 `M`）。 -/
theorem lipschitzOn_ball_of_length_eq {k : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hk : 1 ≤ k)
    {U : Set (Euclid n)} (hU : IsOpen U) {u : Euclid n → ℝ} (hu : MemCkClosure k U u)
    (hholder : ∀ α : MultiIndex n, α.length = k → HolderOn U γ (iterDeriv u α))
    {β : MultiIndex n} (hβ : β.length = k - 1) {x₀ : Euclid n} {r : ℝ} (hr : 0 < r)
    (hrU : Metric.closedBall x₀ r ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      |iterDeriv u β x - iterDeriv u β y| ≤ C * ‖x - y‖ := by
  have hlenβ : β.length < k := by omega
  -- 笔记第 226–229 行：每个 `|i::β| = k` 的导数在 `\overline V` 上有界
  have hbound : ∀ i : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall x₀ r,
      |iterDeriv u (i :: β) z| ≤ M := by
    intro i
    have hlen : (i :: β).length = k := by simp only [List.length_cons]; omega
    have hcont : ContinuousOn (iterDeriv u (i :: β)) (Metric.closedBall x₀ r) :=
      ((hholder (i :: β) hlen).continuousOn hγ0).mono hrU
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hcont
    refine ⟨M, le_trans (norm_nonneg _) (hM x₀ (Metric.mem_closedBall_self hr.le)), ?_⟩
    intro z hz
    rw [← Real.norm_eq_abs]
    exact hM z hz
  choose M hM using hbound
  refine ⟨∑ i : Fin n, M i, Finset.sum_nonneg fun i _ => (hM i).1, fun x hx y hy => ?_⟩
  -- 笔记第 234 行：链式法则 `Σ_{|α|=k} D^α u · (x-y)`
  have hfderiv : ∀ z ∈ Metric.ball x₀ r, ‖fderiv ℝ (iterDeriv u β) z‖ ≤ ∑ i : Fin n, M i := by
    intro z hz
    exact norm_fderiv_iterDeriv_le u β z M (fun i => (hM i).2 z (Metric.ball_subset_closedBall hz))
  -- 笔记第 230 行：`D^β u` 在 `V` 上可微
  have hdiff : ∀ z ∈ Metric.ball x₀ r, DifferentiableAt ℝ (iterDeriv u β) z := by
    intro z hz
    have hcd := contDiffOn_iterDeriv hU hu.1 β (le_of_lt hlenβ)
    have hne : (((k - β.length : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
      have hk0 : k - β.length ≠ 0 := by omega
      intro h
      exact hk0 (by exact_mod_cast h)
    exact (hcd.differentiableOn hne).differentiableAt
      (hU.mem_nhds (hrU (Metric.ball_subset_closedBall hz)))
  -- 笔记第 232–238 行：微积分基本定理给出的积分估计
  have hmvt := (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le
    (f := iterDeriv u β) hdiff hfderiv hx hy
  rw [Real.norm_eq_abs, norm_sub_rev, abs_sub_comm] at hmvt
  calc |iterDeriv u β x - iterDeriv u β y| ≤ (∑ i : Fin n, M i) * ‖x - y‖ := hmvt
    _ = (∑ i : Fin n, M i) * ‖x - y‖ := rfl

/-- **`|β| < k` 的归纳**（LaTeX: `section-01.tex:246-248`）。 -/
theorem lipschitzOn_ball_of_length_lt {k : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    {U : Set (Euclid n)} (hU : IsOpen U) {u : Euclid n → ℝ} (hu : MemCkClosure k U u)
    (hholder : ∀ α : MultiIndex n, α.length = k → HolderOn U γ (iterDeriv u α))
    {β : MultiIndex n} (hβ : β.length < k) {x₀ : Euclid n} {r : ℝ} (hr : 0 < r)
    (hrU : Metric.closedBall x₀ r ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      |iterDeriv u β x - iterDeriv u β y| ≤ C * ‖x - y‖ := by
  have hmain : ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ β : MultiIndex n, β.length = k - m →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
        |iterDeriv u β x - iterDeriv u β y| ≤ C * ‖x - y‖ := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm hmk β hβ
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · -- ── `m = 1`（`|β| = k-1`）：上一引理
        subst hm0
        have hβ' : β.length = k - 1 := by simpa using hβ
        exact lipschitzOn_ball_of_length_eq hγ0 (by omega) hU hu hholder hβ' hr hrU
      · -- ── 归纳步：`|β| = k-(m+1)`，每个 `i::β` 的长度是 `k-m`
        have hkm : m ≤ k := by omega
        have hsucc : ∀ i : Fin n, (i :: β).length = k - m := by
          intro i
          simp only [List.length_cons]
          omega
        -- 笔记第 247 行：`|α| = j` 的导数 Lipschitz ⟹ 有界
        choose C hC using fun i : Fin n => ih (by omega) hkm (i :: β) (hsucc i)
        have hbound : ∀ i : Fin n, ∃ M : ℝ, 0 ≤ M ∧
            ∀ z ∈ Metric.ball x₀ r, |iterDeriv u (i :: β) z| ≤ M := by
          intro i
          refine ⟨|iterDeriv u (i :: β) x₀| + C i * r,
            add_nonneg (abs_nonneg _) (mul_nonneg (hC i).1 hr.le), fun z hz => ?_⟩
          have h1 : |iterDeriv u (i :: β) z - iterDeriv u (i :: β) x₀| ≤ C i * ‖z - x₀‖ :=
            (hC i).2 z hz x₀ (Metric.mem_ball_self hr)
          have h2 : ‖z - x₀‖ ≤ r := le_of_lt (by rw [← dist_eq_norm]; exact hz)
          calc |iterDeriv u (i :: β) z|
              ≤ |iterDeriv u (i :: β) z - iterDeriv u (i :: β) x₀|
                  + |iterDeriv u (i :: β) x₀| := by
                have := abs_add_le (iterDeriv u (i :: β) z - iterDeriv u (i :: β) x₀)
                  (iterDeriv u (i :: β) x₀)
                rw [sub_add_cancel] at this
                exact this
            _ ≤ C i * r + |iterDeriv u (i :: β) x₀| :=
                add_le_add (le_trans h1 (mul_le_mul_of_nonneg_left h2 (hC i).1)) le_rfl
            _ = |iterDeriv u (i :: β) x₀| + C i * r := by ring
        choose M hM using hbound
        refine ⟨∑ i : Fin n, M i, Finset.sum_nonneg fun i _ => (hM i).1, fun x hx y hy => ?_⟩
        have hfderiv : ∀ z ∈ Metric.ball x₀ r,
            ‖fderiv ℝ (iterDeriv u β) z‖ ≤ ∑ i : Fin n, M i :=
          fun z hz => norm_fderiv_iterDeriv_le u β z M (fun i => (hM i).2 z hz)
        have hdiff : ∀ z ∈ Metric.ball x₀ r, DifferentiableAt ℝ (iterDeriv u β) z := by
          intro z hz
          have hcd := contDiffOn_iterDeriv hU hu.1 β (by omega)
          have hne : (((k - β.length : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
            have hk0 : k - β.length ≠ 0 := by omega
            intro h
            exact hk0 (by exact_mod_cast h)
          exact (hcd.differentiableOn hne).differentiableAt
            (hU.mem_nhds (hrU (Metric.ball_subset_closedBall hz)))
        have hmvt := (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le
          (f := iterDeriv u β) hdiff hfderiv hx hy
        rw [Real.norm_eq_abs, norm_sub_rev, abs_sub_comm] at hmvt
        exact hmvt
  have hm : 1 ≤ k - β.length := by omega
  have hmk : k - β.length ≤ k := Nat.sub_le _ _
  exact hmain (k - β.length) hm hmk β (by rw [Nat.sub_sub_self (le_of_lt hβ)])

/-- **低阶导数在 `U` 每点的某球上 Lipschitz**（LaTeX: `section-01.tex:248`
「可知所有 `|β| < k` 的导数 `D^β u` 在 `U` 的任意紧子集上都是 Lipschitz 连续的」）。 -/
theorem exists_lipschitzOn_ball_of_length_lt {k : ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    {U : Set (Euclid n)} (hU : IsOpen U) {u : Euclid n → ℝ} (hu : MemCkClosure k U u)
    (hholder : ∀ α : MultiIndex n, α.length = k → HolderOn U γ (iterDeriv u α))
    {β : MultiIndex n} (hβ : β.length < k) {x₀ : Euclid n} (hx₀ : x₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      |iterDeriv u β x - iterDeriv u β y| ≤ C * ‖x - y‖ := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  refine ⟨ε / 2, by linarith, ?_⟩
  refine lipschitzOn_ball_of_length_lt hγ0 hU hu hholder hβ (by linarith) ?_
  intro z hz
  exact hεU (by rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hz; linarith)

/-- **低阶导数自动 `γ` 阶 Hölder**（LaTeX: `section-01.tex:248`「从而也是 `γ` 阶 Hölder 连续的」）。

在半径 `≤ 1/2` 的球上 `|x-y| ≤ 1`，故 `|x-y| ≤ |x-y|^γ`，Lipschitz 蕴含 `γ` 阶 Hölder。 -/
theorem exists_holderOn_ball_of_length_lt {k : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {U : Set (Euclid n)} (hU : IsOpen U) {u : Euclid n → ℝ} (hu : MemCkClosure k U u)
    (hholder : ∀ α : MultiIndex n, α.length = k → HolderOn U γ (iterDeriv u α))
    {β : MultiIndex n} (hβ : β.length < k) {x₀ : Euclid n} (hx₀ : x₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
      |iterDeriv u β x - iterDeriv u β y| ≤ C * ‖x - y‖ ^ γ := by
  obtain ⟨r, hr, C, hC, hLip⟩ := exists_lipschitzOn_ball_of_length_lt hγ0 hU hu hholder hβ hx₀
  refine ⟨min r 1 / 2, by positivity, C, hC, fun x hx y hy => ?_⟩
  have hx' : x ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball] at hx ⊢
    linarith [min_le_left r 1]
  have hy' : y ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball] at hy ⊢
    linarith [min_le_left r 1]
  have h1 : ‖x - y‖ ≤ 1 := by
    rw [← dist_eq_norm]
    have hlt : dist x y < 1 := by
      calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle _ _ _
        _ < min r 1 / 2 + min r 1 / 2 :=
            add_lt_add (Metric.mem_ball.mp hx) (by rw [dist_comm]; exact Metric.mem_ball.mp hy)
        _ = min r 1 := by ring
        _ ≤ 1 := min_le_right _ _
    exact le_of_lt hlt
  have h2 : ‖x - y‖ ≤ ‖x - y‖ ^ γ := by
    rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
    · rw [← h0, Real.zero_rpow (ne_of_gt hγ0)]
    · calc ‖x - y‖ = ‖x - y‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ‖x - y‖ ^ γ := Real.rpow_le_rpow_of_exponent_ge hpos h1 hγ1
  calc |iterDeriv u β x - iterDeriv u β y| ≤ C * ‖x - y‖ := hLip x hx' y hy'
    _ ≤ C * ‖x - y‖ ^ γ := mul_le_mul_of_nonneg_left h2 hC

/-! ## 环境 13：`examples`（LaTeX 行 253–290）

四个结论已在本工程 `Holder/Ch05HolderExamples.lean` 按同一路线证明：
`holderOn_unitInterval_id` 与 `holderSeminorm_unitInterval_id`（`u₁ = x` 的半范数 `= 1`）、
`holderOn_unitInterval_sqrt_add` 与 `holderSeminorm_unitInterval_sqrt_add`（`u₂ = √x + x` 的
半范数 `= 2`）。证明按原文走：先证 `|x-y|^{1/2} ≤ 1` 得归属，再用 `x → 1, y → 0` 的极限
（`δ` 参数族）得下界，上下界夹出精确值。此处不再重复声明。 -/

/-! ## 环境 14：`remark`（LaTeX 行 299–310）

原文对比两个例子：`u₁ = x` 的半范数是 `1`、`u₂ = √x + x` 的半范数是 `2`，二者都在
`C^{0,1/2}` 中；`u₂` 在原点附近多了一个 `√x`，故「陡峭度」是 `u₁` 的两倍；半范数在不关心函数
绝对高度的情况下度量局部粗糙度；半范数有限即属于该空间，半范数越大越粗糙。

**无新的数学断言**（是环境 13 的文字复述），故无 Lean 声明。 -/

/-! ## 环境 15：`definition`（LaTeX 行 312–317，`\label{definition:ch05-Ckgamma}`）

> 设 `U ⊂ ℝⁿ` 为开集，`k` 为非负整数，`0 < γ ≤ 1`。定义 Hölder 空间
> `C^{k,γ}(\overline U) := {u ∈ C^k(\overline U) | 对 ∀|α|=k, D^α u 都是以 γ 为指数的 Hölder
> 连续函数，且 ‖u‖_{C^{k,γ}} < ∞}`。

Lean 用已有的 `MemCkGamma k γ U u`（`Holder/Holder.lean:233`）。范数有限性由 `HolderOn` 蕴含
（`HolderOn.holderSeminorm_lt_top`、`supNormOn` 有限），故不单独列出。 -/

/-- `MemCkGamma` 的定义展开（LaTeX: `section-01.tex:315`）。 -/
theorem memCkGamma_iff (k : ℕ) (γ : ℝ) (U : Set (Euclid n)) (u : Euclid n → ℝ) :
    MemCkGamma k γ U u ↔
      MemCkClosure k U u ∧ ∀ α : MultiIndex n, α.length = k → HolderOn U γ (iterDeriv u α) :=
  Iff.rfl

/-! ## 环境 16：`remark`（LaTeX 行 318–338）

原文解释 `C^{k,γ}` 范数的结构：第一项 `Σ_{|α|≤k}‖D^α u‖_{C(\overline U)}` 控制函数及其直到
`k` 阶导数的「绝对高度」（缺了它，常数函数或高阶导数剧烈震荡的函数无法区分，如
`u₁ = sin(100x)` 与 `u₂ = 1000x + sin(100x)` 的一阶导数 Hölder 半范数相等）；第二项
`Σ_{|α|=k}[D^α u]` 只对最高阶导数施加半范数，限制局部粗糙度；两部分之和使空间成为 Banach 空间；
定义中要求范数有限，是为保证完备性。

**无新的数学断言**（是环境 15 与环境 17 的文字解释），故无 Lean 声明。 -/
/-! ## 环境 17：`theorem` + `proof`（LaTeX 行 340–468，`\label{theorem:ch05-holder空间Banach}`）

> 设 `U ⊂ ℝⁿ` 为开集，Hölder 空间 `C^{k,γ}(\overline U)` 是 Banach 空间。

证明按笔记的 8 步：

| 步 | LaTeX 行 | 内容 | Lean |
|---|---|---|---|
| Step 1 | 345–358 | 线性空间 + 范数定义 | `MemCkGamma.add`、`MemCkGamma.const_mul` |
| Step 2 | 360–365 | 正定性 | `MemCkGamma.step2_positive` |
| Step 3 | 367–376 | 齐次性 | `MemCkGamma.step3_homogeneous`（`supNormOn_const_mul` + `holderSeminorm_const_mul`） |
| Step 4 | 378–397 | 三角不等式 | `MemCkGamma.step4_triangle`（`supNormOn_add_le` + `holderSeminorm_add_le`） |
| Step 5 | 399–415 | Cauchy 列 → 各阶导数一致收敛 | `MemCkGamma.step5_uniform` |
| Step 6 | 417–439 | 极限函数的导数就是各阶极限 | `MemCkGamma.step6_deriv` |
| Step 7 | 441–460 | 最高阶导数的 Hölder 半范数收敛 | `MemCkGamma.step7_holder` |
| Step 8 | 461–467 | 范数收敛，结论 | `MemCkGamma.banach_of_cauchy` |

⚠ 陈述层：笔记的假设是「`{u_m}` 是 `C^{k,γ}` 中的 Cauchy 列」（`‖u_m - u_l‖_{C^{k,γ}} < ε`）。
Lean 按范数定义展开为 `hcauchy`（各阶导数的 `sup` 部分）与 `hcauchyH`（最高阶导数的 Hölder
半范数部分），与 `\eqref{eq:holder-cauchy}` 逐项对应；结论同样按「逐项收敛到 0」展开，
对应笔记第 463–465 行的两个求和项。 -/

/-! Step 1–4 已在文件末尾的「补充」节实现（`MemCkGamma.add`、`MemCkGamma.const_mul`、
`MemCkGamma.step2_positive`、`MemCkGamma.step3_homogeneous`、`MemCkGamma.step4_triangle`，
组装 `MemCkGamma.norm_axioms`）。所需新件 `iterDeriv_add_eqOn`、`iterDeriv_const_mul_eqOn`
由 `fderiv_add`/`fderiv_const_mul` 对多重指标归纳得到；`supNormOn`/`holderSeminorm` 的
齐次性与次可加性由 `ENNReal.mul_iSup`/`ENNReal.mul_sSup`/`iSup_add_le` 得到。 -/

/-- **Step 5（行 399–415）**：Cauchy 列的各阶导数在 `U` 上**一致收敛**。

笔记：由 `\eqref{eq:holder-cauchy}` 得每个 `‖D^α u_m - D^α u_l‖_{C(\overline U)} < ε`，
故 `{D^α u_m}` 是 `C(\overline U)` 的 Cauchy 列，收敛到 `v_α ∈ C(\overline U)`；
取 `α = 0` 得 `u_m → u`。Lean 用逐点极限（`ℝ` 完备）+ 一致 Cauchy 直接得到一致收敛。 -/
theorem MemCkGamma.step5_uniform {k : ℕ} {γ : ℝ} {U : Set (Euclid n)}
    {u : ℕ → Euclid n → ℝ}
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, ∀ α : MultiIndex n, α.length ≤ k →
      ∀ x ∈ U, |iterDeriv (u m) α x - iterDeriv (u l) α x| < ε) :
    ∃ L : MultiIndex n → Euclid n → ℝ,
      (∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ U,
        Tendsto (fun m => iterDeriv (u m) α x) atTop (𝓝 (L α x))) ∧
      (∀ (α : MultiIndex n), α.length ≤ k →
        TendstoUniformlyOn (fun m => iterDeriv (u m) α) (L α) atTop U) := by
  classical
  have hex : ∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ U,
      ∃ L : ℝ, Tendsto (fun m => iterDeriv (u m) α x) atTop (𝓝 L) := by
    intro α hα x hx
    have hcs : CauchySeq (fun m => iterDeriv (u m) α x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy ε hε
      exact ⟨N, fun m hm l hl => by rw [Real.dist_eq]; exact hN m hm l hl α hα x hx⟩
    exact cauchySeq_tendsto_of_complete hcs
  let L : MultiIndex n → Euclid n → ℝ := fun α x =>
    if h : x ∈ U ∧ α.length ≤ k then Classical.choose (hex α h.2 x h.1) else 0
  have hL : ∀ (α : MultiIndex n) (hα : α.length ≤ k) {x : Euclid n} (hx : x ∈ U),
      Tendsto (fun m => iterDeriv (u m) α x) atTop (𝓝 (L α x)) := by
    intro α hα x hx
    simp only [L]
    rw [dif_pos (show x ∈ U ∧ α.length ≤ k from ⟨hx, hα⟩)]
    exact Classical.choose_spec (hex α hα x hx)
  have hUnif : ∀ (α : MultiIndex n) (hα : α.length ≤ k),
      TendstoUniformlyOn (fun m => iterDeriv (u m) α) (L α) atTop U := by
    intro α hα
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (by linarith)
    filter_upwards [Filter.eventually_ge_atTop N] with m hm x hx
    rw [Real.dist_eq, abs_sub_comm]
    have htend : Tendsto (fun l => dist (iterDeriv (u m) α x) (iterDeriv (u l) α x)) atTop
        (𝓝 (dist (iterDeriv (u m) α x) (L α x))) :=
      tendsto_const_nhds.dist (hL α hα hx)
    have hle : |iterDeriv (u m) α x - L α x| ≤ ε / 2 :=
      le_of_tendsto htend (Filter.eventually_ge_atTop N |>.mono fun l hl => by
        rw [Real.dist_eq]
        exact le_of_lt (hN m hm l hl α hα x hx))
    linarith
  exact ⟨L, fun α hα x hx => hL α hα hx, hUnif⟩

/-- **Step 6（行 417–439）**：极限函数的导数就是各阶极限。

笔记：对一阶偏导数用**微积分基本定理**
`(u_m(x+he_i) - u_m(x))/h = ∫₀¹ D_i u_m(x + t h e_i) dt`，令 `m → ∞`（一致收敛），
再令 `h → 0`（`v_i` 连续，即 Lebesgue 积分的平均连续性），得 `D_i u = v_i`；
对多重指标逐次应用。

Lean 说明：`hasFDerivAt_of_tendstoUniformlyOn` 是「一致收敛极限的导数 = 导数的极限」的
mathlib 打包形式（其证明即 FTC + 链式法则），用它实现该步；`fderiv_iterDeriv_eq_sum` 与
`norm_fderiv_iterDeriv_le` 给出多重指标逐次求导的展开。 -/
theorem MemCkGamma.step6_deriv {k : ℕ} {γ : ℝ} {U : Set (Euclid n)} (hUo : IsOpen U)
    {u : ℕ → Euclid n → ℝ} (hu : ∀ m, MemCkGamma k γ U (u m))
    {L : MultiIndex n → Euclid n → ℝ}
    (hUnif : ∀ (α : MultiIndex n), α.length ≤ k →
      TendstoUniformlyOn (fun m => iterDeriv (u m) α) (L α) atTop U)
    (hL : ∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ U,
      Tendsto (fun m => iterDeriv (u m) α x) atTop (𝓝 (L α x))) :
    ContDiffOn ℝ (k : ℕ∞) (L []) U ∧
      (∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ U, iterDeriv (L []) α x = L α x) ∧
      (∀ α : MultiIndex n, α.length ≤ k → UniformContinuousOnBdd U (iterDeriv (L []) α)) := by
  have hCont : ∀ (α : MultiIndex n) (hα : α.length ≤ k), ContinuousOn (L α) U := by
    intro α hα
    exact continuousOn_of_tendstoUniformlyOn (hUnif α hα) fun m =>
      (contDiffOn_iterDeriv hUo (hu m).1.1 α hα).continuousOn
  have hderiv : ∀ (α : MultiIndex n), α.length < k → ∀ x ∈ U,
      HasFDerivAt (L α) (fderivCand L α x) x := by
    intro α hα x hx
    have hαk : α.length ≤ k := le_of_lt hα
    have hfun : TendstoUniformlyOn
        (fun m y => ∑ i : Fin n, iterDeriv (u m) (i :: α) y • dualBasis n i)
        (fun y => ∑ i : Fin n, L (i :: α) y • dualBasis n i) atTop U := by
      have h1 : ∀ i : Fin n, TendstoUniformlyOn
          (fun m y => iterDeriv (u m) (i :: α) y • dualBasis n i)
          (fun y => L (i :: α) y • dualBasis n i) atTop U := by
        intro i
        exact tendstoUniformlyOn_const_smul (dualBasis n i)
          (hUnif (i :: α) (by simp only [List.length_cons]; omega))
      exact tendstoUniformlyOn_finset_sum Finset.univ (fun i _ => h1 i)
    have hm : HasFDerivAt (L α) (fderivCand L α x) x := by
      refine hasFDerivAt_of_tendstoUniformlyOn (f := fun m => iterDeriv (u m) α) (g := L α)
        hUo hfun ?_ ?_ hx
      · intro m y hy
        have hcd := contDiffOn_iterDeriv hUo (hu m).1.1 α hαk
        have hne : (((k - α.length : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
          have hk0 : k - α.length ≠ 0 := by omega
          intro h
          exact hk0 (by exact_mod_cast h)
        have hd : DifferentiableAt ℝ (iterDeriv (u m) α) y :=
          (hcd.differentiableOn hne).differentiableAt (hUo.mem_nhds hy)
        simpa only [fderiv_iterDeriv_eq_sum] using hd.hasFDerivAt
      · intro y hy
        exact hL α hαk y hy
    simpa only [fderivCand] using hm
  have hgrade : ∀ m : ℕ, m ≤ k → ∀ α : MultiIndex n, α.length = k - m →
      ContDiffOn ℝ ((m : ℕ) : ℕ∞) (L α) U := by
    intro m
    induction m with
    | zero =>
        intro _ α hα
        have hz : (((0 : ℕ) : ℕ∞) : WithTop ℕ∞) = (0 : WithTop ℕ∞) := by simp
        rw [hz]
        exact contDiffOn_zero.mpr (hCont α (by omega))
    | succ m ih =>
        intro hm α hα
        have hmk : m ≤ k := by omega
        have hlt : α.length < k := by omega
        have hlen : ∀ i : Fin n, (i :: α).length = k - m := by
          intro i
          simp only [List.length_cons]
          omega
        have hfdc : ContDiffOn ℝ ((m : ℕ) : ℕ∞) (fderiv ℝ (L α)) U := by
          have hsum : ContDiffOn ℝ ((m : ℕ) : ℕ∞)
              (fun x => ∑ i : Fin n, L (i :: α) x • dualBasis n i) U := by
            refine ContDiffOn.sum ?_
            intro i _
            exact ContDiffOn.smul (ih hmk (i :: α) (hlen i))
              (contDiffOn_const (c := dualBasis n i) (s := U) (𝕜 := ℝ))
          refine hsum.congr ?_
          intro x hx
          exact (hderiv α hlt x hx).fderiv
        have hdiffon : DifferentiableOn ℝ (L α) U :=
          fun x hx => (hderiv α hlt x hx).differentiableAt.differentiableWithinAt
        have hcast : ((m : ℕ) : ℕ∞) + 1 = (((m + 1 : ℕ) : ℕ∞)) := by
          rw [← Nat.cast_one, ← Nat.cast_add]
        rw [← hcast]
        have htop : (((m : ℕ) : ℕ∞) : WithTop ℕ∞) = ⊤ → AnalyticOn ℝ (L α) U := by
          intro h
          exact absurd h (by simp)
        exact (contDiffOn_succ_iff_fderiv_of_isOpen hUo).mpr ⟨hdiffon, htop, hfdc⟩
  have hiter : ∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ U, iterDeriv (L []) α x = L α x := by
    intro α
    induction α with
    | nil =>
        intro _ x _
        rfl
    | cons i α ih =>
        intro hα x hx
        have hα' : α.length ≤ k := by simp only [List.length_cons] at hα; omega
        have hlt : α.length < k := by simp only [List.length_cons] at hα; omega
        rw [iterDeriv_cons]
        beta_reduce
        have heq : iterDeriv (L []) α =ᶠ[𝓝 x] L α := by
          filter_upwards [hUo.mem_nhds hx] with y hy
          exact ih hα' y hy
        have hfdeq : fderiv ℝ (iterDeriv (L []) α) x = fderiv ℝ (L α) x := heq.fderiv_eq
        rw [hfdeq, (hderiv α hlt x hx).fderiv, fderivCand_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          rw [PiLp.single_apply]
          simp [hji]
        · intro hi
          simp at hi
  refine ⟨?_, hiter, ?_⟩
  · have h := hgrade k le_rfl [] (by simp)
    simpa using h
  · intro α hα
    exact uniformContinuousOnBdd_congr (fun x hx => (hiter α hα x hx).symm)
      (uniformContinuousOnBdd_of_tendstoUniformlyOn (hUnif α hα) (fun m => (hu m).1.2 α hα))

/-- **Step 7（行 441–460）**：最高阶导数的 Hölder 半范数收敛。

笔记：由 `\eqref{eq:holder-cauchy}`，对 `|α| = k`、`x ≠ y` 有
`|(D^α u_m - D^α u_l)(x) - (D^α u_m - D^α u_l)(y)|/|x-y|^γ ≤ ‖u_m - u_l‖_{C^{k,γ}} < ε`；
令 `l → ∞` 得 `\eqref{eq:holder-seminorm-conv}`，即 `[D^α u_m - D^α u] ≤ ε`。 -/
theorem MemCkGamma.step7_holder {k : ℕ} {γ : ℝ} {U : Set (Euclid n)}
    {u : ℕ → Euclid n → ℝ} (hu : ∀ m, MemCkGamma k γ U (u m))
    {L : MultiIndex n → Euclid n → ℝ}
    (hL : ∀ (α : MultiIndex n), α.length ≤ k → ∀ x ∈ U,
      Tendsto (fun m => iterDeriv (u m) α x) atTop (𝓝 (L α x)))
    (hcauchyH : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, ∀ α : MultiIndex n, α.length = k →
      ∀ x ∈ U, ∀ y ∈ U, |(iterDeriv (u m) α x - iterDeriv (u l) α x)
        - (iterDeriv (u m) α y - iterDeriv (u l) α y)| ≤ ε * ‖x - y‖ ^ γ) :
    (∀ α : MultiIndex n, α.length = k → HolderOn U γ (L α)) ∧
      (∀ α : MultiIndex n, α.length = k → ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ U, ∀ y ∈ U,
        |(L α x - iterDeriv (u m) α x) - (L α y - iterDeriv (u m) α y)|
          ≤ ε * ‖x - y‖ ^ γ) := by
  have hboundAll : ∀ α : MultiIndex n, α.length = k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℕ) (x : Euclid n), x ∈ U → ∀ y ∈ U,
        |iterDeriv (u m) α x - iterDeriv (u m) α y| ≤ C * ‖x - y‖ ^ γ := by
    intro α hα
    obtain ⟨N, hN⟩ := hcauchyH 1 (by norm_num)
    have hsingle : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ U,
        |iterDeriv (u m) α x - iterDeriv (u m) α y| ≤ C * ‖x - y‖ ^ γ :=
      fun m => (hu m).2 α hα
    choose Cs hCs using hsingle
    refine ⟨(∑ l ∈ Finset.range N, Cs l) + Cs N + 1, ?_, ?_⟩
    · have h1 : 0 ≤ ∑ l ∈ Finset.range N, Cs l :=
        Finset.sum_nonneg fun l _ => (hCs l).1
      have h2 : 0 ≤ Cs N := (hCs N).1
      linarith
    · intro m x hx y hy
      have hnorm : 0 ≤ ‖x - y‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) γ
      have hsum0 : 0 ≤ ∑ l ∈ Finset.range N, Cs l :=
        Finset.sum_nonneg fun l _ => (hCs l).1
      rcases lt_or_ge m N with hm | hm
      · have hle : Cs m ≤ ∑ l ∈ Finset.range N, Cs l :=
          Finset.single_le_sum (f := Cs) (fun l _ => (hCs l).1) (Finset.mem_range.mpr hm)
        calc |iterDeriv (u m) α x - iterDeriv (u m) α y|
            ≤ Cs m * ‖x - y‖ ^ γ := (hCs m).2 x hx y hy
          _ ≤ ((∑ l ∈ Finset.range N, Cs l) + Cs N + 1) * ‖x - y‖ ^ γ := by
              apply mul_le_mul_of_nonneg_right _ hnorm
              linarith [(hCs N).1]
      · have htri : |iterDeriv (u m) α x - iterDeriv (u m) α y| ≤
            |(iterDeriv (u m) α x - iterDeriv (u N) α x)
              - (iterDeriv (u m) α y - iterDeriv (u N) α y)|
            + |iterDeriv (u N) α x - iterDeriv (u N) α y| := by
          have heq : iterDeriv (u m) α x - iterDeriv (u m) α y =
              ((iterDeriv (u m) α x - iterDeriv (u N) α x)
                - (iterDeriv (u m) α y - iterDeriv (u N) α y))
              + (iterDeriv (u N) α x - iterDeriv (u N) α y) := by ring
          rw [heq]
          exact abs_add_le _ _
        have h1 : |(iterDeriv (u m) α x - iterDeriv (u N) α x)
              - (iterDeriv (u m) α y - iterDeriv (u N) α y)| ≤ 1 * ‖x - y‖ ^ γ :=
          hN m hm N le_rfl α hα x hx y hy
        have h2 : |iterDeriv (u N) α x - iterDeriv (u N) α y| ≤ Cs N * ‖x - y‖ ^ γ :=
          (hCs N).2 x hx y hy
        calc |iterDeriv (u m) α x - iterDeriv (u m) α y|
            ≤ |(iterDeriv (u m) α x - iterDeriv (u N) α x)
              - (iterDeriv (u m) α y - iterDeriv (u N) α y)|
              + |iterDeriv (u N) α x - iterDeriv (u N) α y| := htri
          _ ≤ 1 * ‖x - y‖ ^ γ + Cs N * ‖x - y‖ ^ γ := add_le_add h1 h2
          _ ≤ ((∑ l ∈ Finset.range N, Cs l) + Cs N + 1) * ‖x - y‖ ^ γ := by
              rw [one_mul]
              nlinarith [hnorm, hsum0, (hCs N).1]
  refine ⟨fun α hα => ?_, fun α hα ε hε => ?_⟩
  · obtain ⟨C, hC, hb⟩ := hboundAll α hα
    exact holderOn_of_tendsto_on hC hb (fun x hx => hL α (le_of_eq hα) x hx)
  · obtain ⟨N, hN⟩ := hcauchyH (ε / 2) (by linarith)
    refine ⟨N, fun m hm x hx y hy => ?_⟩
    have htend : Tendsto
        (fun l => (iterDeriv (u l) α x - iterDeriv (u m) α x)
          - (iterDeriv (u l) α y - iterDeriv (u m) α y)) atTop
        (𝓝 ((L α x - iterDeriv (u m) α x) - (L α y - iterDeriv (u m) α y))) :=
      ((hL α (le_of_eq hα) x hx).sub tendsto_const_nhds).sub
        ((hL α (le_of_eq hα) y hy).sub tendsto_const_nhds)
    have hbound : ∀ᶠ l in atTop,
        |(iterDeriv (u l) α x - iterDeriv (u m) α x)
          - (iterDeriv (u l) α y - iterDeriv (u m) α y)| ≤ (ε / 2) * ‖x - y‖ ^ γ :=
      Filter.eventually_ge_atTop N |>.mono fun l hl => by
        have h := hN m hm l hl α hα x hx y hy
        rwa [show (iterDeriv (u l) α x - iterDeriv (u m) α x)
              - (iterDeriv (u l) α y - iterDeriv (u m) α y)
            = -((iterDeriv (u m) α x - iterDeriv (u l) α x)
              - (iterDeriv (u m) α y - iterDeriv (u l) α y)) by ring, abs_neg]
    have hmain := le_of_tendsto htend.abs hbound
    calc |(L α x - iterDeriv (u m) α x) - (L α y - iterDeriv (u m) α y)|
        ≤ (ε / 2) * ‖x - y‖ ^ γ := hmain
      _ ≤ ε * ‖x - y‖ ^ γ := by
          have hnorm : 0 ≤ ‖x - y‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) γ
          nlinarith

/-- **`theorem:ch05-holder空间Banach`（LaTeX 行 340–342、461–467）**：
`C^{k,γ}(\overline U)` 完备 —— 每个 Cauchy 列在 `‖·‖_{C^{k,γ}}` 下收敛到空间中的函数。

Step 5–8 的组装（笔记第 461–467 行「结合前面已证的一致收敛 …… 这就证明了
`u_m → u` 于 `C^{k,γ}(\overline U)`，从而 `C^{k,γ}(\overline U)` 是 Banach 空间」）。 -/
theorem MemCkGamma.banach_of_cauchy {k : ℕ} {γ : ℝ} (hγ : 0 < γ) {U : Set (Euclid n)}
    (hUo : IsOpen U) {u : ℕ → Euclid n → ℝ} (hu : ∀ m, MemCkGamma k γ U (u m))
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, ∀ α : MultiIndex n, α.length ≤ k →
      ∀ x ∈ U, |iterDeriv (u m) α x - iterDeriv (u l) α x| < ε)
    (hcauchyH : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, ∀ α : MultiIndex n, α.length = k →
      ∀ x ∈ U, ∀ y ∈ U, |(iterDeriv (u m) α x - iterDeriv (u l) α x)
        - (iterDeriv (u m) α y - iterDeriv (u l) α y)| ≤ ε * ‖x - y‖ ^ γ) :
    ∃ u₀ : Euclid n → ℝ, MemCkGamma k γ U u₀ ∧
      (∀ α : MultiIndex n, α.length ≤ k → ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ U,
        |iterDeriv u₀ α x - iterDeriv (u m) α x| ≤ ε) ∧
      (∀ α : MultiIndex n, α.length = k → ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ U, ∀ y ∈ U,
        |(iterDeriv u₀ α x - iterDeriv (u m) α x)
          - (iterDeriv u₀ α y - iterDeriv (u m) α y)| ≤ ε * ‖x - y‖ ^ γ) := by
  -- ── Step 5（行 399–415）
  obtain ⟨L, hL, hUnif⟩ := MemCkGamma.step5_uniform (k := k) (γ := γ) hcauchy
  -- ── Step 6（行 417–439）
  obtain ⟨hContDiff, hiter, hUnifc⟩ := MemCkGamma.step6_deriv hUo hu hUnif hL
  -- ── Step 7（行 441–460）
  obtain ⟨hHolder, hSemi⟩ := MemCkGamma.step7_holder hu hL hcauchyH
  -- ── Step 8（行 461–467）
  refine ⟨L [], ⟨⟨hContDiff, hUnifc⟩, ?_⟩, ?_, ?_⟩
  · intro α hα
    exact holderOn_congr (fun x hx => hiter α (le_of_eq hα) x hx) (hHolder α hα)
  · intro α hα ε hε
    have huα := hUnif α hα
    rw [Metric.tendstoUniformlyOn_iff] at huα
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (huα ε hε)
    refine ⟨N, fun m hm x hx => ?_⟩
    have h1 : dist (iterDeriv (u m) α x) (L α x) < ε := by
      rw [dist_comm]; exact hN m hm x hx
    rw [Real.dist_eq, abs_sub_comm] at h1
    rw [hiter α hα x hx]
    exact le_of_lt h1
  · intro α hα ε hε
    obtain ⟨N, hN⟩ := hSemi α hα ε hε
    exact ⟨N, fun m hm x hx y hy => by
      have h1 := hN m hm x hx y hy
      have h2 : iterDeriv (L []) α x = L α x := hiter α (le_of_eq hα) x hx
      have h3 : iterDeriv (L []) α y = L α y := hiter α (le_of_eq hα) y hy
      rwa [h2, h3]⟩

/-! # 补充：环境 7(c) 与环境 17 Step 1–4（本轮补齐）

本节补齐上一轮遗留的两个缺口（原「偏离清单」C1、C2）：

* **A2 / 环境 7(c)**（LaTeX 行 122–126）：u(x) = |x|^γ ∉ C^1(\overline U)；
* **A1 / 环境 17 Step 1–4**（LaTeX 行 345–397）：C^{k,γ}(\overline U) 的范数公理
  （正定性、齐次性、三角不等式）与线性空间结构。 -/

/-! ## A2：`u(x) = |x|^γ ∉ C^1(Ū)`（环境 7(c)） -/

/-- `Euclid 1` 的单位基向量 `e₀`（第 `0` 个坐标为 `1`）。 -/
noncomputable def e₀ : Euclid 1 := EuclideanSpace.single (0 : Fin 1) 1

theorem norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

theorem coord_smul_e₀ (t : ℝ) : ((t • e₀ : Euclid 1) 0) = t := by simp [e₀]

/-- `Euclid 1` 是一维的：向量由它的第 `0` 个坐标决定。 -/
theorem eq_coord_smul_e₀ (x : Euclid 1) : x = (x 0) • e₀ := by
  ext i
  fin_cases i
  simp [e₀]

theorem smul_e₀_mem_negOneOneU {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (t • e₀ : Euclid 1) ∈ negOneOneU := by
  rw [mem_negOneOneU, coord_smul_e₀]
  exact ⟨by linarith, h1⟩

/-- **`t>0` 时 `(d/dt)|t|^γ = γ t^{γ-1}`**（LaTeX: `section-01.tex:122-126`）。 -/
theorem hasDerivAt_abs_rpow {γ : ℝ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => |s| ^ γ) (γ * t ^ (γ - 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ γ) (γ * t ^ (γ - 1)) t := by
    simpa using Real.hasDerivAt_rpow_const (x := t) (p := γ) (Or.inl ht.ne')
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [abs_of_pos (Set.mem_Ioi.mp hs)]

/-- **`u` 沿 `t ↦ t • e₀` 的切片等于 `|t|^γ`**。 -/
theorem abs_rpow_comp_smul_e₀ (γ : ℝ) :
    (fun t : ℝ => (fun y : Euclid 1 => |y 0| ^ γ) (t • e₀)) = fun t : ℝ => |t| ^ γ := by
  funext t
  simp only [coord_smul_e₀]

/-- **`iterDeriv u [0]` 在 `x`（`x₀ > 0`）处的值**（LaTeX: `section-01.tex:124`）。 -/
theorem iterDeriv_abs_rpow {γ : ℝ} {x : Euclid 1} (hx : 0 < x 0)
    (hdx : DifferentiableAt ℝ (fun y : Euclid 1 => |y 0| ^ γ) x) :
    iterDeriv (fun y : Euclid 1 => |y 0| ^ γ) [0] x = γ * x 0 ^ (γ - 1) := by
  have hline : HasDerivAt (fun s : ℝ => s • e₀) e₀ (x 0) := by
    have h := (hasDerivAt_id (x 0)).smul_const e₀
    simpa [one_smul] using h
  have hdx' : DifferentiableAt ℝ (fun y : Euclid 1 => |y 0| ^ γ) ((x 0) • e₀) := by
    rw [← eq_coord_smul_e₀ x]; exact hdx
  have hcomp : HasDerivAt
      (fun s : ℝ => (fun y : Euclid 1 => |y 0| ^ γ) (s • e₀))
      ((fderiv ℝ (fun y : Euclid 1 => |y 0| ^ γ) ((x 0) • e₀)) e₀) (x 0) := by
    have h := HasFDerivAt.comp_hasDerivAt (x := x 0)
      (l := fun y : Euclid 1 => |y 0| ^ γ)
      (l' := fderiv ℝ (fun y : Euclid 1 => |y 0| ^ γ) ((x 0) • e₀))
      (f := fun s : ℝ => s • e₀) (f' := e₀) hdx'.hasFDerivAt hline
    simpa [Function.comp_def] using h
  rw [abs_rpow_comp_smul_e₀] at hcomp
  have huniq : (fderiv ℝ (fun y : Euclid 1 => |y 0| ^ γ) ((x 0) • e₀)) e₀
      = γ * x 0 ^ (γ - 1) :=
    hcomp.unique (hasDerivAt_abs_rpow hx)
  have hfe : fderiv ℝ (fun y : Euclid 1 => |y 0| ^ γ) ((x 0) • e₀)
      = fderiv ℝ (fun y : Euclid 1 => |y 0| ^ γ) x := by
    rw [← eq_coord_smul_e₀ x]
  rw [hfe] at huniq
  rw [← huniq]
  rfl

/-- **`u(x) = |x|^γ ∉ C^1(\overline U)`**（LaTeX: `section-01.tex:122-126`）。

笔记的论证：`x > 0` 时 `u'(x) = γx^{γ-1} → +∞`（`x → 0⁺`），故 `u` 在原点不可微，
于是 `u ∉ C^1(\overline U)`。

⚠ **笔记此行跳步**（见「偏离清单」B4）：由「`u'(x) = γx^{γ-1} → +∞`」直接得到
「因此在原点不可微」不是有效推理 —— 一般地，函数可以在 `0` 处可微而 `f'` 在 `0` 附近无界
（例如 `f(x) = x² sin(1/x²)`：`f'(0) = 0`，而
`f'(x) = 2x sin(1/x²) - (2/x)cos(1/x²)` 在 `0` 的任何邻域内无界）。
本文件按能走通的路线实现：`u ∈ C^1(\overline U)` 要求 `u' = iterDeriv u [0]` 在 `U` 的
每个有界子集上一致连续，从而 `u'` 在 `U` 上有界；而 `u'(t•e₀) = γt^{γ-1} → +∞`
（下面按一致连续性的 `ε = 1` 判据实现：两点 `t • e₀`、`(t+η) • e₀` 距离 `η < δ`，
一致性给出 `|u' - u'| < 1`，但 `t → 0⁺` 时该差 `→ +∞`，矛盾）。 -/
theorem abs_rpow_not_memCkClosure_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ¬ MemCkClosure 1 negOneOneU (fun x : Euclid 1 => |x 0| ^ γ) := by
  intro h
  set u : Euclid 1 → ℝ := fun x => |x 0| ^ γ with hu
  have huc : UniformContinuousOnBdd negOneOneU (iterDeriv u [0]) := h.2 [0] (by simp)
  have hdiff : ∀ x ∈ negOneOneU, DifferentiableAt ℝ u x := by
    intro x hx
    have hne : (((1 : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    exact (h.1.differentiableOn hne).differentiableAt (IsOpen.mem_nhds isOpen_negOneOneU hx)
  obtain ⟨δ, hδ0, hδ⟩ := huc 1 (by norm_num) 1 (by norm_num)
  set η : ℝ := min (δ / 2) (1 / 2) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηhalf : η ≤ 1 / 2 := min_le_right _ _
  have hηpow : 0 ≤ γ * η ^ (γ - 1) :=
    mul_nonneg hγ0.le (Real.rpow_nonneg hη0.le _)
  have htend : Tendsto (fun t : ℝ => γ * t ^ (γ - 1)) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : γ - 1 < 0)).const_mul_atTop hγ0
  have hev₁ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 1 + γ * η ^ (γ - 1) < γ * t ^ (γ - 1) :=
    htend.eventually (eventually_gt_atTop _)
  have hev₂ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 / 2 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨ε, hε0, hε⟩ := Metric.mem_nhdsWithin_iff.mp (hev₁.and hev₂)
  set t : ℝ := min (ε / 2) (1 / 4) with htdef
  have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
  have htball : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    have := min_le_left (ε / 2) (1 / 4)
    linarith
  obtain ⟨htbig, ht2⟩ := hε ⟨htball, ht0⟩
  set x : Euclid 1 := t • e₀ with hxdef
  set y : Euclid 1 := (t + η) • e₀ with hydef
  have hx0 : x 0 = t := coord_smul_e₀ t
  have hy0 : y 0 = t + η := coord_smul_e₀ (t + η)
  have hxmem : x ∈ negOneOneU := smul_e₀_mem_negOneOneU ht0 (by linarith)
  have hymem : y ∈ negOneOneU := smul_e₀_mem_negOneOneU (by linarith) (by linarith)
  have hxball : x ∈ Metric.ball (0 : Euclid 1) 1 := by
    rw [← negOneOneU_eq_ball]; exact hxmem
  have hyball : y ∈ Metric.ball (0 : Euclid 1) 1 := by
    rw [← negOneOneU_eq_ball]; exact hymem
  have hdist : dist x y < δ := by
    have hcoord : (x - y) 0 = t - (t + η) := by simp [hx0, hy0]
    rw [dist_eq_norm, euclid_one_norm_eq_abs, hcoord, show t - (t + η) = -η by ring, abs_neg,
      abs_of_pos hη0]
    exact hηδ
  have hcont := hδ x ⟨hxmem, hxball⟩ y ⟨hymem, hyball⟩ hdist
  rw [Real.dist_eq] at hcont
  have hgx : iterDeriv u [0] x = γ * t ^ (γ - 1) := by
    have h := iterDeriv_abs_rpow (x := x) (by rw [hx0]; exact ht0) (hdiff x hxmem)
    rwa [hx0] at h
  have hgy : iterDeriv u [0] y = γ * (t + η) ^ (γ - 1) := by
    have h := iterDeriv_abs_rpow (x := y) (by rw [hy0]; linarith) (hdiff y hymem)
    rwa [hy0] at h
  rw [hgx, hgy] at hcont
  have hmono : (t + η) ^ (γ - 1) ≤ η ^ (γ - 1) := by
    have htη : 0 < t + η := by linarith
    have hle : η ^ (1 - γ) ≤ (t + η) ^ (1 - γ) :=
      Real.rpow_le_rpow hη0.le (by linarith) (by linarith : (0 : ℝ) ≤ 1 - γ)
    have h := one_div_le_one_div_of_le (a := η ^ (1 - γ)) (b := (t + η) ^ (1 - γ))
      (Real.rpow_pos_of_pos hη0 (1 - γ)) hle
    have e1 : (t + η) ^ (γ - 1) = 1 / (t + η) ^ (1 - γ) := by
      rw [show γ - 1 = -(1 - γ) by ring, Real.rpow_neg htη.le, one_div]
    have e2 : η ^ (γ - 1) = 1 / η ^ (1 - γ) := by
      rw [show γ - 1 = -(1 - γ) by ring, Real.rpow_neg hη0.le, one_div]
    rw [e1, e2]
    exact h
  have hle : γ * (t + η) ^ (γ - 1) ≤ γ * η ^ (γ - 1) :=
    mul_le_mul_of_nonneg_left hmono hγ0.le
  have hbig : 1 < |γ * t ^ (γ - 1) - γ * (t + η) ^ (γ - 1)| := by
    have hj : γ * (t + η) ^ (γ - 1) ≤ γ * t ^ (γ - 1) := by
      refine mul_le_mul_of_nonneg_left ?_ hγ0.le
      have hle : t ^ (1 - γ) ≤ (t + η) ^ (1 - γ) :=
        Real.rpow_le_rpow ht0.le (by linarith) (by linarith : (0 : ℝ) ≤ 1 - γ)
      have h := one_div_le_one_div_of_le (a := t ^ (1 - γ)) (b := (t + η) ^ (1 - γ))
        (Real.rpow_pos_of_pos ht0 (1 - γ)) hle
      have e1 : (t + η) ^ (γ - 1) = 1 / (t + η) ^ (1 - γ) := by
        rw [show γ - 1 = -(1 - γ) by ring, Real.rpow_neg (by linarith : (0 : ℝ) ≤ t + η), one_div]
      have e2 : t ^ (γ - 1) = 1 / t ^ (1 - γ) := by
        rw [show γ - 1 = -(1 - γ) by ring, Real.rpow_neg ht0.le, one_div]
      rw [e1, e2]
      exact h
    rw [abs_of_nonneg (by linarith)]
    linarith
  linarith [hcont, hbig]

/-! ## A1：`C^{k,γ}(Ū)` 的范数公理（环境 17 Step 1–4，LaTeX 行 345–397） -/

/-- `supNormOn` 只依赖函数在 `U` 上的值。 -/
theorem supNormOn_congr {U : Set (Euclid n)} {f g : Euclid n → ℝ}
    (h : ∀ x ∈ U, f x = g x) : supNormOn U f = supNormOn U g :=
  iSup_congr fun x => by rw [h x.1 x.2]

/-- `holderSeminorm` 只依赖函数在 `U` 上的值。 -/
theorem holderSeminorm_congr {U : Set (Euclid n)} {γ : ℝ} {f g : Euclid n → ℝ}
    (h : ∀ x ∈ U, f x = g x) : holderSeminorm U γ f = holderSeminorm U γ g := by
  rw [holderSeminorm, holderSeminorm]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ⟨x, hx, y, hy, hxy, ha⟩, rfl⟩
    exact ⟨|g x - g y| / ‖x - y‖ ^ γ, ⟨x, hx, y, hy, hxy, rfl⟩, by rw [ha, h x hx, h y hy]⟩
  · rintro ⟨a, ⟨x, hx, y, hy, hxy, ha⟩, rfl⟩
    exact ⟨|f x - f y| / ‖x - y‖ ^ γ, ⟨x, hx, y, hy, hxy, rfl⟩, by rw [ha, h x hx, h y hy]⟩

/-- **一致范数的次可加性**。 -/
theorem supNormOn_add_le (U : Set (Euclid n)) (f g : Euclid n → ℝ) :
    supNormOn U (f + g) ≤ supNormOn U f + supNormOn U g := by
  calc supNormOn U (f + g) = ⨆ x : U, ENNReal.ofReal |f x + g x| := rfl
    _ ≤ ⨆ x : U, (ENNReal.ofReal |f x| + ENNReal.ofReal |g x|) := by
        refine iSup_mono fun x => ?_
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ ≤ (⨆ x : U, ENNReal.ofReal |f x|) + ⨆ x : U, ENNReal.ofReal |g x| := iSup_add_le _ _

/-- **一致范数的齐次性**。 -/
theorem supNormOn_const_mul (U : Set (Euclid n)) (c : ℝ) (f : Euclid n → ℝ) :
    supNormOn U (fun x => c * f x) = ENNReal.ofReal |c| * supNormOn U f := by
  rw [supNormOn, supNormOn, ENNReal.mul_iSup]
  refine iSup_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg c), abs_mul]

/-- **Hölder 半范数的次可加性**（LaTeX: `section-01.tex:385-390`）。 -/
theorem holderSeminorm_add_le (U : Set (Euclid n)) (γ : ℝ) (f g : Euclid n → ℝ) :
    holderSeminorm U γ (f + g) ≤ holderSeminorm U γ f + holderSeminorm U γ g := by
  rw [holderSeminorm, holderSeminorm, holderSeminorm]
  refine sSup_le ?_
  rintro b ⟨a, ⟨x, hx, y, hy, hxy, ha⟩, rfl⟩
  subst ha
  have hd : 0 < ‖x - y‖ ^ γ :=
    Real.rpow_pos_of_pos (by rw [norm_pos_iff]; exact sub_ne_zero.mpr hxy) γ
  have h1 : |(f + g) x - (f + g) y| / ‖x - y‖ ^ γ
      ≤ |f x - f y| / ‖x - y‖ ^ γ + |g x - g y| / ‖x - y‖ ^ γ := by
    rw [div_le_iff₀ hd]
    have heq : (f + g) x - (f + g) y = (f x - f y) + (g x - g y) := by
      simp only [Pi.add_apply]; ring
    rw [heq]
    calc |(f x - f y) + (g x - g y)| ≤ |f x - f y| + |g x - g y| := abs_add_le _ _
      _ = (|f x - f y| / ‖x - y‖ ^ γ + |g x - g y| / ‖x - y‖ ^ γ) * ‖x - y‖ ^ γ := by
          field_simp
  calc ENNReal.ofReal (|(f + g) x - (f + g) y| / ‖x - y‖ ^ γ)
      ≤ ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ γ + |g x - g y| / ‖x - y‖ ^ γ) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ γ)
          + ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ γ) :=
        ENNReal.ofReal_add (by positivity) (by positivity)
    _ ≤ holderSeminorm U γ f + holderSeminorm U γ g :=
        add_le_add (le_sSup ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩)
          (le_sSup ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩)

/-- **Hölder 半范数的齐次性**（LaTeX: `section-01.tex:369-376`）。 -/
theorem holderSeminorm_const_mul (U : Set (Euclid n)) (γ : ℝ) (c : ℝ) (f : Euclid n → ℝ) :
    holderSeminorm U γ (fun x => c * f x) = ENNReal.ofReal |c| * holderSeminorm U γ f := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro b ⟨a, ⟨x, hx, y, hy, hxy, ha⟩, rfl⟩
    subst ha
    calc ENNReal.ofReal (|c * f x - c * f y| / ‖x - y‖ ^ γ)
        = ENNReal.ofReal (|c| * (|f x - f y| / ‖x - y‖ ^ γ)) := by
          rw [show |c * f x - c * f y| / ‖x - y‖ ^ γ
            = |c| * (|f x - f y| / ‖x - y‖ ^ γ) by rw [← mul_sub, abs_mul]; ring]
      _ = ENNReal.ofReal |c| * ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ γ) :=
          ENNReal.ofReal_mul (abs_nonneg c)
      _ ≤ ENNReal.ofReal |c| * holderSeminorm U γ f :=
          mul_le_mul_of_nonneg_left (le_sSup ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩)
            zero_le
  · rw [holderSeminorm, ENNReal.mul_sSup]
    refine iSup₂_le fun b hb => ?_
    obtain ⟨r, hr, rfl⟩ := hb
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := hr
    calc ENNReal.ofReal |c| * ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ γ)
        = ENNReal.ofReal (|c| * (|f x - f y| / ‖x - y‖ ^ γ)) :=
          (ENNReal.ofReal_mul (abs_nonneg c)).symm
      _ = ENNReal.ofReal (|c * f x - c * f y| / ‖x - y‖ ^ γ) := by
          rw [show |c| * (|f x - f y| / ‖x - y‖ ^ γ)
            = |c * f x - c * f y| / ‖x - y‖ ^ γ by rw [← mul_sub, abs_mul]; ring]
      _ ≤ holderSeminorm U γ (fun z => c * f z) :=
          le_sSup ⟨_, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩

/-- **`iterDeriv` 在开集上对加法线性**。 -/
theorem iterDeriv_add_eqOn {k : ℕ} {U : Set (Euclid n)} (hU : IsOpen U)
    {u v : Euclid n → ℝ} (hu : ContDiffOn ℝ (k : ℕ∞) u U) (hv : ContDiffOn ℝ (k : ℕ∞) v U)
    {α : MultiIndex n} (hα : α.length ≤ k) :
    Set.EqOn (iterDeriv (u + v) α) (fun x => iterDeriv u α x + iterDeriv v α x) U := by
  induction α with
  | nil => intro x _; rfl
  | cons i is ih =>
      intro x hx
      have h2 : is.length + 1 ≤ k := by simpa only [List.length_cons] using hα
      have hlen : is.length ≤ k := by omega
      have hlt : is.length < k := by omega
      have hloc : iterDeriv (u + v) is =ᶠ[𝓝 x]
          (fun y => iterDeriv u is y + iterDeriv v is y) := by
        filter_upwards [IsOpen.mem_nhds hU hx] with y hy
        exact ih hlen hy
      have hdu : DifferentiableAt ℝ (iterDeriv u is) x := by
        have hcd := contDiffOn_iterDeriv hU hu is hlen
        have hne : (((k - is.length : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
          have hk0 : k - is.length ≠ 0 := by omega
          intro h
          exact hk0 (by exact_mod_cast h)
        exact (hcd.differentiableOn hne).differentiableAt (IsOpen.mem_nhds hU hx)
      have hdv : DifferentiableAt ℝ (iterDeriv v is) x := by
        have hcd := contDiffOn_iterDeriv hU hv is hlen
        have hne : (((k - is.length : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
          have hk0 : k - is.length ≠ 0 := by omega
          intro h
          exact hk0 (by exact_mod_cast h)
        exact (hcd.differentiableOn hne).differentiableAt (IsOpen.mem_nhds hU hx)
      have hfd : fderiv ℝ (fun y => iterDeriv u is y + iterDeriv v is y) x
          = fderiv ℝ (iterDeriv u is) x + fderiv ℝ (iterDeriv v is) x :=
        fderiv_add hdu hdv
      simp only [iterDeriv_cons]
      rw [hloc.fderiv_eq, hfd]
      simp

/-- **`iterDeriv` 在开集上与数乘交换**。 -/
theorem iterDeriv_const_mul_eqOn {k : ℕ} {U : Set (Euclid n)} (hU : IsOpen U)
    {u : Euclid n → ℝ} (hu : ContDiffOn ℝ (k : ℕ∞) u U) (c : ℝ) {α : MultiIndex n}
    (hα : α.length ≤ k) :
    Set.EqOn (iterDeriv (fun x => c * u x) α) (fun x => c * iterDeriv u α x) U := by
  induction α with
  | nil => intro x _; rfl
  | cons i is ih =>
      intro x hx
      have h2 : is.length + 1 ≤ k := by simpa only [List.length_cons] using hα
      have hlen : is.length ≤ k := by omega
      have hlt : is.length < k := by omega
      have hloc : iterDeriv (fun x => c * u x) is =ᶠ[𝓝 x] (fun y => c * iterDeriv u is y) := by
        filter_upwards [IsOpen.mem_nhds hU hx] with y hy
        exact ih hlen hy
      have hdu : DifferentiableAt ℝ (iterDeriv u is) x := by
        have hcd := contDiffOn_iterDeriv hU hu is hlen
        have hne : (((k - is.length : ℕ) : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
          have hk0 : k - is.length ≠ 0 := by omega
          intro h
          exact hk0 (by exact_mod_cast h)
        exact (hcd.differentiableOn hne).differentiableAt (IsOpen.mem_nhds hU hx)
      have hfd : fderiv ℝ (fun y => c * iterDeriv u is y) x
          = c • fderiv ℝ (iterDeriv u is) x :=
        fderiv_const_mul hdu c
      simp only [iterDeriv_cons]
      rw [hloc.fderiv_eq, hfd]
      simp

/-- **`u` 在 `U` 上恒为零 ⟹ 各阶导数在 `U` 上恒为零**（正定性「反之」方向所需）。 -/
theorem iterDeriv_eq_zero_of_eqOn_zero {U : Set (Euclid n)} (hU : IsOpen U)
    {u : Euclid n → ℝ} (hu : ∀ x ∈ U, u x = 0) (α : MultiIndex n) :
    ∀ x ∈ U, iterDeriv u α x = 0 := by
  induction α with
  | nil => intro x hx; exact hu x hx
  | cons i is ih =>
      intro x hx
      have hloc : iterDeriv u is =ᶠ[𝓝 x] (0 : Euclid n → ℝ) := by
        filter_upwards [IsOpen.mem_nhds hU hx] with y hy
        exact ih y hy
      simp only [iterDeriv_cons]
      rw [hloc.fderiv_eq]
      simp

/-- `UniformContinuousOnBdd` 的数乘封闭。 -/
theorem UniformContinuousOnBdd.const_mul {U : Set (Euclid n)} {f : Euclid n → ℝ} (c : ℝ)
    (hf : UniformContinuousOnBdd U f) : UniformContinuousOnBdd U (fun x => c * f x) := by
  intro R hR ε hε
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨1, one_pos, fun x _ y _ _ => by simpa using hε⟩
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨δ, hδ, hδ'⟩ := hf R hR (ε / |c|) (by positivity)
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    have h1 : |f x - f y| < ε / |c| := by
      have h2 := hδ' x hx y hy hxy
      rwa [Real.dist_eq] at h2
    rw [Real.dist_eq, show c * f x - c * f y = c * (f x - f y) by ring, abs_mul]
    calc |c| * |f x - f y| < |c| * (ε / |c|) := mul_lt_mul_of_pos_left h1 hcpos
      _ = ε := by field_simp

/-- **Step 1（行 345）：`C^{k,γ}(Ū)` 对加法封闭**。 -/
theorem MemCkGamma.add {k : ℕ} {γ : ℝ} {U : Set (Euclid n)} (hU : IsOpen U)
    {u v : Euclid n → ℝ} (hu : MemCkGamma k γ U u) (hv : MemCkGamma k γ U v) :
    MemCkGamma k γ U (u + v) := by
  refine ⟨⟨hu.1.1.add hv.1.1, ?_⟩, ?_⟩
  · intro α hα
    exact uniformContinuousOnBdd_congr
      (f := fun x => iterDeriv u α x + iterDeriv v α x) (g := iterDeriv (u + v) α)
      (fun x hx => (iterDeriv_add_eqOn hU hu.1.1 hv.1.1 hα hx).symm)
      ((hu.1.2 α hα).add (hv.1.2 α hα))
  · intro α hα
    exact holderOn_congr (fun x hx => iterDeriv_add_eqOn hU hu.1.1 hv.1.1 (le_of_eq hα) hx)
      ((hu.2 α hα).add (hv.2 α hα))

/-- **Step 1（行 367）：`C^{k,γ}(Ū)` 对数乘封闭**。 -/
theorem MemCkGamma.const_mul {k : ℕ} {γ : ℝ} {U : Set (Euclid n)} (hU : IsOpen U)
    {u : Euclid n → ℝ} (hu : MemCkGamma k γ U u) (c : ℝ) :
    MemCkGamma k γ U (fun x => c * u x) := by
  refine ⟨⟨hu.1.1.const_smul c, ?_⟩, ?_⟩
  · intro α hα
    exact uniformContinuousOnBdd_congr
      (f := fun x => c * iterDeriv u α x) (g := iterDeriv (fun x => c * u x) α)
      (fun x hx => (iterDeriv_const_mul_eqOn hU hu.1.1 c hα hx).symm)
      ((hu.1.2 α hα).const_mul c)
  · intro α hα
    exact holderOn_congr
      (fun x hx => iterDeriv_const_mul_eqOn hU hu.1.1 c (le_of_eq hα) hx)
      ((hu.2 α hα).const_mul c)

/-- **Step 2（行 360–365）：正定性**。`‖u‖_{C^{k,γ}} = 0 ⟺ u ≡ 0` 于 `U`。 -/
theorem MemCkGamma.step2_positive {k : ℕ} {γ : ℝ} {U : Set (Euclid n)} (hU : IsOpen U)
    {u : Euclid n → ℝ} : ckGammaNorm k γ U u = 0 ↔ ∀ x ∈ U, u x = 0 := by
  constructor
  · intro h
    have hsum1 : (∑ α ∈ listsUpTo (n := n) k, supNormOn U (iterDeriv u α)) = 0 := by
      have hle : (∑ α ∈ listsUpTo (n := n) k, supNormOn U (iterDeriv u α)) ≤ 0 := by
        rw [← h, ckGammaNorm]
        exact le_self_add
      exact le_antisymm hle zero_le
    intro x hx
    have hnil : supNormOn U (iterDeriv u ([] : MultiIndex n)) = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum1) [] (mem_listsUpTo.mpr (Nat.zero_le k))
    have hle : ENNReal.ofReal |u x| ≤ 0 := by
      rw [← hnil, supNormOn]
      exact le_iSup (fun y : U => ENNReal.ofReal |u y.1|) ⟨x, hx⟩
    have habs : |u x| ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hle zero_le)
    exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
  · intro h
    rw [ckGammaNorm]
    have h1 : ∀ α : MultiIndex n, supNormOn U (iterDeriv u α) = 0 := by
      intro α
      refine le_antisymm ?_ zero_le
      rw [supNormOn]
      refine iSup_le fun x => ?_
      rw [iterDeriv_eq_zero_of_eqOn_zero hU h α x.1 x.2]
      simp
    have h2 : ∀ α : MultiIndex n, holderSeminorm U γ (iterDeriv u α) = 0 := by
      intro α
      refine le_antisymm ?_ zero_le
      rw [holderSeminorm]
      refine sSup_le ?_
      rintro b ⟨a, ⟨x, hx, y, hy, hxy, ha⟩, rfl⟩
      subst ha
      rw [iterDeriv_eq_zero_of_eqOn_zero hU h α x hx,
        iterDeriv_eq_zero_of_eqOn_zero hU h α y hy]
      simp
    simp only [h1, h2, Finset.sum_const_zero, add_zero]

/-- **Step 3（行 367–376）：齐次性**。`‖λu‖ = |λ| ‖u‖`。 -/
theorem MemCkGamma.step3_homogeneous {k : ℕ} {γ : ℝ} {U : Set (Euclid n)} (hU : IsOpen U)
    {u : Euclid n → ℝ} (hu : ContDiffOn ℝ (k : ℕ∞) u U) (c : ℝ) :
    ckGammaNorm k γ U (fun x => c * u x) = ENNReal.ofReal |c| * ckGammaNorm k γ U u := by
  rw [ckGammaNorm, ckGammaNorm, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun α hα => ?_
    exact (supNormOn_congr (fun x hx =>
      iterDeriv_const_mul_eqOn hU hu c (mem_listsUpTo.mp hα) hx)).trans
      (supNormOn_const_mul U c _)
  · refine Finset.sum_congr rfl fun α hα => ?_
    have hαk : α.length ≤ k := mem_listsUpTo.mp (Finset.mem_filter.mp hα).1
    exact (holderSeminorm_congr (fun x hx =>
      iterDeriv_const_mul_eqOn hU hu c hαk hx)).trans
      (holderSeminorm_const_mul U γ c _)

/-- **Step 4（行 378–397）：三角不等式**。‖u+v‖ ≤ ‖u‖ + ‖v‖。 -/
theorem MemCkGamma.step4_triangle {k : ℕ} {γ : ℝ} {U : Set (Euclid n)} (hU : IsOpen U)
    {u v : Euclid n → ℝ} (hu : ContDiffOn ℝ (k : ℕ∞) u U) (hv : ContDiffOn ℝ (k : ℕ∞) v U) :
    ckGammaNorm k γ U (u + v) ≤ ckGammaNorm k γ U u + ckGammaNorm k γ U v := by
  have h1 : (∑ α ∈ listsUpTo (n := n) k, supNormOn U (iterDeriv (u + v) α))
      ≤ (∑ α ∈ listsUpTo (n := n) k, supNormOn U (iterDeriv u α))
        + (∑ α ∈ listsUpTo (n := n) k, supNormOn U (iterDeriv v α)) := by
    calc (∑ α ∈ listsUpTo (n := n) k, supNormOn U (iterDeriv (u + v) α))
        ≤ ∑ α ∈ listsUpTo (n := n) k,
            (supNormOn U (iterDeriv u α) + supNormOn U (iterDeriv v α)) := by
          refine Finset.sum_le_sum fun α hα => ?_
          exact (supNormOn_congr (fun x hx =>
            iterDeriv_add_eqOn hU hu hv (mem_listsUpTo.mp hα) hx)).trans_le
            (supNormOn_add_le U _ _)
      _ = _ + _ := Finset.sum_add_distrib
  have h2 : (∑ α ∈ (listsUpTo (n := n) k).filter (fun α => α.length = k),
        holderSeminorm U γ (iterDeriv (u + v) α))
      ≤ (∑ α ∈ (listsUpTo (n := n) k).filter (fun α => α.length = k),
          holderSeminorm U γ (iterDeriv u α))
        + (∑ α ∈ (listsUpTo (n := n) k).filter (fun α => α.length = k),
          holderSeminorm U γ (iterDeriv v α)) := by
    calc (∑ α ∈ (listsUpTo (n := n) k).filter (fun α => α.length = k),
          holderSeminorm U γ (iterDeriv (u + v) α))
        ≤ ∑ α ∈ (listsUpTo (n := n) k).filter (fun α => α.length = k),
            (holderSeminorm U γ (iterDeriv u α) + holderSeminorm U γ (iterDeriv v α)) := by
          refine Finset.sum_le_sum fun α hα => ?_
          have hαk : α.length ≤ k := mem_listsUpTo.mp (Finset.mem_filter.mp hα).1
          exact (holderSeminorm_congr (fun x hx =>
            iterDeriv_add_eqOn hU hu hv hαk hx)).trans_le
            (holderSeminorm_add_le U γ _ _)
      _ = _ + _ := Finset.sum_add_distrib
  rw [ckGammaNorm, ckGammaNorm, ckGammaNorm]
  calc _ ≤ ((∑ α ∈ listsUpTo (n := n) k, supNormOn U (iterDeriv u α))
          + (∑ α ∈ listsUpTo (n := n) k, supNormOn U (iterDeriv v α)))
        + ((∑ α ∈ (listsUpTo (n := n) k).filter (fun α => α.length = k),
            holderSeminorm U γ (iterDeriv u α))
          + (∑ α ∈ (listsUpTo (n := n) k).filter (fun α => α.length = k),
            holderSeminorm U γ (iterDeriv v α))) := add_le_add h1 h2
    _ = _ := by ac_rfl

/-- **`C^{k,γ}(Ū)` 是赋范线性空间**（LaTeX: `section-01.tex:345-397`）。 -/
theorem MemCkGamma.norm_axioms {k : ℕ} {γ : ℝ} {U : Set (Euclid n)} (hU : IsOpen U) :
    (∀ u : Euclid n → ℝ, ckGammaNorm k γ U u = 0 ↔ ∀ x ∈ U, u x = 0) ∧
      (∀ (u : Euclid n → ℝ), ContDiffOn ℝ (k : ℕ∞) u U → ∀ c : ℝ,
        ckGammaNorm k γ U (fun x => c * u x) = ENNReal.ofReal |c| * ckGammaNorm k γ U u) ∧
      (∀ (u v : Euclid n → ℝ), ContDiffOn ℝ (k : ℕ∞) u U → ContDiffOn ℝ (k : ℕ∞) v U →
        ckGammaNorm k γ U (u + v) ≤ ckGammaNorm k γ U u + ckGammaNorm k γ U v) :=
  ⟨fun _ => MemCkGamma.step2_positive hU,
    fun _ hu c => MemCkGamma.step3_homogeneous hU hu c,
    fun _ _ hu hv => MemCkGamma.step4_triangle hU hu hv⟩

/-! ## 偏离清单（⚠ 项，逐条对应 `FIDELITY.md` 第四节）

### A. 陈述层（与笔记不逐字一致，但等价或为编码选择）

**A1. 环境 3（`align:ch05-holder`，行 67）**：笔记写 `C ∈ ℝ`，Lean 的 `HolderOn` 写 `0 ≤ C`。
*类型：编码选择（等价）*。若 `C < 0`，由 `‖x-y‖^γ ≥ 0` 得 `x ≠ y` 时 `|u x - u y| ≤ 0`，
故 `u` 在 `U` 上为常数，此时 `C = 0` 亦满足；反之 `0 ≤ C` 强于 `C ∈ ℝ` 但无损。

**A2. 环境 17（行 399–402，`\eqref{eq:holder-cauchy}`）**：笔记假设「`{u_m}` 是 `C^{k,γ}` 中的
Cauchy 列」，即 `‖u_m - u_l‖_{C^{k,γ}} < ε`；Lean 按范数定义**展开**为 `hcauchy`（`sup` 部分）与
`hcauchyH`（`k` 阶导数的 Hölder 半范数部分），结论也按两个求和项展开（行 463–465）。
*类型：编码选择*。理由：`ckGammaNorm` 取 `ℝ≥0∞` 值（`sSup` 定义），「`< ε`」需先 `toReal`；
展开形式与笔记的逐项估计逐字对应。

**A3. 环境 12（行 248）**：笔记结论是「在 `U` 的任意紧子集上都是 Lipschitz 连续的」；Lean 给出
「对每点 `x₀ ∈ U` 存在一个球，在该球上 Lipschitz」（`exists_lipschitzOn_ball_of_length_lt`）。
*类型：等价（弱形式）*。由「每点有球」+ 紧集用有限个球覆盖即可得笔记的结论，该拼接未写出。

**A4. 环境 9 的 (a)(b)**：笔记的连续性与不可微性两条，本文件未重复声明，而是引用本工程
`Holder/Ch05HolderExamples.lean` 中按同一路线证明的 `gammaSin_continuousAt_zero`（夹逼）与
`gammaSin_not_differentiableAt`（差商沿 `t_k = 1/(π/2+2πk)` 发散）。环境 9 (c) 的四情形
在本文件中完整实现（`gammaSinE_key`，四支对应笔记的四个 `align*` 块）。

**A5. 环境 13 的四个结论**：引用本工程 `Holder/Ch05HolderExamples.lean` 的
`holderOn_unitInterval_id`、`holderSeminorm_unitInterval_id`、
`holderOn_unitInterval_sqrt_add`、`holderSeminorm_unitInterval_sqrt_add`（同一路线：
`|x-y|^{1/2} ≤ 1` 给归属，`δ` 参数族取下界）。环境 7 的 `abs_rpow_sub_abs_rpow_le`
（= 笔记 `\eqref{eq:ch05-幂函数Holder估计}`）同样引用
`WeakDeriv/Ch05Gamma.lean` 的同名定理。

### B. 证明路线替换（结论已证，但用的不是笔记字面上的那一步）

**B1. 环境 12（行 230–238）**：笔记用**微积分基本定理 + 链式法则**的显式积分
`D^β u(x) - D^β u(y) = ∫₀¹ (d/dt)D^β u(y+t(x-y))dt`；Lean 用 mathlib 的
`Convex.norm_image_sub_le_of_norm_fderiv_le`（中值不等式）。该引理在 mathlib 中的证明正是
沿线段对 `t ↦ f(y+t(x-y))` 用 FTC 并复合链式法则，故两者是同一论证的打包/展开形式；
链式法则的系数由 `norm_fderiv_iterDeriv_le` 显式给出。

**B2. 环境 17 Step 6（行 421–435）**：笔记用**微积分基本定理 + Lebesgue 积分的平均连续性**
证明 `D_i u = v_i`；Lean 用 mathlib 的 `hasFDerivAt_of_tendstoUniformlyOn`
（「一致收敛极限的导数 = 导数的极限」，其证明即 FTC + 链式法则），再用
`fderiv_iterDeriv_eq_sum`/`norm_fderiv_iterDeriv_le` 完成「逐次应用同样的论证」。

**B3. 环境 17 Step 5（行 405–409）**：笔记直接引用「`C(\overline U)` 在一致范数下是 Banach 空间」；
Lean 未构造 `C(\overline U)` 的完备空间结构，而是用「逐点极限（`ℝ` 完备）+ 一致 Cauchy
⟹ 一致收敛」（`MemCkGamma.step5_uniform`），这是同一条 `ε/3` 论证的展开。

**B4. 环境 7(c)（行 122–126）：`u'(x) → +∞` ⟹「在原点不可微」是一处跳步**。
笔记由 `x>0` 时 `u'(x) = γx^{γ-1} → +∞` 断言「这意味着该函数在 `x=0` 处的导数趋于无穷大，
因此它在原点不可微」。一般地这个推理**不成立**：`f(x) = x² sin(1/x²)`（`f(0)=0`）在 `0`
处可微（`f'(0) = 0`），但 `f'(x) = 2x sin(1/x²) - (2/x)cos(1/x²)`（`x ≠ 0`）在 `0` 的任何
邻域内无界。*类型：证明缺步（B）*。结论 `u ∉ C^1(\overline U)` 仍真，两条能走通的修正：

1. **差商路线**：`(u(t)-u(0))/t = t^{γ-1} → +∞`（`t → 0⁺`），故差商极限不存在，
   `u` 在 `0` 处不可微 —— 而 `C^1(\overline U)` 要求在 `0 ∈ U` 处可微。
2. **一致连续性路线**（本文件的实现，`abs_rpow_not_memCkClosure_one`）：
   `u ∈ C^1(\overline U)` ⟹ `u'` 在 `U` 的每个有界子集上一致连续 ⟹ `u'` 在 `U` 上有界；
   但 `u'(t•e₀) = γt^{γ-1} → +∞`，矛盾。

两条都用到笔记算出的 `u'(x) = γx^{γ-1}`，故仍是对笔记论证的忠实补全。

### C. 缺口（本轮未实现，如实登记）

**C1. 环境 17 Step 1–4（行 345–397）：线性空间与范数公理 —— 已补齐（本轮）**。
补在文件末尾「补充」节：`iterDeriv_add_eqOn`、`iterDeriv_const_mul_eqOn`（`fderiv_add` /
`fderiv_const_mul` 对多重指标归纳）、`supNormOn_add_le`、`supNormOn_const_mul`、
`holderSeminorm_add_le`、`holderSeminorm_const_mul`（`ENNReal` 上的 `iSup_add_le` 与
`ENNReal.mul_iSup`/`ENNReal.mul_sSup`）、`MemCkGamma.add`/`MemCkGamma.const_mul`（线性空间）、
`MemCkGamma.step2_positive`/`step3_homogeneous`/`step4_triangle`，组装为
`MemCkGamma.norm_axioms`。**已无缺口**。

**C2. 环境 7 (c)（行 126）：`u ∉ C^1(\overline U)` —— 已补齐（本轮）**。
补在文件末尾「补充」节：`iterDeriv_abs_rpow` 由链式法则（`HasFDerivAt.comp_hasDerivAt`，
沿直线 `t ↦ t • e₀`）算出 `iterDeriv u [0] x = γ (x_0)^{γ-1}`（`x_0 > 0`）；
`abs_rpow_not_memCkClosure_one` 按笔记论证「一致连续 ⟹ 有界，而 `γt^{γ-1} → +∞`」：
取 `ε = 1` 得 `δ`，两点 `t • e₀`、`(t+η) • e₀`（`η = min (δ/2) (1/2)`）距离 `η < δ`，
一致连续性给出 `|u' - u'| < 1`，而 `t → 0⁺` 时该差 `→ +∞`，矛盾。**已无缺口**。

**C3. 环境 5 的「⟺」**：已按 `UniformContinuousOn`（`U` 上整体一致连续）陈述并证明；
注意本工程 `C(\overline U)` 用的是 `UniformContinuousOnBdd`（有界子集上一致连续），
两者在 `U` 有界时一致，本文件的 `ω_u` 定理用的是前者（与笔记第 83 行的「一致连续」一致）。

## 状态汇总

| 环境 | 状态 |
|---|---|
| 1 | 定义完成；末句「唯一连续延拓」完成 |
| 2 | Cauchy 像、极限存在、唯一性（证法一）、边界延拓及其连续性 全部完成 |
| 3 | 定义（`HolderOn`），⚠A1 |
| 4 | 说明性，无声明 |
| 5 | 连续模定义 + 单调 + ⟺ 一致连续 + `≤ Cδ^γ` 全部完成 |
| 6 | (i) `γ>1 ⟹ 常数` 完成；(ii) 说明性 |
| 7 | (a) Hölder、(b) 不可微、(c) `∉ C^1` 全部完成（C2 已补齐） |
| 8 | 与环境 6 重复，说明性 |
| 9 | (c) 四情形完整；(a)(b) 引用（⚠A4） |
| 10 | 说明性 |
| 11 | 三个范数定义 + Hölder 范数展开 |
| 12 | 基础情形 + 归纳 + Hölder 化完成（⚠A3、⚠B1） |
| 13 | 引用（⚠A5） |
| 14 | 说明性 |
| 15 | 定义（`MemCkGamma`） |
| 16 | 说明性 |
| 17 | Step 1–4 完成（`MemCkGamma.norm_axioms`）；Step 5–8 完成（`MemCkGamma.banach_of_cauchy`） |
-/

end LeanProject.PDE
