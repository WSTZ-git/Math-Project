import MathNote.PDE.Ch05.S02_WeakDeriv
import MathNote.PDE.Ch05.S02b_WkpByParts
import MathNote.PDE.WeakDeriv.Ch05DensePoleSeries

/-!
# §2 环境 15：稠密极点奇异函数

对应 LaTeX：`contents/Chapter-05/section-02.tex:1038-1281`，
`\label{example:ch05-稠密点奇异}`：

> 设 `{r_k}_{k=1}^∞` 为 `U = B⁰(0,1)` 的一个可数稠密子集。写
> `u(x) = ∑_{k=1}^∞ 2^{-k} |x - r_k|^{-α}`（`x ∈ U`）。
> 则当 `0 < α < (n-p)/p` 时，有 `u ∈ W^{1,p}(U)`，但 `u` 在 `U` 的每个开子集上都无界。

笔记的证明（行 1048–1281）分五步：

1. **级数几乎处处收敛且和属于 `L^p`**（行 1067–1134）：`‖f_k‖_{L^p} ≤ C_0`（极坐标），
   Minkowski 给出 `‖u_m‖_{L^p} ≤ C_0`；`u_m` 单调递增，Levi 定理给出 `∫ w^p ≤ C_0^p`，
   故 `w < ∞` a.e.；去掉零测集 `N` 取代表元 `u`，控制收敛给出 `u_m → u` 于 `L^p`。
2. **每个 `f_k` 的弱梯度**（行 1136–1178）：平移 + 伸缩 `x = r_k + 2y` 化到
   `example:ch05-径向奇异` 的 `h(y) = |y|^{-α}`；链式法则给出
   `g_k(x) = -α (x-r_k)|x-r_k|^{-α-2}`。
3. **`g_k` 的 `L^p` 界**（行 1180–1201）：同样的平移 + 极坐标，常数 `C_1` 与 `k` 无关。
4. **`v_m = ∑_{k≤m} 2^{-k} g_k` 的 Cauchy 性与极限 `v`**（行 1202–1221）：
   Minkowski 给 `‖v_ℓ - v_m‖ ≤ C_1 2^{-m}`，`L^p` 完备性给极限。
5. **`v` 是 `u` 的弱导数**（行 1223–1256）：对每个 `m` 有过极限的恒等式，Hölder 控制；
   最后 **每个非空开子集上无界**（行 1258–1280）：取 `r_m ∈ V`，沿 `x → r_m` 发散。

本文件的陈述用这些内容的形式化版本 `example_ch05_densePole`
（`WeakDeriv/Ch05DensePoleSeries.lean`，逐句对应上述五步，其中第 5 步的
「过极限」用有限测度上 `L^p ⊆ L^1` 代替 Hölder，结论相同）。
`u` 取笔记行 1113–1118 的代表元 `poleU`（在零测集 `N` 上取 `0`），
并用「部分和 `u_m` 几乎处处收敛到 `u`」表达「`u` 等于题设级数」。
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal BigOperators

namespace LeanProject.PDE

variable {n : ℕ}

/-- **`\label{example:ch05-稠密点奇异}`**（`section-02.tex:1038-1044`）：

设 `r_k` 是 `U = B⁰(0,1)` 的可数稠密子集（即 `U` 中每点都在 `{r_k}` 的闭包内），
`α > 0`、`1 ≤ p`、`(α+1)p < n`。则存在 `u`，使

* `u` 是部分和 `∑_{k≤m} 2^{-k}|x-r_k|^{-α}` 的几乎处处极限（即题设级数的和）；
* `u ∈ W^{1,p}(U)`（笔记载体 `MemWkp`）；
* `u` 在 `U` 的每个非空开子集上无界。

条件 `(α+1)p < n` 与笔记的 `0 < α < (n-p)/p` 等价（`α > 0`、`p ≥ 1` 时）。 -/
theorem example_ch05_densePoleSeries [NeZero n]
    {r : ℕ → EuclideanSpace ℝ (Fin n)} {α p : ℝ}
    (hdense : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      x ∈ closure (Set.range r))
    (hr : ∀ k, r k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hα : 0 < α) (hp : 1 ≤ p) (hαp : (α + 1) * p < (n : ℝ)) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)),
        Tendsto (fun m => polePartial r α m x) atTop (𝓝 (u x))) ∧
      MemWkp (ENNReal.ofReal p) 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) u ∧
      (∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V →
        V ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 → V.Nonempty →
        ∀ M : ℝ, ∃ x ∈ V, M < u x) := by
  classical
  set U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    with hUdef
  -- `p` 的 `ℝ≥0∞` 版本及其基本性质
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hPtop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hPtoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  -- 笔记行 1049–1052：`α p < (α+1) p < n`
  have hαp' : (α + 1) * (ENNReal.ofReal p).toReal < (n : ℝ) := by
    rw [hPtoReal]; exact hαp
  have hαp : α * (ENNReal.ofReal p).toReal < (n : ℝ) := by
    rw [hPtoReal]
    nlinarith
  -- 笔记「稠密子集」的 `ε` 形式
  have hdense' : ∀ x ∈ U, ∀ ε > 0, ∃ k, dist (r k) x < ε := by
    intro x hx ε hε
    have hmem : x ∈ closure (Set.range r) := hdense x hx
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨y, ⟨k, rfl⟩, hxy⟩ := hmem ε hε
    exact ⟨k, by simpa only [dist_comm] using hxy⟩
  have hUmeas : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hUsub : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := subset_rfl
  -- 主结论（五步的汇编）
  obtain ⟨hwkp, hunbdd⟩ :=
    example_ch05_densePole (U := U) (r := r) hUmeas hdense' hUsub hr hα hP1 hPtop hαp'
  -- 级数几乎处处收敛到 `poleU`
  have hconv : ∀ᵐ x ∂(volume.restrict U),
      Tendsto (fun m => polePartial r α m x) atTop (𝓝 (poleU U r α x)) :=
    tendsto_polePartial_ae hUmeas hUsub hr hα hP1 hPtop hαp
  -- `MemLloc`：`[]` 阶的 `L^p` 归属
  have hmemLp : MemLp (poleU U r α) (ENNReal.ofReal p) (volume.restrict U) := by
    obtain ⟨g, hg, hgLp⟩ := hwkp [] (Nat.zero_le 1)
    have hgu : g = poleU U r α := hg
    rwa [hgu] at hgLp
  have hLloc : MemLloc U (poleU U r α) :=
    ext_locallyIntegrableOn_of_memLp hmemLp hP1
  exact ⟨poleU U r α, hconv, ⟨hLloc, hwkp⟩, hunbdd⟩

end LeanProject.PDE
