import Mathlib

/-!
# `L^p` 完备性包装：`eLpNorm`-Cauchy 列有 `MemLp` 极限

对应 LaTeX：`Chapter-05/section-02.tex` 中 `proposition:ch05-Winftyp` 的 (1)
（`W^{∞,p}(U)` 的完备性，`\label{proposition:ch05-Winftyp-1}`）所依赖的
**`L^p` 完备性**这一层。

## 为什么需要这一层

命题 5.6 (1) 的完备性证明路线是：`d`-Cauchy 列 ⟹ 各阶弱导数在 `L^p(U)` 中 Cauchy ⟹
用 `L^p` 完备性取出极限函数。Mathlib 已有 `MeasureTheory.Lp` 的 `CompleteSpace`
（`MeasureTheory.Lp.instCompleteSpace`），但它的用法是「`Lp` 中的 Cauchy 列收敛」，
而我们的输入是**函数列** `f : ℕ → α → ℝ` 满足 `eLpNorm (f m - f n) p μ` 任意小。

本文件把这两端接起来：

* `exists_memLp_tendsto_eLpNorm_of_cauchy`：若 `∀ n, MemLp (f n) p μ` 且
  `eLpNorm (f m - f n) p μ` 是 Cauchy（`∃ N` 形式），则存在 `g` 使
  `MemLp g p μ` 且 `eLpNorm (f n - g) p μ → 0`（**整列**收敛，不需要取子列）。
* `exists_memLp_tendsto_eLpNorm_of_cauchy_ae`：同上，但 Cauchy 条件写成
  `∀ᶠ m, ∀ᶠ n` 的形式（这是 `d`-Cauchy 经各项估计后自然得到的形状）。

对 `1 ≤ p`（含 `p = ∞`）统一成立：`p = ∞` 时 `eLpNorm` 是本质上确界，
`MemLp.cauchy_complete_eLpNorm` 本身已处理该情形；`p = 0` 被 `1 ≤ p` 排除。

## 主要工具

* `MemLp.toLp`：把函数送到 `Lp` 类；
* `MeasureTheory.Lp.instCompleteSpace`：`Lp ℝ p μ` 完备；
* `Lp.tendsto_Lp_iff_tendsto_eLpNorm''`：`Lp` 收敛 ⟺ `eLpNorm` 差收敛；
* `Lp.dist_def`：`Lp` 中的距离就是差的 `eLpNorm` 的 `toReal`。
-/

set_option linter.style.haveILetI false

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}

/-- **`L^p` 完备性包装（`∃ N` 形式）**：若 `f` 各项属于 `L^p`，且
`eLpNorm (f m - f n) p μ` 满足 Cauchy 条件，则存在 `MemLp` 函数 `g` 使
`eLpNorm (f n - g) p μ → 0`。

证明：由 `Lp.dist_def`，`f` 在 `Lp` 中的像 `n ↦ (hf n).toLp (f n)` 是 Cauchy 列；
由 `Lp` 的完备性取极限 `gLp`，再用 `Lp.tendsto_Lp_iff_tendsto_eLpNorm''` 把
`Lp` 收敛翻译回 `eLpNorm` 收敛。 -/
theorem exists_memLp_tendsto_eLpNorm_of_cauchy {f : ℕ → α → ℝ} (hp : 1 ≤ p)
    (hf : ∀ n, MemLp (f n) p μ)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ n : ℕ, N ≤ n →
      eLpNorm (f m - f n) p μ < ENNReal.ofReal ε) :
    ∃ g : α → ℝ, MemLp g p μ ∧ Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
  classical
  haveI : Fact (1 ≤ p) := ⟨hp⟩
  -- 第一步：`Lp` 中的像是 Cauchy 列
  have hcs : CauchySeq (fun n => (hf n).toLp (f n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [MeasureTheory.Lp.dist_def]
    have hcoe : ⇑((hf m).toLp (f m)) - ⇑((hf n).toLp (f n)) =ᵐ[μ] f m - f n :=
      ((hf m).coeFn_toLp).sub ((hf n).coeFn_toLp)
    rw [eLpNorm_congr_ae hcoe]
    exact (ENNReal.lt_ofReal_iff_toReal_lt ((hf m).sub (hf n)).eLpNorm_lt_top.ne).mp
      (hN m hm n hn)
  -- 第二步：取 `Lp` 极限
  obtain ⟨gLp, hgLp⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨⇑gLp, Lp.memLp gLp, ?_⟩
  -- 第三步：把 `Lp` 收敛翻译成 `eLpNorm` 收敛
  have hgLp' : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 ((Lp.memLp gLp).toLp ⇑gLp)) := by
    simpa only [Lp.toLp_coeFn] using hgLp
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf ⇑gLp (Lp.memLp gLp)).mp hgLp'

/-- **`L^p` 完备性包装（`∀ᶠ` 形式）**：Cauchy 条件写成
`∀ᶠ m in atTop, ∀ᶠ n in atTop, eLpNorm (f m - f n) p μ < ε`。

由 `eLpNorm` 的三角不等式（`eLpNorm_add_le`）把「两两最终接近」升级为
「存在公共的 `N`」：若对 `m`、`n` 分别有阈值 `M m`、`M n`，取
`M := max (M m) (M n)` 即可用两次三角不等式得到 `ε`。 -/
theorem exists_memLp_tendsto_eLpNorm_of_cauchy_ae {f : ℕ → α → ℝ} (hp : 1 ≤ p)
    (hf : ∀ n, MemLp (f n) p μ)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      eLpNorm (f m - f n) p μ < ENNReal.ofReal ε) :
    ∃ g : α → ℝ, MemLp g p μ ∧ Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
  classical
  refine exists_memLp_tendsto_eLpNorm_of_cauchy hp hf ?_
  intro ε hε
  simp only [eventually_atTop] at hc
  obtain ⟨N, hN⟩ := hc (ε / 2) (by linarith)
  refine ⟨N, fun m hm n hn => ?_⟩
  obtain ⟨Mm, hMm⟩ := hN m hm
  obtain ⟨Mn, hMn⟩ := hN n hn
  set M := max Mm Mn with hM
  have h1 : eLpNorm (f m - f M) p μ < ENNReal.ofReal (ε / 2) := hMm M (le_max_left _ _)
  have h2 : eLpNorm (f M - f n) p μ < ENNReal.ofReal (ε / 2) := by
    rw [show f M - f n = -(f n - f M) by funext x; simp only [Pi.sub_apply, Pi.neg_apply]; ring,
      eLpNorm_neg]
    exact hMn M (le_max_right _ _)
  have htri : eLpNorm (f m - f n) p μ ≤
      eLpNorm (f m - f M) p μ + eLpNorm (f M - f n) p μ := by
    have hEq : f m - f n = (f m - f M) + (f M - f n) := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [hEq]
    exact eLpNorm_add_le hp
  refine lt_of_le_of_lt htri ?_
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    rw [show ε / 2 + ε / 2 = ε by ring]
  exact lt_of_lt_of_le (ENNReal.add_lt_add h1 h2) (le_of_eq hsum)

end LeanProject.PDE
