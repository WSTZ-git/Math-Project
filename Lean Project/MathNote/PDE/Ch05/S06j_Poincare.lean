import MathNote.PDE.Ch05.S06_SobolevIneq

/-!
# 第 5 章 §5.6 `corollary:ch05-Poincare不等式`

对应 LaTeX：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-06.tex`
第 452–517 行（`\begin{corollary}[Poincaré不等式]` 在 452–458 行，`\begin{proof}...\end{proof}` 在 459–517 行）。

## 环境清单

`section-06.tex` 中本文件负责的环境只有一条：

| LaTeX 行号 | 环境 | Lean 声明 | 状态 |
|---|---|---|---|
| 452–517 | `corollary:ch05-Poincare不等式` | `s06_poincareInequality` | ✅ 本文件 |

该推论在 `S06_SobolevIneq.lean` 的环境清单里**缺失**（`grep -rn 'corollary:ch05-Poincare'`
在整个 `MathNote/PDE/` 下无命中）：它是 §5.6 中唯一没有 Lean 对应物的命题。

## 与笔记的对应

笔记陈述（第 452–458 行）：

```
设 $n\geqslant2$，$U\subset\mathbb{R}^n$ 为有界开集，$1\leqslant q<+\infty$。则存在常数
$C=C(q,n,U)$，使得
  ‖u‖_{L^q(U)} ≤ C‖Du‖_{L^q(U)},  ∀u∈W^{1,q}_0(U).
当 $q\geqslant n$ 时，上式中的常数可取为 $C=C(q,n)|U|^{1/n}$，
其中 $C(q,n)$ 只依赖于 $q$ 与 $n$。
```

笔记证明（第 459–517 行）分两支：

1. `1 ≤ q < n`：在 `theorem:ch05-W1p0估计` 中取 `p = q`；
2. `q ≥ n`：令 `p = nq/(n+q)`，则 `n/2 ≤ p < n`、`p* = q`、`1/p - 1/q = 1/n`；
   先用 Hölder 把 `‖Du‖_{L^p(U)}` 换成 `|U|^{1/n}‖Du‖_{L^q(U)}`，
   再用 `theorem:ch05-W1p0估计`（目标指数取 `p* = q`），合并即得。

## 陈述约定（与 §5.6 的其余定理一致）

* `‖u‖_{L^q(U)}` ↔ `eLpNorm u (ENNReal.ofReal q) (volume.restrict U)`；
* `‖Du‖_{L^q(U)}` ↔ `sobolevIneq.weakGradENorm (ENNReal.ofReal q) U u hu.toMemWkpOn`
  （逐坐标弱导数的 `L^q` 半范数之和；弱导数无典范代表，只能如此，
  与 `s06_w1p0_estimate` 的口径完全相同）；
* 「`C` 只依赖于 `q` 与 `n`」↔ 存在**不依赖 `U`** 的常数，即把 `U` 放在 `∃ C` 的右边
  （`∀ U, … ≤ C(q,n)|U|^{1/n}‖Du‖`）。这是 Lean 中唯一能忠实表达「常数与 `U` 无关」的写法：
  若把 `U` 留在左边，`C` 就可以偷藏 `U` 的依赖，第二句会退化为第一句的重言式。
  尖锐常数写成显式函数 `s06PoincareSharpConst n q = q(n-1)/n`（正是
  `p(n-1)/(n-p)` 在 `p = nq/(n+q)` 处的值），使依赖关系在语法上可见。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、尖锐常数 `C(q,n)` -/

/-- **尖锐常数** `C(q,n) := q(n-1)/n`。

它等于 GNS 常数 `p(n-1)/(n-p)` 在 `p = nq/(n+q)` 处的值：
此时 `n - p = n²/(n+q)`，故 `p(n-1)/(n-p) = q(n-1)/n`。只依赖 `q` 与 `n`，与 `U` 无关。 -/
noncomputable def s06PoincareSharpConst (n : ℕ) (q : ℝ) : ℝ := q * ((n : ℝ) - 1) / (n : ℝ)

/-- `s06PoincareSharpConst n q ≥ 0`（`2 ≤ n`、`1 ≤ q`）。 -/
theorem s06PoincareSharpConst_nonneg {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 ≤ q) :
    0 ≤ s06PoincareSharpConst n q := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : 0 ≤ q * ((n : ℝ) - 1) :=
    mul_nonneg (le_trans zero_le_one hq) (by linarith)
  exact div_nonneg h1 hn0.le

/-- `c₁ * Σ_i (f i * c₂) = c₁ * c₂ * Σ_i f i`（`ℝ≥0∞` 中的纯乘法重排）。 -/
theorem s06_mul_sum_mul {ι : Type*} (s : Finset ι) (c₁ c₂ : ℝ≥0∞) (f : ι → ℝ≥0∞) :
    c₁ * ∑ i ∈ s, f i * c₂ = c₁ * c₂ * ∑ i ∈ s, f i := by
  conv_lhs => rw [← Finset.sum_mul, ← mul_assoc, mul_right_comm]

/-! ## 二、`q ≥ n` 的尖锐估计（`U` 无关常数）

这一节把笔记第 459–517 行中 `q ≥ n` 的一支完整译成 Lean。笔记直接对 `u` 用
`theorem:ch05-W1p0估计`；本库的 `s06_w1p0_estimate` 以 `MemWkp0On (ofReal p) 1 U u`
为载体，而从 `MemWkp0On (ofReal q) 1 U u`（`q ≥ n > p`）到 `MemWkp0On (ofReal p) 1 U u`
需要「指数下降」引理。本文件改走等价路线：**把 GNS 用在 `W^{1,q}_0` 定义里的
试验函数列 `uₘ` 上**，再对 `m → ∞` 用 Fatou 型极限
（`sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le`）。这与笔记是同一条论证
（笔记的 `u` 换成 `uₘ`，极限过程补出），且顺带得到 `U` 无关的常数。

逐步对应（`uₘ` 是 `hu : MemWkp0On (ofReal q) 1 U u` 给出的试验函数列）：

* 笔记「Hölder：`‖Du‖_{L^p(U)} ≤ |U|^{1/n}‖Du‖_{L^q(U)}`」↔ `hholder`；
* 笔记「`‖u‖_{L^q} ≤ C(p,n)‖Du‖_{L^p}`」↔ 对每个 `m` 用 GNS（`hstep` 的第一步）；
* 笔记「合并两式」↔ `hstep` 的 `calc`；
* 笔记未写、但极限过程必需的一步（把 `uₘ` 换成 `u`）↔ `hmain`（Fatou）。 -/

/-- **`q ≥ n` 时的 Poincaré 估计，尖锐常数**：

`‖u‖_{L^q(U)} ≤ C(q,n)|U|^{1/n}‖Du‖_{L^q(U)}`，`C(q,n) = q(n-1)/n` 与 `U` 无关。

即笔记 `corollary:ch05-Poincare不等式` 的第二句（`section-06.tex` 第 457 行）。 -/
theorem s06_poincareSharp {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq1 : 1 ≤ q) (hqn : (n : ℝ) ≤ q) :
    ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (_hUo : IsOpen U) (_hUb : Bornology.IsBounded U)
      (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkp0On (ENNReal.ofReal q) 1 U u),
      eLpNorm u (ENNReal.ofReal q) (volume.restrict U) ≤
        ENNReal.ofReal (s06PoincareSharpConst n q) *
          ENNReal.ofReal ((volume U).toReal ^ (1 / (n : ℝ))) *
          sobolevIneq.weakGradENorm (ENNReal.ofReal q) U u hu.toMemWkpOn := by
  intro U hUo hUb u hu
  classical
  -- ── 0. 基本不等式、指数 `p := nq/(n+q)` 与三条算术恒等式 ──
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_one hq1
  have hq2 : (2 : ℝ) ≤ q := le_trans hn2 hqn
  have hden : (0 : ℝ) < (n : ℝ) + q := by linarith
  -- 三个恒等式先按显式表达式证明（`p` 还是 `set` 局部定义，避免 `field_simp` 与定义纠缠）
  have hden_eq : (n : ℝ) - (n : ℝ) * q / ((n : ℝ) + q) = (n : ℝ) ^ 2 / ((n : ℝ) + q) := by
    nth_rewrite 1 [show (n : ℝ) = (n : ℝ) * ((n : ℝ) + q) / ((n : ℝ) + q) from
      (mul_div_cancel_right₀ (n : ℝ) (ne_of_gt hden)).symm]
    rw [← sub_div]
    congr 1
    ring
  have hconj_ex : (n : ℝ) * ((n : ℝ) * q / ((n : ℝ) + q)) /
      ((n : ℝ) - (n : ℝ) * q / ((n : ℝ) + q)) = q := by
    rw [hden_eq]
    rw [show (n : ℝ) * ((n : ℝ) * q / ((n : ℝ) + q))
        = (n : ℝ) ^ 2 * q / ((n : ℝ) + q) by ring]
    field_simp
  have hexp_ex : 1 / ((n : ℝ) * q / ((n : ℝ) + q)) - 1 / q = 1 / (n : ℝ) := by
    field_simp
    ring
  have hconst_ex : ((n : ℝ) * q / ((n : ℝ) + q)) * ((n : ℝ) - 1) /
      ((n : ℝ) - (n : ℝ) * q / ((n : ℝ) + q)) = q * ((n : ℝ) - 1) / (n : ℝ) := by
    rw [hden_eq]
    field_simp
  set p : ℝ := (n : ℝ) * q / ((n : ℝ) + q) with hpdef
  have hp_pos : 0 < p := by
    rw [hpdef]
    exact div_pos (mul_pos hn0 hq0) hden
  have hpn : p < n := by
    rw [hpdef, div_lt_iff₀ hden]
    nlinarith [hn0]
  have hp1 : 1 ≤ p := by
    rw [hpdef, le_div_iff₀ hden]
    have hm1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have hm2 : (1 : ℝ) ≤ q - 1 := by linarith
    have hmul : (1 : ℝ) ≤ ((n : ℝ) - 1) * (q - 1) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ ((n : ℝ) - 1) * (q - 1) :=
            mul_le_mul hm1 hm2 (by linarith) (by linarith)
    nlinarith [hmul]
  have hpq : p ≤ q := by
    rw [hpdef, div_le_iff₀ hden]
    nlinarith [hq0]
  have hp_den : ((n : ℝ) - p) ≠ 0 := by
    rw [hpdef, hden_eq]
    exact ne_of_gt (div_pos (pow_pos hn0 2) hden)
  -- `p* = q`、`1/p - 1/q = 1/n`、`C(q,n) = p(n-1)/(n-p)`
  have hconj : sobolevIneq.conjugateExponent n p = q := by
    rw [sobolevIneq.conjugateExponent, hpdef]
    exact hconj_ex
  have hexp : 1 / p - 1 / q = 1 / (n : ℝ) := by
    rw [hpdef]
    exact hexp_ex
  have hconst : p * ((n : ℝ) - 1) / ((n : ℝ) - p) = s06PoincareSharpConst n q := by
    rw [s06PoincareSharpConst, hpdef]
    exact hconst_ex
  -- ── 1. 拆开 `hu`，取弱导数代表 ──
  obtain ⟨hu1, um, htest, happrox⟩ := hu
  have hderiv : ∀ i : Fin n, ∃ g, HasWeakDerivMulti u [i] g ∧
      Filter.Tendsto (fun m => eLpNorm (fun x => iterDeriv (um m) [i] x - g x)
        (ENNReal.ofReal q) (volume.restrict U)) Filter.atTop (𝓝 0) :=
    fun i => happrox [i] (by simp)
  choose gg hgg hgglim using hderiv
  have hgg_eq : ∀ i : Fin n, eLpNorm (gg i) (ENNReal.ofReal q) (volume.restrict U)
      = eLpNorm (Classical.choose (hu1 [i] (by simp)))
          (ENNReal.ofReal q) (volume.restrict U) := by
    intro i
    refine eLpNorm_congr_ae ?_
    exact ae_mono Measure.restrict_le_self
      (HasWeakDerivMulti.ae_eq (hgg i) (Classical.choose_spec (hu1 [i] (by simp))).1)
  set W : ℝ≥0∞ := sobolevIneq.weakGradENorm (ENNReal.ofReal q) U u hu1 with hWdef
  have hW_eq : W = ∑ i : Fin n, eLpNorm (gg i) (ENNReal.ofReal q) (volume.restrict U) := by
    rw [hWdef, sobolevIneq.weakGradENorm]
    exact Finset.sum_congr rfl fun i _ => (hgg_eq i).symm
  -- ── 2. 因子 `|U|^{1/n}` 与支集外为零 ──
  set volU : ℝ := (volume U).toReal with hvoldef
  have hvolnn : 0 ≤ volU := ENNReal.toReal_nonneg
  have hbase : volume U = ENNReal.ofReal volU :=
    (ENNReal.ofReal_toReal hUb.measure_lt_top.ne).symm
  have hfactor : (volume U) ^ (1 / p - 1 / q) = ENNReal.ofReal (volU ^ (1 / (n : ℝ))) := by
    rw [hbase, ← ENNReal.ofReal_rpow_of_nonneg hvolnn (by positivity), hexp]
  have hzero0 : ∀ m, ∀ x, x ∉ U → um m x = 0 := fun m x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx ((htest m).tsupport_subset h))
  have hzerograd : ∀ m, ∀ x, x ∉ U → sobolevIneq.gradNorm (um m) x = 0 := by
    intro m x hx
    have hxt : x ∉ tsupport (um m) := fun h => hx ((htest m).tsupport_subset h)
    have hns : um m =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport (um m)).isOpen_compl.mem_nhds hxt] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ (um m) x = 0 := by simpa using hns.fderiv_eq
    simp [sobolevIneq.gradNorm, hfd]
  -- ── 3. 每个 `m` 的界（GNS + Hölder + 三角不等式）──
  have hstep : ∀ m : ℕ, eLpNorm (um m) (ENNReal.ofReal q) (volume.restrict U) ≤
      ENNReal.ofReal (s06PoincareSharpConst n q) *
        ENNReal.ofReal (volU ^ (1 / (n : ℝ))) *
        ∑ i : Fin n,
          (eLpNorm (fun x => iterDeriv (um m) [i] x - gg i x) (ENNReal.ofReal q)
              (volume.restrict U)
            + eLpNorm (gg i) (ENNReal.ofReal q) (volume.restrict U)) := by
    intro m
    -- 3a. GNS
    have hgns := sobolevIneq.gns hp1 hpn (um m) (htest m).contDiff (htest m).hasCompactSupport
    rw [hconj] at hgns
    -- 3b. 全空间与 `restrict U` 的范数相同
    have htr : eLpNorm (um m) (ENNReal.ofReal q) (volume.restrict U)
        = eLpNorm (um m) (ENNReal.ofReal q) volume :=
      (sobolevIneq.eLpNorm_eq_restrict_of_eq_zero_off hUo.measurableSet (hzero0 m) _).symm
    have htrg : eLpNorm (sobolevIneq.gradNorm (um m)) (ENNReal.ofReal p) volume
        = eLpNorm (sobolevIneq.gradNorm (um m)) (ENNReal.ofReal p) (volume.restrict U) :=
      sobolevIneq.eLpNorm_eq_restrict_of_eq_zero_off hUo.measurableSet (hzerograd m) _
    -- 3c. `‖∇uₘ‖_{L^p} ≤ Σ_i ‖∂_i uₘ‖_{L^p}`
    have hgrad := sobolevIneq.eLpNorm_gradNorm_le_sum_iterDeriv (μ := volume.restrict U)
      (p := ENNReal.ofReal p) (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1)
      (htest m).contDiff
    -- 3d. Hölder `‖∂_i uₘ‖_{L^p} ≤ |U|^{1/n}‖∂_i uₘ‖_{L^q}`
    have hholder : ∀ i : Fin n, eLpNorm (iterDeriv (um m) [i]) (ENNReal.ofReal p)
          (volume.restrict U) ≤
        eLpNorm (iterDeriv (um m) [i]) (ENNReal.ofReal q) (volume.restrict U) *
          ENNReal.ofReal (volU ^ (1 / (n : ℝ))) := by
      intro i
      have hle : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hpq
      have hmeas : AEStronglyMeasurable (iterDeriv (um m) [i]) (volume.restrict U) :=
        (contDiff_iterDeriv (htest m).contDiff [i]).continuous.aestronglyMeasurable
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := volume.restrict U) (f := iterDeriv (um m) [i])
        (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) hle hmeas
      have hexp' : 1 / (ENNReal.ofReal p).toReal - 1 / (ENNReal.ofReal q).toReal
          = 1 / p - 1 / q := by
        rw [ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hq0.le]
      rw [Measure.restrict_apply_univ, hexp', hfactor] at h
      exact h
    -- 3e. 三角不等式 `‖∂_i uₘ‖_{L^q} ≤ ‖∂_i uₘ - g_i‖ + ‖g_i‖`
    have hsplit : ∀ i : Fin n, eLpNorm (iterDeriv (um m) [i]) (ENNReal.ofReal q)
          (volume.restrict U) ≤
        eLpNorm (fun x => iterDeriv (um m) [i] x - gg i x) (ENNReal.ofReal q)
            (volume.restrict U)
          + eLpNorm (gg i) (ENNReal.ofReal q) (volume.restrict U) := by
      intro i
      have hq1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
      have h := eLpNorm_add_le (μ := volume.restrict U) (p := ENNReal.ofReal q)
        (f := fun x => iterDeriv (um m) [i] x - gg i x) (g := gg i) hq1e
      have heq : ((fun x => iterDeriv (um m) [i] x - gg i x) + gg i)
          = iterDeriv (um m) [i] := by
        funext x
        simp
      rwa [heq] at h
    calc eLpNorm (um m) (ENNReal.ofReal q) (volume.restrict U)
        = eLpNorm (um m) (ENNReal.ofReal q) volume := htr
      _ ≤ ENNReal.ofReal (p * ((n : ℝ) - 1) / ((n : ℝ) - p)) *
            eLpNorm (sobolevIneq.gradNorm (um m)) (ENNReal.ofReal p) volume := hgns
      _ = ENNReal.ofReal (s06PoincareSharpConst n q) *
            eLpNorm (sobolevIneq.gradNorm (um m)) (ENNReal.ofReal p) volume := by
          rw [hconst]
      _ = ENNReal.ofReal (s06PoincareSharpConst n q) *
            eLpNorm (sobolevIneq.gradNorm (um m)) (ENNReal.ofReal p) (volume.restrict U) := by
          rw [htrg]
      _ ≤ ENNReal.ofReal (s06PoincareSharpConst n q) *
            ∑ i : Fin n, eLpNorm (iterDeriv (um m) [i]) (ENNReal.ofReal p)
              (volume.restrict U) :=
          mul_le_mul' le_rfl hgrad
      _ ≤ ENNReal.ofReal (s06PoincareSharpConst n q) *
            ∑ i : Fin n, (eLpNorm (iterDeriv (um m) [i]) (ENNReal.ofReal q)
                (volume.restrict U) * ENNReal.ofReal (volU ^ (1 / (n : ℝ)))) :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => hholder i)
      _ ≤ ENNReal.ofReal (s06PoincareSharpConst n q) *
            ∑ i : Fin n, ((eLpNorm (fun x => iterDeriv (um m) [i] x - gg i x)
                  (ENNReal.ofReal q) (volume.restrict U)
                + eLpNorm (gg i) (ENNReal.ofReal q) (volume.restrict U)) *
              ENNReal.ofReal (volU ^ (1 / (n : ℝ)))) :=
          mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => by
            exact mul_le_mul_of_nonneg_right (hsplit i) (by positivity))
      _ = ENNReal.ofReal (s06PoincareSharpConst n q) *
            ENNReal.ofReal (volU ^ (1 / (n : ℝ))) *
            ∑ i : Fin n, (eLpNorm (fun x => iterDeriv (um m) [i] x - gg i x)
                  (ENNReal.ofReal q) (volume.restrict U)
                + eLpNorm (gg i) (ENNReal.ofReal q) (volume.restrict U)) :=
          s06_mul_sum_mul Finset.univ _ _ _
  -- ── 4. 极限：`uₘ → u` 于 `L^q`，取 a.e. 收敛子列，Fatou ──
  obtain ⟨g0, hg0, hlim0⟩ := happrox [] (by simp)
  have hgu : g0 = u := hg0
  have hconv : Filter.Tendsto (fun m => eLpNorm (fun x => um m x - u x)
      (ENNReal.ofReal q) (volume.restrict U)) Filter.atTop (𝓝 0) := by
    rw [hgu] at hlim0
    simpa [iterDeriv_nil] using hlim0
  have hmem : MemLp u (ENNReal.ofReal q) (volume.restrict U) := by
    obtain ⟨g, hg, hgm⟩ := hu1 [] (by simp)
    have hgu2 : g = u := hg
    rwa [hgu2] at hgm
  have hmeasU : AEStronglyMeasurable u (volume.restrict U) := hmem.aestronglyMeasurable
  have hq0e : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq0
  have htends : TendstoInMeasure (volume.restrict U) um Filter.atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm hq0e hconv
  obtain ⟨φ, hφ, hφae⟩ := htends.exists_seq_tendsto_ae
  -- 常数侧的收敛：`δ_i` 沿子列趋于 `0`
  have hC : Filter.Tendsto (fun k => ENNReal.ofReal (s06PoincareSharpConst n q) *
        ENNReal.ofReal (volU ^ (1 / (n : ℝ))) *
        ∑ i : Fin n,
          (eLpNorm (fun x => iterDeriv (um (φ k)) [i] x - gg i x) (ENNReal.ofReal q)
              (volume.restrict U)
            + eLpNorm (gg i) (ENNReal.ofReal q) (volume.restrict U)))
      Filter.atTop
      (𝓝 (ENNReal.ofReal (s06PoincareSharpConst n q) *
        ENNReal.ofReal (volU ^ (1 / (n : ℝ))) *
        ∑ i : Fin n, (0 + eLpNorm (gg i) (ENNReal.ofReal q) (volume.restrict U)))) := by
    have h0 : Filter.Tendsto (fun k => ∑ i : Fin n,
        eLpNorm (fun x => iterDeriv (um (φ k)) [i] x - gg i x) (ENNReal.ofReal q)
          (volume.restrict U)) Filter.atTop (𝓝 0) :=
      sobolevIneq.tendsto_sum_fin (fun i => (hgglim i).comp hφ.tendsto_atTop)
    have h1 : Filter.Tendsto (fun k =>
          ∑ i : Fin n, (eLpNorm (fun x => iterDeriv (um (φ k)) [i] x - gg i x)
              (ENNReal.ofReal q) (volume.restrict U)
            + eLpNorm (gg i) (ENNReal.ofReal q) (volume.restrict U)))
        Filter.atTop (𝓝 (0 + ∑ i : Fin n,
          eLpNorm (gg i) (ENNReal.ofReal q) (volume.restrict U))) := by
      have hsum := h0.add (tendsto_const_nhds (x := ∑ i : Fin n,
        eLpNorm (gg i) (ENNReal.ofReal q) (volume.restrict U)))
      simpa [Finset.sum_add_distrib] using hsum
    set S : ℝ≥0∞ := ∑ i : Fin n, (0 + eLpNorm (gg i) (ENNReal.ofReal q)
        (volume.restrict U)) with hSdef
    have h2 : Filter.Tendsto (fun x : ℝ≥0∞ =>
        ENNReal.ofReal (s06PoincareSharpConst n q) * x) (𝓝 S)
        (𝓝 (ENNReal.ofReal (s06PoincareSharpConst n q) * S)) :=
      (ENNReal.continuous_const_mul (a := ENNReal.ofReal (s06PoincareSharpConst n q))
        ENNReal.ofReal_ne_top).tendsto S
    have h3 : Filter.Tendsto (fun x : ℝ≥0∞ => ENNReal.ofReal (volU ^ (1 / (n : ℝ))) * x)
        (𝓝 (ENNReal.ofReal (s06PoincareSharpConst n q) * S))
        (𝓝 (ENNReal.ofReal (volU ^ (1 / (n : ℝ))) *
          (ENNReal.ofReal (s06PoincareSharpConst n q) * S))) :=
      (ENNReal.continuous_const_mul (a := ENNReal.ofReal (volU ^ (1 / (n : ℝ))))
        ENNReal.ofReal_ne_top).tendsto _
    have h1' : Filter.Tendsto (fun k =>
          ∑ i : Fin n, (eLpNorm (fun x => iterDeriv (um (φ k)) [i] x - gg i x)
              (ENNReal.ofReal q) (volume.restrict U)
            + eLpNorm (gg i) (ENNReal.ofReal q) (volume.restrict U))) Filter.atTop (𝓝 S) := by
      simpa [hSdef] using h1
    have hcom := h3.comp (h2.comp h1')
    simpa [hSdef, Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using hcom
  have hmain : eLpNorm u (ENNReal.ofReal q) (volume.restrict U) ≤
      ENNReal.ofReal (s06PoincareSharpConst n q) *
        ENNReal.ofReal (volU ^ (1 / (n : ℝ))) * W :=
    sobolevIneq.eLpNorm_le_of_tendsto_ae_of_eventually_le (n := n)
      (μ := volume.restrict U) (f := fun k => um (φ k)) (g := u) (p := q)
      hq0 (fun k => ((htest (φ k)).contDiff.continuous).measurable) hmeasU hφae
      (Filter.Eventually.of_forall (fun k => hstep (φ k))) (by simpa [hW_eq] using hC)
  simpa [hWdef, hvoldef] using hmain

/-! ## 三、推论本体：`corollary:ch05-Poincare不等式`

笔记的两句话在这里写成两个合取支：

1. `∀ U, ∃ C(q,n,U), ‖u‖_{L^q(U)} ≤ C‖Du‖_{L^q(U)}`（第一句）；
2. `∀ U, ‖u‖_{L^q(U)} ≤ C(q,n)|U|^{1/n}‖Du‖_{L^q(U)}`，其中
   `C(q,n) = s06PoincareSharpConst n q` 是**显式**的、与 `U` 无关的函数（第二句）。

把 `U` 放在 `∃ C` 右边是 Lean 中表达「`C(q,n)` 只依赖 `q` 与 `n`」的唯一忠实方式
（见文件头的「陈述约定」）。 -/

/-- **Poincaré 不等式**（`corollary:ch05-Poincare不等式`，`section-06.tex` 第 452–478 行）。

笔记原文（第 452–466 行）：

```
设 $n\geqslant2$，$U\subset\mathbb{R}^n$ 为有界开集，$1\leqslant q<+\infty$。则存在常数
$C=C(q,n,U)$，使得
  ‖u‖_{L^q(U)} ≤ C‖Du‖_{L^q(U)},  ∀u∈W^{1,q}_0(U).
当 $q\geqslant n$ 时，上式中的常数可取为 $C=C(q,n)|U|^{1/n}$，
其中 $C(q,n)$ 只依赖于 $q$ 与 $n$。
```

假设对应：
  - 笔记「`n ≥ 2`」            ↔ `hn : 2 ≤ n`（`n` 是 Euclid 空间的维数）
  - 笔记「`U` 有界开」          ↔ `hUo : IsOpen U`、`hUb : Bornology.IsBounded U`
  - 笔记「`1 ≤ q < ∞`」         ↔ `hq1 : 1 ≤ q`（`q : ℝ`，`< ∞` 自动成立）
  - 笔记「`u ∈ W^{1,q}_0(U)`」  ↔ `hu : MemWkp0On (ENNReal.ofReal q) 1 U u`

结论对应：
  - 笔记「`‖u‖_{L^q(U)}`」      ↔ `eLpNorm u (ENNReal.ofReal q) (volume.restrict U)`
  - 笔记「`‖Du‖_{L^q(U)}`」     ↔ `sobolevIneq.weakGradENorm (ENNReal.ofReal q) U u hu.toMemWkpOn`
  - 笔记「存在 `C = C(q,n,U)`」 ↔ 第一个合取支里的 `∃ C`（`U` 在它的左边，允许依赖）
  - 笔记「`C = C(q,n)|U|^{1/n}`，`C(q,n)` 只依赖 `q,n`」
                                ↔ 第二个合取支，`C(q,n)` 取显式函数 `s06PoincareSharpConst n q`，
                                  且 `U` 在 `C(q,n)` 的**右边**（常数与 `U` 无关）

量词顺序：`∀ U ∃ C ∀ u`（第一句）与 `∀ U ∀ u, q ≥ n → ...`（第二句），与笔记的
「固定 `U` 后存在 `C`」及「`q ≥ n` 时常数可加强」一致。

证明对应（笔记第 467–478 行）：
  - `1 ≤ q < n`：`s06_w1p0_estimate`（= `theorem:ch05-W1p0估计`）取 `p = q`；
    笔记的「取 `p=q`」↔ 分支 `hqn' : q < n`；
  - `q ≥ n`：`s06_poincareSharp`（本文件 §二），常数 `C(q,n)|U|^{1/n}`。 -/
theorem s06_poincareInequality {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq1 : 1 ≤ q) :
    (∀ (U : Set (EuclideanSpace ℝ (Fin n))) (_hUo : IsOpen U) (_hUb : Bornology.IsBounded U),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (hu : MemWkp0On (ENNReal.ofReal q) 1 U u),
        eLpNorm u (ENNReal.ofReal q) (volume.restrict U) ≤
          ENNReal.ofReal C *
            sobolevIneq.weakGradENorm (ENNReal.ofReal q) U u hu.toMemWkpOn) ∧
    (∀ (U : Set (EuclideanSpace ℝ (Fin n))) (_hUo : IsOpen U) (_hUb : Bornology.IsBounded U)
        (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemWkp0On (ENNReal.ofReal q) 1 U u),
        (n : ℝ) ≤ q →
        eLpNorm u (ENNReal.ofReal q) (volume.restrict U) ≤
          ENNReal.ofReal (s06PoincareSharpConst n q) *
            ENNReal.ofReal ((volume U).toReal ^ (1 / (n : ℝ))) *
            sobolevIneq.weakGradENorm (ENNReal.ofReal q) U u hu.toMemWkpOn) := by
  constructor
  · -- 第一句：常数允许依赖 `U`
    intro U hUo hUb
    by_cases hqn : (n : ℝ) ≤ q
    · -- `q ≥ n`：用尖锐估计，把 `|U|^{1/n}` 吸收进常数
      refine ⟨s06PoincareSharpConst n q * (volume U).toReal ^ (1 / (n : ℝ)), ?_, ?_⟩
      · exact mul_nonneg (s06PoincareSharpConst_nonneg hn hq1)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      · intro u hu
        have h := s06_poincareSharp hn hq1 hqn U hUo hUb u hu
        rw [← ENNReal.ofReal_mul (s06PoincareSharpConst_nonneg hn hq1)] at h
        exact h
    · -- `1 ≤ q < n`：直接用 `W^{1,p}_0` 的估计（取 `p = q`）
      have hqn' : q < (n : ℝ) := not_le.mp hqn
      obtain ⟨C, hC, hb⟩ := s06_w1p0_estimate (n := n) (p := q) hq1 hqn' hUo hUb
      refine ⟨C, hC, ?_⟩
      intro u hu
      have hle : q ≤ s06SobolevConjugate n q := by
        rw [s06SobolevConjugate_eq]
        exact le_of_lt (sobolevIneq.conjugateExponent_gt_self
          (lt_of_lt_of_le zero_lt_one hq1) hqn')
      exact hb u hu q hq1 hle
  · -- 第二句：尖锐常数
    intro U hUo hUb u hu hqn
    exact s06_poincareSharp hn hq1 hqn U hUo hUb u hu

end LeanProject.PDE
