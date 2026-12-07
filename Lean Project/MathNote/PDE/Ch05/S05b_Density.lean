import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.Tools.LpTools
import MathNote.PDE.WeakDeriv.MultiUniqueness
import MathNote.PDE.Approximation.CbarDensity

/-!
# §5.3 的「直到边界光滑」逼近定理：S05（迹）所需的稠密性基础件

对应 LaTeX：`contents/Chapter-05/section-03.tex` 的
`theorem:ch05-直到边界光滑的函数整体逼近定理`（`section-03.tex` 第 1107–1791 行）。

§5.5（迹）的 Step 3、Step 5、Step 8 都要用这条稠密性：
$C^\infty(\overline U)$ 在 $W^{k,p}(U)$ 中稠密（$1\le p<\infty$，$\partial U$ 为 $C^1$）。
本文件只做 §5.5 实际要用的那部分：**一般 $k$** 的稠密性。

## 与 §5.3 原文的对应

原文的证明（`section-03.tex:1107–1791`）分七步：

| 步骤 | 原文行号 | 内容 |
|---|---|---|
| Step 1 | 1131–1226 | 边界局部坐标与**平移方向**：$B(x+\lambda\varepsilon a,\varepsilon)\subseteq U$ |
| Step 2 | 1228–1300 | 平移函数 $u_\varepsilon$ 与磨光 $v_\varepsilon$，弱导数公式 |
| Step 3 | 1302–1396 | $\|v_\varepsilon-u\|_{W^{k,p}(V)}\to0$（平移连续 + 磨光收敛） |
| Step 4 | 1398–1428 | 有限覆盖与光滑单位分解 |
| Step 5 | 1430–1470 | 逐片构造 $v_i$，局部误差 $\le 2\Omega((\lambda_i+1)\varepsilon_i)$ |
| Step 6 | 1472–1596 | 拼接 $\sum_i\zeta_iv_i$，Leibniz 估计 $\le C\delta$ |
| Step 7 | 1598–1790 | $u\in C(\overline U)$ 时的一致收敛（本文件不需要） |

本文件对应 **Step 1–3** 的 Lean 版本。Step 4–6 的零件见 `Ch05/S05c_Assembly.lean`；
整条稠密性定理由 `Ch05/S04p_Bridge.lean` 的 `cbApprox_of_isC1Boundary_uncond`
无条件给出。

## 与原文的技术差别（Lean 编码，不是数学差别）

原文的 $u_\varepsilon=F_0(\cdot+\lambda\varepsilon a)$ 是**弱导数代表的零延拓**的平移，
$v_\varepsilon=\eta_\varepsilon*u_\varepsilon$。Lean 里 $u$ 只在 $U$ 上有 $L^p$ 控制，
零延拓 $F_0$ 只在 $L^p$ 中、没有弱导数；因此本文件把原文 Step 2 的「$u$ 换成 $F_\alpha$」
改为：取 $\theta\in C_c^\infty(U)$ 在平移管上 $\equiv1$，令 $w:=\theta u$。
$w$ 具紧支撑于 $U$，由多指标 Leibniz 公式（`hasWeakDerivMulti_leib`）
是**全空间** $W^{k,p}(\mathbb R^n)$ 函数；在 $\{\theta=1\}$ 上 $w$ 与 $u$ 的各阶弱导数
$a.e.$ 相等（弱导数的局部性）。于是 $v_\varepsilon:=\eta_\varepsilon*w$
的全空间弱导数就是 $u$ 的弱导数在 $\{\theta=1\}$ 上的磨光，Step 3 的三角不等式
（原文 `align:ch05-边界逼近收敛1`）照原样成立。
## 本文件的 Lean 环境清单

| 内容 | Lean 声明 | 对应原文 |
|---|---|---|
| 弱导数射流与相邻层相容性 | `cbJet`、`cbJet_spec`、`cbJet_nil`、`cbJet_memLp`、`cbJet_step`、`cbJet_locallyIntegrable` | 预备 |
| 一般 `k` 的紧支撑截断（全空间载体） | `memWkpOn_truncation_general` | Step 2 |
| 平移球包含 | `trace_shift_ball_subset` | Step 1 |
| `iterDeriv` 与平移交换 | `iterDeriv_comp_add` | Step 2 |
| 磨光–平移的弱导数公式 | `trace_iterDeriv_mollify_shift` | Step 2 |
| 磨光误差的平移不变性 | `trace_eLpNorm_mollify_shift_le` | Step 3 |
| **局部逼近（三项三角不等式）** | `trace_localApprox_of_shift` | Step 2–3 |

**剩余缺口**：把 `trace_localApprox_of_shift` 沿 `∂U` 的有限覆盖、用单位分解拼成
整条 `C^∞(\overline U)` 在 `W^{k,p}(U)` 中稠密的定理（原文 Step 4–6，含
`δ₀` 的选取与逐片常数的 `Cδ` 估计）。

-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

set_option linter.unusedVariables false

set_option maxHeartbeats 1600000

/-! ## 1. 由 `MemWkpOn` 取出一致的弱导数射流 -/

/-- **弱导数射流**：由 `u ∈ W^{k,p}(U)` 逐多指标取定弱导数代表。

`|is| > k` 时取零（仅为让后面 `∀ t` 形式的假设成立）。 -/
noncomputable def cbJet {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k U u) :
    MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ :=
  fun is => if his : is.length ≤ k then Classical.choose (h is his) else 0

/-- `cbJet` 的取定值就是 `h` 给出的弱导数见证。 -/
theorem cbJet_spec {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k U u) {is : MultiIndex n}
    (his : is.length ≤ k) : HasWeakDerivMulti u is (cbJet h is) := by
  rw [cbJet, dite_eq_left his]
  exact (Classical.choose_spec (h is his)).1

/-- `cbJet` 的零阶项就是 `u`。 -/
theorem cbJet_nil {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k U u) : cbJet h [] = u :=
  cbJet_spec h (is := []) (by simp)

/-- `cbJet` 的各阶项在 `L^p(U)` 中。 -/
theorem cbJet_memLp {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k U u) {is : MultiIndex n}
    (his : is.length ≤ k) : MemLp (cbJet h is) p (volume.restrict U) := by
  rw [cbJet, dite_eq_left his]
  exact (Classical.choose_spec (h is his)).2

/-- **射流的相邻层相容性**：`cbJet h` 的 `i :: t` 层是 `t` 层沿 `i` 的弱导数。

证明：`h (i :: t)` 的见证给出某个 `t` 阶代表 `h'` 与 `HasWeakDeriv h' (V (i::t)) i`；
由弱导数唯一性（`HasWeakDerivMulti.ae_eq`），`h' =ᵐ V t`，再用 `HasWeakDeriv.congr`。 -/
theorem cbJet_step {p : ℝ≥0∞} {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k U u) (t : MultiIndex n)
    (i : Fin n) (hle : (i :: t).length ≤ k) :
    HasWeakDeriv (cbJet h t) (cbJet h (i :: t)) i := by
  classical
  have ht : t.length ≤ k := by
    simp only [List.length_cons] at hle
    omega
  obtain ⟨h', hh', hg'⟩ := (Classical.choose_spec (h (i :: t) hle)).1
  have hval : cbJet h (i :: t) = Classical.choose (h (i :: t) hle) := by
    rw [cbJet, dite_eq_left hle]
  rw [hval]
  have hae : h' =ᵐ[volume] cbJet h t := HasWeakDerivMulti.ae_eq hh' (cbJet_spec h ht)
  exact HasWeakDeriv.congr hg' hae (EventuallyEq.refl _ _)

/-- `cbJet` 的各阶项局部可积（`n ≥ 1`、`k ≥ 1`）。

对 `is = []` 需要 `u` 本身局部可积：由 `k ≥ 1` 与某个方向 `i` 的一阶弱导数见证
`HasWeakDeriv u g i` 给出。 -/
theorem cbJet_locallyIntegrable [NeZero n] {p : ℝ≥0∞} {k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : MemWkpOn p k U u) (hk : 1 ≤ k) (t : MultiIndex n) :
    LocallyIntegrable (cbJet h t) volume := by
  classical
  by_cases ht : t.length ≤ k
  · rcases t with _ | ⟨i, t'⟩
    · -- `t = []`：用一阶弱导数见证
      have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      let i : Fin n := ⟨0, hpos⟩
      have h1 : (i :: ([] : MultiIndex n)).length ≤ k := by simpa using hk
      obtain ⟨h', hh', hg'⟩ := (Classical.choose_spec (h [i] h1)).1
      have hh'u : h' = u := hh'
      rw [cbJet_nil]
      rw [← hh'u]
      exact hg'.1
    · -- `t = i :: t'`：弱导数本身局部可积
      have hle : (i :: t').length ≤ k := ht
      obtain ⟨h', hh', hg'⟩ := (Classical.choose_spec (h (i :: t') hle)).1
      have hval : cbJet h (i :: t') = Classical.choose (h (i :: t') hle) := by
        rw [cbJet, dite_eq_left hle]
      rw [hval]
      exact hg'.2.1
  · -- `|t| > k`：`cbJet` 取值为零
    rw [cbJet, dite_eq_right ht]
    exact locallyIntegrable_zero


/-! ## 2. 全空间载体上的截断（多指标 Leibniz 公式） -/

/-- **一般 `k` 的截断**：`u ∈ W^{k,p}(U)`、`θ ∈ C_c^∞(U)`，则 `θ·u ∈ W^{k,p}(ℝⁿ)`。

这是 `ext_memWkpOn_truncation`（只有 `k = 1`）的多指标版本，由
`hasWeakDerivMulti_leib`（弱导数 Leibniz）与 `ms_memLp_leib`（Leibniz 和的 `L^p` 归属）
在射流 `cbJet` 上拼成。§5.3 原文 Step 2 把弱导数零延拓到全空间时用的正是这一步。 -/
theorem memWkpOn_truncation_general [NeZero n] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {k : ℕ} (hk : 1 ≤ k) {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ U) :
    MemWkpOn p k Set.univ (fun x => θ x * u x) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  intro is his
  refine ⟨leib θ (cbJet hu) is,
    hasWeakDerivMulti_leib (k := k) hθ hθc (cbJet_locallyIntegrable hu hk) (cbJet_step hu)
      (cbJet_nil hu) is his, ?_⟩
  have hmem : MemLp (leib θ (cbJet hu) is) p volume :=
    ms_memLp_leib hUo hp0 hθ hθc hθs (fun t => ?_) is
  · simpa only [Measure.restrict_univ] using hmem
  · by_cases ht : t.length ≤ k
    · exact cbJet_memLp hu ht
    · rw [cbJet, dite_eq_right ht]
      exact MemLp.zero


/-! ## 3. Step 1：平移方向与几何包含（原文第 1131–1226 行）

原文在 `x₀ ∈ ∂U` 的拉平坐标（正交变换 `T`、`∂U` 是 `C¹` 函数 `γ` 的图像）下证明：
沿内法向 `a = Qᵀeₙ` 平移 `λε`、再磨光半径 `ε`，整个磨光球仍留在 `U` 内。

下面把「拉平坐标」抽象成三条假设：
* `h` 是拉平坐标的法向分量（连续线性泛函，`h a = 1`、`‖h‖ ≤ 1`）；
* `g` 是拉平坐标下的边界函数（沿 `a` 不变，且在 `x₀` 的球上 Lipschitz 常数 `L`）；
* `z ∈ U ↔ g z < h z`（在 `x₀` 的球内，即 epigraph 表示）。

这三条正是 `traceIsC1Boundary` 给出的信息。 -/

/-- **平移球包含（原文 `eq:ch05-内移小球包含于U`，`section-03.tex` 第 1185–1188 行）**：

设 `U` 在 `x₀` 附近是 `{g < h}` 的 epigraph，`g` 沿方向 `a` 不变、`h a = 1`、`‖h‖ ≤ 1`、
`‖a‖ = 1`，`g` 的 Lipschitz 常数为 `L`。则对 `0 < ε < r/(4(L+3))` 与
`x ∈ closure U ∩ closedBall x₀ (r/2)`，

`closedBall (x + (L+2)ε • a) ε ⊆ U ∩ ball x₀ r`。

证明即原文第 1196–1224 行的估计（本文件用 `h` 的线性性把那里的坐标计算写成范数估计）。 -/
theorem trace_shift_ball_subset
    {U : Set (EuclideanSpace ℝ (Fin n))} {x0 : EuclideanSpace ℝ (Fin n)}
    {r L : ℝ} {a : EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hr : 0 < r) (hL : 1 ≤ L)
    (hchart : ∀ z : EuclideanSpace ℝ (Fin n), z ∈ Metric.ball x0 r → (z ∈ U ↔ g z < h z))
    (hx0 : x0 ∈ closure U)
    (hshiftg : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), g (x + t • a) = g x)
    (ha : h a = 1) (hunit : ‖h‖ ≤ 1) (hanorm : ‖a‖ = 1)
    (hlip : ∀ y z : EuclideanSpace ℝ (Fin n), y ∈ Metric.ball x0 r → z ∈ Metric.ball x0 r →
      |g y - g z| ≤ L * ‖y - z‖)
    (hgc : Continuous g) :
    ∀ ε : ℝ, 0 < ε → ε < r / (4 * (L + 3)) →
      ∀ x ∈ closure U ∩ Metric.closedBall x0 (r / 2),
        Metric.closedBall (x + (((L + 2) * ε) • a)) ε ⊆ U ∩ Metric.ball x0 r := by
  intro ε hε hεr x hx z hz
  obtain ⟨hxU, hxr⟩ := hx
  set lam : ℝ := L + 2 with hlam
  have hL0 : 0 ≤ L := by linarith
  have hlam1 : 1 ≤ lam := by rw [hlam]; linarith
  -- `(L+3)ε < r/4`，从而 `λε < r/4`、`ε < r/4`
  have h4 : (L + 3) * ε < r / 4 := by
    have hden : (0 : ℝ) < 4 * (L + 3) := by positivity
    rw [lt_div_iff₀ hden] at hεr
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hlam_eps : lam * ε < r / 4 := by
    rw [hlam]
    nlinarith [hε.le]
  have heps_lt : ε < r / 4 := by
    nlinarith [hlam_eps, hε.le, hlam1]
  have hdx : ‖x - x0‖ ≤ r / 2 := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hxr
  have hx_ball : x ∈ Metric.ball x0 r := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  -- `x` 是 `U ∩ ball x₀ r` 的闭包点（`U` 的闭包点 + 球内）
  have hx_cl : x ∈ closure (U ∩ Metric.ball x0 r) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hgap : 0 < r - ‖x - x0‖ := by linarith
    have hδ' : 0 < min δ (r - ‖x - x0‖) / 2 := by positivity
    obtain ⟨y, hyU, hyx⟩ := Metric.mem_closure_iff.mp hxU _ hδ'
    have h1 : ‖y - x‖ < min δ (r - ‖x - x0‖) / 2 := by
      simpa [dist_eq_norm, norm_sub_rev] using hyx
    have hyball : y ∈ Metric.ball x0 r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h2 : min δ (r - ‖x - x0‖) ≤ r - ‖x - x0‖ := min_le_right _ _
      calc ‖y - x0‖ ≤ ‖y - x‖ + ‖x - x0‖ := by
            rw [show y - x0 = (y - x) + (x - x0) from by abel]
            exact norm_add_le _ _
        _ < min δ (r - ‖x - x0‖) / 2 + ‖x - x0‖ := by linarith
        _ ≤ (r - ‖x - x0‖) / 2 + ‖x - x0‖ := by linarith
        _ < r := by linarith
    refine ⟨y, ⟨hyU, hyball⟩, ?_⟩
    have h2 : min δ (r - ‖x - x0‖) ≤ δ := min_le_left _ _
    linarith
  -- 于是 `g x ≤ h x`
  have hgle : g x ≤ h x := by
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin n) | g y ≤ h y} :=
      isClosed_le hgc h.continuous
    have hsub : U ∩ Metric.ball x0 r ⊆ {y : EuclideanSpace ℝ (Fin n) | g y ≤ h y} :=
      fun y hy => le_of_lt ((hchart y hy.2).mp hy.1)
    exact hclosed.closure_subset (closure_mono hsub hx_cl)
  -- 平移后的点 `p := x + λε • a`
  set p : EuclideanSpace ℝ (Fin n) := x + (lam * ε) • a with hp
  have hzp : ‖z - p‖ ≤ ε := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
  have hshift_norm : ‖p - x‖ = lam * ε := by
    simp only [hp]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), hanorm, mul_one]
  -- `w := z - λε a`：`g z = g w`、`h z = h w + λε`、`h w = h x + h (w - x)`
  have hgz : g z = g (z - (lam * ε) • a) := by
    conv_lhs => rw [show z = (z - (lam * ε) • a) + (lam * ε) • a from by abel]
    exact hshiftg _ _
  have hhz : h z = h (z - (lam * ε) • a) + lam * ε := by
    conv_lhs => rw [show z = (z - (lam * ε) • a) + (lam * ε) • a from by abel]
    rw [map_add, ContinuousLinearMap.map_smul, ha, smul_eq_mul, mul_one]
  have hhx : h (z - (lam * ε) • a) = h x + h (z - (lam * ε) • a - x) := by
    rw [← map_add]
    congr 1
    abel
  have hw_norm : ‖z - (lam * ε) • a - x‖ ≤ ε := by
    calc ‖z - (lam * ε) • a - x‖ = ‖z - p‖ := by
          congr 1
          simp only [hp]
          abel
      _ ≤ ε := hzp
  have hwit : z - (lam * ε) • a ∈ Metric.ball x0 r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h2 : ‖z - (lam * ε) • a - x0‖
        ≤ ‖z - (lam * ε) • a - x‖ + ‖x - x0‖ := by
      rw [show z - (lam * ε) • a - x0 = (z - (lam * ε) • a - x) + (x - x0) from by abel]
      exact norm_add_le _ _
    linarith [hw_norm, hdx]
  have hhbound : |h (z - (lam * ε) • a - x)| ≤ ε := by
    calc |h (z - (lam * ε) • a - x)| ≤ ‖h‖ * ‖z - (lam * ε) • a - x‖ := h.le_opNorm _
      _ ≤ 1 * ε := by gcongr
      _ = ε := one_mul _
  have hhz' : h z ≥ h x + lam * ε - ε := by
    rw [hhz, hhx]
    have := abs_le.mp hhbound
    linarith [this.1]
  have hwlip : |g (z - (lam * ε) • a) - g x| ≤ L * ‖z - (lam * ε) • a - x‖ :=
    hlip _ _ hwit hx_ball
  have hgz' : g z ≤ h x + L * ε := by
    rw [hgz]
    have h2 := (abs_le.mp hwlip).2
    have hmul : L * ‖z - (lam * ε) • a - x‖ ≤ L * ε :=
      mul_le_mul_of_nonneg_left hw_norm hL0
    linarith
  have hlt : g z < h z := by
    nlinarith [hhz', hgz', hlam]
  -- `z ∈ ball x₀ r`
  have hzball : z ∈ Metric.ball x0 r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hzx : ‖z - x0‖ ≤ ‖z - p‖ + ‖p - x‖ + ‖x - x0‖ := by
      calc ‖z - x0‖ = ‖(z - p) + (p - x) + (x - x0)‖ := by congr 1; abel
        _ ≤ ‖z - p‖ + ‖p - x‖ + ‖x - x0‖ := norm_add₃_le
    linarith [hzp, hshift_norm, hdx, hlam_eps, heps_lt]
  exact ⟨(hchart z hzball).mpr hlt, hzball⟩


/-! ## 4. Step 2–3 的工具：`iterDeriv` 与平移、磨光的交换 -/

/-- **`iterDeriv` 与平移可交换**：`D^α(g(· + c)) = (D^α g)(· + c)`。 -/
theorem iterDeriv_comp_add {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (c : EuclideanSpace ℝ (Fin n)) (is : MultiIndex n) (x : EuclideanSpace ℝ (Fin n)) :
    iterDeriv (fun y => g (y + c)) is x = iterDeriv g is (x + c) := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
      rw [iterDeriv_cons, iterDeriv_cons]
      have hfun : iterDeriv (fun y => g (y + c)) is = fun y => iterDeriv g is (y + c) := by
        funext y
        exact ih y
      rw [hfun]
      show (fderiv ℝ (fun y => iterDeriv g is (y + c)) x) (EuclideanSpace.single i 1)
        = (fderiv ℝ (iterDeriv g is) (x + c)) (EuclideanSpace.single i 1)
      rw [fderiv_comp_add_right]

/-- **平移–磨光的弱导数公式**（原文第 1288 行的 `D^α v_ε` 公式）：

若 `w ∈ W^{k,p}(ℝⁿ)`、`D^α w = H`，则
`D^α (η_ε * w)(· + c) = (η_ε * H)(· + c)`（逐点）。

证明：先对 `mollify ε w` 用 `approx_iterDeriv_mollify`，再用 `iterDeriv_comp_add`。 -/
theorem trace_iterDeriv_mollify_shift {w H : EuclideanSpace ℝ (Fin n) → ℝ}
    {is : MultiIndex n} (h : HasWeakDerivMulti w is H) {ε : ℝ} (hε : 0 < ε)
    (c : EuclideanSpace ℝ (Fin n)) :
    iterDeriv (fun x => mollify (n := n) ε hε w (x + c)) is
      = fun x => mollify (n := n) ε hε H (x + c) := by
  funext x
  rw [iterDeriv_comp_add]
  exact congrFun (approx_iterDeriv_mollify is h ε hε) (x + c)

/-- **磨光误差的平移不变性**：在平移后的区域上，磨光误差不超过全空间上的磨光误差
（Lebesgue 测度在平移下不变）。 -/
theorem trace_eLpNorm_mollify_shift_le {p : ℝ≥0∞} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH : MemLp H p volume)
    {E₀ : Set (EuclideanSpace ℝ (Fin n))} (c : EuclideanSpace ℝ (Fin n)) :
    eLpNorm (fun x => mollify (n := n) ε hε H (x + c) - H (x + c)) p
        (volume.restrict E₀)
      ≤ eLpNorm (fun y => mollify (n := n) ε hε H y - H y) p volume := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => x + c) volume volume :=
    measurePreserving_add_right volume c
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) => mollify (n := n) ε hε H y - H y) volume :=
    ((mollify_contDiff (hH.locallyIntegrable hp) ε hε).continuous.aestronglyMeasurable).sub
      hH.aestronglyMeasurable
  have := eLpNorm_comp_measurePreserving (p := p) (μ := volume) (ν := volume)
    (f := fun x : EuclideanSpace ℝ (Fin n) => x + c)
    (g := fun y => mollify (n := n) ε hε H y - H y) hmeas hmp
  calc eLpNorm (fun x => mollify (n := n) ε hε H (x + c) - H (x + c)) p
        (volume.restrict E₀)
      ≤ eLpNorm (fun x => mollify (n := n) ε hε H (x + c) - H (x + c)) p volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm (fun y => mollify (n := n) ε hε H y - H y) p volume := this


/-! ## 5. Step 2–3：局部平移–磨光逼近（原文第 1228–1396 行） -/

/-- **局部逼近（原文 Step 2–3）**。

设 `u ∈ W^{k,p}(U)`、`θ ∈ C_c^∞(U)` 在开集 `V` 上 `≡ 1`、`E₀ ⊆ U` 可测、
`c` 是位移且 `E₀ + c ⊆ V`。设 `u` 的弱导数零延拓在平移 `c` 下的 `L^p` 误差 `< δ/4`
（原文 Step 3 的 `ω_α(λε)` 项），则存在光滑 `v`，使 `v` 的各阶导数在 `E₀` 上与
`u` 的弱导数相差 `< δ`。

证明对应原文 Step 2–3：
* 原文的 $v_\varepsilon=\eta_\varepsilon*F_0(\cdot+\lambda\varepsilon a)$ 在这里换成
  $v=\eta_\varepsilon*(\theta u)(\cdot+c)$（见文件头「与原文的技术差别」）；
* 三项三角不等式（原文 `align:ch05-边界逼近收敛1`）：
  `η*H - D^αu = (η*H - H) + (H - F) + (F(·+c) - F)`，
  第一项是磨光误差（`trace_eLpNorm_mollify_shift_le` + `mollify_tendsto_Lp'`），
  第二项在 `V` 上 `a.e.` 为零（弱导数的局部性），第三项是 `hC`。 -/
theorem trace_localApprox_of_shift [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k U u)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hVo : IsOpen V)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ U) (hθV : ∀ y ∈ V, θ y = 1)
    {E₀ : Set (EuclideanSpace ℝ (Fin n))} (hE₀meas : MeasurableSet E₀) (hE₀U : E₀ ⊆ U)
    (c : EuclideanSpace ℝ (Fin n)) (hE₀V : ∀ x ∈ E₀, x + c ∈ V)
    {δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ is : MultiIndex n, is.length ≤ k →
      eLpNorm (fun x => U.indicator (cbJet hu is) (x + c) - U.indicator (cbJet hu is) x) p
        volume < ENNReal.ofReal (δ / 4)) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) v ∧
      ∀ is : MultiIndex n, is.length ≤ k →
        eLpNorm (fun x => iterDeriv v is x - cbJet hu is x) p (volume.restrict E₀)
          < ENNReal.ofReal δ := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => θ x * u x with hwdef
  have hw : MemWkpOn p k Set.univ w := memWkpOn_truncation_general hp1 hk hUo hu hθ hθc hθs
  have hwLI : LocallyIntegrable w volume := by
    obtain ⟨g0, hg0, hmem0⟩ := hw [] (Nat.zero_le k)
    have hmem0' : MemLp w p volume := by
      rw [show g0 = w from hg0] at hmem0
      simpa using hmem0
    exact hmem0'.locallyIntegrable hp1
  have hVU : V ⊆ U := by
    intro y hy
    apply hθs
    apply subset_tsupport
    rw [Function.mem_support, hθV y hy]
    exact one_ne_zero
  have huv : u =ᵐ[volume.restrict V] w := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hVo.measurableSet]
    filter_upwards with y hy
    show u y = θ y * u y
    rw [hθV y hy, one_mul]
  -- 弱导数与 `L^p` 归属
  have hHspec : ∀ is : MultiIndex n, is.length ≤ k →
      HasWeakDerivMulti w is (leib θ (cbJet hu) is) := fun is his =>
    hasWeakDerivMulti_leib (k := k) hθ hθc (cbJet_locallyIntegrable hu hk) (cbJet_step hu)
      (cbJet_nil hu) is his
  have hHmem : ∀ is : MultiIndex n, is.length ≤ k → MemLp (leib θ (cbJet hu) is) p volume := by
    intro is his
    refine ms_memLp_leib hUo hp0 hθ hθc hθs (fun t => ?_) is
    by_cases ht : t.length ≤ k
    · exact cbJet_memLp hu ht
    · rw [cbJet, dite_eq_right ht]
      exact MemLp.zero
  -- `H` 与 `F` 在 `V` 上 `a.e.` 相等
  have hHF : ∀ is : MultiIndex n, is.length ≤ k →
      (fun y => leib θ (cbJet hu) is y - U.indicator (cbJet hu is) y)
        =ᵐ[volume.restrict V] 0 := by
    intro is his
    have hae : cbJet hu is =ᵐ[volume.restrict V] leib θ (cbJet hu) is :=
      cb_hasWeakDerivMulti_ae_eq_on_open hVo huv (cbJet_spec hu his) (hHspec is his)
    filter_upwards [hae, ae_restrict_mem hVo.measurableSet] with y hy hmem
    have hyU : y ∈ U := hVU hmem
    rw [Set.indicator_of_mem hyU, hy]
    simp
  -- 选一个足够小的磨光半径
  have hlim : ∀ is ∈ (listsUpTo (n := n) k), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      eLpNorm (fun y => lpToolsMollify (n := n) ε (leib θ (cbJet hu) is) y
        - leib θ (cbJet hu) is y) p volume < ENNReal.ofReal (δ / 4) := by
    intro is his
    have hlen : is.length ≤ k := mem_listsUpTo.mp his
    have h := mollify_tendsto_Lp' (n := n) hp1 hp (hHmem is hlen)
    rw [ENNReal.tendsto_nhds_zero] at h
    have hle := h (ENNReal.ofReal (δ / 8)) (ENNReal.ofReal_pos.mpr (by positivity))
    refine hle.mono (fun ε hε => ?_)
    refine lt_of_le_of_lt hε ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ is ∈ (listsUpTo (n := n) k),
      eLpNorm (fun y => lpToolsMollify (n := n) ε (leib θ (cbJet hu) is) y
        - leib θ (cbJet hu) is y) p volume < ENNReal.ofReal (δ / 4) :=
    (Finset.eventually_all (listsUpTo (n := n) k)).2 hlim
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hall
  obtain ⟨r, hr0, hr⟩ := hall
  have hr2pos : 0 < r / 2 := by linarith
  have hr2 : r / 2 < r := by linarith
  have hmem_ball : r / 2 ∈ Metric.ball (0 : ℝ) r ∧ (0 : ℝ) < r / 2 := by
    refine ⟨?_, hr2pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr2pos]
    exact hr2
  have hgood : ∀ is ∈ (listsUpTo (n := n) k),
      eLpNorm (fun y => mollify (n := n) (r / 2) hr2pos (leib θ (cbJet hu) is) y
        - leib θ (cbJet hu) is y) p volume < ENNReal.ofReal (δ / 4) := by
    intro is his
    have h := hr hmem_ball is his
    rwa [lpToolsMollify_of_pos hr2pos] at h
  -- 候选 `v`
  refine ⟨fun x => mollify (n := n) (r / 2) hr2pos w (x + c), ?_, ?_⟩
  · exact (mollify_contDiff hwLI (r / 2) hr2pos).comp (contDiff_id.add contDiff_const)
  · intro is his
    have hlen : is.length ≤ k := his
    have himem : is ∈ listsUpTo (n := n) k := mem_listsUpTo.mpr his
    have hH : HasWeakDerivMulti w is (leib θ (cbJet hu) is) := hHspec is hlen
    have hshift : iterDeriv (fun x => mollify (n := n) (r / 2) hr2pos w (x + c)) is
        = fun x => mollify (n := n) (r / 2) hr2pos (leib θ (cbJet hu) is) (x + c) :=
      trace_iterDeriv_mollify_shift hH hr2pos c
    rw [hshift]
    -- 在 `E₀` 上把 `cbJet` 换成零延拓 `F`
    have hFEq : (fun x => cbJet hu is x)
        =ᵐ[volume.restrict E₀] (fun x => U.indicator (cbJet hu is) x) := by
      filter_upwards [ae_restrict_mem hE₀meas] with x hx
      exact (Set.indicator_of_mem (hE₀U hx) _).symm
    have hEqq : eLpNorm (fun x => mollify (n := n) (r / 2) hr2pos (leib θ (cbJet hu) is)
            (x + c) - cbJet hu is x) p (volume.restrict E₀)
        = eLpNorm (fun x => mollify (n := n) (r / 2) hr2pos (leib θ (cbJet hu) is)
            (x + c) - U.indicator (cbJet hu is) x) p (volume.restrict E₀) := by
      apply eLpNorm_congr_ae
      filter_upwards [hFEq] with x hx
      rw [hx]
    rw [hEqq]
    -- 三项分解
    have hdecomp : (fun x => mollify (n := n) (r / 2) hr2pos (leib θ (cbJet hu) is) (x + c)
          - U.indicator (cbJet hu is) x)
        = fun x => (mollify (n := n) (r / 2) hr2pos (leib θ (cbJet hu) is) (x + c)
              - leib θ (cbJet hu) is (x + c))
            + ((leib θ (cbJet hu) is (x + c) - U.indicator (cbJet hu is) (x + c))
              + (U.indicator (cbJet hu is) (x + c) - U.indicator (cbJet hu is) x)) := by
      funext x
      ring
    rw [hdecomp]
    -- 第二项 `a.e.` 为零
    have hBzero : eLpNorm (fun x => leib θ (cbJet hu) is (x + c)
        - U.indicator (cbJet hu is) (x + c)) p (volume.restrict E₀) = 0 := by
      have hnull : volume (V ∩ {y : EuclideanSpace ℝ (Fin n) |
          leib θ (cbJet hu) is y - U.indicator (cbJet hu is) y ≠ 0}) = 0 := by
        have := hHF is hlen
        have h1 : (volume.restrict V) {y : EuclideanSpace ℝ (Fin n) | leib θ (cbJet hu) is y - U.indicator (cbJet hu is) y ≠ 0} = 0 := by
          have := hHF is hlen
          rwa [Filter.EventuallyEq, ae_iff] at this
        rw [Set.inter_comm, ← Measure.restrict_apply₀' hVo.nullMeasurableSet]
        exact h1
      have hpre : volume ((fun x : EuclideanSpace ℝ (Fin n) => x + c) ⁻¹'
          (V ∩ {y : EuclideanSpace ℝ (Fin n) |
            leib θ (cbJet hu) is y - U.indicator (cbJet hu is) y ≠ 0})) = 0 := by
        have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => x + c)
            volume volume := measurePreserving_add_right volume c
        exact hmp.quasiMeasurePreserving.preimage_null hnull
      have hsub : {x : EuclideanSpace ℝ (Fin n) | x ∈ E₀ ∧
          leib θ (cbJet hu) is (x + c) - U.indicator (cbJet hu is) (x + c) ≠ 0}
          ⊆ (fun x : EuclideanSpace ℝ (Fin n) => x + c) ⁻¹'
            (V ∩ {y : EuclideanSpace ℝ (Fin n) |
              leib θ (cbJet hu) is y - U.indicator (cbJet hu is) y ≠ 0}) := by
        rintro x ⟨hxE, hxne⟩
        exact ⟨hE₀V x hxE, hxne⟩
      have hzero : volume {x : EuclideanSpace ℝ (Fin n) | x ∈ E₀ ∧
          leib θ (cbJet hu) is (x + c) - U.indicator (cbJet hu is) (x + c) ≠ 0} = 0 :=
        measure_mono_null hsub hpre
      rw [eLpNorm_eq_zero_iff hp0]
      rw [Filter.EventuallyEq, ae_restrict_iff' hE₀meas]
      rw [ae_iff]
      convert hzero using 2
      ext x
      by_cases hx : x ∈ E₀ <;> simp [hx, sub_eq_zero]
    -- 第三项
    have hCis : eLpNorm (fun x => U.indicator (cbJet hu is) (x + c)
        - U.indicator (cbJet hu is) x) p (volume.restrict E₀)
        < ENNReal.ofReal (δ / 4) :=
      lt_of_le_of_lt (eLpNorm_mono_measure _ Measure.restrict_le_self) (hC is hlen)
    -- 第一项
    have hA : eLpNorm (fun x => mollify (n := n) (r / 2) hr2pos (leib θ (cbJet hu) is) (x + c)
        - leib θ (cbJet hu) is (x + c)) p (volume.restrict E₀) < ENNReal.ofReal (δ / 4) :=
      lt_of_le_of_lt (trace_eLpNorm_mollify_shift_le hp1 hr2pos (hHmem is hlen) c) (hgood is himem)
    -- 组装
    have harith : ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) = ENNReal.ofReal (δ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    calc eLpNorm (fun x => (mollify (n := n) (r / 2) hr2pos (leib θ (cbJet hu) is) (x + c)
            - leib θ (cbJet hu) is (x + c))
          + ((leib θ (cbJet hu) is (x + c) - U.indicator (cbJet hu is) (x + c))
            + (U.indicator (cbJet hu is) (x + c) - U.indicator (cbJet hu is) x))) p
          (volume.restrict E₀)
        ≤ eLpNorm (fun x => mollify (n := n) (r / 2) hr2pos (leib θ (cbJet hu) is) (x + c)
              - leib θ (cbJet hu) is (x + c)) p (volume.restrict E₀)
            + eLpNorm (fun x => (leib θ (cbJet hu) is (x + c) - U.indicator (cbJet hu is) (x + c))
              + (U.indicator (cbJet hu is) (x + c) - U.indicator (cbJet hu is) x)) p
              (volume.restrict E₀) := eLpNorm_add_le hp1
      _ ≤ eLpNorm (fun x => mollify (n := n) (r / 2) hr2pos (leib θ (cbJet hu) is) (x + c)
              - leib θ (cbJet hu) is (x + c)) p (volume.restrict E₀)
            + (eLpNorm (fun x => leib θ (cbJet hu) is (x + c)
                - U.indicator (cbJet hu is) (x + c)) p (volume.restrict E₀)
              + eLpNorm (fun x => U.indicator (cbJet hu is) (x + c)
                - U.indicator (cbJet hu is) x) p (volume.restrict E₀)) := by
          gcongr
          exact eLpNorm_add_le hp1
      _ ≤ ENNReal.ofReal (δ / 4) + (0 + ENNReal.ofReal (δ / 4)) := by
          refine add_le_add hA.le (add_le_add hBzero.le hCis.le)
      _ = ENNReal.ofReal (δ / 2) := by rw [zero_add, harith]
      _ < ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          linarith


/-! ## 6. Step 6 的工具：截断的 Leibniz 和的 `L^p` 估计 -/

/-- 光滑函数的一次迭代导数是弱导数（在 `iterDeriv_cons` 的形式下）。 -/
theorem hasWeakDeriv_iterDeriv {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (t : MultiIndex n) (i : Fin n) :
    HasWeakDeriv (iterDeriv f t) (iterDeriv f (i :: t)) i := by
  rw [iterDeriv_cons]
  exact hasWeakDeriv_of_contDiff (contDiff_iterDeriv hf t) i

/-- **有界因子不增 `L^p` 半范数**：`|ψ| ≤ M` 时 `‖ψ·f‖_{L^p} ≤ M‖f‖_{L^p}`。 -/
theorem eLpNorm_mul_le_of_abs_le {p : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f ψ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : AEStronglyMeasurable f μ) (hψ : AEStronglyMeasurable ψ μ)
    (h : ∀ x, |ψ x| ≤ M) :
    eLpNorm (fun x => ψ x * f x) p μ ≤ ENNReal.ofReal M * eLpNorm f p μ := by
  have h1 : eLpNorm (fun x => ψ x * f x) p μ ≤ eLpNorm (fun x => M * f x) p μ := by
    refine eLpNorm_mono (hψ.mul hf) (fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)
  have h2 : eLpNorm (fun x => M * f x) p μ = ENNReal.ofReal M * eLpNorm f p μ := by
    have hsmul : (fun x => M * f x) = M • f := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM]
  rw [← h2]
  exact h1

/-- **Leibniz 和的 `L^p` 界**（原文 Step 6 的逐片常数）。

存在只依赖 `θ`、`k` 的有限常数 `C`，使得对任意 jet `V` 与 `|is| ≤ k`，

`‖leib θ V is‖_{L^p(Ω)} ≤ C · Σ_{|t|≤k} ‖V t‖_{L^p(Ω)}`。

证明：`leib` 是 `Σ_σ D^{subIdx is σ}θ · V (…)`，逐项用
`‖ψ·f‖ ≤ sup|ψ| · ‖f‖`，再对 `σ` 求和、把每个 `‖V t‖` 放大为全和。 -/
theorem exists_eLpNorm_leib_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (k : ℕ)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : ContDiff ℝ (↑(⊤ : ℕ∞)) θ)
    (hθc : HasCompactSupport θ) {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (V : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ)
      (_hV : ∀ t, AEStronglyMeasurable (V t) (volume.restrict Ω))
      (is : MultiIndex n) (_his : is.length ≤ k),
      eLpNorm (leib θ V is) p (volume.restrict Ω) ≤
        C * ∑ t ∈ listsUpTo (n := n) k, eLpNorm (V t) p (volume.restrict Ω) := by
  classical
  -- 每个 `(is, σ)` 的 `sup |D^{subIdx is σ}θ|`
  set M : (is : MultiIndex n) → Mask is → ℝ := fun is σ =>
    Classical.choose ((hasCompactSupport_iterDeriv hθc (subIdx is σ)).exists_bound_of_continuous
      (contDiff_iterDeriv hθ (subIdx is σ)).continuous) with hMdef
  have hMle : ∀ is σ (x : EuclideanSpace ℝ (Fin n)),
      |iterDeriv θ (subIdx is σ) x| ≤ M is σ := by
    intro is σ x
    have h := Classical.choose_spec
      ((hasCompactSupport_iterDeriv hθc (subIdx is σ)).exists_bound_of_continuous
        (contDiff_iterDeriv hθ (subIdx is σ)).continuous)
    rw [hMdef]
    simpa [Real.norm_eq_abs] using h x
  have hM0 : ∀ is σ, 0 ≤ M is σ := fun is σ => le_trans (abs_nonneg _) (hMle is σ 0)
  refine ⟨∑ is ∈ listsUpTo (n := n) k, ∑ σ : Mask is, ENNReal.ofReal (M is σ), ?_, ?_⟩
  · refine ENNReal.sum_lt_top.mpr ?_
    intro is _
    refine ENNReal.sum_lt_top.mpr ?_
    intro σ _
    exact ENNReal.ofReal_lt_top
  · intro V hV is his
    -- `V` 的各个分量被总和控制（只对 `|t| ≤ k` 的 `t` 需要）
    have hS : ∀ t : MultiIndex n, t.length ≤ k →
        eLpNorm (V t) p (volume.restrict Ω)
          ≤ ∑ t ∈ listsUpTo (n := n) k, eLpNorm (V t) p (volume.restrict Ω) := by
      intro t ht
      exact Finset.single_le_sum (f := fun t => eLpNorm (V t) p (volume.restrict Ω))
        (fun _ _ => zero_le) (mem_listsUpTo.mpr ht)
    have hleib : leib θ V is =
        ∑ σ : Mask is, (fun x => iterDeriv θ (subIdx is σ) x * V (subIdx is (cmask σ)) x) := by
      funext x
      rw [leib, Finset.sum_apply]
    calc eLpNorm (leib θ V is) p (volume.restrict Ω)
        = eLpNorm (∑ σ : Mask is,
            (fun x => iterDeriv θ (subIdx is σ) x * V (subIdx is (cmask σ)) x)) p
            (volume.restrict Ω) := by rw [hleib]
      _ ≤ ∑ σ : Mask is, eLpNorm (fun x => iterDeriv θ (subIdx is σ) x *
            V (subIdx is (cmask σ)) x) p (volume.restrict Ω) :=
          eLpNorm_sum_le hp1
      _ ≤ ∑ σ : Mask is, ENNReal.ofReal (M is σ) *
            eLpNorm (V (subIdx is (cmask σ))) p (volume.restrict Ω) := by
          refine Finset.sum_le_sum (fun σ _ => ?_)
          exact eLpNorm_mul_le_of_abs_le (hM0 is σ) (hV _)
            ((contDiff_iterDeriv hθ (subIdx is σ)).continuous.aestronglyMeasurable) (hMle is σ)
      _ ≤ ∑ σ : Mask is, ENNReal.ofReal (M is σ) *
            (∑ t ∈ listsUpTo (n := n) k, eLpNorm (V t) p (volume.restrict Ω)) := by
          refine Finset.sum_le_sum (fun σ _ => ?_)
          gcongr
          exact hS _ (subIdx_length_le is (cmask σ) |>.trans his)
      _ = (∑ σ : Mask is, ENNReal.ofReal (M is σ)) *
            (∑ t ∈ listsUpTo (n := n) k, eLpNorm (V t) p (volume.restrict Ω)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ is ∈ listsUpTo (n := n) k, ∑ σ : Mask is, ENNReal.ofReal (M is σ)) *
            (∑ t ∈ listsUpTo (n := n) k, eLpNorm (V t) p (volume.restrict Ω)) := by
          gcongr
          exact Finset.single_le_sum (f := fun is =>
            ∑ σ : Mask is, ENNReal.ofReal (M is σ)) (fun _ _ => zero_le)
            (mem_listsUpTo.mpr his)
