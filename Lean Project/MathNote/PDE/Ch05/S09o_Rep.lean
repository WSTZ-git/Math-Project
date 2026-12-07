import MathNote.PDE.Ch05.S09n_Mollify

/-!
# 第 5 章 §9 定理 4：(i) 的代表元改写（第 33、34、41 条）

对应 LaTeX：`contents/Chapter-05/section-09.tex`
（`theorem:ch05-更好空间映射`，L327–379；`Step 2` L358–370、`Step 3` L372–376）。

## 一、这一步要解决什么

定理 4 的 (i) 断言「在一个零测集上重新定义之后 `u ∈ C([0,T];H^{m+1}(U))`」。
按字面读，它要求先知道端点值 `u(0)`、`u(T)`；而第 41 条指出，`t` 方向磨光的修正
恰恰需要这两个端点值，故字面路线是循环。

本文件改用**代表元改写**，不问 `ū` 在端点的值，而构造 `F ∈ C([0,T];H^{m+1})`
使 `ū(t) = F(t)` 对 a.e. `t` 成立。`F` 只用**内部**信息：把 `F(t)` 取作
`ū` 在 `t` 处的零阶代表 `W ∅ t`。端点 `t = 0, T` 不预先知道，由 `F` 的连续性取值。
这就是第 41 条补救 1（只在内部做、端点由连续性取）的实现；补救 2 所需的端点值完全不需要。

载体取 `Ω = univ`（全空间 `volume`）：本库的 `HasWeakDerivMulti` 是全空间谓词
（检验积分遍历 `ℝⁿ`），故 `L²` 极限也只能用全空间的 `eLpNorm`。
`ū = Eu` 在 `V` 中紧支撑，故 `H^{m+1}(ℝⁿ)` 的结论可再限制到 `V`（本文件不做这一步）。

## 二、输入与输出

输入是 `Step 2` 的逐层输出：

* `hae`：对 a.e. `t`，`W γ t` 是 `ū(t)` 的 `γ` 阶空间弱导数（`hder` 的 a.e. 版本）；
* `hcont`：每个 `t ↦ [W γ t]`（全空间 `L²` 类）在 `[0,T]` 上连续；
* `hmem`：每个 `W γ t` 属于 `L²(ℝⁿ)`。

输出：

* `MemCTimeHm univ T (m+1) F`（即 (i)）；
* `ū = F` a.e.；
* **对每个 `t ∈ [0,T]`**（不只 a.e.）`W γ t` 是 `F(t)` 的 `γ` 阶弱导数。

最后一条把 `hder` 由假设降为结论：这正是「`hder` 接口」的消去。

## 三、环境清单

| 内容 | Lean 声明 |
|---|---|
| `L²` 类收敛 ⟹ 差的 `eLpNorm` 收敛 | `rep_tendsto_eLpNorm_sub_of_tendsto_h1ZeroLp` |
| 弱导数在 `L²` 极限下封闭（单方向） | `hasWeakDeriv_of_tendsto_eLpNorm` |
| 弱导数在 `L²` 极限下封闭（多重指标、沿好时刻列） | `hasWeakDerivMulti_of_good_seq` |
| 由 a.e. 弱导数取内部好时刻列 | `rep_exists_good_seq` |
| **代表元改写：(i)** | `exists_representative_memCTimeHm` |
| 把 (ii) 归约到逐层极大值估计 | `theorem4_ii_reduction` |

## 四、解析内容与后续补齐（路线登记）

`hcont` 与逐层极大值估计 `hB` **不是**编码接口，而是 `Step 2` 的解析内容：
它们要求 `t ↦ ‖D^γū(t)‖²` 的**一阶能量恒等式**
（第 34 条：`d/dt‖Dū‖² = -2∫ Δū·ū'` 的严格化）。`S09l` 只给出**有界**算子 `S`
的版本；`S → ∂ᵢ` 的极限（真 `∂ᵢ` 无界）由 `S09n_Mollify.lean`、`S09p_EnergyId.lean`
补上。因此

* 本文件在 `theorem4_ii_reduction` 中把 (ii) 归约到 `hB`；
* `hcont`、`hB` 后分别由 `S09af_LionsMagenes.lean` 与 `S09t_IIfin.lean` 消去；
  代表元改写消掉的是 `hder`。

（另：`t ↦ ‖ū(t)‖_{H^{m+1}}` 的绝对连续性本身**不能**给出 `H^{m+1}` 中的极限
`F(t) = lim_{s→t} ū(s)` —— 范数绝对连续而曲线不收敛的例子是旋转的单位向量。
本文件因此不用「半范数绝对连续」路线，而用 `L²` 类连续 + 弱导数在 `L²` 极限下封闭。）
-/

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace LeanProject.PDE

variable {n : ℕ}

namespace ch05s09

open otherSpaces

local notation "Vol" => (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## 1. `L²` 类收敛 ⟹ 差的 `eLpNorm` 收敛 -/

/-- **`L²` 类收敛的 `eLpNorm` 形式**：若 `t ↦ [F t]` 在 `t₀` 连续，则
`eLpNorm (F t - F t₀) → 0`。

证明：`‖[F t] - [F t₀]‖ = (eLpNorm (F t - F t₀)).toReal`（`norm_h1ZeroLp_sub`），
再用 `ENNReal.ofReal_toReal` 换回 `eLpNorm`。 -/
theorem rep_tendsto_eLpNorm_sub_of_tendsto_h1ZeroLp
    {α : Type*} {l : Filter α} {F : α → EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ τ, MemLp (F τ) 2 Vol) (hy : MemLp y 2 Vol)
    (h : Tendsto (fun τ => h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (F τ)) l
      (𝓝 (h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n))) y))) :
    Tendsto (fun τ => eLpNorm (fun x => F τ x - y x) 2 Vol) l (𝓝 0) := by
  classical
  -- 差的 L² 范数趋于零
  have hconst : Tendsto (fun _ : α =>
      h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n))) y) l
      (𝓝 (h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n))) y)) :=
    tendsto_const_nhds
  have hsub : Tendsto (fun τ => h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (F τ)
      - h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n))) y) l (𝓝 0) := by
    have := h.sub hconst
    simpa using this
  have hnorm : Tendsto (fun τ => ‖h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (F τ)
      - h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n))) y‖) l (𝓝 0) := by
    simpa using hsub.norm
  -- 换成 eLpNorm 的 	oReal（先在 olume.restrict univ 上，再换回 olume）
  have htoReal1 : Tendsto (fun τ => (eLpNorm (fun x => F τ x - y x) 2
      (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin n))))).toReal) l (𝓝 0) := by
    refine hnorm.congr' (Eventually.of_forall fun τ => ?_)
    exact norm_h1ZeroLp_sub (by simpa using hF τ) (by simpa using hy)
  have htoReal : Tendsto (fun τ => (eLpNorm (fun x => F τ x - y x) 2 Vol).toReal)
      l (𝓝 0) := by
    simpa only [Measure.restrict_univ] using htoReal1
  -- 	oReal 收敛 + 有限性 ⟹ eLpNorm 收敛
  have hfin : ∀ τ, eLpNorm (fun x => F τ x - y x) 2 Vol ≠ ⊤ :=
    fun τ => ((hF τ).sub hy).eLpNorm_lt_top.ne
  have hEq : (fun τ => eLpNorm (fun x => F τ x - y x) 2 Vol)
      = fun τ => ENNReal.ofReal ((eLpNorm (fun x => F τ x - y x) 2 Vol).toReal) := by
    funext τ
    exact (ENNReal.ofReal_toReal (hfin τ)).symm
  rw [hEq]
  have hcomp := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp htoReal
  simpa [Function.comp_def] using hcomp

/-! ## 2. 弱导数在 `L²` 极限下封闭 -/

/-- **单方向弱导数在 `L²` 极限下封闭**：若 `g k` 是 `u k` 沿 `i` 的弱导数、
`u k → uLim`、`g k → gLim` 于 `L²`，则 `gLim` 是 `uLim` 沿 `i` 的弱导数。

证明：对试验函数 `ψ`，两侧的积分各自通过 `L²` 收敛取极限
（`tendsto_integral_mul_of_eLpNorm`），逐 `k` 的恒等式取极限即得。 -/
theorem hasWeakDeriv_of_tendsto_eLpNorm {i : Fin n}
    {u g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {uLim gLim : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ k, HasWeakDeriv (u k) (g k) i)
    (hu : ∀ k, MemLp (u k) 2 Vol) (hg : ∀ k, MemLp (g k) 2 Vol)
    (huLim : MemLp uLim 2 Vol) (hgLim : MemLp gLim 2 Vol)
    (huconv : Tendsto (fun k => eLpNorm (fun x => u k x - uLim x) 2 Vol) atTop (𝓝 0))
    (hgconv : Tendsto (fun k => eLpNorm (fun x => g k x - gLim x) 2 Vol) atTop (𝓝 0)) :
    HasWeakDeriv uLim gLim i := by
  classical
  refine ⟨huLim.locallyIntegrable (by norm_num),
    hgLim.locallyIntegrable (by norm_num), ?_⟩
  intro φ hφcd hφc
  -- 试验函数与它的方向导数
  have hDφcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (iterDeriv φ [i]) := contDiff_iterDeriv hφcd [i]
  have hDφc : HasCompactSupport (iterDeriv φ [i]) := hasCompactSupport_iterDeriv hφc [i]
  have hDφmem : MemLp (iterDeriv φ [i]) 2 Vol :=
    memLp_of_testFunction_univ ⟨hDφcd, hDφc, Set.subset_univ _⟩
  have hφmem : MemLp φ 2 Vol := memLp_of_testFunction_univ ⟨hφcd, hφc, Set.subset_univ _⟩
  -- 逐 `k` 的恒等式
  have hstep : ∀ k, ∫ x, u k x * iterDeriv φ [i] x = -∫ x, g k x * φ x := by
    intro k
    simpa only [iterDeriv_cons, iterDeriv_nil] using (h k).integral_eq_neg hφcd hφc
  -- 左端的极限
  have hL : Tendsto (fun k => ∫ x, u k x * iterDeriv φ [i] x) atTop
      (𝓝 (∫ x, uLim x * iterDeriv φ [i] x)) := by
    have h0 : Tendsto (fun k => ∫ x, iterDeriv φ [i] x * u k x) atTop
        (𝓝 (∫ x, iterDeriv φ [i] x * uLim x)) :=
      tendsto_integral_mul_of_eLpNorm hDφmem hu huLim huconv
    have hfun : (fun k => ∫ x, u k x * iterDeriv φ [i] x)
        = fun k => ∫ x, iterDeriv φ [i] x * u k x := by
      funext k
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [hfun]
    have hlim : (∫ x, uLim x * iterDeriv φ [i] x)
        = ∫ x, iterDeriv φ [i] x * uLim x :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [hlim]
    exact h0
  -- 右端的极限
  have hR : Tendsto (fun k => ∫ x, u k x * iterDeriv φ [i] x) atTop
      (𝓝 (-∫ x, gLim x * φ x)) := by
    have h0 : Tendsto (fun k => -(∫ x, φ x * g k x)) atTop
        (𝓝 (-(∫ x, φ x * gLim x))) :=
      (tendsto_integral_mul_of_eLpNorm hφmem hg hgLim hgconv).neg
    have hfun : (fun k => ∫ x, u k x * iterDeriv φ [i] x)
        = fun k => -(∫ x, φ x * g k x) := by
      funext k
      rw [hstep k]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [hfun]
    have hlim : (-∫ x, gLim x * φ x) = -(∫ x, φ x * gLim x) := by
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [hlim]
    exact h0
  exact tendsto_nhds_unique hL hR

/-! ## 3. 多重指标版本（沿一列好时刻） -/

/-- **多重指标弱导数沿一列时刻的极限**：设 `s k → t`、`s k ∈ [0,T]`，`W` 的各阶代表
在 `[0,T]` 上 `L²` 连续（`hcont`），且每个 `s k` 处 `W γ (s k)` 确实是 `ū (s k)` 的
`γ` 阶弱导数（`hgood`）。则**在每个** `t ∈ [0,T]` 处，`W γ t` 是 `W ∅ t` 的
`γ` 阶弱导数。

对 `γ` 归纳，单步用 `hasWeakDeriv_of_tendsto_eLpNorm`。中间层的代表由
`HasWeakDerivMulti.ae_eq`（弱导数 a.e. 唯一）与 `hgood` 在该层的值对齐。 -/
theorem hasWeakDerivMulti_of_good_seq {T : ℝ} {m : ℕ}
    {s : ℕ → ℝ} {t : ℝ} {ū : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {W : MultiIndex n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : Tendsto s atTop (𝓝 t)) (hsin : ∀ k, s k ∈ Set.Icc 0 T)
    (ht : t ∈ Set.Icc 0 T)
    (hmem : ∀ γ τ, MemLp (W γ τ) 2 Vol)
    (hcont : ∀ γ, ContinuousOn (fun τ => h1ZeroLp
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (W γ τ)) (Set.Icc 0 T))
    (hgood : ∀ (k : ℕ) (γ : MultiIndex n), γ.length ≤ m + 1 →
      HasWeakDerivMulti (ū (s k)) γ (W γ (s k))) :
    ∀ (γ : MultiIndex n), γ.length ≤ m + 1 →
      HasWeakDerivMulti (W [] t) γ (W γ t) := by
  classical
  -- `s` 最终落在 `[0,T]` 内
  have hs' : Tendsto s atTop (𝓝[Set.Icc 0 T] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall hsin⟩
  -- 每一层的类在 `s k` 处收敛到 `t` 处
  have hlim : ∀ γ : MultiIndex n,
      Tendsto (fun k => h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (W γ (s k)))
        atTop (𝓝 (h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (W γ t))) := by
    intro γ
    exact ((hcont γ) t ht).tendsto.comp hs'
  have hconv : ∀ γ : MultiIndex n,
      Tendsto (fun k => eLpNorm (fun x => W γ (s k) x - W γ t x) 2 Vol) atTop (𝓝 0) := by
    intro γ
    exact rep_tendsto_eLpNorm_sub_of_tendsto_h1ZeroLp (F := fun k => W γ (s k))
      (y := W γ t) (fun k => hmem γ (s k)) (hmem γ t) (by simpa using hlim γ)
  -- 对多重指标归纳
  intro γ
  induction γ with
  | nil =>
      intro _
      exact hasWeakDerivMulti_nil _
  | cons i is ih =>
      intro hγ
      have his : is.length ≤ m + 1 := by
        have h := hγ
        simp only [List.length_cons] at h
        omega
      -- 逐 `k` 的单步弱导数（中间层用 `W is`，由 a.e. 唯一性对齐）
      have hstep : ∀ k, HasWeakDeriv (W is (s k)) (W (i :: is) (s k)) i := by
        intro k
        obtain ⟨h', hh', hg'⟩ := hgood k (i :: is) hγ
        have hEq : h' =ᵐ[Vol] W is (s k) :=
          HasWeakDerivMulti.ae_eq hh' (hgood k is his)
        exact hg'.congr hEq (Filter.EventuallyEq.refl _ _)
      exact ⟨W is t, ih his,
        hasWeakDeriv_of_tendsto_eLpNorm hstep
          (fun k => hmem is (s k)) (fun k => hmem (i :: is) (s k))
          (hmem is t) (hmem (i :: is) t) (hconv is) (hconv (i :: is))⟩

/-! ## 4. 由 a.e. 弱导数取内部好时刻列 -/

/-- **a.e. 弱导数给出零测集**：若 `W γ τ` 对 a.e. `τ` 是 `ū τ` 的弱导数，则
坏时刻集 `{τ ∈ (0,T) | 某个 γ 处失效}` 是零测集。 -/
theorem rep_ae_null_hasWeakDerivMulti {T : ℝ} {m : ℕ}
    {ū : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {W : ↥(listsUpTo (n := n) (m + 1)) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hae : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)), ∀ γ,
      HasWeakDerivMulti (ū τ) γ.1 (W γ τ)) :
    volume {τ : ℝ | τ ∈ Set.Ioo 0 T ∧
      ¬ (∀ γ, HasWeakDerivMulti (ū τ) γ.1 (W γ τ))} = 0 := by
  classical
  have h1 : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Set.Ioo 0 T →
      ∀ γ, HasWeakDerivMulti (ū τ) γ.1 (W γ τ) :=
    (ae_restrict_iff' measurableSet_Ioo).mp hae
  have h2 : ∀ᵐ τ ∂(volume : Measure ℝ),
      ¬ (τ ∈ Set.Ioo 0 T ∧ ¬ (∀ γ, HasWeakDerivMulti (ū τ) γ.1 (W γ τ))) := by
    filter_upwards [h1] with τ hτ hcon
    exact hcon.2 (hτ hcon.1)
  simpa only [not_not] using ae_iff.mp h2

/-- **内部好时刻列**：对每个 `t ∈ [0,T]` 与每个 `k`，存在 `s k` 使
`dist (s k) t < 1/(k+1)`、`s k ∈ (0,T)`，且 `s k` 处的各阶弱导数由 `W` 给出。
（区间取 `(max 0 (t-δ), min T (t+δ))`，它非空且落在 `(0,T)` 内；
坏集零测故不能包含这个非空开区间。） -/
theorem rep_exists_good_seq {T : ℝ} (hT : 0 < T) {m : ℕ}
    {ū : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {W : ↥(listsUpTo (n := n) (m + 1)) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hae : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)), ∀ γ,
      HasWeakDerivMulti (ū τ) γ.1 (W γ τ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 t) ∧ (∀ k, s k ∈ Set.Ioo 0 T) ∧
      (∀ (k : ℕ) (γ : ↥(listsUpTo (n := n) (m + 1))),
        HasWeakDerivMulti (ū (s k)) γ.1 (W γ (s k))) := by
  classical
  set N : Set ℝ := {τ : ℝ | τ ∈ Set.Ioo 0 T ∧
    ¬ (∀ γ, HasWeakDerivMulti (ū τ) γ.1 (W γ τ))} with hN
  have hN0 : volume N = 0 := rep_ae_null_hasWeakDerivMulti (T := T) hae
  -- 在每个区间里挑一个好时刻
  have hkey : ∀ k : ℕ, ∃ s : ℝ,
      s ∈ Set.Ioo (max 0 (t - 1 / ((k : ℝ) + 1)))
        (min T (t + 1 / ((k : ℝ) + 1))) ∧ s ∉ N := by
    intro k
    have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlt : max 0 (t - 1 / ((k : ℝ) + 1)) < min T (t + 1 / ((k : ℝ) + 1)) := by
      have h1 : max 0 (t - 1 / ((k : ℝ) + 1)) < T := by
        by_cases hle : t - 1 / ((k : ℝ) + 1) ≤ 0
        · rw [max_eq_left hle]
          exact hT
        · rw [max_eq_right (le_of_lt (lt_of_not_ge hle))]
          linarith [ht.2]
      have h2 : max 0 (t - 1 / ((k : ℝ) + 1)) < t + 1 / ((k : ℝ) + 1) := by
        have h0 : (0 : ℝ) < t + 1 / ((k : ℝ) + 1) := by linarith [ht.1]
        by_cases hle : t - 1 / ((k : ℝ) + 1) ≤ 0
        · rw [max_eq_left hle]
          exact h0
        · rw [max_eq_right (le_of_lt (lt_of_not_ge hle))]
          linarith
      exact lt_min h1 h2
    by_contra hcon
    push_neg at hcon
    have hsub : Set.Ioo (max 0 (t - 1 / ((k : ℝ) + 1)))
        (min T (t + 1 / ((k : ℝ) + 1))) ⊆ N := fun s hs => hcon s hs
    have hzero : volume (Set.Ioo (max 0 (t - 1 / ((k : ℝ) + 1)))
        (min T (t + 1 / ((k : ℝ) + 1)))) = 0 :=
      measure_mono_null hsub hN0
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero
    linarith
  choose s hsJ hsN using hkey
  -- 位置与距离估计
  have hsIoo : ∀ k, s k ∈ Set.Ioo 0 T := by
    intro k
    obtain ⟨h1, h2⟩ := hsJ k
    exact ⟨lt_of_le_of_lt (le_max_left 0 _) h1, lt_of_lt_of_le h2 (min_le_left T _)⟩
  have hsdist : ∀ k, dist (s k) t < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨h1, h2⟩ := hsJ k
    have h1' : t - 1 / ((k : ℝ) + 1) < s k := lt_of_le_of_lt (le_max_right 0 _) h1
    have h2' : s k < t + 1 / ((k : ℝ) + 1) := lt_of_lt_of_le h2 (min_le_right T _)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨s, ?_, hsIoo, ?_⟩
  · have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun k => dist_nonneg) (fun k => (hsdist k).le) h0)
  · intro k γ
    have hP : ∀ γ : ↥(listsUpTo (n := n) (m + 1)),
        HasWeakDerivMulti (ū (s k)) γ.1 (W γ (s k)) := by
      by_contra hcon
      exact (hsN k) ⟨hsIoo k, hcon⟩
    exact hP γ

/-! ## 5. 代表元改写：(i) -/

/-- **定理 4 的 (i)：代表元改写**（`Ω = univ`）。

设 `W γ t` 对 a.e. `t` 是 `ū(t)` 的 `γ` 阶空间弱导数（`hae`），
每个 `t ↦ [W γ t]` 在 `[0,T]` 上 `L²(ℝⁿ)` 连续（`hcont`），且各时刻属 `L²(ℝⁿ)`（`hmem`）。
则存在 `F`（取作零阶代表 `t ↦ W ∅ t`）使

* `MemCTimeHm univ T (m+1) F`，即 `F ∈ C([0,T];H^{m+1}(ℝⁿ))`（(i)）；
* `ū = F` 于 `(0,T)` 上几乎处处；
* **每个** `t ∈ [0,T]` 处 `W γ t` 都是 `F(t)` 的 `γ` 阶弱导数（`hder` 由假设降为结论）。

端点 `0, T` 不预先给定，由 `F` 的连续性取值 —— 这就是绕开第 41 条端点循环的地方。 -/
theorem exists_representative_memCTimeHm [NeZero n] {T : ℝ} (hT : 0 < T) {m : ℕ}
    {ū : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {W : ↥(listsUpTo (n := n) (m + 1)) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hmem : ∀ γ τ, MemLp (W γ τ) 2 Vol)
    (hcont : ∀ γ, ContinuousOn (fun τ => h1ZeroLp
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (W γ τ)) (Set.Icc 0 T))
    (hae : ∀ᵐ τ ∂(volume.restrict (Set.Ioo 0 T)), ∀ γ,
      HasWeakDerivMulti (ū τ) γ.1 (W γ τ)) :
    ∃ F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      MemCTimeHm (Set.univ : Set (EuclideanSpace ℝ (Fin n))) T (m + 1) F ∧
      ū =ᵐ[volume.restrict (Set.Ioo 0 T)] F ∧
      (∀ t ∈ Set.Icc 0 T, ∀ γ, HasWeakDerivMulti (F t) γ.1 (W γ t)) := by
  classical
  -- 零阶指标
  let nilIdx : ↥(listsUpTo (n := n) (m + 1)) := ⟨[], by rw [mem_listsUpTo]; simp⟩
  -- 把 `W` 延拓成 `MultiIndex` 上的族（重建引理要求全定义）
  let W' : MultiIndex n → ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun γ τ =>
    if h : γ.length ≤ m + 1 then W ⟨γ, mem_listsUpTo.mpr h⟩ τ else W nilIdx 0
  have hW' : ∀ (γ : MultiIndex n) (h : γ.length ≤ m + 1),
      W' γ = W ⟨γ, mem_listsUpTo.mpr h⟩ := by
    intro γ h
    funext τ
    simp only [W', dif_pos h]
  -- §2–4 的输入
  have hmem' : ∀ (γ : MultiIndex n) (τ : ℝ), MemLp (W' γ τ) 2 Vol := by
    intro γ τ
    by_cases h : γ.length ≤ m + 1
    · rw [hW' γ h]
      exact hmem ⟨γ, mem_listsUpTo.mpr h⟩ τ
    · simp only [W', dif_neg h]
      exact hmem nilIdx 0
  have hcont' : ∀ γ : MultiIndex n,
      ContinuousOn (fun τ => h1ZeroLp
        (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (W' γ τ)) (Set.Icc 0 T) := by
    intro γ
    by_cases h : γ.length ≤ m + 1
    · have hfun : (fun τ => h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (W' γ τ))
          = fun τ => h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
              (W ⟨γ, mem_listsUpTo.mpr h⟩ τ) := by
        funext τ
        rw [hW' γ h]
      rw [hfun]
      exact hcont ⟨γ, mem_listsUpTo.mpr h⟩
    · have hfun : (fun τ => h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (W' γ τ))
          = fun _ => h1ZeroLp (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (W nilIdx 0) := by
        funext τ
        simp only [W', dif_neg h]
      rw [hfun]
      exact continuous_const.continuousOn
  -- 每个 `t` 处的弱导数（用内部好时刻列）
  have hder : ∀ t ∈ Set.Icc 0 T, ∀ γ : ↥(listsUpTo (n := n) (m + 1)),
      HasWeakDerivMulti (W nilIdx t) γ.1 (W γ t) := by
    intro t ht γ
    obtain ⟨s, hs, hsin, hgood⟩ := rep_exists_good_seq (T := T) hT hae ht
    have hsinIcc : ∀ k, s k ∈ Set.Icc 0 T :=
      fun k => ⟨(hsin k).1.le, (hsin k).2.le⟩
    have hgood' : ∀ (k : ℕ) (β : MultiIndex n), β.length ≤ m + 1 →
        HasWeakDerivMulti (ū (s k)) β (W' β (s k)) := by
      intro k β hβ
      rw [hW' β hβ]
      exact hgood k ⟨β, mem_listsUpTo.mpr hβ⟩
    have h := hasWeakDerivMulti_of_good_seq hs hsinIcc ht hmem' hcont' hgood'
      γ.1 (mem_listsUpTo.mp γ.2)
    -- 把 `W'` 换回 `W`
    have h1 : W' [] t = W nilIdx t := by
      have hh := hW' ([] : MultiIndex n) (by simp)
      simpa using congrFun hh t
    have h2 : W' γ.1 t = W γ t := by
      rw [hW' γ.1 (mem_listsUpTo.mp γ.2)]
    simpa only [h1, h2] using h
  refine ⟨fun t => W nilIdx t, ?_, ?_, hder⟩
  · exact step3_continuity (ũ := fun t => W nilIdx t) (W := W) hder
      (fun γ τ => by simpa using hmem γ τ) hcont
  · filter_upwards [hae] with t ht
    exact (ht nilIdx).symm

/-! ## 6. (ii) 的归约：逐层极大值估计 ⟹ `H^{m+1}` 估计 -/

/-- **(ii) 的归约**：若逐层有极大值估计
`‖D^γ F(t)‖_{L²} ≤ B γ`（对一切 `t ∈ [0,T]`），则
`‖F(t)‖_{H^{m+1}} ≤ ∑_γ B γ`。

**这不是 (ii) 的证明**：`hB` 正是 `Step 2` 要交付的逐层估计（一阶能量恒等式 +
`t₀` 手法），本文件没有证成它（见文件头第四节）。本定理只把 (ii) 精确归约到 `hB`，
其中 `hder` 已由 `exists_representative_memCTimeHm` 给出（不再是假设）。 -/
theorem theorem4_ii_reduction [NeZero n] {T : ℝ} {m : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {W : ↥(listsUpTo (n := n) (m + 1)) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hder : ∀ t ∈ Set.Icc 0 T, ∀ γ, HasWeakDerivMulti (F t) γ.1 (W γ t))
    (hmem : ∀ γ τ, MemLp (W γ τ) 2 Vol)
    {B : ↥(listsUpTo (n := n) (m + 1)) → ℝ}
    (hB : ∀ γ, ∀ t ∈ Set.Icc 0 T,
      (eLpNorm (W γ t) 2 Vol).toReal ≤ B γ) :
    ∀ t ∈ Set.Icc 0 T,
      (hmENorm (Set.univ : Set (EuclideanSpace ℝ (Fin n))) (m + 1) (F t)).toReal
        ≤ ∑ γ, B γ := by
  have h := step3_bound (Ω := Set.univ) (ũ := F) (W := W) hder
    (fun γ τ => by simpa using hmem γ τ)
    (fun γ t ht => by simpa using hB γ t ht)
  simpa using h

end ch05s09

end LeanProject.PDE
