import Mathlib
import MathNote.PDE.WeakDeriv.Sobolev
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.Extension.Extension
import MathNote.PDE.Inequalities.SobolevInequality

/-!
# 紧性：Rellich--Kondrachov（§7）

对应 LaTeX：`Chapter-05/section-07.tex`。

* `finDimLpNorm_le`：有限维空间中 `L^p` 与 `L^∞` 范数的比较
  （`lemma:有限维lp与ln范数`）
* `IsCompactEmbedding`：紧嵌入的定义（`definition:ch05-紧嵌入`）
* `rellichKondrachov`：**Rellich--Kondrachov 紧性定理**
  （`theorem:Rellich--Kondrachov紧性定理`）
* `rellichKondrachov_holder`：`p > n` 时的 `C^{0,γ}` 紧嵌入

## 声明清单与状态

| 声明 | 状态 |
|---|---|
| `finDimLpNorm_le` | 已证（有限维 `l^p`/`l^∞` 范数比较） |
| `finDim_holder` | 已证（有限维 Hölder） |
| `IsCompactEmbedding` | 定义 |
| `rellichKondrachov` | **已证**（连续嵌入 `fk_rellich_continuous` + 紧性 `fk_rellich_compact`；以 `HasExtension` 为假设） |
| `fk_cutoff_exists` | **已证**（有界开集上的光滑截断：`U` 上为 `1`、`0 ≤ ζ ≤ 1`、支撑在固定球内） |
| `fk_rellich_compact` | **已证**（`W^{1,p}(U) ⋐ L^q(U)`，`q < p*`：**紧性半**） |
| `rellichKondrachov_holder` | **已证**（以 `HasExtension` 为假设；辅助引理 `rellich_*` 均已证） |
| `fk_avg_lintegral_le_ae` | **已证**（可测版 Jensen + Tonelli） |
| `fk_rpow_eLpNorm_eq_lintegral` | **已证**（`‖g‖_{L^p}^r = ∫⁻ ‖g‖^r`） |
| `fk_tendsto_lintegral_sub_translation` | **已证**（平移连续性的 `∫⁻` 形式） |
| `fk_exists_subseq_tendsto_data` | **已证**（紧性抽取：网格数据与系数子列同时收敛） |
| `fk_exists_subseq_tendsto_cauchy` | **已证**（Cauchy 估计：`ε` 论证） |
| `fk_exists_subseq_tendsto_meas` | **已证**（可测情形的 `L^p` 完备性取极限） |
| `fk_exists_subseq_tendsto` | **已证**（**Fréchet–Kolmogorov 紧性判据本体**，经可测代表元归约） |
| `fkCell` / `fkTransBox` / `fkBigBox` | **已证**（网格几何：可测、体积 `δ^n`、互不相交、覆盖、直径 `δ√n`） |
| `fkCellAvg` / `fk_ofReal_abs_sub_average_rpow_le` | **已证**（格点平均的 `ℝ≥0∞` 形式 Jensen） |
| `fkProj` / `fk_abs_sub_proj_rpow_le` | **已证**（逐点逼近误差，无需体积公式） |
| `fk_lintegral_swap_transBox` | **已证**（平移立方体上的 Tonelli） |
| `fk_lintegral_swap_transBox'` | **已证**（裸联合可测形式的 Tonelli，解除了 indicator 假设的 whnf 爆炸） |
| `fk_aemeasurable_uncurry_ofReal_rpow` | **已证**（平移核的联合可测性） |
| `fk_cellAvg_rpow_le` / `fk_abs_cellAvg_le` | **已证**（格点平均的一致界） |
| `fk_lintegral_abs_sub_proj_rpow_le` | **已证**（**主估计**：网格投影的逼近误差，`∫⁻` 形式） |
| `fk_rpow_eLpNorm_sub_proj_le` / `fk_eLpNorm_sub_proj_le` | **已证**（`L^p` 范数形式的逼近误差） |
| `fk_rpow_eLpNorm_proj_sub_proj_le` / `fk_eLpNorm_proj_sub_proj_le` | **已证**（两个投影之差的 `L^p` 界） |
| `fk_eLpNorm_le_of_rpow_le` | **已证**（由 `r` 次幂的界反推 `eLpNorm` 的界） |
| `fkCell_subset_bigBox` / `fkProj_measurable` / `fkProj_eq_zero_of_notMem` | **已证**（投影的支撑与可测性） |
| `fk_inv_prod_mul_volume_transBox` | **已证**（`|C|⁻¹·|T| = 2ⁿ`） |
| `fk_eLpNorm_interp_le` | **已证**（实插值 `‖g‖_{L^q} ≤ ‖g‖_{L^p}^{1-θ}‖g‖_{L^r}^{θ}`，Hölder） |
| `fk_fderiv_intervalIntegral` | **已证**（光滑函数沿线段的基本定理） |
| `fk_smooth_step_lintegral` / `fk_smooth_jensen` | **已证**（Jensen + Tonelli + 平移不变性） |
| `fk_smooth_translate_le` | **已证**（光滑情形的 `‖v(·+z)-v‖_{L^p} ≤ ‖z‖‖∇v‖_{L^p}`） |
| `fk_translate_le` | **已证**（`W^{1,p}(ℝⁿ)` 的定量平移估计，磨光取极限） |
| `fk_rellich_continuous` | **已证**（`W^{1,p}(U) ⊆ L^q(U)`，`q < p*`） |

**本轮新增**（均已证，零 `sorry`）：

| 声明 | 内容 |
|---|---|
| `rellich_ofReal_wkpNormReal` | `ofReal (wkpNormReal …) = wkpENorm …` |
| `rellich_memLp_of_memWkpOn` | `MemWkpOn p k Ω u ⇒ MemLp u p (volume.restrict Ω)` |
| `rellich_abs_le_of_supNormOn_le` | `supNormOn` 的界 ⇒ 逐点界 |
| `rellich_holder_le_of_seminorm_le` | `holderSeminorm` 的界 ⇒ 带指定常数的 Hölder 估计 |
| `rellich_totallyBounded_of_isBounded` | 有界集在 `ℝⁿ` 中全有界 |
| `rellich_exists_denseSeq` | 开集内存在落在其中的可数稠密点列 |
| `rellich_exists_finset_net` | 全有界 + 稠密点列 ⇒ 有限 `3ρ`-网 |
| `rellich_eLpNorm_top_le_of_ae_bound` | `eLpNorm … ⊤` 的 `ofReal` 上界判据 |

**依赖关系（重要）**：`IsCompactEmbedding` 的第一部分（连续嵌入）必须由
`sobolevIneq.w1p_estimate`（`SobolevInequality.lean`，**已证**）得到，而后者以
`sobolevIneq.HasExtension (ofReal p) 1 U` 为假设——这正是 **扩张定理**的
**定量形式**（含紧支撑与范数不等式，见 `SobolevExp.lean`）。`Extension.extension_exists`
目前只有 `k = 1` 的**存在性形式**（无范数估计），**不足以**推出它；缺的是定量扩张定理。
故 §7 的紧性定理在证明顺序上位于「定量扩张定理」之后。
-/

open MeasureTheory Filter
open scoped Topology ENNReal

set_option maxHeartbeats 1600000

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 有限维范数比较 -/

/-- **有限维 `L^p` 与 `L^∞` 范数的比较**（`lemma:有限维lp与ln范数`）。

若 `|v i| ≤ M`（`M ≥ 0`）则 `‖v‖_{l^p} ≤ m^{1/p} M`；
这是“有限维空间上所有范数等价”的定量版本。 -/
theorem finDimLpNorm_le {m : ℕ} (v : Fin m → ℝ) {p : ℝ} (hp : 1 ≤ p)
    {M : ℝ} (hM : ∀ i, |v i| ≤ M) (hM0 : 0 ≤ M) :
    (∑ i, |v i| ^ p) ^ (1 / p) ≤ (m : ℝ) ^ (1 / p) * M := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, |v i| ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have h1 : (∑ i : Fin m, |v i| ^ p) ≤ (m : ℝ) * M ^ p := by
    calc ∑ i : Fin m, |v i| ^ p ≤ ∑ _i : Fin m, M ^ p :=
          Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) (hM i) hp0.le
      _ = (m : ℝ) * M ^ p := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (∑ i : Fin m, |v i| ^ p) ^ (1 / p)
      ≤ ((m : ℝ) * M ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hsum_nonneg h1 (by positivity)
    _ = (m : ℝ) ^ (1 / p) * M := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hM0 _),
          ← Real.rpow_mul hM0, mul_one_div, div_self (ne_of_gt hp0), Real.rpow_one]

/-- **有限维 H"older 不等式**（`lemma:有限维lp与ln范数` 的应用）。

`|∑ cᵢ xᵢ| ≤ ‖c‖_{l^q} ‖x‖_{l^p}`（`1/p + 1/q = 1`）。 -/
theorem finDim_holder {m : ℕ} (c x : Fin m → ℝ) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hp : 1 < p) :
    |∑ i, c i * x i| ≤ (∑ i, |c i| ^ q) ^ (1 / q) * (∑ i, |x i| ^ p) ^ (1 / p) := by
  have habs : |∑ i, c i * x i| ≤ ∑ i, |c i| * |x i| := by
    calc |∑ i, c i * x i| ≤ ∑ i, |c i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |c i| * |x i| := by simp [abs_mul]
  have hholder :
      (∑ i, |c i| * |x i|) ≤
        (∑ i, |c i| ^ q) ^ (1 / q) * (∑ i, |x i| ^ p) ^ (1 / p) := by
    have h := Real.inner_le_Lp_mul_Lq Finset.univ (fun i => |x i|) (fun i => |c i|) hpq
    simp only [abs_abs] at h
    calc ∑ i, |c i| * |x i| = ∑ i, |x i| * |c i| := by simp [mul_comm]
      _ ≤ (∑ i, |x i| ^ p) ^ (1 / p) * (∑ i, |c i| ^ q) ^ (1 / q) := h
      _ = (∑ i, |c i| ^ q) ^ (1 / q) * (∑ i, |x i| ^ p) ^ (1 / p) := by ring
  linarith


/-- **有限维 `l^{p'}` 与 `l^{n}` 范数的比较**（`lemma:有限维lp与ln范数`）。

设 `0 < r < s`。则对任意实数列 `v : Fin m → ℝ` 有

`∑ i, |v i|^r ≤ m^{1-r/s} (∑ i, |v i|^s)^{r/s}`，

即 LaTeX 的不等式（取 `m = n+1`、`r = p'`、`s = n`）：
`∑_{i=0}^{n} a_i^{p'} ≤ (n+1)^{1-p'/n} (∑_{i=0}^{n} a_i^{n})^{p'/n}`
（`a_i ≥ 0` 时 `|a_i| = a_i`，故上式更强）。

证明：令共轭指数 `p := s/r`、`q := p/(p-1) = s/(s-r)`，对 `f i := |v i|^r`、`g i := 1`
用有限维 Hölder 不等式（`Real.inner_le_Lp_mul_Lq`）；再用
`(|v i|^r)^{s/r} = |v i|^s` 与 `(∑ i, 1)^{1/q} = m^{1-r/s}` 化简。 -/
theorem finDim_lp_sum_le {m : ℕ} (v : Fin m → ℝ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∑ i, |v i| ^ r ≤ (m : ℝ) ^ (1 - r / s) * (∑ i, |v i| ^ s) ^ (r / s) := by
  have hs : 0 < s := lt_trans hr hrs
  -- 共轭指数
  set p : ℝ := s / r with hpdef
  set q : ℝ := Real.conjExponent p with hqdef
  have hp1 : 1 < p := by rw [hpdef, one_lt_div hr]; linarith
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hpinv : 1 / p = r / s := by rw [hpdef]; field_simp
  have hinv : 1 / p + 1 / q = 1 := by
    simpa using hpq.one_div_add_one_div
  have hqinv : 1 / q = 1 - r / s := by linarith
  -- 第一个因子：`(|v i|^r)^{s/r} = |v i|^s`
  have hfirst : ∑ i : Fin m, |(|v i| ^ r)| ^ p = ∑ i : Fin m, |v i| ^ s := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    rw [hpdef]
    field_simp
  -- 第二个因子：`∑ i, |1|^q = m`
  have hsecond : ∑ _i : Fin m, |(1 : ℝ)| ^ q = (m : ℝ) := by
    simp [Real.one_rpow]
  -- 有限维 Hölder
  have hholder := Real.inner_le_Lp_mul_Lq (s := Finset.univ)
    (f := fun i : Fin m => |v i| ^ r) (g := fun _ : Fin m => (1 : ℝ)) hpq
  have hmain : ∑ i : Fin m, |v i| ^ r ≤
      (∑ i : Fin m, |v i| ^ s) ^ (r / s) * (m : ℝ) ^ (1 - r / s) := by
    simpa only [hfirst, hsecond, hpinv, hqinv, mul_one] using hholder
  calc ∑ i : Fin m, |v i| ^ r
      ≤ (∑ i : Fin m, |v i| ^ s) ^ (r / s) * (m : ℝ) ^ (1 - r / s) := hmain
    _ = (m : ℝ) ^ (1 - r / s) * (∑ i : Fin m, |v i| ^ s) ^ (r / s) := mul_comm _ _

/-! ## 紧嵌入 -/

/-- **紧嵌入**（`definition:ch05-紧嵌入`）。

`W^{k,p}(U)` 紧嵌入 `W^{m,q}(U)`：包含映射连续，且把 `W^{k,p}` 中的有界集
映为 `W^{m,q}` 中的相对紧集。

形式化取「集合包含 + `W^{k,p}` 有界列有 `L^q` 收敛子列」。LaTeX 定义 (i) 的**定量**
范数不等式 `‖u‖_{W^{m,q}} ≤ C‖u‖_{W^{k,p}}` 不在此 `def` 内：本库的 `MemWkpOn` 是
`a.e.` 等价类谓词，而定量估计由 `theorem:ch05-W1p估计`（`sobolevIneq.w1p_estimate`）
与 `fk_eLpNorm_interp_le` 导出，但未打包进本 `def`。 -/
def IsCompactEmbedding (p q : ℝ≥0∞) (k m : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) :
    Prop :=
  (∀ u : EuclideanSpace ℝ (Fin n) → ℝ, MemWkpOn p k U u → MemWkpOn q m U u) ∧
  ∀ (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ), (∀ l, MemWkpOn p k U (u l)) →
    (∃ C : ℝ, ∀ l, ∀ h : MemWkpOn p k U (u l), wkpNormReal p k U (u l) h ≤ C) →
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (sub : ℕ → ℕ),
      StrictMono sub ∧ MemWkpOn q m U v ∧
        ∀ α : MultiIndex n, α.length ≤ m → ∃ g,
          HasWeakDerivMulti v α g ∧
            Filter.Tendsto
              (fun l => eLpNorm (fun x => iterDeriv (u (sub l)) α x - g x) q
                (volume.restrict U))
              Filter.atTop (nhds 0)


/-! ## `p > n` 情形的辅助引理（`rellich` 前缀）

本小节为 `rellichKondrachov_holder` 铺路：一致 Hölder 代表元的定量界、可数稠密点列、有界集的全有界性与有限 `ρ`-网、以及 `eLpNorm … ⊤` 的 `ofReal` 上界判据。 -/

/-- `wkpENorm` 与 `wkpNormReal` 的 `ofReal` 关系。 -/
lemma rellich_ofReal_wkpNormReal {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p k Ω u) :
    ENNReal.ofReal (wkpNormReal p k Ω u h) = wkpENorm p k Ω u h := by
  simp only [wkpNormReal]
  exact ENNReal.ofReal_toReal (ne_of_lt (wkpENorm_lt_top h))

/-- `W^{k,p}(Ω)` 成员性给出 `Ω` 上的 `L^p` 成员性。 -/
lemma rellich_memLp_of_memWkpOn {p : ℝ≥0∞} {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemWkpOn p k Ω u) :
    MemLp u p (volume.restrict Ω) := by
  obtain ⟨g, hg, hgm⟩ := hu [] (by simp)
  rwa [show g = u from hg] at hgm

/-- 一致范数的界给出逐点界。 -/
lemma rellich_abs_le_of_supNormOn_le {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : supNormOn U f ≤ ENNReal.ofReal C) : ∀ x ∈ U, |f x| ≤ C := by
  intro x hx
  have h1 : ENNReal.ofReal |f x| ≤ ENNReal.ofReal C :=
    le_trans (le_iSup (fun y : U => ENNReal.ofReal |f y|) ⟨x, hx⟩) h
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp h1

/-- Hölder 半范数的界给出带指定常数的逐点估计。 -/
lemma rellich_holder_le_of_seminorm_le {U : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : holderSeminorm U γ f ≤ ENNReal.ofReal C) :
    ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ C * ‖x - y‖ ^ γ := by
  intro x hx y hy
  rcases eq_or_ne x y with rfl | hxy
  · rcases eq_or_ne γ 0 with h0 | h0
    · simp only [h0, sub_self, abs_zero, norm_zero, Real.rpow_zero, mul_one]
      exact hC
    · simp [Real.zero_rpow h0]
  · have hpos : (0 : ℝ) < ‖x - y‖ ^ γ :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) γ
    have h2 : ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ γ) ≤ holderSeminorm U γ f :=
      le_sSup ⟨|f x - f y| / ‖x - y‖ ^ γ, ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
    have h1 : ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ γ) ≤ ENNReal.ofReal C :=
      le_trans h2 h
    exact (div_le_iff₀ hpos).mp ((ENNReal.ofReal_le_ofReal_iff hC).mp h1)

/-- 有界集在 `ℝⁿ` 中全有界。 -/
lemma rellich_totallyBounded_of_isBounded {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded U) : TotallyBounded U := by
  obtain ⟨R, hR⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).totallyBounded.subset hR

/-- 开集中存在落在 `U` 内的可数稠密点列。 -/
lemma rellich_exists_denseSeq {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hUne : U.Nonempty) :
    ∃ d : ℕ → U, ∀ x : U, ∀ ρ : ℝ, 0 < ρ →
      ∃ k, dist (x : EuclideanSpace ℝ (Fin n)) (d k : EuclideanSpace ℝ (Fin n)) < ρ := by
  classical
  obtain ⟨x₀, hx₀⟩ := hUne
  have hdr : DenseRange (TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin n))) :=
    TopologicalSpace.denseRange_denseSeq _
  refine ⟨fun k => if h : TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin n)) k ∈ U
      then ⟨_, h⟩ else ⟨x₀, hx₀⟩, ?_⟩
  intro x ρ hρ
  have hopen : IsOpen (Metric.ball (x : EuclideanSpace ℝ (Fin n)) ρ ∩ U) :=
    Metric.isOpen_ball.inter hUo
  have hne : (Metric.ball (x : EuclideanSpace ℝ (Fin n)) ρ ∩ U).Nonempty :=
    ⟨x, Metric.mem_ball_self hρ, x.2⟩
  obtain ⟨k, hk1, hk2⟩ := hdr.exists_mem_open hopen hne
  have hkU : TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin n)) k ∈ U := hk2
  refine ⟨k, ?_⟩
  simp only [dif_pos hkU]
  rw [Metric.mem_ball] at hk1
  simpa only [dist_comm] using hk1

/-- 由全有界与稠密点列得到有限网。 -/
lemma rellich_exists_finset_net {U : Set (EuclideanSpace ℝ (Fin n))}
    (hTB : TotallyBounded U)
    {d : ℕ → U} (hd : ∀ x : U, ∀ ρ : ℝ, 0 < ρ →
      ∃ k, dist (x : EuclideanSpace ℝ (Fin n)) (d k : EuclideanSpace ℝ (Fin n)) < ρ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F : Finset ℕ, ∀ x : U, ∃ k ∈ F,
      dist (x : EuclideanSpace ℝ (Fin n)) (d k : EuclideanSpace ℝ (Fin n)) < 3 * ρ := by
  classical
  obtain ⟨t, htfin, ht⟩ := Metric.totallyBounded_iff.mp hTB ρ hρ
  set kf : EuclideanSpace ℝ (Fin n) → ℕ := fun y =>
    if h : ∃ z : U, dist (z : EuclideanSpace ℝ (Fin n)) y < ρ then
      Classical.choose (hd (Classical.choose h) ρ hρ)
    else 0 with hkfdef
  have hkf : ∀ y (h : ∃ z : U, dist (z : EuclideanSpace ℝ (Fin n)) y < ρ),
      dist (d (kf y) : EuclideanSpace ℝ (Fin n)) y < 2 * ρ := by
    intro y h
    have h1 : dist ((Classical.choose h : U) : EuclideanSpace ℝ (Fin n)) y < ρ :=
      Classical.choose_spec h
    have h2 : dist ((Classical.choose h : U) : EuclideanSpace ℝ (Fin n))
        ((d (Classical.choose (hd (Classical.choose h) ρ hρ)) : U) :
          EuclideanSpace ℝ (Fin n)) < ρ :=
      Classical.choose_spec (hd (Classical.choose h) ρ hρ)
    have hkfeq : kf y = Classical.choose (hd (Classical.choose h) ρ hρ) := by
      simp only [hkfdef]
      exact dif_pos h
    rw [hkfeq]
    have h3 : dist ((d (Classical.choose (hd (Classical.choose h) ρ hρ)) : U) :
          EuclideanSpace ℝ (Fin n)) y
        ≤ dist ((d (Classical.choose (hd (Classical.choose h) ρ hρ)) : U) :
            EuclideanSpace ℝ (Fin n)) ((Classical.choose h : U) : EuclideanSpace ℝ (Fin n))
          + dist ((Classical.choose h : U) : EuclideanSpace ℝ (Fin n)) y := dist_triangle _ _ _
    have h4 : dist ((d (Classical.choose (hd (Classical.choose h) ρ hρ)) : U) :
          EuclideanSpace ℝ (Fin n)) ((Classical.choose h : U) : EuclideanSpace ℝ (Fin n)) < ρ := by
      rw [dist_comm]
      exact h2
    linarith
  refine ⟨htfin.toFinset.image kf, ?_⟩
  intro x
  have hx : (x : EuclideanSpace ℝ (Fin n)) ∈ ⋃ y ∈ t, Metric.ball y ρ := ht x.2
  simp only [Set.mem_iUnion] at hx
  obtain ⟨y, hyt, hxy⟩ := hx
  rw [Metric.mem_ball] at hxy
  have hex : ∃ z : U, dist (z : EuclideanSpace ℝ (Fin n)) y < ρ := ⟨x, hxy⟩
  refine ⟨kf y, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨y, htfin.mem_toFinset.mpr hyt, rfl⟩
  · have h1 := hkf y hex
    have h2 : dist (x : EuclideanSpace ℝ (Fin n)) (d (kf y) : EuclideanSpace ℝ (Fin n))
        ≤ dist (x : EuclideanSpace ℝ (Fin n)) y
          + dist y (d (kf y) : EuclideanSpace ℝ (Fin n)) := dist_triangle _ _ _
    rw [dist_comm y (d (kf y) : EuclideanSpace ℝ (Fin n))] at h2
    linarith

/-- `eLpNorm … ⊤` 的 `ofReal` 上界判据。 -/
lemma rellich_eLpNorm_top_le_of_ae_bound {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    eLpNorm f ⊤ μ ≤ ENNReal.ofReal C := by
  rw [eLpNorm_exponent_top hf]
  exact eLpNormEssSup_le_of_ae_bound h

set_option maxHeartbeats 4000000 in
/-- **`p > n` 时的紧嵌入**：有界列有一致 Hölder 的收敛子列。

设 `U` 有界开、`∂U` 为 `C^1`（以 `hExt` 携带）、`p > n`、
`0 ≤ γ < 1 - n/p`。若 `{u_k} ⊂ W^{1,p}(U)` 且 `wkpNormReal p 1 U (u_k) 有界`，
则存在严格递增的 `sub : ℕ → ℕ` 与 `v`，使

* `HolderOn U γ v`（即 `v ∈ C^{0,γ}(Ū)`，带**有限** Hölder 常数）；
* `‖u_{sub l} - v‖_{L^∞(U)} → 0`，即
  `eLpNorm (u_{sub l} - v) ⊤ (volume.restrict U) → 0`。

证明路线（**不使用** `Extension.extension_exists`，只把同一结论作为假设 `hExt`）：

1. **一致有界 + 一致 Hölder 代表元**：`sobolevIneq.w1p_bounded_estimate`（已证）
   由 `hExt` 给出常数 `C₀`，使每个 `u_k` 有代表元 `u'_k =ᵐ u_k`（于 `U` 上）满足
   `supNormOn U u'_k ≤ C₀‖u_k‖`、`holderSeminorm U γ' u'_k ≤ C₀‖u_k‖`
   （`γ' = 1 - n/p = morreyExponent n p`）。由有界性假设得统一的 `Λ`（取代 `C₀‖u_k‖`），
   进而 `|u'_k| ≤ Λ` 与 `Λ`-Hölder 估计
   （`rellich_abs_le_of_supNormOn_le`、`rellich_holder_le_of_seminorm_le`）。
2. **紧性抽取**：取 `U` 内的可数稠密点列 `d`（`rellich_exists_denseSeq`），
   系数 `(u'_k (d j))_j` 落入紧乘积盒 `∏_j [-Λ, Λ]`，
   `isCompact_univ_pi` + `IsCompact.tendsto_subseq` 抽出使所有 `j` 同时收敛的子列。
3. **一致 Cauchy / 极限**：由 `U` 全有界（`rellich_totallyBounded_of_isBounded`）
   与稠密点列得有限 `ρ`-网（`rellich_exists_finset_net`），把差拆成
   「Hölder 振荡 + 网点处的收敛」，得**全 `U` 上的一致** Cauchy 估计；
   逐点由 `CauchySeq.tendsto_limUnder` 定义极限 `v`（`atTop.limUnder`）。
   注意这里完全不用 Arzelà--Ascoli：一致收敛直接由
   「一致 Hölder + 有限网点上的收敛」得到。
4. **极限保持**：`HolderOn` 与逐点界由 `le_of_tendsto` 传递；
   `eLpNorm … ⊤` 的收敛由一致收敛 + `eLpNormEssSup_le_of_ae_bound`
   + `ENNReal.tendsto_nhds_zero` 得到；最后用 `u'_k =ᵐ u_k` 换回原序列
   （`eLpNorm_congr_ae`）。此外 `γ = 0` 的情形单独处理：
   `HolderOn U 0 v` 只需 `v` 在 `U` 上有界，由 `|v| ≤ Λ` 立得。

`TODO(statement fixed)`: 原陈述**缺少** `sobolevIneq.HasExtension (ENNReal.ofReal p) 1 U`。
理由：结论要求 `HolderOn U γ v`（带**有限** Hölder 常数）与
`L^∞(U)` 收敛，即要从 `MemWkpOn p 1 U u` 取出**在 `U` 上一致 Hölder** 的代表元；
而 `MemWkpOn` 只约束 a.e. 等价类，单凭 `MemWkpOn` 无法控制边界附近的取值。
本库中给出该代表元及其定量界的**唯一**工具是
`sobolevIneq.w1p_bounded_estimate`，其假设恰为 `HasExtension (ofReal p) 1 U`
（即「`U` 有界开、`∂U` 为 `C^1`」的弱形式）。**核实结论**：`Extension.extension_exists`
（`Extension/ExtensionExists.lean`）现已是**无条件定理**（不再是 `sorry`），但它只有
`k = 1` 的**存在性形式** `∃ ũ, MemWkpOn p 1 univ ũ ∧ ũ = u 于 U`，**不含**紧支撑与
范数估计 `‖ũ‖_{W^{1,p}(ℝⁿ)} ≤ C‖u‖_{W^{1,p}(U)}`；而 `HasExtension` 的结论恰为后者。
因此 `IsOpen U`、`Bornology.IsBounded U`、`IsC1Boundary U` 仍**推不出** `HasExtension`：
缺的是**定量**扩张定理，而不是 `extension_exists` 的证明。故按 `HasExtension` 假设化。 -/
theorem rellichKondrachov_holder [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hC1 : IsC1Boundary U)
    {p : ℝ} (hpn : (n : ℝ) < p) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1 - (n : ℝ) / p)
    (hExt : sobolevIneq.HasExtension (ENNReal.ofReal p) 1 U) :
    ∀ (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ l, MemWkpOn (ENNReal.ofReal p) 1 U (u l)) →
      (∃ C : ℝ, ∀ l, ∀ h : MemWkpOn (ENNReal.ofReal p) 1 U (u l),
        wkpNormReal (ENNReal.ofReal p) 1 U (u l) h ≤ C) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (sub : ℕ → ℕ), StrictMono sub ∧
        HolderOn U γ v ∧
        Filter.Tendsto (fun l => eLpNorm (fun x => u (sub l) x - v x) ⊤
          (volume.restrict U)) Filter.atTop (nhds 0) := by
  classical
  intro u hu hbd
  have hn : 0 < n := NeZero.pos n
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hγ'pos : 0 < sobolevIneq.morreyExponent n p :=
    sobolevIneq.morreyExponent_pos hn0 hpn
  have hγγ : γ ≤ sobolevIneq.morreyExponent n p := by
    rw [sobolevIneq.morreyExponent]
    exact le_of_lt hγ
  rcases eq_or_ne U ∅ with hUe | hUne0
  · subst hUe
    refine ⟨fun _ => 0, id, strictMono_id, holderOn_const ∅ γ 0, ?_⟩
    have hzero : ∀ l, eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => u l x - 0) ⊤
        (volume.restrict (∅ : Set (EuclideanSpace ℝ (Fin n)))) = 0 := by
      intro l
      rw [Measure.restrict_empty]
      simp
    simp only [hzero]
    exact tendsto_const_nhds
  · have hUne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hUne0
    obtain ⟨M, hM⟩ := hbd
    obtain ⟨C₀, hC₀, hbe⟩ := sobolevIneq.w1p_bounded_estimate (n := n) hn hpn hExt
    have hMnn : 0 ≤ M := by
      refine le_trans ?_ (hM 0 (hu 0))
      simp only [wkpNormReal]
      exact ENNReal.toReal_nonneg
    set Λ : ℝ := C₀ * M + 1 with hΛdef
    have hΛpos : 0 < Λ := by rw [hΛdef]; nlinarith
    have hΛnn : 0 ≤ Λ := hΛpos.le
    set u' : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun l => Classical.choose (hbe (u l) (hu l)) with hu'def
    have hu'ae : ∀ l, u' l =ᵐ[volume.restrict U] u l := fun l =>
      (Classical.choose_spec (hbe (u l) (hu l))).1
    have hWle : ∀ l, wkpENorm (ENNReal.ofReal p) 1 U (u l) (hu l) ≤ ENNReal.ofReal M := by
      intro l
      rw [← rellich_ofReal_wkpNormReal (hu l)]
      exact ENNReal.ofReal_le_ofReal (hM l (hu l))
    have hbound : ∀ l, ENNReal.ofReal C₀ * wkpENorm (ENNReal.ofReal p) 1 U (u l) (hu l)
        ≤ ENNReal.ofReal Λ := by
      intro l
      have h2 : ENNReal.ofReal C₀ * wkpENorm (ENNReal.ofReal p) 1 U (u l) (hu l)
          ≤ ENNReal.ofReal C₀ * ENNReal.ofReal M :=
        mul_le_mul_of_nonneg_left (hWle l) (by positivity)
      have h3 : ENNReal.ofReal C₀ * ENNReal.ofReal M = ENNReal.ofReal (C₀ * M) :=
        (ENNReal.ofReal_mul hC₀).symm
      have h4 : ENNReal.ofReal (C₀ * M) ≤ ENNReal.ofReal Λ := by
        rw [hΛdef]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
      exact le_trans h2 (le_trans (le_of_eq h3) h4)
    have hsup : ∀ l, supNormOn U (u' l) ≤ ENNReal.ofReal Λ := fun l =>
      le_trans (Classical.choose_spec (hbe (u l) (hu l))).2.2.1 (hbound l)
    have hsemi : ∀ l,
        holderSeminorm U (sobolevIneq.morreyExponent n p) (u' l) ≤ ENNReal.ofReal Λ := fun l =>
      le_trans (Classical.choose_spec (hbe (u l) (hu l))).2.2.2 (hbound l)
    have hbd' : ∀ l, ∀ x ∈ U, |u' l x| ≤ Λ := fun l =>
      rellich_abs_le_of_supNormOn_le hΛnn (hsup l)
    have hHolder' : ∀ l, ∀ x ∈ U, ∀ y ∈ U,
        |u' l x - u' l y| ≤ Λ * ‖x - y‖ ^ (sobolevIneq.morreyExponent n p) := fun l =>
      rellich_holder_le_of_seminorm_le hΛnn (hsemi l)
    obtain ⟨d, hd⟩ := rellich_exists_denseSeq (n := n) hUo hUne
    have hTB : TotallyBounded U := rellich_totallyBounded_of_isBounded hUb
    set coef : ℕ → (ℕ → ℝ) := fun l k => u' l (d k) with hcoefdef
    have hcoefMem : ∀ l, coef l ∈ Set.univ.pi (fun _ : ℕ => Set.Icc (-Λ) Λ) := by
      intro l
      simp only [Set.mem_univ_pi, Set.mem_Icc]
      intro k
      exact ⟨neg_le_of_abs_le (hbd' l (d k) (d k).2), le_of_abs_le (hbd' l (d k) (d k).2)⟩
    have hKc : IsCompact (Set.univ.pi (fun _ : ℕ => Set.Icc (-Λ) Λ)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨Φ, -, sub, hsub, hconv⟩ := hKc.tendsto_subseq hcoefMem
    have hconv' : ∀ k, Tendsto (fun l => u' (sub l) (d k)) atTop (𝓝 (Φ k)) := by
      intro k
      have h2 : Tendsto (fun l => coef (sub l) k) atTop (𝓝 (Φ k)) :=
        ((continuous_apply k).tendsto Φ).comp hconv
      simpa only [hcoefdef] using h2
    have hUCauchy : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L, ∀ m ≥ L, ∀ x : U,
        |u' (sub l) x - u' (sub m) x| ≤ ε := by
      intro ε hε
      set ρ₁ : ℝ := (ε / (4 * Λ)) ^ (1 / sobolevIneq.morreyExponent n p) with hρ₁def
      have hρ₁pos : 0 < ρ₁ := by
        rw [hρ₁def]
        exact Real.rpow_pos_of_pos (by positivity) _
      have hρ₁ : ρ₁ ^ (sobolevIneq.morreyExponent n p) = ε / (4 * Λ) := by
        rw [hρ₁def, ← Real.rpow_mul (by positivity)]
        have h : 1 / sobolevIneq.morreyExponent n p * sobolevIneq.morreyExponent n p = 1 := by
          field_simp
        rw [h, Real.rpow_one]
      have hΛρ : Λ * ρ₁ ^ (sobolevIneq.morreyExponent n p) = ε / 4 := by
        rw [hρ₁]
        field_simp
      obtain ⟨F, hF⟩ := rellich_exists_finset_net (n := n) hTB hd (ρ := ρ₁ / 3) (by positivity)
      have hex : ∀ k : ℕ, ∃ Lk : ℕ, k ∈ F → ∀ l ≥ Lk,
          |u' (sub l) (d k) - Φ k| ≤ ε / 4 := by
        intro k
        by_cases hk : k ∈ F
        · obtain ⟨Lk, hLk⟩ := Metric.tendsto_atTop.mp (hconv' k) (ε / 4) (by linarith)
          refine ⟨Lk, fun _ l hl => ?_⟩
          have h5 := hLk l hl
          rw [Real.dist_eq] at h5
          exact le_of_lt h5
        · exact ⟨0, fun hk' => absurd hk' hk⟩
      choose Lf hLf using hex
      refine ⟨F.sup Lf, fun l hl m hm x => ?_⟩
      obtain ⟨k, hkF, hk⟩ := hF x
      have hlk : Lf k ≤ l := le_trans (Finset.le_sup hkF) hl
      have hmk : Lf k ≤ m := le_trans (Finset.le_sup hkF) hm
      have h1 : |u' (sub l) x - u' (sub l) (d k)|
          ≤ Λ * ‖x - (d k : EuclideanSpace ℝ (Fin n))‖ ^
              (sobolevIneq.morreyExponent n p) :=
        hHolder' (sub l) x x.2 (d k) (d k).2
      have h2 : |u' (sub m) x - u' (sub m) (d k)|
          ≤ Λ * ‖x - (d k : EuclideanSpace ℝ (Fin n))‖ ^
              (sobolevIneq.morreyExponent n p) :=
        hHolder' (sub m) x x.2 (d k) (d k).2
      have h3 := hLf k hkF l hlk
      have h4 := hLf k hkF m hmk
      have hxk : ‖x - (d k : EuclideanSpace ℝ (Fin n))‖ < ρ₁ := by
        have h5 : dist (x : EuclideanSpace ℝ (Fin n)) (d k : EuclideanSpace ℝ (Fin n))
            < 3 * (ρ₁ / 3) := hk
        rw [dist_eq_norm] at h5
        linarith
      have hkey : Λ * ‖x - (d k : EuclideanSpace ℝ (Fin n))‖ ^
            (sobolevIneq.morreyExponent n p) ≤ ε / 4 := by
        have h6 : ‖x - (d k : EuclideanSpace ℝ (Fin n))‖ ^ (sobolevIneq.morreyExponent n p)
            < ρ₁ ^ (sobolevIneq.morreyExponent n p) :=
          Real.rpow_lt_rpow (norm_nonneg _) hxk hγ'pos
        calc Λ * ‖x - (d k : EuclideanSpace ℝ (Fin n))‖ ^ (sobolevIneq.morreyExponent n p)
            ≤ Λ * ρ₁ ^ (sobolevIneq.morreyExponent n p) :=
              mul_le_mul_of_nonneg_left h6.le hΛnn
          _ = ε / 4 := hΛρ
      have h4' : |Φ k - u' (sub m) (d k)| ≤ ε / 4 := by
        rw [abs_sub_comm]
        exact h4
      have h2' : |u' (sub m) (d k) - u' (sub m) x|
          ≤ Λ * ‖x - (d k : EuclideanSpace ℝ (Fin n))‖ ^
              (sobolevIneq.morreyExponent n p) := by
        rw [abs_sub_comm]
        exact h2
      have e1 : |u' (sub l) x - u' (sub m) x|
          ≤ |u' (sub l) x - u' (sub l) (d k)| + |u' (sub l) (d k) - u' (sub m) x| :=
        abs_sub_le _ _ _
      have e2 : |u' (sub l) (d k) - u' (sub m) x|
          ≤ |u' (sub l) (d k) - Φ k| + |Φ k - u' (sub m) x| := abs_sub_le _ _ _
      have e3 : |Φ k - u' (sub m) x|
          ≤ |Φ k - u' (sub m) (d k)| + |u' (sub m) (d k) - u' (sub m) x| := abs_sub_le _ _ _
      linarith
    have hptCauchy : ∀ x : U, CauchySeq (fun l => u' (sub l) x) := by
      intro x
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨L, hL⟩ := hUCauchy (ε / 2) (by linarith)
      refine ⟨L, fun m hm n hn => ?_⟩
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hL m hm n hn x) (by linarith)
    set v : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x => if hx : x ∈ U then atTop.limUnder (fun l => u' (sub l) x) else 0 with hvdef
    have hvTend : ∀ x ∈ U, Tendsto (fun l => u' (sub l) x) atTop (𝓝 (v x)) := by
      intro x hx
      have h1 : v x = atTop.limUnder (fun l => u' (sub l) x) := by
        simp only [hvdef]
        exact dif_pos hx
      rw [h1]
      exact (hptCauchy ⟨x, hx⟩).tendsto_limUnder
    have hvbd : ∀ x ∈ U, |v x| ≤ Λ := by
      intro x hx
      exact le_of_tendsto ((hvTend x hx).abs)
        (Eventually.of_forall fun l => hbd' (sub l) x hx)
    have hvHolder' : ∀ x ∈ U, ∀ y ∈ U,
        |v x - v y| ≤ Λ * ‖x - y‖ ^ (sobolevIneq.morreyExponent n p) := by
      intro x hx y hy
      exact le_of_tendsto (((hvTend x hx).sub (hvTend y hy)).abs)
        (Eventually.of_forall fun l => hHolder' (sub l) x hx y hy)
    have hvHolderOn : HolderOn U (sobolevIneq.morreyExponent n p) v :=
      ⟨Λ, hΛnn, fun x hx y hy => hvHolder' x hx y hy⟩
    have hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ x ∈ U, |u' (sub l) x - v x| ≤ ε := by
      intro ε hε
      obtain ⟨L, hL⟩ := hUCauchy (ε / 2) (by linarith)
      refine eventually_atTop.mpr ⟨L, fun l hl x hx => ?_⟩
      have h1 : Tendsto (fun m => |u' (sub l) x - u' (sub m) x|) atTop
          (𝓝 |u' (sub l) x - v x|) := by
        have h0 : Tendsto (fun m => u' (sub l) x - u' (sub m) x) atTop
            (𝓝 (u' (sub l) x - v x)) :=
          (tendsto_const_nhds).sub (hvTend x hx)
        exact h0.abs
      have h2 : |u' (sub l) x - v x| ≤ ε / 2 :=
        le_of_tendsto h1 (eventually_atTop.mpr ⟨L, fun m hm => hL l hl m hm ⟨x, hx⟩⟩)
      linarith
    have haes : ∀ l, AEStronglyMeasurable (fun x => u' (sub l) x - v x)
        (volume.restrict U) := by
      intro l
      have hu_l : MemLp (u (sub l)) (ENNReal.ofReal p) (volume.restrict U) :=
        rellich_memLp_of_memWkpOn (hu (sub l))
      have h1 : AEStronglyMeasurable (u (sub l)) (volume.restrict U) :=
        hu_l.aestronglyMeasurable
      have h2 : AEStronglyMeasurable v (volume.restrict U) :=
        (hvHolderOn.continuousOn hγ'pos).aestronglyMeasurable hUo.measurableSet
      have h3 : AEStronglyMeasurable (fun x => u (sub l) x - v x) (volume.restrict U) :=
        h1.sub h2
      exact h3.congr ((hu'ae (sub l)).symm.sub (EventuallyEq.refl _ _))
    have hmain : Tendsto (fun l => eLpNorm (fun x => u' (sub l) x - v x) ⊤
        (volume.restrict U)) atTop (nhds 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      rcases eq_or_ne ε ⊤ with htop | htop
      · rw [htop]
        exact Eventually.of_forall fun l => le_top
      · have hε0 : ε ≠ 0 := ne_of_gt hε
        have hpos : (0 : ℝ) < ε.toReal := ENNReal.toReal_pos hε0 htop
        obtain ⟨L, hL⟩ := eventually_atTop.mp (hunif (ε.toReal / 2) (by linarith))
        refine eventually_atTop.mpr ⟨L, fun l hl => ?_⟩
        have hb : eLpNorm (fun x => u' (sub l) x - v x) ⊤ (volume.restrict U)
            ≤ ENNReal.ofReal (ε.toReal / 2) := by
          refine rellich_eLpNorm_top_le_of_ae_bound (haes l) ?_
          filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
          simpa only [Real.norm_eq_abs] using hL l hl x hx
        have hlt : ENNReal.ofReal (ε.toReal / 2) < ε := by
          have h2 : ENNReal.ofReal (ε.toReal / 2) < ENNReal.ofReal ε.toReal := by
            rw [ENNReal.ofReal_lt_ofReal_iff hpos]
            linarith
          rwa [ENNReal.ofReal_toReal htop] at h2
        exact le_trans hb hlt.le
    refine ⟨v, sub, hsub, ?_, ?_⟩
    · rcases eq_or_ne γ 0 with h0 | h0
      · subst h0
        refine ⟨2 * Λ, by positivity, fun x hx y hy => ?_⟩
        have h1 := hvbd x hx
        have h2 := hvbd y hy
        rw [Real.rpow_zero, mul_one]
        calc |v x - v y| ≤ |v x - 0| + |0 - v y| := abs_sub_le _ _ _
          _ = |v x| + |v y| := by simp
          _ ≤ Λ + Λ := by linarith
          _ = 2 * Λ := by ring
      · have hγpos : 0 < γ := lt_of_le_of_ne' hγ0 h0
        exact holderOn_mono_exponent hUb hγpos hγγ hvHolderOn
    · have hfun : (fun l => eLpNorm (fun x => u (sub l) x - v x) ⊤ (volume.restrict U))
          = (fun l => eLpNorm (fun x => u' (sub l) x - v x) ⊤ (volume.restrict U)) := by
        funext l
        exact eLpNorm_congr_ae ((hu'ae (sub l)).symm.sub (EventuallyEq.refl _ _))
      rw [hfun]
      exact hmain



/-! ## Fréchet–Kolmogorov 紧性判据（自建）

Mathlib v4.36 没有 `L^p` 空间中的任何紧性判据（既无「相对紧 ⟺ 有界 + 平移连续 +
一致胎紧」，也无 `L^p` 版本的 Arzelà–Ascoli）。本节从零建立该判据及其所需的
底层砖块。

### 判据本体 `fk_exists_subseq_tendsto`

`{f_k} ⊂ L^p(E)`（`E` 有界可测、`1 ≤ p < ∞`、`f_k` 在 `E` 外为零）若满足
1. 一致 `L^p` 有界；
2. **平移在 `L^p` 中一致连续**：`sup_k ‖f_k(· + z) - f_k‖_{L^p} → 0`（`z → 0`），

则存在子列在 `L^p` 中收敛。

### 证明架构（Kolmogorov–Riesz 的「网格平均 + 有限维紧性」路线）

不使用磨光，也不使用 Arzelà–Ascoli，而是直接用**等体积网格立方体上的平均**把
函数族化成有限维向量，再用有限维的 Bolzano–Weierstrass 定理抽取子列。要点是
三个估计，其中「平均的逼近误差」与「系数向量的收敛」都不需要任何体积公式：

* `fk_avg_lintegral_le_ae`：**可测版 Jensen + Tonelli**
  `∫⁻_K ‖∫_0^1 F x t dt‖^r ≤ ∫⁻_t ∫⁻_x ‖F x t‖^r`。
* `fk_rpow_eLpNorm_eq_lintegral`：`‖g‖_{L^p}^r = ∫⁻ ‖g‖^r`（`r = p.toReal`）。
* `fk_tendsto_lintegral_sub_translation`：**平移连续性的 `∫⁻` 形式**
  `∫⁻ x, ‖f (x + z) - f x‖^r → 0`。

设 `δ > 0`，把 `ℝⁿ` 分成边长 `δ` 的半开立方体 `C_m`，`c_m(k) = ⨍_{C_m} f_k`，
`P_δ f_k = Σ_m c_m(k) · 1_{C_m}`。则

* **逼近误差**：逐点 Jensen 给
  `|f_k x - c_m(k)|^r ≤ ⨍_{C_m} |f_k x - f_k y|^r`，把 `y = x + z` 换元并用
  `|C_m - x| = |C_m|`（平移不变性）后，`Σ_m` 上的归一化因子 `1/|C_m|` 与
  `|C_m - x|` 精确抵消，得
  `‖f_k - P_δ f_k‖^r_{L^p(E)} ≤ |E| · sup_{‖z‖ ≤ δ√n} ∫⁻ x, ‖f_k(x+z) - f_k x‖^r`，
  右端由 (2) 关于 `k` 一致地趋于 `0`（`δ → 0`）。**无需任何球体积公式。**
* **有限维化**：`P_δ f_k` 只依赖有限个系数 `c_m(k)`（`E` 有界故只有有限多个
  `C_m` 与 `E` 相交），每个系数有与 `k` 一致的界，故系数向量落在某个紧盒中，
  Bolzano–Weierstrass 给出系数收敛的子列。
* **收尾**：`ε` 论证 + `L^p` 的完备性（`Lp.instCompleteSpace`）。

本节的 `fk_*` 砖块与判据本体 `fk_exists_subseq_tendsto` 均已证明（零 `sorry`）。
判据本体拆为三条引理组装：
* `fk_exists_subseq_tendsto_data`：网格几何 + 系数落在紧盒中，
  用 `isCompact_univ_pi` 与 `IsCompact.tendsto_subseq` 一次抽出对所有尺度
  `δ_j = 1/(j+1)` 同时收敛的子列；
* `fk_exists_subseq_tendsto_cauchy`：`ε` 论证，把差拆成
  「逼近误差 + 两投影之差 + 逼近误差」，得子列在 `eLpNorm` 意义下 Cauchy；
* `fk_exists_subseq_tendsto_meas`：`Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm`
  + `cauchySeq_tendsto_of_complete` + `Lp.tendsto_Lp_iff_tendsto_eLpNorm`
  取极限（可测情形）；最后由 `fk_exists_subseq_tendsto` 用可测代表元
  `E.indicator ((hmeas k).mk (f k))` 归约到可测情形。 -/

/-- **可测版本的 Jensen + Tonelli**：`‖∫_0^1 F x t dt‖^r` 在 `K` 上的 `L^r` 积分被
`F` 的 `L^r` 二重积分控制。

与 `DifferenceQuotient.avg_lintegral_le` 相同，但把 `(x,t) ↦ F x t` 的**连续性**
换成（逐点）截面可测与联合可测，供只具可测性的被积函数使用
（如 `(x,t) ↦ g(x + t • h)`，其中 `g` 只局部可积）。 -/
lemma fk_avg_lintegral_le_ae {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} (hr : 1 ≤ r)
    (hsec : ∀ x, AEMeasurable (fun t : ℝ => ‖F x t‖ₑ) (volume.restrict (Set.Ioc (0:ℝ) 1)))
    (hjoint : AEMeasurable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) => ‖F x t‖ₑ ^ r)
      ((volume.restrict K).prod (volume.restrict (Set.Ioc (0:ℝ) 1)))) :
    ∫⁻ x in K, ‖∫ t in (0:ℝ)..1, F x t‖ₑ ^ r
      ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ∫⁻ x in K, ‖F x t‖ₑ ^ r := by
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖∫ t in (0:ℝ)..1, F x t‖ₑ ^ r
        ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ‖F x t‖ₑ ^ r := by
    intro x
    have hrepr : ∫ t in (0:ℝ)..1, F x t
        = ∫ t, F x t ∂(volume.restrict (Set.Ioc (0:ℝ) 1)) :=
      intervalIntegral.integral_of_le (by norm_num)
    rw [hrepr]
    refine le_trans (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by linarith)) ?_
    have hmass : ∫⁻ t, (1 : ℝ≥0∞) ∂(volume.restrict (Set.Ioc (0:ℝ) 1)) = 1 := by
      simp [Real.volume_Ioc]
    simpa using lpTools_rpow_lintegral_mul_le (μ := volume.restrict (Set.Ioc (0:ℝ) 1))
      aemeasurable_const (hsec x) hmass hr
  refine le_trans (lintegral_mono_ae (Eventually.of_forall hpt)) (le_of_eq ?_)
  exact lintegral_lintegral_swap hjoint

/-- `eLpNorm` 的 `r` 次幂等于 `∫⁻ ‖·‖^r`（`r = p.toReal`）：

`‖g‖_{L^p(μ)}^r = ∫⁻ x, ‖g x‖ₑ^r ∂μ`。

正指数 `p.toReal > 0` 下 `x ↦ x^r` 是双射，故由 `eLpNorm` 的
`(∫⁻ ‖g‖^r)^{1/r}` 定义式与 `ENNReal.rpow_inv_rpow` 得到。 -/
lemma fk_rpow_eLpNorm_eq_lintegral {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : AEStronglyMeasurable g volume) :
    (eLpNorm g p volume) ^ p.toReal
      = ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂(volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg]
  rw [show (1 : ℝ) / p.toReal = p.toReal⁻¹ by ring]
  exact ENNReal.rpow_inv_rpow hr.ne' _

/-- **平移连续性的 `∫⁻` 形式**：`∫⁻ x, ‖f (x + z) - f x‖^r → 0`（`z → 0`）。

由 `lpTools_tendsto_eLpNorm_sub_translation`（`eLpNorm` 形式）经
`fk_rpow_eLpNorm_eq_lintegral` 换算得到：目标 `a` 取 `a^{1/r}` 的 `r` 次根，
使 `(a^{1/r})^r = a`。 -/
lemma fk_tendsto_lintegral_sub_translation {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume) :
    Tendsto (fun s : EuclideanSpace ℝ (Fin n) =>
        ∫⁻ x, ‖f (x + s) - f x‖ₑ ^ p.toReal ∂(volume : Measure (EuclideanSpace ℝ (Fin n))))
      (nhds 0) (nhds 0) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hr : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hptop hp1
    simpa using h
  have hr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr
  set A : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun s => eLpNorm (fun x => f (x + s) - f x) p volume with hA
  have hbase : Tendsto A (nhds 0) (nhds 0) := by
    have h1 : Tendsto (fun t : EuclideanSpace ℝ (Fin n) =>
        eLpNorm (fun x => f (x - t) - f x) p volume) (nhds 0) (nhds 0) :=
      lpTools_tendsto_eLpNorm_sub_translation hp1 hptop hf
    have h2 : Tendsto (fun s : EuclideanSpace ℝ (Fin n) => -s) (nhds 0) (nhds 0) := by
      simpa using (continuous_neg (G := EuclideanSpace ℝ (Fin n))).tendsto (0 : _)
    have h3 := h1.comp h2
    refine h3.congr' ?_
    filter_upwards with s
    simp only [Function.comp_apply, hA, sub_neg_eq_add]
  have hpt : ∀ s : EuclideanSpace ℝ (Fin n),
      ∫⁻ x, ‖f (x + s) - f x‖ₑ ^ p.toReal ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))
        = A s ^ p.toReal := by
    intro s
    have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => f (x + s) - f x) volume := by
      have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => x + s) volume volume :=
        measurePreserving_add_right volume s
      exact (hf.aestronglyMeasurable.comp_measurePreserving hmp).sub hf.aestronglyMeasurable
    exact (fk_rpow_eLpNorm_eq_lintegral hp0 hptop hmeas).symm
  simp only [hpt]
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  by_cases hatop : a = ⊤
  · exact Eventually.of_forall fun s => by simp [hatop]
  · have ha0 : a ≠ 0 := ha.ne'
    have hbase_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 hatop
    set c : ℝ≥0∞ := ENNReal.ofReal ((a.toReal) ^ (p.toReal)⁻¹) with hc
    have hxx : ((a.toReal) ^ (p.toReal)⁻¹) ^ p.toReal = a.toReal := by
      rw [← Real.rpow_mul (le_of_lt hbase_pos), inv_mul_cancel₀ hr0.ne', Real.rpow_one]
    have hstep : ENNReal.ofReal (a.toReal ^ (p.toReal)⁻¹) ^ p.toReal
        = ENNReal.ofReal ((a.toReal ^ (p.toReal)⁻¹) ^ p.toReal) :=
      ENNReal.ofReal_rpow_of_nonneg (x := a.toReal ^ (p.toReal)⁻¹) (p := p.toReal)
        (Real.rpow_nonneg (le_of_lt hbase_pos) _) hr0.le
    have hcval : c ^ p.toReal = a := by
      rw [hc, hstep, hxx, ENNReal.ofReal_toReal hatop]
    have hcpos : (0 : ℝ≥0∞) < c := by
      rw [hc]
      exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hbase_pos _)
    filter_upwards [hbase.eventually (Iio_mem_nhds hcpos)] with s hs
    exact le_trans (ENNReal.rpow_le_rpow (le_of_lt hs) hr0.le) (le_of_eq hcval)


/-! ## 网格几何 -/

/-- 若所有坐标的绝对值都 `≤ δ`，则范数 `≤ δ √n`。 -/
lemma fk_norm_le_of_abs_le (z : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, |z i| ≤ δ) : ‖z‖ ≤ δ * Real.sqrt n := by
  have hsq : ‖z‖ ^ 2 = ∑ j, (z j) ^ 2 := EuclideanSpace.real_norm_sq_eq z
  have h2 : ∑ j, (z j) ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
    calc ∑ j : Fin n, (z j) ^ 2 ≤ ∑ _j : Fin n, δ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs (z j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
      _ = (n : ℝ) * δ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : ‖z‖ ^ 2 ≤ (δ * Real.sqrt n) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ j, (z j) ^ 2 ≤ (n : ℝ) * δ ^ 2 := h2
      _ = δ ^ 2 * n := by ring
  calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((δ * Real.sqrt n) ^ 2) := Real.sqrt_le_sqrt h3
    _ = δ * Real.sqrt n := Real.sqrt_sq (by positivity)

/-- **坐标差的绝对值被范数控制**：`|x i - y i| ≤ ‖x - y‖`。 -/
lemma fk_abs_coord_sub_le_norm (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i - y i| ≤ ‖x - y‖ := by
  have hsq : ‖x - y‖ ^ 2 = ∑ j, (x j - y j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  have hle : (x i - y i) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hsq]
    exact Finset.single_le_sum (f := fun j => (x j - y j) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  calc |x i - y i| = Real.sqrt ((x i - y i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (‖x - y‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = ‖x - y‖ := Real.sqrt_sq (norm_nonneg _)

lemma fk_sub_apply (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : (x - y) i = x i - y i := rfl

/-- 若所有坐标差的绝对值都 `≤ δ`，则两点的距离 `≤ δ √n`。 -/
lemma fk_norm_le_of_coord_le (x y : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, |x i - y i| ≤ δ) : ‖x - y‖ ≤ δ * Real.sqrt n :=
  fk_norm_le_of_abs_le (x - y) hδ (fun i => by rw [fk_sub_apply]; exact h i)

/-- **格点立方体** `C_m = ∏ i [c i + m i δ, c i + (m i + 1) δ)`。 -/
def fkCell (c : Fin n → ℝ) (δ : ℝ) (m : Fin n → ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Set.Ico (c i + (m i : ℝ) * δ) (c i + ((m i : ℝ) + 1) * δ))

/-- **平移立方体** `{z | ∀ i, -δ < z i ≤ δ}`。 -/
def fkTransBox (δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin n => Set.Ioc (-δ) δ)

/-- **大方盒** `{x | ∀ i, x i ∈ [c i, c i + L)}`。 -/
def fkBigBox (c : Fin n → ℝ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Set.Ico (c i) (c i + L))

lemma fkCell_mem_iff {c : Fin n → ℝ} {δ : ℝ} {m : Fin n → ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ fkCell c δ m ↔ ∀ i, x i ∈ Set.Ico (c i + (m i : ℝ) * δ) (c i + ((m i : ℝ) + 1) * δ) := by
  simp [fkCell, Set.pi]

lemma fkTransBox_mem_iff {δ : ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ fkTransBox δ ↔ ∀ i, -δ < z i ∧ z i ≤ δ := by
  simp [fkTransBox, Set.pi]

lemma fkBigBox_mem_iff {c : Fin n → ℝ} {L : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ fkBigBox c L ↔ ∀ i, x i ∈ Set.Ico (c i) (c i + L) := by
  simp [fkBigBox, Set.pi]

lemma fk_ofLp_measurable :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) => (WithLp.ofLp x : Fin n → ℝ)) :=
  (PiLp.volume_preserving_ofLp (Fin n)).measurable


/-- 体积在 `WithLp.ofLp` 下的搬运：`volume (ofLp ⁻¹' s) = volume s`。 -/
lemma fk_volume_pi_preimage {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    volume (WithLp.ofLp ⁻¹' s : Set (EuclideanSpace ℝ (Fin n))) = volume s := by
  have hmap : Measure.map (fun x : EuclideanSpace ℝ (Fin n) => (WithLp.ofLp x : Fin n → ℝ)) volume
      = volume := (PiLp.volume_preserving_ofLp (Fin n)).map_eq
  rw [← Measure.map_apply fk_ofLp_measurable hs, hmap]

lemma fkCell_measurable (c : Fin n → ℝ) (δ : ℝ) (m : Fin n → ℕ) :
    MeasurableSet (fkCell c δ m) := by
  apply MeasurableSet.preimage
  · exact MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ico)
  · exact fk_ofLp_measurable

lemma fkTransBox_measurable (δ : ℝ) : MeasurableSet (fkTransBox (n := n) δ) := by
  apply MeasurableSet.preimage
  · exact MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ioc)
  · exact fk_ofLp_measurable

lemma fkBigBox_measurable (c : Fin n → ℝ) (L : ℝ) : MeasurableSet (fkBigBox (n := n) c L) := by
  apply MeasurableSet.preimage
  · exact MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ico)
  · exact fk_ofLp_measurable

/-- 格点立方体的体积：`|C_m| = δ^n`。 -/
lemma fkCell_volume (c : Fin n → ℝ) (δ : ℝ) (m : Fin n → ℕ) :
    volume (fkCell c δ m) = ∏ _i : Fin n, ENNReal.ofReal δ := by
  have hfk : fkCell c δ m = WithLp.ofLp ⁻¹'
      (Set.univ.pi fun i => Set.Ico (c i + (m i : ℝ) * δ) (c i + ((m i : ℝ) + 1) * δ)) := rfl
  rw [hfk,
    fk_volume_pi_preimage (MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ico)),
    Real.volume_pi_Ico]
  have hsub : ∀ i, c i + ((m i : ℝ) + 1) * δ - (c i + (m i : ℝ) * δ) = δ := by
    intro i
    ring
  simp only [hsub]

lemma fkTransBox_volume (δ : ℝ) :
    volume (fkTransBox (n := n) δ) = ∏ _i : Fin n, ENNReal.ofReal (2 * δ) := by
  have hfk : fkTransBox δ = WithLp.ofLp ⁻¹'
      (Set.univ.pi fun _ : Fin n => Set.Ioc (-δ) δ) := rfl
  rw [hfk,
    fk_volume_pi_preimage (MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ioc)),
    Real.volume_pi_Ioc]
  have hsub : δ - -δ = 2 * δ := by ring
  simp only [hsub]

lemma fkBigBox_volume (c : Fin n → ℝ) (L : ℝ) :
    volume (fkBigBox (n := n) c L) = ∏ _i : Fin n, ENNReal.ofReal L := by
  have hfk : fkBigBox c L = WithLp.ofLp ⁻¹'
      (Set.univ.pi fun i => Set.Ico (c i) (c i + L)) := rfl
  rw [hfk,
    fk_volume_pi_preimage (MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ico)),
    Real.volume_pi_Ico]
  have hsub : ∀ _i : Fin n, c _i + L - c _i = L := by
    intro i
    ring
  simp only [hsub]

lemma fkCell_volume_ne_zero {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (m : Fin n → ℕ) :
    volume (fkCell c δ m) ≠ 0 := by
  rw [fkCell_volume]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => by
    simp only [ne_eq, ENNReal.ofReal_eq_zero]
    linarith)

lemma fkCell_volume_ne_top (c : Fin n → ℝ) (δ : ℝ) (m : Fin n → ℕ) :
    volume (fkCell c δ m) ≠ ⊤ := by
  rw [fkCell_volume]
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)

/-- 同一个格点立方体内的两点，各坐标差 `< δ`。 -/
lemma fkCell_coord_lt {c : Fin n → ℝ} {δ : ℝ} {m : Fin n → ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ fkCell c δ m) (hy : y ∈ fkCell c δ m)
    (i : Fin n) : |x i - y i| < δ := by
  rw [fkCell_mem_iff] at hx hy
  have h1 := hx i
  have h2 := hy i
  rw [Set.mem_Ico] at h1 h2
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- 同一个格点立方体内的两点距离 `≤ δ √n`。 -/
lemma fkCell_dist_le {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) {m : Fin n → ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ fkCell c δ m) (hy : y ∈ fkCell c δ m) :
    ‖x - y‖ ≤ δ * Real.sqrt n :=
  fk_norm_le_of_coord_le x y hδ.le (fun i => le_of_lt (fkCell_coord_lt hx hy i))

/-- 格点立方体内的点平移 `-x` 后落进平移立方体。 -/
lemma fkCell_sub_mem_transBox {c : Fin n → ℝ} {δ : ℝ} {m : Fin n → ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ fkCell c δ m) (hy : y ∈ fkCell c δ m) :
    y - x ∈ fkTransBox δ := by
  rw [fkTransBox_mem_iff]
  intro i
  have h := fkCell_coord_lt hx hy i
  rw [abs_lt] at h
  show -δ < y i - x i ∧ y i - x i ≤ δ
  constructor <;> linarith [h.1, h.2]

lemma fkTransBox_abs_le {δ : ℝ} {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ fkTransBox δ)
    (i : Fin n) : |z i| ≤ δ := by
  rw [fkTransBox_mem_iff] at hz
  rw [abs_le]
  exact ⟨le_of_lt (hz i).1, (hz i).2⟩

lemma fkTransBox_subset_closedBall {δ : ℝ} (hδ : 0 ≤ δ) :
    fkTransBox (n := n) δ ⊆ Metric.closedBall 0 (δ * Real.sqrt n) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact fk_norm_le_of_abs_le z hδ (fkTransBox_abs_le hz)

/-- 相邻格点立方体互不相交。 -/
lemma fkCell_pairwiseDisjoint (c : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Pairwise (Function.onFun Disjoint (fkCell (n := n) c δ)) := by
  intro m m' hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  rw [fkCell_mem_iff] at hx hx'
  apply hne
  funext i
  have h1 := hx i
  have h2 := hx' i
  rw [Set.mem_Ico] at h1 h2
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have h3 : (m i : ℝ) + 1 ≤ (m' i : ℝ) := by
      have : m i + 1 ≤ m' i := hlt
      exact_mod_cast this
    have h4 : c i + ((m i : ℝ) + 1) * δ ≤ c i + (m' i : ℝ) * δ := by
      have := mul_le_mul_of_nonneg_right h3 hδ.le
      linarith
    linarith [h1.2, h2.1]
  · have h3 : (m' i : ℝ) + 1 ≤ (m i : ℝ) := by
      have : m' i + 1 ≤ m i := hlt
      exact_mod_cast this
    have h4 : c i + ((m' i : ℝ) + 1) * δ ≤ c i + (m i : ℝ) * δ := by
      have := mul_le_mul_of_nonneg_right h3 hδ.le
      linarith
    linarith [h2.2, h1.1]

/-- **覆盖引理**：大方盒 `∏ i [c i, c i + N δ)` 被 `N^n` 个格点立方体覆盖。 -/
lemma fkBigBox_subset_iUnion_cell (c : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (_hN : 0 < N) : fkBigBox (n := n) c ((N : ℝ) * δ) ⊆
      ⋃ m : Fin n → Fin N, fkCell c δ (fun i => (m i : ℕ)) := by
  intro x hx
  rw [fkBigBox_mem_iff] at hx
  have hx' : ∀ i, c i ≤ x i ∧ x i < c i + (N : ℝ) * δ := by
    intro i
    have := hx i
    rw [Set.mem_Ico] at this
    exact this
  set t : Fin n → ℝ := fun i => (x i - c i) / δ with ht
  have ht0 : ∀ i, 0 ≤ t i := by
    intro i
    rw [ht]
    exact div_nonneg (by linarith [(hx' i).1]) hδ.le
  have htN : ∀ i, t i < (N : ℝ) := by
    intro i
    rw [ht, div_lt_iff₀ hδ]
    have h := (hx' i).2
    calc x i - c i < c i + (N : ℝ) * δ - c i := by linarith
      _ = (N : ℝ) * δ := by ring
  have hfloor0 : ∀ i, 0 ≤ ⌊t i⌋ := fun i => Int.floor_nonneg.mpr (ht0 i)
  have hfloorN : ∀ i, ⌊t i⌋ < (N : ℤ) := by
    intro i
    rw [Int.floor_lt]
    exact_mod_cast htN i
  refine Set.mem_iUnion.mpr ⟨fun i => ⟨(⌊t i⌋).toNat, ?_⟩, ?_⟩
  · have h1 := hfloorN i
    have h0 := hfloor0 i
    omega
  · rw [fkCell_mem_iff]
    intro i
    have hcast : ((((⌊t i⌋).toNat : ℕ)) : ℝ) = (⌊t i⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hfloor0 i)]
    rw [Set.mem_Ico]
    constructor
    · have h1 : (⌊t i⌋ : ℝ) ≤ t i := Int.floor_le _
      have h2 : (⌊t i⌋ : ℝ) * δ ≤ t i * δ := mul_le_mul_of_nonneg_right h1 hδ.le
      have h3 : t i * δ = x i - c i := by
        rw [ht]
        field_simp
      rw [hcast]
      linarith
    · have h1 : t i < (⌊t i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : t i * δ < ((⌊t i⌋ : ℝ) + 1) * δ :=
        mul_lt_mul_of_pos_right h1 hδ
      have h3 : t i * δ = x i - c i := by
        rw [ht]
        field_simp
      rw [hcast]
      nlinarith [h2, h3]

/-! ## 格点平均与 Jensen 估计 -/

/-- 格点立方体上的平均 `c_m = ⨍_{C_m} f`。 -/
noncomputable def fkCellAvg (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : Fin n → ℝ) (δ : ℝ)
    (m : Fin n → ℕ) : ℝ :=
  ⨍ y in fkCell c δ m, f y

/-- 格点立方体上 `L^p` 函数可积（`p ≥ 1`，立方体体积有限）。 -/
lemma fk_cell_integrableOn {p : ℝ≥0∞} (hp1 : 1 ≤ p) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f p volume) (c : Fin n → ℝ) (δ : ℝ) (m : Fin n → ℕ) :
    IntegrableOn f (fkCell c δ m) volume := by
  haveI : IsFiniteMeasure (volume.restrict (fkCell c δ m)) :=
    isFiniteMeasure_restrict.mpr (fkCell_volume_ne_top c δ m)
  exact (MemLp.restrict _ hf).integrable hp1

/-- 平均的三角不等式：`|⨍ g| ≤ ⨍ |g|`。 -/
lemma fk_abs_average_le {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g μ) :
    |⨍ y, g y ∂μ| ≤ ⨍ y, |g y| ∂μ := by
  rw [MeasureTheory.average_eq, MeasureTheory.average_eq, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity)]
  gcongr
  exact abs_integral_le_integral_abs

/-- **`ℝ≥0∞` 形式的 Jensen（归一化平均版）**：对总质量归一化为 `1` 的密度
`Φ = |s|⁻¹ · 1_s`，有 `(|s|⁻¹ ∫⁻_s a)^r ≤ |s|⁻¹ ∫⁻_s a^r`。 -/
lemma fk_laverage_rpow_le {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (h0 : volume s ≠ 0) (htop : volume s ≠ ⊤) {a : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (ha : AEMeasurable a volume) {r : ℝ} (hr : 1 ≤ r) :
    ((volume s)⁻¹ * ∫⁻ y in s, a y) ^ r ≤ (volume s)⁻¹ * ∫⁻ y in s, a y ^ r := by
  have hΦ : AEMeasurable (s.indicator (fun _ => (volume s)⁻¹)) volume :=
    aemeasurable_const.indicator hs
  have hΦ1 : ∫⁻ y, s.indicator (fun _ => (volume s)⁻¹) y ∂volume = 1 := by
    rw [lintegral_indicator_const hs, ENNReal.inv_mul_cancel h0 htop]
  have hkey : (∫⁻ y, s.indicator (fun _ => (volume s)⁻¹) y * a y ∂volume) ^ r
      ≤ ∫⁻ y, s.indicator (fun _ => (volume s)⁻¹) y * a y ^ r ∂volume :=
    lpTools_rpow_lintegral_mul_le hΦ ha hΦ1 hr
  have hne : (volume s)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr h0
  have e1 : ∫⁻ y, s.indicator (fun _ => (volume s)⁻¹) y * a y ∂volume
      = (volume s)⁻¹ * ∫⁻ y in s, a y := by
    have hfun : (fun y => s.indicator (fun _ => (volume s)⁻¹) y * a y)
        = s.indicator (fun y => (volume s)⁻¹ * a y) := by
      funext y
      by_cases hy : y ∈ s <;> simp [Set.indicator_apply, hy]
    rw [hfun, lintegral_indicator hs, lintegral_const_mul' _ _ hne]
  have e2 : ∫⁻ y, s.indicator (fun _ => (volume s)⁻¹) y * a y ^ r ∂volume
      = (volume s)⁻¹ * ∫⁻ y in s, a y ^ r := by
    have hfun : (fun y => s.indicator (fun _ => (volume s)⁻¹) y * a y ^ r)
        = s.indicator (fun y => (volume s)⁻¹ * a y ^ r) := by
      funext y
      by_cases hy : y ∈ s <;> simp [Set.indicator_apply, hy]
    rw [hfun, lintegral_indicator hs, lintegral_const_mul' _ _ hne]
  rw [e1, e2] at hkey
  exact hkey

/-- **逐点 Jensen 估计的 `ℝ≥0∞` 形式**：
`ofReal |f x - ⨍_s f|^r ≤ |s|⁻¹ ∫⁻_{y∈s} ofReal |f x - f y|^r`。 -/
lemma fk_ofReal_abs_sub_average_rpow_le {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MeasurableSet s) (h0 : volume s ≠ 0) (htop : volume s ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f s volume)
    (hfm : AEStronglyMeasurable f volume) {r : ℝ} (hr : 1 ≤ r)
    (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (|f x - ⨍ y in s, f y| ^ r)
      ≤ (volume s)⁻¹ * ∫⁻ y in s, ENNReal.ofReal (|f x - f y| ^ r) := by
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  haveI : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr htop
  have hc : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => f x) s volume :=
    integrableOn_const htop
  -- 1. 线性：`f x - ⨍ f = ⨍ (f x - f y)`
  have havg : f x - ⨍ y in s, f y = ⨍ y in s, (f x - f y) := by
    have hsub := setAverage_sub (f := fun _ : EuclideanSpace ℝ (Fin n) => f x) (g := f) hc hf
    simp only [Pi.sub_apply] at hsub
    rw [hsub, setAverage_const h0 htop]
  -- 2. 积分与三角不等式
  have hg_int : IntegrableOn (fun y => f x - f y) s volume := hc.sub hf
  have habs_int : IntegrableOn (fun y => |f x - f y|) s volume := hg_int.abs
  have htri : |⨍ y in s, (f x - f y)| ≤ ⨍ y in s, |f x - f y| :=
    fk_abs_average_le hg_int
  have hstep : ENNReal.ofReal |⨍ y in s, (f x - f y)|
      ≤ (volume s)⁻¹ * ∫⁻ y in s, ENNReal.ofReal |f x - f y| := by
    refine le_trans (ENNReal.ofReal_le_ofReal htri) ?_
    rw [ofReal_setAverage habs_int (Eventually.of_forall fun y => abs_nonneg _),
      ENNReal.div_eq_inv_mul]
  -- 3. rpow 单调 + `ℝ≥0∞` Jensen
  have hmono : ENNReal.ofReal (|⨍ y in s, (f x - f y)| ^ r)
      = (ENNReal.ofReal |⨍ y in s, (f x - f y)|) ^ r :=
    (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0).symm
  rw [havg, hmono]
  refine le_trans (ENNReal.rpow_le_rpow hstep hr0) ?_
  have heq : ∀ y, (ENNReal.ofReal |f x - f y|) ^ r = ENNReal.ofReal (|f x - f y| ^ r) :=
    fun y => ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0
  simpa only [heq] using
    fk_laverage_rpow_le hs h0 htop (a := fun y => ENNReal.ofReal |f x - f y|)
    (ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.sub hfm.aemeasurable).abs) hr

/-! ## 网格投影与逼近误差 -/

/-- **网格投影** `P_δ f = Σ_m (⨍_{C_m} f) · 1_{C_m}`（按 `Fin N` 编号的格子求和）。 -/
noncomputable def fkProj (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : Fin n → ℝ) (δ : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ m : Fin n → Fin N, (fkCell c δ (fun i => (m i : ℕ))).indicator
    (fun _ => fkCellAvg f c δ (fun i => (m i : ℕ))) x

lemma fkCell_coe_injective {N : ℕ} :
    Function.Injective (fun m : Fin n → Fin N => fun i => (m i : ℕ)) := by
  intro a b h
  funext i
  exact Fin.ext (by exact_mod_cast congrFun h i)

lemma fkCell_disjoint_of_ne {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    {a b : Fin n → Fin N} (hab : a ≠ b) :
    Disjoint (fkCell c δ (fun i => (a i : ℕ))) (fkCell c δ (fun i => (b i : ℕ))) :=
  fkCell_pairwiseDisjoint (n := n) c hδ (fun heq => hab (fkCell_coe_injective heq))

lemma fkProj_of_mem {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ} {x : EuclideanSpace ℝ (Fin n)} {m : Fin n → Fin N}
    (hx : x ∈ fkCell c δ (fun i => (m i : ℕ))) :
    fkProj f c δ N x = fkCellAvg f c δ (fun i => (m i : ℕ)) := by
  rw [fkProj, Finset.sum_eq_single m]
  · rw [Set.indicator_of_mem hx]
  · intro b _ hb
    by_cases hxb : x ∈ fkCell c δ (fun i => (b i : ℕ))
    · exact absurd hx ((Set.disjoint_left.mp (fkCell_disjoint_of_ne (n := n) hδ hb) hxb))
    · rw [Set.indicator_of_notMem hxb]
  · intro h
    exact absurd (Finset.mem_univ m) h

/-- **平移换元（`∫⁻` 形式）**：`∫⁻_{y∈s} F y = ∫⁻_{z ∈ (x+·)⁻¹ s} F (x + z)`。 -/
lemma fk_lintegral_restrict_add_left {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y in s, F y = ∫⁻ z in ((fun z => x + z) ⁻¹' s), F (x + z) := by
  have hT : MeasurableSet ((fun z : EuclideanSpace ℝ (Fin n) => x + z) ⁻¹' s) :=
    hs.preimage (measurable_const.add measurable_id)
  rw [← lintegral_indicator hs, ← lintegral_indicator hT]
  have h : (fun y => s.indicator F y)
      = fun y => ((fun z => x + z) ⁻¹' s).indicator (fun z => F (x + z)) (y - x) := by
    funext y
    by_cases hy : y ∈ s
    · have hy' : y - x ∈ (fun z => x + z) ⁻¹' s := by
        simp only [Set.mem_preimage]
        rw [add_comm x (y - x), sub_add_cancel]
        exact hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', add_comm x (y - x),
        sub_add_cancel]
    · have hy' : y - x ∉ (fun z => x + z) ⁻¹' s := by
        simp only [Set.mem_preimage]
        rw [add_comm x (y - x), sub_add_cancel]
        exact hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  rw [h, lintegral_sub_right_eq_self]

/-- 格子内的点平移后落在平移立方体内：`x ∈ C_m ⟹ (· + x)⁻¹ C_m ⊆ 平移立方体`。 -/
lemma fk_preimage_add_subset_transBox {c : Fin n → ℝ} {δ : ℝ} {m : Fin n → ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ fkCell c δ m) :
    ((fun z => x + z) ⁻¹' fkCell c δ m) ⊆ fkTransBox δ := by
  intro z hz
  have hzx : x + z ∈ fkCell c δ m := hz
  rw [fkTransBox_mem_iff]
  intro i
  have h1 : (x + z) i = x i + z i := rfl
  have h := fkCell_coord_lt hzx hx i
  rw [h1] at h
  constructor <;> linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]

/-- **逐点逼近误差**：`x ∈ E` 时 `|f x - P_δ f x|^r ≤ |C|⁻¹ ∫⁻_{T} |f x - f (x+z)|^r`。 -/
lemma fk_abs_sub_proj_rpow_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume)
    (hfm : AEStronglyMeasurable f volume) {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN : 0 < N) {E : Set (EuclideanSpace ℝ (Fin n))}
    (hEbox : E ⊆ fkBigBox c ((N : ℝ) * δ)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ E) :
    ENNReal.ofReal (|f x - fkProj f c δ N x| ^ p.toReal)
      ≤ (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
          ∫⁻ z in fkTransBox δ, ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal) := by
  have hr : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hptop hp1
    simpa using h
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp
    ((fkBigBox_subset_iUnion_cell (n := n) c hδ hN) (hEbox hx))
  have hxcell : x ∈ fkCell c δ (fun i => (m i : ℕ)) := hm
  have hproj : fkProj f c δ N x = fkCellAvg f c δ (fun i => (m i : ℕ)) :=
    fkProj_of_mem hδ hxcell
  rw [hproj]
  have hint := fk_cell_integrableOn hp1 hf c δ (fun i => (m i : ℕ))
  have hjensen := fk_ofReal_abs_sub_average_rpow_le
    (fkCell_measurable c δ (fun i => (m i : ℕ)))
    (fkCell_volume_ne_zero hδ (fun i => (m i : ℕ)))
    (fkCell_volume_ne_top c δ (fun i => (m i : ℕ))) hint hfm hr x
  refine le_trans hjensen ?_
  rw [fkCell_volume]
  refine mul_le_mul_right ?_ _
  rw [fk_lintegral_restrict_add_left
    (fkCell_measurable c δ (fun i => (m i : ℕ)))
    (fun y => ENNReal.ofReal (|f x - f y| ^ p.toReal)) x]
  exact lintegral_mono_set (fk_preimage_add_subset_transBox hxcell)


/-- **Tonelli（平移立方体版）**：`∫⁻_x ∫⁻_{z∈T} G x z = ∫⁻_{z∈T} ∫⁻_x G x z`。 -/
lemma fk_lintegral_swap_transBox {δ : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hG : AEMeasurable (Function.uncurry fun (x z : EuclideanSpace ℝ (Fin n)) =>
      (fkTransBox δ).indicator (fun z => G x z) z) (volume.prod volume)) :
    ∫⁻ x, ∫⁻ z in fkTransBox δ, G x z = ∫⁻ z in fkTransBox δ, ∫⁻ x, G x z := by
  have hT : MeasurableSet (fkTransBox (n := n) δ) := fkTransBox_measurable δ
  have step1 : ∫⁻ x, ∫⁻ z in fkTransBox δ, G x z
      = ∫⁻ x, ∫⁻ z, (fkTransBox δ).indicator (fun z => G x z) z := by
    simp_rw [lintegral_indicator hT]
  have step2 : ∫⁻ x, ∫⁻ z, (fkTransBox δ).indicator (fun z => G x z) z
      = ∫⁻ z, ∫⁻ x, (fkTransBox δ).indicator (fun z => G x z) z :=
    lintegral_lintegral_swap hG
  have step3 : ∫⁻ z, ∫⁻ x, (fkTransBox δ).indicator (fun z => G x z) z
      = ∫⁻ z, (fkTransBox δ).indicator (fun z => ∫⁻ x, G x z) z := by
    congr 1 with z
    by_cases hz : z ∈ fkTransBox δ <;> simp [Set.indicator_apply, hz]
  have step4 : ∫⁻ z, (fkTransBox δ).indicator (fun z => ∫⁻ x, G x z) z
      = ∫⁻ z in fkTransBox δ, ∫⁻ x, G x z := lintegral_indicator hT _
  rw [step1, step2, step3, step4]


/-! ## 裸联合可测形式的 Tonelli -/

/-- **Tonelli（平移立方体版，裸联合可测形式）**：
只需 `(x, z) ↦ G x z` 本身联合可测，截断后的联合可测性由
`AEMeasurable.indicator` 自动得到。 -/
lemma fk_lintegral_swap_transBox' {δ : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hG : AEMeasurable (Function.uncurry G) (volume.prod volume)) :
    ∫⁻ x, ∫⁻ z in fkTransBox δ, G x z = ∫⁻ z in fkTransBox δ, ∫⁻ x, G x z := by
  refine fk_lintegral_swap_transBox (n := n) ?_
  have hT : MeasurableSet (fkTransBox (n := n) δ) := fkTransBox_measurable δ
  have hstep : AEMeasurable
      ((Prod.snd ⁻¹' fkTransBox (n := n) δ).indicator (Function.uncurry G))
      (volume.prod volume) :=
    hG.indicator (hT.preimage measurable_snd)
  have heq : (Function.uncurry fun (x z : EuclideanSpace ℝ (Fin n)) =>
        (fkTransBox δ).indicator (fun z => G x z) z)
      = (Prod.snd ⁻¹' fkTransBox (n := n) δ).indicator (Function.uncurry G) := by
    funext p
    by_cases hp : p.2 ∈ fkTransBox (n := n) δ <;>
      simp [Function.uncurry, Set.indicator, hp]
  rw [heq]
  exact hstep

/-- 平移核 `(x, z) ↦ ‖f x - f (x+z)‖ₑ ^ r` 的联合可测性（`f` 可测）。 -/
lemma fk_aemeasurable_uncurry_eNorm_rpow {r : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfm : Measurable f) :
    AEMeasurable (Function.uncurry fun (x z : EuclideanSpace ℝ (Fin n)) =>
      ‖f x - f (x + z)‖ₑ ^ r) (volume.prod volume) := by
  fun_prop

/-- 平移核 `(x, z) ↦ ofReal (|f x - f (x+z)| ^ r)` 的联合可测性（`f` 可测，`r ≥ 0`）。 -/
lemma fk_aemeasurable_uncurry_ofReal_rpow {r : ℝ} (hr : 0 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfm : Measurable f) :
    AEMeasurable (Function.uncurry fun (x z : EuclideanSpace ℝ (Fin n)) =>
      ENNReal.ofReal (|f x - f (x + z)| ^ r)) (volume.prod volume) := by
  have hbase := fk_aemeasurable_uncurry_eNorm_rpow (n := n) (r := r) hfm
  refine hbase.congr ?_
  filter_upwards with p
  simp only [Function.uncurry, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr]

/-! ## 格点平均的一致界 -/

/-- **格点平均的 `r` 次幂界**：`ofReal |⨍_{C_m} f|^r ≤ |C_m|⁻¹ · ‖f‖_{L^p}^r`。 -/
lemma fk_cellAvg_rpow_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume)
    (hfm : AEStronglyMeasurable f volume) {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (m : Fin n → ℕ) :
    ENNReal.ofReal (|fkCellAvg f c δ m| ^ p.toReal)
      ≤ (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ * (eLpNorm f p volume) ^ p.toReal := by
  have hr : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hptop hp1
    simpa using h
  have hr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hsm : MeasurableSet (fkCell c δ m) := fkCell_measurable c δ m
  have hv0 : volume (fkCell c δ m) ≠ 0 := fkCell_volume_ne_zero hδ m
  have hvt : volume (fkCell c δ m) ≠ ⊤ := fkCell_volume_ne_top c δ m
  haveI : IsFiniteMeasure (volume.restrict (fkCell c δ m)) := isFiniteMeasure_restrict.mpr hvt
  have hint : IntegrableOn f (fkCell c δ m) volume := fk_cell_integrableOn hp1 hf c δ m
  -- 1. 平均的绝对值被绝对值的平均控制
  have h1 : |fkCellAvg f c δ m| ≤ ⨍ y in fkCell c δ m, |f y| :=
    fk_abs_average_le (μ := volume.restrict (fkCell c δ m)) hint
  -- 2. 单调性：取 `r` 次幂
  have h2 : ENNReal.ofReal (|fkCellAvg f c δ m| ^ p.toReal)
      ≤ ENNReal.ofReal ((⨍ y in fkCell c δ m, |f y|) ^ p.toReal) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) h1 hr0.le)
  -- 3. `ofReal` 与 `rpow` 交换
  have hnn : 0 ≤ ⨍ y in fkCell c δ m, |f y| := le_trans (abs_nonneg _) h1
  have h3 : ENNReal.ofReal ((⨍ y in fkCell c δ m, |f y|) ^ p.toReal)
      = (ENNReal.ofReal (⨍ y in fkCell c δ m, |f y|)) ^ p.toReal :=
    (ENNReal.ofReal_rpow_of_nonneg hnn hr0.le).symm
  -- 4. 归一化平均的 `∫⁻` 形式
  have h4 : ENNReal.ofReal (⨍ y in fkCell c δ m, |f y|)
      = (volume (fkCell c δ m))⁻¹ * ∫⁻ y in fkCell c δ m, ENNReal.ofReal |f y| := by
    rw [MeasureTheory.ofReal_setAverage hint.abs
      (Eventually.of_forall fun y => abs_nonneg _), ENNReal.div_eq_inv_mul]
  -- 5. Jensen（`ℝ≥0∞` 形式）
  have h5 : ((volume (fkCell c δ m))⁻¹
        * ∫⁻ y in fkCell c δ m, ENNReal.ofReal |f y|) ^ p.toReal
      ≤ (volume (fkCell c δ m))⁻¹
        * ∫⁻ y in fkCell c δ m, (ENNReal.ofReal |f y|) ^ p.toReal :=
    fk_laverage_rpow_le hsm hv0 hvt
      (ENNReal.measurable_ofReal.comp_aemeasurable hfm.aemeasurable.abs) hr
  -- 6. 单格积分被全空间积分控制
  have h6 : ∫⁻ y in fkCell c δ m, (ENNReal.ofReal |f y|) ^ p.toReal
      ≤ (eLpNorm f p volume) ^ p.toReal := by
    refine le_trans (lintegral_mono_set (Set.subset_univ _)) ?_
    rw [Measure.restrict_univ, fk_rpow_eLpNorm_eq_lintegral hp0 hptop hfm]
    simp [Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
  calc ENNReal.ofReal (|fkCellAvg f c δ m| ^ p.toReal)
      ≤ ENNReal.ofReal ((⨍ y in fkCell c δ m, |f y|) ^ p.toReal) := h2
    _ = (ENNReal.ofReal (⨍ y in fkCell c δ m, |f y|)) ^ p.toReal := h3
    _ = ((volume (fkCell c δ m))⁻¹
          * ∫⁻ y in fkCell c δ m, ENNReal.ofReal |f y|) ^ p.toReal := by rw [h4]
    _ ≤ (volume (fkCell c δ m))⁻¹
          * ∫⁻ y in fkCell c δ m, (ENNReal.ofReal |f y|) ^ p.toReal := h5
    _ ≤ (volume (fkCell c δ m))⁻¹ * (eLpNorm f p volume) ^ p.toReal := by gcongr
    _ = (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ * (eLpNorm f p volume) ^ p.toReal := by
        rw [fkCell_volume]

/-! ## 主估计：网格投影的逼近误差 -/

set_option maxHeartbeats 4000000 in
/-- **主估计（`∫⁻` 形式）**：设 `f ∈ L^p`、`f` 可测、`δ > 0`，`S = fkBigBox c (N δ)` 为
覆盖 `E` 的大方盒，`T = fkTransBox δ` 为平移立方体。则

`∫⁻_S ofReal |f x - P_δ f x|^r ≤ |C|⁻¹ · ∫⁻_{z∈T} ∫⁻_S ofReal |f x - f (x+z)|^r`，

其中 `|C| = ∏ ofReal δ` 是单个格点立方体的体积。 -/
lemma fk_lintegral_abs_sub_proj_rpow_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfm : Measurable f) (hf : MemLp f p volume)
    {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 0 < N) :
    ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
        ENNReal.ofReal (|f x - fkProj f c δ N x| ^ p.toReal)
      ≤ (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
        ∫⁻ z in fkTransBox δ, ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
          ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal) := by
  have hr0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hS : MeasurableSet (fkBigBox c ((N : ℝ) * δ)) := fkBigBox_measurable c _
  have hKne : (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => by
      simp only [ne_eq, ENNReal.ofReal_eq_zero]
      linarith))
  -- 逐点估计（把 `S` 外置零）
  have hbox : ∀ x, (fkBigBox c ((N : ℝ) * δ)).indicator
        (fun x => ENNReal.ofReal (|f x - fkProj f c δ N x| ^ p.toReal)) x
      ≤ (fkBigBox c ((N : ℝ) * δ)).indicator
        (fun x => (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
          ∫⁻ z in fkTransBox δ, ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal)) x := by
    intro x
    by_cases hx : x ∈ fkBigBox c ((N : ℝ) * δ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact fk_abs_sub_proj_rpow_le hp1 hptop hf hfm.aestronglyMeasurable hδ hN le_rfl hx
    · simp [Set.indicator_of_notMem hx]
  -- 第一步：逐点比较
  have step1 : ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
        ENNReal.ofReal (|f x - fkProj f c δ N x| ^ p.toReal)
      ≤ ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
        ((∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
          ∫⁻ z in fkTransBox δ, ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal)) := by
    rw [← lintegral_indicator hS, ← lintegral_indicator hS]
    exact lintegral_mono hbox
  -- 第二步：常数提出
  have step2 : ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
        ((∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
          ∫⁻ z in fkTransBox δ, ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal))
      = (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
        ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
          ∫⁻ z in fkTransBox δ, ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal) := by
    rw [← lintegral_indicator hS]
    have hfun : (fkBigBox c ((N : ℝ) * δ)).indicator
          (fun x => (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
            ∫⁻ z in fkTransBox δ, ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal))
        = fun a => (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
            (fkBigBox c ((N : ℝ) * δ)).indicator
              (fun x => ∫⁻ z in fkTransBox δ,
                ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal)) a := by
      funext a
      by_cases ha : a ∈ fkBigBox c ((N : ℝ) * δ) <;> simp [Set.indicator, ha]
    rw [hfun, lintegral_const_mul' _ _ hKne, lintegral_indicator hS]
  -- 第三步：Tonelli（把两重积分换序）
  have step3 : ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
        ∫⁻ z in fkTransBox δ, ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal)
      = ∫⁻ z in fkTransBox δ, ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
          ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal) := by
    have hGm : AEMeasurable (Function.uncurry fun (x z : EuclideanSpace ℝ (Fin n)) =>
        (fkBigBox c ((N : ℝ) * δ)).indicator
          (fun x => ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal)) x)
        (volume.prod volume) := by
      have hbase := (fk_aemeasurable_uncurry_ofReal_rpow (n := n) hr0 hfm).indicator
        (hS.preimage measurable_fst)
      have heq : (Function.uncurry fun (x z : EuclideanSpace ℝ (Fin n)) =>
            (fkBigBox c ((N : ℝ) * δ)).indicator
              (fun x => ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal)) x)
          = (Prod.fst ⁻¹' fkBigBox c ((N : ℝ) * δ)).indicator
              (Function.uncurry fun (x z : EuclideanSpace ℝ (Fin n)) =>
                ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal)) := by
        funext p
        by_cases hp : p.1 ∈ fkBigBox c ((N : ℝ) * δ) <;>
          simp [Function.uncurry, Set.indicator, hp]
      rw [heq]
      exact hbase
    have hswap := fk_lintegral_swap_transBox' (n := n) (δ := δ) hGm
    have e1 : ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
          ∫⁻ z in fkTransBox δ, ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal)
        = ∫⁻ x, ∫⁻ z in fkTransBox δ,
          (fkBigBox c ((N : ℝ) * δ)).indicator
            (fun x => ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal)) x := by
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ fkBigBox c ((N : ℝ) * δ) <;> simp [Set.indicator, hx]
    have e2 : ∫⁻ z in fkTransBox δ, ∫⁻ x,
          (fkBigBox c ((N : ℝ) * δ)).indicator
            (fun x => ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal)) x
        = ∫⁻ z in fkTransBox δ, ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
          ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal) :=
      lintegral_congr fun z => lintegral_indicator hS _
    rw [e1, hswap, e2]
  calc ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
        ENNReal.ofReal (|f x - fkProj f c δ N x| ^ p.toReal)
      ≤ ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
        ((∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
          ∫⁻ z in fkTransBox δ, ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal)) := step1
    _ = (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
        ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
          ∫⁻ z in fkTransBox δ, ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal) := step2
    _ = (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
        ∫⁻ z in fkTransBox δ, ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
          ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal) := by rw [step3]

/-! ## 网格投影的支撑与 `L^p` 范数形式的逼近误差 -/

/-- 编号 `m : Fin n → Fin N` 的格点立方体落在大方盒 `fkBigBox c (N δ)` 内。 -/
lemma fkCell_subset_bigBox {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    {m : Fin n → Fin N} :
    fkCell c δ (fun i => (m i : ℕ)) ⊆ fkBigBox c ((N : ℝ) * δ) := by
  intro x hx
  rw [fkBigBox_mem_iff]
  intro i
  have h1 := (fkCell_mem_iff.mp hx) i
  rw [Set.mem_Ico] at h1 ⊢
  constructor
  · have h2 : 0 ≤ (m i : ℝ) * δ := by positivity
    linarith [h1.1]
  · have hmN : (m i : ℝ) + 1 ≤ (N : ℝ) := by
      have h3 : (m i : ℕ) + 1 ≤ N := Nat.succ_le_of_lt (m i).isLt
      exact_mod_cast h3
    have h4 : ((m i : ℝ) + 1) * δ ≤ (N : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hmN hδ.le
    linarith [h1.2]

/-- 网格投影 `fkProj f c δ N` 可测。 -/
lemma fkProj_measurable (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : Fin n → ℝ) (δ : ℝ)
    (N : ℕ) : Measurable (fkProj f c δ N) := by
  unfold fkProj
  exact Finset.measurable_sum _ fun m _ =>
    Measurable.indicator measurable_const (fkCell_measurable c δ _)

/-- 网格投影在大方盒外为零。 -/
lemma fkProj_eq_zero_of_notMem {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin n → ℝ}
    {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ fkBigBox c ((N : ℝ) * δ)) : fkProj f c δ N x = 0 := by
  rw [fkProj]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [Set.indicator_of_notMem]
  intro hxm
  exact hx (fkCell_subset_bigBox hδ hxm)

/-- `f - P_δ f` 在大方盒外为零（因 `f` 在 `E ⊆ S` 外为零、`P_δ f` 在 `S` 外为零）。 -/
lemma fk_indicator_sub_proj {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin n → ℝ}
    {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hES : E ⊆ fkBigBox c ((N : ℝ) * δ)) (hsupp : ∀ x, x ∉ E → f x = 0) :
    (fkBigBox c ((N : ℝ) * δ)).indicator (fun x => f x - fkProj f c δ N x)
      = fun x => f x - fkProj f c δ N x := by
  funext x
  by_cases hx : x ∈ fkBigBox c ((N : ℝ) * δ)
  · rw [Set.indicator_of_mem hx]
  · have hxE : x ∉ E := fun h => hx (hES h)
    rw [Set.indicator_of_notMem hx, hsupp x hxE, fkProj_eq_zero_of_notMem hδ hx, sub_zero]

/-- **`|C|⁻¹ · |T| = 2^n`**：格点立方体体积的倒数乘以平移立方体的体积。 -/
lemma fk_inv_prod_mul_volume_transBox {δ : ℝ} (hδ : 0 < δ) :
    (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ * volume (fkTransBox (n := n) δ)
      = ENNReal.ofReal (2 ^ n) := by
  have hδn : 0 < δ ^ n := pow_pos hδ n
  have e1 : (∏ _i : Fin n, ENNReal.ofReal δ) = ENNReal.ofReal (δ ^ n) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (ENNReal.ofReal_pow hδ.le n).symm
  have e2 : (∏ _i : Fin n, ENNReal.ofReal (2 * δ)) = ENNReal.ofReal ((2 * δ) ^ n) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (ENNReal.ofReal_pow (by positivity) n).symm
  rw [fkTransBox_volume, e1, e2, ← ENNReal.ofReal_inv_of_pos hδn,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← div_eq_inv_mul, ← div_pow, mul_div_cancel_right₀ 2 hδ.ne']

set_option maxHeartbeats 4000000 in
/-- **`L^p` 范数形式的逼近误差**：
`‖f - P_δ f‖_{L^p}^r ≤ ofReal (2^n) · M`，其中 `M` 控制 `‖f - f(·+z)‖_{L^p}^r`（`z ∈ T`）。 -/
lemma fk_rpow_eLpNorm_sub_proj_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfm : Measurable f) (hf : MemLp f p volume)
    {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 0 < N)
    {E : Set (EuclideanSpace ℝ (Fin n))}
    (hES : E ⊆ fkBigBox c ((N : ℝ) * δ)) (hsupp : ∀ x, x ∉ E → f x = 0)
    {M : ℝ≥0∞}
    (hM : ∀ z ∈ fkTransBox δ,
      (eLpNorm (fun x => f x - f (x + z)) p volume) ^ p.toReal ≤ M) :
    (eLpNorm (fun x => f x - fkProj f c δ N x) p volume) ^ p.toReal
      ≤ ENNReal.ofReal (2 ^ n) * M := by
  have hr0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hS : MeasurableSet (fkBigBox c ((N : ℝ) * δ)) := fkBigBox_measurable c _
  have hT : MeasurableSet (fkTransBox (n := n) δ) := fkTransBox_measurable δ
  have hg : AEStronglyMeasurable (fun x => f x - fkProj f c δ N x) volume :=
    (hfm.sub (fkProj_measurable f c δ N)).aestronglyMeasurable
  -- (1) `‖·‖_{L^p}^r = ∫⁻ ‖·‖^r`
  have h1 : (eLpNorm (fun x => f x - fkProj f c δ N x) p volume) ^ p.toReal
      = ∫⁻ x, ‖f x - fkProj f c δ N x‖ₑ ^ p.toReal :=
    fk_rpow_eLpNorm_eq_lintegral hp0 hptop hg
  -- (2) 把积分搬到 `S` 上
  have h2 : ∫⁻ x, ‖f x - fkProj f c δ N x‖ₑ ^ p.toReal
      = ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
          ENNReal.ofReal (|f x - fkProj f c δ N x| ^ p.toReal) := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ fkBigBox c ((N : ℝ) * δ)
    · rw [Set.indicator_of_mem hx, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0]
    · have hxE : x ∉ E := fun h => hx (hES h)
      rw [Set.indicator_of_notMem hx, hsupp x hxE,
        fkProj_eq_zero_of_notMem (n := n) hδ hx, sub_self, Real.eNorm_eq_ofReal_abs,
        abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hrpos]
  -- (3) 主估计
  have h3 : ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
        ENNReal.ofReal (|f x - fkProj f c δ N x| ^ p.toReal)
      ≤ (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
        ∫⁻ z in fkTransBox δ, ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
          ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal) :=
    fk_lintegral_abs_sub_proj_rpow_le hp1 hptop hfm hf hδ hN
  -- (4) 内层积分被 `L^p` 范数控制
  have h4 : ∀ z, ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
        ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal)
      ≤ (eLpNorm (fun x => f x - f (x + z)) p volume) ^ p.toReal := by
    intro z
    have hm : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin n) => f x - f (x + z)) volume := by
      have hshift : Measurable (fun x : EuclideanSpace ℝ (Fin n) => x + z) := by fun_prop
      exact (hfm.sub (hfm.comp hshift)).aestronglyMeasurable
    refine le_trans (lintegral_mono_set (Set.subset_univ _)) ?_
    rw [Measure.restrict_univ, fk_rpow_eLpNorm_eq_lintegral hp0 hptop hm]
    refine lintegral_mono fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0]
  -- (5) 用 `M` 控制
  have h5 : ∫⁻ z in fkTransBox δ,
        (eLpNorm (fun x => f x - f (x + z)) p volume) ^ p.toReal
      ≤ M * volume (fkTransBox (n := n) δ) := by
    have hmono : ∫⁻ z in fkTransBox δ,
          (eLpNorm (fun x => f x - f (x + z)) p volume) ^ p.toReal
        ≤ ∫⁻ (_z : EuclideanSpace ℝ (Fin n)) in fkTransBox δ, M := by
      rw [← lintegral_indicator hT, ← lintegral_indicator hT]
      exact lintegral_mono fun z => by
        by_cases hz : z ∈ fkTransBox (n := n) δ
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          exact hM z hz
        · simp [Set.indicator_of_notMem hz]
    refine le_trans hmono (le_of_eq ?_)
    rw [← lintegral_indicator hT]
    exact lintegral_indicator_const hT M
  -- (6) 内层积分换序后的单调性
  have hmid : ∫⁻ z in fkTransBox δ, ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
        ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal)
      ≤ ∫⁻ z in fkTransBox δ,
          (eLpNorm (fun x => f x - f (x + z)) p volume) ^ p.toReal := by
    rw [← lintegral_indicator hT, ← lintegral_indicator hT]
    exact lintegral_mono fun z => by
      by_cases hz : z ∈ fkTransBox (n := n) δ
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
        exact h4 z
      · simp [Set.indicator_of_notMem hz]
  calc (eLpNorm (fun x => f x - fkProj f c δ N x) p volume) ^ p.toReal
      = ∫⁻ x, ‖f x - fkProj f c δ N x‖ₑ ^ p.toReal := h1
    _ = ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
          ENNReal.ofReal (|f x - fkProj f c δ N x| ^ p.toReal) := h2
    _ ≤ (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
        ∫⁻ z in fkTransBox δ, ∫⁻ x in fkBigBox c ((N : ℝ) * δ),
          ENNReal.ofReal (|f x - f (x + z)| ^ p.toReal) := h3
    _ ≤ (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
        ∫⁻ z in fkTransBox δ,
          (eLpNorm (fun x => f x - f (x + z)) p volume) ^ p.toReal :=
        mul_le_mul' le_rfl hmid
    _ ≤ (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ *
        (M * volume (fkTransBox (n := n) δ)) := mul_le_mul' le_rfl h5
    _ = ((∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ * volume (fkTransBox (n := n) δ)) * M := by
        rw [mul_comm M, mul_assoc]
    _ = ENNReal.ofReal (2 ^ n) * M := by rw [fk_inv_prod_mul_volume_transBox hδ]

/-! ## 两个网格投影之差 -/

/-- 同一格点内两个投影之差等于格点平均之差。 -/
lemma fkProj_sub_apply {f g : EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin n → ℝ} {δ : ℝ}
    (hδ : 0 < δ) {N : ℕ} {x : EuclideanSpace ℝ (Fin n)} {m : Fin n → Fin N}
    (hx : x ∈ fkCell c δ (fun i => (m i : ℕ))) :
    fkProj f c δ N x - fkProj g c δ N x
      = fkCellAvg f c δ (fun i => (m i : ℕ)) - fkCellAvg g c δ (fun i => (m i : ℕ)) := by
  rw [fkProj_of_mem hδ hx, fkProj_of_mem hδ hx]

/-- 两个投影之差在大方盒外为零。 -/
lemma fkProj_sub_eq_zero_of_notMem {f g : EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin n → ℝ}
    {δ : ℝ} (hδ : 0 < δ) {N : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ fkBigBox c ((N : ℝ) * δ)) :
    fkProj f c δ N x - fkProj g c δ N x = 0 := by
  rw [fkProj_eq_zero_of_notMem (n := n) hδ (f := f) hx,
    fkProj_eq_zero_of_notMem (n := n) hδ (f := g) hx, sub_self]

/-- 投影差的逐点界：被系数差的上确界乘大方盒的指示函数控制。 -/
lemma fk_abs_proj_sub_le {f g : EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin n → ℝ}
    {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 0 < N) {D : ℝ}
    (hDle : ∀ m : Fin n → Fin N,
      |fkCellAvg f c δ (fun i => (m i : ℕ)) - fkCellAvg g c δ (fun i => (m i : ℕ))| ≤ D)
    (x : EuclideanSpace ℝ (Fin n)) :
    |fkProj f c δ N x - fkProj g c δ N x|
      ≤ D * (fkBigBox c ((N : ℝ) * δ)).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ fkBigBox c ((N : ℝ) * δ)
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ((fkBigBox_subset_iUnion_cell (n := n) c hδ hN) hx)
    rw [fkProj_sub_apply (n := n) hδ hm, Set.indicator_of_mem hx, mul_one]
    exact hDle m
  · rw [fkProj_sub_eq_zero_of_notMem (n := n) hδ hx, Set.indicator_of_notMem hx, mul_zero,
      abs_zero]

set_option maxHeartbeats 4000000 in
/-- **投影差的 `L^p` 界**：`‖P_δ f - P_δ g‖_{L^p}^r ≤ ofReal (D^r · (Nδ)^n)`，
其中 `D` 是格点平均之差的上界。 -/
lemma fk_rpow_eLpNorm_proj_sub_proj_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN : 0 < N) {D : ℝ} (hD : 0 ≤ D)
    (hDle : ∀ m : Fin n → Fin N,
      |fkCellAvg f c δ (fun i => (m i : ℕ)) - fkCellAvg g c δ (fun i => (m i : ℕ))| ≤ D) :
    (eLpNorm (fun x => fkProj f c δ N x - fkProj g c δ N x) p volume) ^ p.toReal
      ≤ ENNReal.ofReal (D ^ p.toReal * ((N : ℝ) * δ) ^ n) := by
  have hr0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hS : MeasurableSet (fkBigBox c ((N : ℝ) * δ)) := fkBigBox_measurable c _
  have hhm : Measurable (fun x => fkProj f c δ N x - fkProj g c δ N x) :=
    (fkProj_measurable f c δ N).sub (fkProj_measurable g c δ N)
  have h1 : (eLpNorm (fun x => fkProj f c δ N x - fkProj g c δ N x) p volume) ^ p.toReal
      = ∫⁻ x, ‖fkProj f c δ N x - fkProj g c δ N x‖ₑ ^ p.toReal :=
    fk_rpow_eLpNorm_eq_lintegral hp0 hptop hhm.aestronglyMeasurable
  have h2 : ∫⁻ x, ‖fkProj f c δ N x - fkProj g c δ N x‖ₑ ^ p.toReal
      ≤ ENNReal.ofReal (D ^ p.toReal) * volume (fkBigBox c ((N : ℝ) * δ)) := by
    have hpt : ∀ x, ‖fkProj f c δ N x - fkProj g c δ N x‖ₑ ^ p.toReal
        ≤ ENNReal.ofReal (D ^ p.toReal)
            * (fkBigBox c ((N : ℝ) * δ)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      intro x
      by_cases hx : x ∈ fkBigBox c ((N : ℝ) * δ)
      · rw [Set.indicator_of_mem hx, mul_one]
        have hle := fk_abs_proj_sub_le (n := n) hδ hN hDle x
        rw [Set.indicator_of_mem hx, mul_one] at hle
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hle hr0)
      · have hz := fkProj_sub_eq_zero_of_notMem (n := n) (f := f) (g := g) (c := c) hδ hx
        rw [Set.indicator_of_notMem hx, mul_zero, hz]
        simp [Real.eNorm_eq_ofReal_abs, ENNReal.zero_rpow_of_pos hrpos]
    refine le_trans (lintegral_mono hpt) (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_const hS]
    simp
  rw [h1]
  refine le_trans h2 ?_
  rw [fkBigBox_volume, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]


/-- 由 `r` 次幂的界反推 `eLpNorm` 的界。 -/
lemma fk_eLpNorm_le_of_rpow_le {p : ℝ≥0∞} {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : (eLpNorm g p volume) ^ r ≤ ENNReal.ofReal A) :
    eLpNorm g p volume ≤ ENNReal.ofReal (A ^ (1 / r)) := by
  have hA1 : 0 ≤ A ^ (1 / r) := Real.rpow_nonneg hA _
  have hAr : (A ^ (1 / r)) ^ r = A := by
    rw [← Real.rpow_mul hA (1 / r) r, div_mul_cancel₀ 1 hr.ne', Real.rpow_one]
  rw [← hAr] at h
  rw [← ENNReal.ofReal_rpow_of_nonneg hA1 hr.le] at h
  exact (ENNReal.rpow_le_rpow_iff hr).mp h

/-- `2^n · ε^r ≤ (2^n · ε)^r`（`r ≥ 1`，`ε ≥ 0`）。 -/
lemma fk_two_pow_mul_rpow_le {r : ℝ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 ≤ ε) :
    (2 : ℝ) ^ n * ε ^ r ≤ ((2 : ℝ) ^ n * ε) ^ r := by
  rw [Real.mul_rpow (by positivity) hε]
  have hbase : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((n : ℝ) * r) := by
    have h1 : ((2 : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) * 1) := by
      rw [mul_one, Real.rpow_natCast]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith)
  calc (2 : ℝ) ^ n * ε ^ r ≤ (2 : ℝ) ^ ((n : ℝ) * r) * ε ^ r :=
        mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hε _)
    _ = ((2 : ℝ) ^ (n : ℝ)) ^ r * ε ^ r := by rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    _ = ((2 : ℝ) ^ n) ^ r * ε ^ r := by rw [Real.rpow_natCast]

/-- `(D^r · L^n)^{1/r} = D · L^{n/r}`。 -/
lemma fk_rpow_mul_rpow_inv {r : ℝ} (hr : 0 < r) {D : ℝ} (hD : 0 ≤ D) {L : ℝ} (hL : 0 ≤ L) :
    (D ^ r * L ^ n) ^ (1 / r) = D * L ^ ((n : ℝ) / r) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hD _) (by positivity)]
  congr 1
  · rw [← Real.rpow_mul hD r (1 / r), mul_one_div, div_self hr.ne', Real.rpow_one]
  · rw [← Real.rpow_natCast L n, ← Real.rpow_mul hL, mul_one_div]

/-- **格点平均的一致界**：`|⨍_{C_m} f| ≤ (|C|⁻¹ ‖f‖_{L^p}^r)^{1/r}`。 -/
lemma fk_abs_cellAvg_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f p volume)
    (hfm : AEStronglyMeasurable f volume) {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (m : Fin n → ℕ) {C : ℝ≥0∞} (hCtop : C ≠ ⊤) (hC : eLpNorm f p volume ≤ C) :
    |fkCellAvg f c δ m|
      ≤ ((∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ * C ^ p.toReal).toReal ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hKtop : (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ * C ^ p.toReal ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ?_)
      (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hrpos.le hCtop))
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      simp only [ne_eq, ENNReal.ofReal_eq_zero]
      linarith
  have h1 : ENNReal.ofReal (|fkCellAvg f c δ m| ^ p.toReal)
      ≤ (∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ * C ^ p.toReal :=
    le_trans (fk_cellAvg_rpow_le hp1 hptop hf hfm hδ m)
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hC hrpos.le))
  have h2 : |fkCellAvg f c δ m| ^ p.toReal
      ≤ ((∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ * C ^ p.toReal).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hKtop).mp h1
  calc |fkCellAvg f c δ m|
      = |fkCellAvg f c δ m| ^ (p.toReal * (1 / p.toReal)) := by
        rw [mul_one_div, div_self hrpos.ne', Real.rpow_one]
    _ = (|fkCellAvg f c δ m| ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_mul (abs_nonneg _) _ _
    _ ≤ ((∏ _i : Fin n, ENNReal.ofReal δ)⁻¹ * C ^ p.toReal).toReal ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h2 (by positivity)

set_option maxHeartbeats 4000000 in
/-- **投影误差的简单界**：`‖f - P_δ f‖_{L^p} ≤ ofReal (2^n · ε)`。 -/
lemma fk_eLpNorm_sub_proj_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfm : Measurable f) (hf : MemLp f p volume)
    {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 0 < N)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hES : E ⊆ fkBigBox c ((N : ℝ) * δ))
    (hsupp : ∀ x, x ∉ E → f x = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (htr : ∀ z ∈ fkTransBox δ,
      eLpNorm (fun x => f x - f (x + z)) p volume ≤ ENNReal.ofReal ε) :
    eLpNorm (fun x => f x - fkProj f c δ N x) p volume
      ≤ ENNReal.ofReal ((2 : ℝ) ^ n * ε) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hr0 : 0 ≤ p.toReal := hrpos.le
  have hr : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hptop hp1
    simpa using h
  have hmain : (eLpNorm (fun x => f x - fkProj f c δ N x) p volume) ^ p.toReal
      ≤ ENNReal.ofReal ((2 : ℝ) ^ n * ε ^ p.toReal) := by
    have h1 := fk_rpow_eLpNorm_sub_proj_le (M := ENNReal.ofReal (ε ^ p.toReal))
      hp1 hptop hfm hf hδ hN hES hsupp ?_
    · refine le_trans h1 ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
    · intro z hz
      calc (eLpNorm (fun x => f x - f (x + z)) p volume) ^ p.toReal
          ≤ (ENNReal.ofReal ε) ^ p.toReal := ENNReal.rpow_le_rpow (htr z hz) hr0
        _ = ENNReal.ofReal (ε ^ p.toReal) := ENNReal.ofReal_rpow_of_nonneg hε hr0
  have hstep := fk_eLpNorm_le_of_rpow_le (p := p) hrpos (by positivity) hmain
  refine le_trans hstep (ENNReal.ofReal_le_ofReal ?_)
  calc ((2 : ℝ) ^ n * ε ^ p.toReal) ^ (1 / p.toReal)
      ≤ (((2 : ℝ) ^ n * ε) ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (by positivity) (fk_two_pow_mul_rpow_le hr hε) (by positivity)
    _ = (2 : ℝ) ^ n * ε := by
        rw [← Real.rpow_mul (by positivity), mul_one_div, div_self hrpos.ne', Real.rpow_one]

set_option maxHeartbeats 4000000 in
/-- **投影差的简单界**：`‖P_δ f - P_δ g‖_{L^p} ≤ ofReal (D · (Nδ)^{n/r})`。 -/
lemma fk_eLpNorm_proj_sub_proj_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN : 0 < N) {D : ℝ} (hD : 0 ≤ D)
    (hDle : ∀ m : Fin n → Fin N,
      |fkCellAvg f c δ (fun i => (m i : ℕ)) - fkCellAvg g c δ (fun i => (m i : ℕ))| ≤ D) :
    eLpNorm (fun x => fkProj f c δ N x - fkProj g c δ N x) p volume
      ≤ ENNReal.ofReal (D * ((N : ℝ) * δ) ^ ((n : ℝ) / p.toReal)) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hL : 0 ≤ (N : ℝ) * δ := by
    have h1 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    positivity
  have hmain := fk_rpow_eLpNorm_proj_sub_proj_le hp1 hptop hδ hN hD hDle
  have hstep := fk_eLpNorm_le_of_rpow_le (p := p) hrpos (by positivity) hmain
  refine le_trans hstep (le_of_eq ?_)
  exact congrArg ENNReal.ofReal (fk_rpow_mul_rpow_inv (n := n) hrpos hD hL)

/-! ## Fréchet–Kolmogorov 判据的组装 -/

set_option maxHeartbeats 4000000 in
/-- **紧性抽取（判据的几何与系数子列部分）**。

在 `f k` 可测、`L^p` 一致有界、在 `E` 外为零的假设下，存在严格递增的子列 `sub`
与一套网格数据 `c`（左下角）、`δs j`（网格步长，趋于 `0`）、`Ns j`（每方向格点数），
使得 `E ⊆ fkBigBox c (Ns j * δs j)` 对每个尺度 `j` 成立，并且所有尺度的格点平均
`fkCellAvg (f (sub l)) c (δs j) m` 随 `l → ∞` 同时收敛（极限记为 `Φ`）。

这是判据证明中的「有限维紧性」一步：每个尺度的系数向量落在紧盒
`∏_m [-Mb j, Mb j]` 中，再用 `isCompact_univ_pi` 与 `IsCompact.tendsto_subseq`
一次性抽出对所有尺度同时收敛的子列。 -/
lemma fk_exists_subseq_tendsto_data {E : Set (EuclideanSpace ℝ (Fin n))}
    (hEb : Bornology.IsBounded E) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hm : ∀ k, Measurable (f k))
    (hbdd : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, eLpNorm (f k) p volume ≤ C) :
    ∃ (sub : ℕ → ℕ) (c : Fin n → ℝ) (δs : ℕ → ℝ) (Ns : ℕ → ℕ)
      (Φ : (j : ℕ) → (Fin n → Fin (Ns j)) → ℝ),
      StrictMono sub ∧ (∀ j, 0 < δs j) ∧ (∀ j, 0 < Ns j) ∧
      (∀ ε : ℝ, 0 < ε → ∃ j, δs j * Real.sqrt n < ε) ∧
      (∀ j, E ⊆ fkBigBox c ((Ns j : ℝ) * δs j)) ∧
      (∀ (j : ℕ) (m : Fin n → Fin (Ns j)),
        Filter.Tendsto (fun l => fkCellAvg (f (sub l)) c (δs j) (fun i => (m i : ℕ)))
          Filter.atTop (nhds (Φ j m))) := by
  classical
  obtain ⟨C, hCtop, hC⟩ := hbdd
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hmem : ∀ k, MemLp (f k) p volume := fun k =>
    lt_of_le_of_lt (hC k) (lt_top_iff_ne_top.mpr hCtop)
  -- ===== 大方盒 =====
  obtain ⟨R, hR⟩ := hEb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set R₀ : ℝ := max R 0 + 1 with hR₀def
  have hR₀pos : 0 < R₀ := by rw [hR₀def]; positivity
  have hRle : R ≤ R₀ - 1 := by rw [hR₀def]; linarith [le_max_left R 0]
  set c : Fin n → ℝ := fun _ => -R₀ with hcdef
  -- ===== 尺度序列 =====
  set δs : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) with hδsdef
  have hδspos : ∀ j, 0 < δs j := fun j => by rw [hδsdef]; positivity
  set Ns : ℕ → ℕ := fun j => Nat.ceil (2 * R₀ / δs j) with hNsdef
  have hNspos : ∀ j, 0 < Ns j := fun j => by
    rw [hNsdef, Nat.ceil_pos]
    exact div_pos (by linarith) (hδspos j)
  have hNsge : ∀ j, 2 * R₀ ≤ (Ns j : ℝ) * δs j := fun j => by
    have h1 : 2 * R₀ / δs j ≤ (Ns j : ℝ) := by rw [hNsdef]; exact Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (hδspos j))
    rwa [div_mul_cancel₀ _ (ne_of_gt (hδspos j))] at h2
  have hδssmall : ∀ ε : ℝ, 0 < ε → ∃ j, δs j * Real.sqrt n < ε := by
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (Real.sqrt n / ε)
    refine ⟨j, ?_⟩
    have hj' : Real.sqrt n / ε < (j : ℝ) + 1 := by linarith
    have h2 : Real.sqrt n < ((j : ℝ) + 1) * ε := by
      calc Real.sqrt n = Real.sqrt n / ε * ε := by field_simp
        _ < ((j : ℝ) + 1) * ε := mul_lt_mul_of_pos_right hj' hε
    have hδj : δs j = 1 / ((j : ℝ) + 1) := by rw [hδsdef]
    have hkey : δs j * Real.sqrt n = Real.sqrt n / ((j : ℝ) + 1) := by
      rw [hδj]; ring
    rw [hkey, div_lt_iff₀ (by positivity)]
    linarith
  -- ===== `E` 落在每个尺度的大方盒里 =====
  have hbox : ∀ j, E ⊆ fkBigBox c ((Ns j : ℝ) * δs j) := by
    intro j x hx
    rw [fkBigBox_mem_iff]
    intro i
    rw [Set.mem_Ico, hcdef]
    simp only
    have hnorm : ‖x‖ ≤ R := by
      have h1 := hR hx
      rwa [Metric.mem_closedBall, dist_zero_right] at h1
    have hcoord : |x i| ≤ R := by
      have h2 : |x i| ≤ ‖x‖ := by simpa using fk_abs_coord_sub_le_norm x 0 i
      linarith
    have hcoord' : |x i| ≤ R₀ - 1 := le_trans hcoord hRle
    constructor
    · linarith [neg_le_of_abs_le hcoord', hR₀pos]
    · have h3 : R₀ ≤ -R₀ + (Ns j : ℝ) * δs j := by linarith [hNsge j]
      linarith [le_of_abs_le hcoord']
  -- ===== 系数的一致界 =====
  set Mb : ℕ → ℝ := fun j =>
    ((∏ _i : Fin n, ENNReal.ofReal (δs j))⁻¹ * C ^ p.toReal).toReal ^ (1 / p.toReal) with hMbdef
  have hMble : ∀ (k j : ℕ) (m : Fin n → Fin (Ns j)),
      |fkCellAvg (f k) c (δs j) (fun i => (m i : ℕ))| ≤ Mb j := fun k j m =>
    fk_abs_cellAvg_le hp1 hptop (hmem k) (hm k).aestronglyMeasurable (hδspos j) _ hCtop (hC k)
  -- ===== 乘积空间紧性抽子列 =====
  set coef : ℕ → (j : ℕ) → (Fin n → Fin (Ns j)) → ℝ :=
    fun k j m => fkCellAvg (f k) c (δs j) (fun i => (m i : ℕ)) with hcoefdef
  have hcoefMem : ∀ k, coef k ∈ Set.univ.pi (fun j =>
      Set.univ.pi (fun _ : Fin n → Fin (Ns j) => Set.Icc (-(Mb j)) (Mb j))) := by
    intro k
    simp only [Set.mem_univ_pi, Set.mem_Icc]
    exact fun j m => ⟨neg_le_of_abs_le (hMble k j m), le_of_abs_le (hMble k j m)⟩
  have hKc : IsCompact (Set.univ.pi (fun j =>
      Set.univ.pi (fun _ : Fin n → Fin (Ns j) => Set.Icc (-(Mb j)) (Mb j)))) :=
    isCompact_univ_pi fun j => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨Φ, -, sub, hsub, hconv⟩ := hKc.tendsto_subseq hcoefMem
  refine ⟨sub, c, δs, Ns, Φ, hsub, hδspos, hNspos, hδssmall, hbox, ?_⟩
  intro j m
  have h2 : Filter.Tendsto (fun l => coef (sub l) j) Filter.atTop (nhds (Φ j)) :=
    ((continuous_apply j).tendsto Φ).comp hconv
  exact ((continuous_apply m).tendsto (Φ j)).comp h2

set_option maxHeartbeats 4000000 in
/-- **Cauchy 估计**：在网格数据与系数收敛的基础上，加上平移的 `L^p` 一致连续性，
子列 `f ∘ sub` 在 `L^p` 意义下是 Cauchy 的：
`eLpNorm (f (sub i) - f (sub i')) p → 0`（沿 `atTop × atTop`）。

证明是标准的 `ε` 论证：取足够细的尺度 `j`（`δs j √n < δ₁`），
把差分成「逼近误差 + 两个投影之差 + 逼近误差」，两项逼近误差各被
`2^n ε` 控制，投影之差被 `D₀ (Ns j δs j)^{n/p}` 控制，
而系数列收敛保证 `D₀` 可以是任意小。 -/
lemma fk_exists_subseq_tendsto_cauchy {E : Set (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsupp : ∀ k, ∀ x, x ∉ E → f k x = 0)
    (hm : ∀ k, Measurable (f k))
    (hmem : ∀ k, MemLp (f k) p volume)
    (htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k (z : EuclideanSpace ℝ (Fin n)),
      ‖z‖ < δ → eLpNorm (fun x => f k (x + z) - f k x) p volume ≤ ε)
    {sub : ℕ → ℕ} {c : Fin n → ℝ} {δs : ℕ → ℝ} {Ns : ℕ → ℕ}
    {Φ : (j : ℕ) → (Fin n → Fin (Ns j)) → ℝ}
    (hδpos : ∀ j, 0 < δs j) (hNpos : ∀ j, 0 < Ns j)
    (hδsmall : ∀ ε : ℝ, 0 < ε → ∃ j, δs j * Real.sqrt n < ε)
    (hbox : ∀ j, E ⊆ fkBigBox c ((Ns j : ℝ) * δs j))
    (hconv : ∀ (j : ℕ) (m : Fin n → Fin (Ns j)),
      Filter.Tendsto (fun l => fkCellAvg (f (sub l)) c (δs j) (fun i => (m i : ℕ)))
        Filter.atTop (nhds (Φ j m))) :
    Filter.Tendsto (fun jj : ℕ × ℕ =>
      eLpNorm (fun x => f (sub jj.1) x - f (sub jj.2) x) p volume) Filter.atTop (nhds 0) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hrpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  -- 平移模的 `ofReal` 形式，对子列一致
  have htrR : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ l (z : EuclideanSpace ℝ (Fin n)),
      ‖z‖ < δ → eLpNorm (fun x => f (sub l) x - f (sub l) (x + z)) p volume
        ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := htrans (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    refine ⟨δ, hδ, fun l z hz => ?_⟩
    have h1 := h (sub l) z hz
    have heq : (fun x => f (sub l) x - f (sub l) (x + z))
        = -(fun x => f (sub l) (x + z) - f (sub l) x) := by
      funext x
      simp only [Pi.neg_apply]
      ring
    rw [heq, eLpNorm_neg]
    exact h1
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  by_cases hatop : a = ⊤
  · exact Eventually.of_forall fun jj => by simp [hatop]
  have hApos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' hatop
  set A : ℝ := a.toReal with hAdef
  -- 常数
  set ε : ℝ := A / (16 * (2 : ℝ) ^ n) with hεdef
  have h2npos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hεpos : 0 < ε := by
    rw [hεdef]
    exact div_pos hApos (mul_pos (by norm_num) h2npos)
  have hε0 : 0 ≤ ε := hεpos.le
  have h2nε : (2 : ℝ) ^ n * ε ≤ A / 8 := by
    have hkey : (2 : ℝ) ^ n * ε = A / 16 := by
      rw [hεdef]
      field_simp
    rw [hkey]
    linarith
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := htrR ε hεpos
  obtain ⟨j, hj⟩ := hδsmall δ₁ hδ₁
  -- 尺度常数
  set L : ℝ := (Ns j : ℝ) * δs j with hLdef
  have hLpos : 0 < L := by
    rw [hLdef]
    exact mul_pos (by exact_mod_cast hNpos j) (hδpos j)
  set E₀ : ℝ := L ^ ((n : ℝ) / p.toReal) with hE₀def
  have hE₀0 : 0 ≤ E₀ := Real.rpow_nonneg hLpos.le _
  set D₀ : ℝ := A / (16 * (E₀ + 1)) with hD₀def
  have hE₀1 : (0 : ℝ) < E₀ + 1 := by linarith
  have hD₀pos : 0 < D₀ := by
    rw [hD₀def]
    exact div_pos hApos (mul_pos (by norm_num) (by linarith))
  have hD₀0 : 0 ≤ D₀ := hD₀pos.le
  have hD₀E : D₀ * E₀ ≤ A / 8 := by
    have hkey : D₀ * E₀ = A / 16 * (E₀ / (E₀ + 1)) := by
      rw [hD₀def]
      field_simp
    have hratio : E₀ / (E₀ + 1) ≤ 1 := by rw [div_le_one hE₀1]; linarith
    rw [hkey]
    calc A / 16 * (E₀ / (E₀ + 1)) ≤ A / 16 * 1 :=
          mul_le_mul_of_nonneg_left hratio (by linarith)
      _ = A / 16 := mul_one _
      _ ≤ A / 8 := by linarith
  -- 两个逼近误差
  have hPi : ∀ i : ℕ,
      eLpNorm (fun x => f (sub i) x - fkProj (f (sub i)) c (δs j) (Ns j) x) p volume
        ≤ ENNReal.ofReal ((2 : ℝ) ^ n * ε) := by
    intro i
    refine fk_eLpNorm_sub_proj_le (p := p) hp1 hptop (hm (sub i)) (hmem (sub i))
      (hδpos j) (hNpos j) (hbox j) (hsupp (sub i)) hε0 ?_
    intro z hz
    have h1 : ‖z‖ ≤ δs j * Real.sqrt n := by
      have h2 := fkTransBox_subset_closedBall (n := n) (le_of_lt (hδpos j)) hz
      rwa [Metric.mem_closedBall, dist_zero_right] at h2
    exact hδ₁' i z (lt_of_le_of_lt h1 hj)
  have hPi' : ∀ i : ℕ,
      eLpNorm (fun x => fkProj (f (sub i)) c (δs j) (Ns j) x - f (sub i) x) p volume
        ≤ ENNReal.ofReal ((2 : ℝ) ^ n * ε) := by
    intro i
    have heq : (fun x => fkProj (f (sub i)) c (δs j) (Ns j) x - f (sub i) x)
        = -(fun x => f (sub i) x - fkProj (f (sub i)) c (δs j) (Ns j) x) := by
      funext x
      simp only [Pi.neg_apply]
      ring
    rw [heq, eLpNorm_neg]
    exact hPi i
  -- 系数最终接近 `Φ`
  have hev : ∀ᶠ l : ℕ in Filter.atTop, ∀ m : Fin n → Fin (Ns j),
      |fkCellAvg (f (sub l)) c (δs j) (fun i => (m i : ℕ)) - Φ j m| ≤ D₀ / 2 := by
    have h : ∀ m : Fin n → Fin (Ns j), ∀ᶠ l : ℕ in Filter.atTop,
        |fkCellAvg (f (sub l)) c (δs j) (fun i => (m i : ℕ)) - Φ j m| ≤ D₀ / 2 := by
      intro m
      have h1 := (Metric.tendsto_nhds.mp (hconv j m)) (D₀ / 2) (by linarith)
      filter_upwards [h1] with l hl
      rw [Real.dist_eq] at hl
      exact le_of_lt hl
    have hh := (eventually_all_finset (Finset.univ : Finset (Fin n → Fin (Ns j)))).mpr
      (fun m _ => h m)
    simpa using hh
  obtain ⟨Nev, hNev⟩ := Filter.eventually_atTop.mp hev
  rw [Filter.eventually_atTop_prod_self]
  refine ⟨Nev, fun i i' hi hi' => ?_⟩
  -- 格点平均之差的界
  have hco : ∀ m : Fin n → Fin (Ns j),
      |fkCellAvg (f (sub i)) c (δs j) (fun t => (m t : ℕ))
        - fkCellAvg (f (sub i')) c (δs j) (fun t => (m t : ℕ))| ≤ D₀ := by
    intro m
    have h1 := hNev i hi m
    have h2 := hNev i' hi' m
    have h4 : |(fkCellAvg (f (sub i)) c (δs j) (fun t => (m t : ℕ)) - Φ j m)
          + -(fkCellAvg (f (sub i')) c (δs j) (fun t => (m t : ℕ)) - Φ j m)|
        ≤ D₀ / 2 + D₀ / 2 := by
      have h5 : |(fkCellAvg (f (sub i)) c (δs j) (fun t => (m t : ℕ)) - Φ j m)
            + -(fkCellAvg (f (sub i')) c (δs j) (fun t => (m t : ℕ)) - Φ j m)|
          ≤ |fkCellAvg (f (sub i)) c (δs j) (fun t => (m t : ℕ)) - Φ j m|
            + |fkCellAvg (f (sub i')) c (δs j) (fun t => (m t : ℕ)) - Φ j m| := by
        simpa only [abs_neg] using abs_add_le
          (fkCellAvg (f (sub i)) c (δs j) (fun t => (m t : ℕ)) - Φ j m)
          (-(fkCellAvg (f (sub i')) c (δs j) (fun t => (m t : ℕ)) - Φ j m))
      linarith
    have h6 : |fkCellAvg (f (sub i)) c (δs j) (fun t => (m t : ℕ))
          - fkCellAvg (f (sub i')) c (δs j) (fun t => (m t : ℕ))|
        = |(fkCellAvg (f (sub i)) c (δs j) (fun t => (m t : ℕ)) - Φ j m)
            + -(fkCellAvg (f (sub i')) c (δs j) (fun t => (m t : ℕ)) - Φ j m)| := by
      congr 1
      ring
    rw [h6]
    linarith
  have hPj : eLpNorm (fun x => fkProj (f (sub i)) c (δs j) (Ns j) x
      - fkProj (f (sub i')) c (δs j) (Ns j) x) p volume
      ≤ ENNReal.ofReal (D₀ * E₀) :=
    fk_eLpNorm_proj_sub_proj_le (p := p) hp1 hptop (hδpos j) (hNpos j) hD₀0 hco
  -- 三项分解
  have hsplit : (fun x => f (sub i) x - f (sub i') x)
      = (fun x => f (sub i) x - fkProj (f (sub i)) c (δs j) (Ns j) x)
        + ((fun x => fkProj (f (sub i)) c (δs j) (Ns j) x
              - fkProj (f (sub i')) c (δs j) (Ns j) x)
           + (fun x => fkProj (f (sub i')) c (δs j) (Ns j) x - f (sub i') x)) := by
    funext x
    simp only [Pi.add_apply]
    ring
  have hAdd1 : eLpNorm ((fun x => f (sub i) x - fkProj (f (sub i)) c (δs j) (Ns j) x)
        + ((fun x => fkProj (f (sub i)) c (δs j) (Ns j) x
              - fkProj (f (sub i')) c (δs j) (Ns j) x)
           + (fun x => fkProj (f (sub i')) c (δs j) (Ns j) x - f (sub i') x))) p volume
      ≤ ENNReal.ofReal ((2 : ℝ) ^ n * ε)
        + (ENNReal.ofReal (D₀ * E₀) + ENNReal.ofReal ((2 : ℝ) ^ n * ε)) := by
    refine le_trans (eLpNorm_add_le hp1) (add_le_add (hPi i) ?_)
    exact le_trans (eLpNorm_add_le hp1) (add_le_add hPj (hPi' i'))
  calc eLpNorm (fun x => f (sub i) x - f (sub i') x) p volume
      = eLpNorm ((fun x => f (sub i) x - fkProj (f (sub i)) c (δs j) (Ns j) x)
          + ((fun x => fkProj (f (sub i)) c (δs j) (Ns j) x
                - fkProj (f (sub i')) c (δs j) (Ns j) x)
             + (fun x => fkProj (f (sub i')) c (δs j) (Ns j) x - f (sub i') x))) p volume := by
        rw [hsplit]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * ε)
          + (ENNReal.ofReal (D₀ * E₀) + ENNReal.ofReal ((2 : ℝ) ^ n * ε)) := hAdd1
    _ ≤ a := by
        have hna : (0 : ℝ) ≤ 2 ^ n * ε := mul_nonneg h2npos.le hε0
        have hnb : (0 : ℝ) ≤ D₀ * E₀ := mul_nonneg hD₀0 hE₀0
        have h1 : ENNReal.ofReal (D₀ * E₀) + ENNReal.ofReal (2 ^ n * ε)
            = ENNReal.ofReal (D₀ * E₀ + 2 ^ n * ε) := (ENNReal.ofReal_add hnb hna).symm
        rw [h1]
        have h2 : ENNReal.ofReal (2 ^ n * ε) + ENNReal.ofReal (D₀ * E₀ + 2 ^ n * ε)
            = ENNReal.ofReal (2 ^ n * ε + (D₀ * E₀ + 2 ^ n * ε)) :=
          (ENNReal.ofReal_add hna (add_nonneg hnb hna)).symm
        rw [h2, ← ENNReal.ofReal_toReal hatop]
        exact ENNReal.ofReal_le_ofReal (by linarith)

set_option maxHeartbeats 4000000 in
/-- **判据本体（`f k` 可测的情形）**：把紧性抽取、Cauchy 估计与 `L^p` 完备性三段组装起来。 -/
theorem fk_exists_subseq_tendsto_meas {E : Set (EuclideanSpace ℝ (Fin n))}
    (hEb : Bornology.IsBounded E) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hptop : p ≠ ⊤) {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsupp : ∀ k, ∀ x, x ∉ E → f k x = 0)
    (hm : ∀ k, Measurable (f k))
    (hbdd : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, eLpNorm (f k) p volume ≤ C)
    (htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k (z : EuclideanSpace ℝ (Fin n)),
      ‖z‖ < δ → eLpNorm (fun x => f k (x + z) - f k x) p volume ≤ ε) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (sub : ℕ → ℕ), StrictMono sub ∧
      MemLp v p volume ∧
      Filter.Tendsto (fun j => eLpNorm (fun x => f (sub j) x - v x) p volume)
        Filter.atTop (nhds 0) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hmem : ∀ k, MemLp (f k) p volume := by
    obtain ⟨C, hCtop, hC⟩ := hbdd
    exact fun k => lt_of_le_of_lt (hC k) (lt_top_iff_ne_top.mpr hCtop)
  obtain ⟨sub, c, δs, Ns, Φ, hsub, hδpos, hNpos, hδsmall, hbox, hconv⟩ :=
    fk_exists_subseq_tendsto_data (n := n) hEb hp1 hptop hm hbdd
  have hcauchy := fk_exists_subseq_tendsto_cauchy (n := n) hp1 hptop hsupp hm hmem htrans
    hδpos hNpos hδsmall hbox hconv
  have hFact : Fact (1 ≤ p) := ⟨hp1⟩
  set M : Measure (EuclideanSpace ℝ (Fin n)) := volume with hMdef
  set Fp : ℕ → Lp ℝ p M := fun l => (hmem (sub l)).toLp (f (sub l)) with hFp
  have hcauchyM : Filter.Tendsto (fun jj : ℕ × ℕ =>
      eLpNorm (⇑(Fp jj.1) - ⇑(Fp jj.2)) p M) Filter.atTop (nhds 0) := by
    have heq : (fun jj : ℕ × ℕ => eLpNorm (⇑(Fp jj.1) - ⇑(Fp jj.2)) p M)
        = fun jj : ℕ × ℕ => eLpNorm (fun x => f (sub jj.1) x - f (sub jj.2) x) p volume := by
      funext jj
      exact eLpNorm_congr_ae ((hmem (sub jj.1)).coeFn_toLp.sub (hmem (sub jj.2)).coeFn_toLp)
    exact heq ▸ hcauchy
  have hFpcauchy : CauchySeq Fp := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    exact hcauchyM
  obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete hFpcauchy
  refine ⟨(⇑V : EuclideanSpace ℝ (Fin n) → ℝ), sub, hsub, Lp.memLp V, ?_⟩
  have hV' : Filter.Tendsto Fp Filter.atTop (nhds ((Lp.memLp V).toLp (⇑V))) := by
    rw [Lp.toLp_coeFn V (Lp.memLp V)]
    exact hV
  have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm Fp (⇑V) (Lp.memLp V)).mp hV'
  refine hlim.congr' ?_
  filter_upwards with l
  exact eLpNorm_congr_ae ((hmem (sub l)).coeFn_toLp.sub EventuallyEq.rfl)

set_option maxHeartbeats 4000000 in
/-- **Fréchet–Kolmogorov 紧性判据**（Lean 侧自备工具）。

笔记里**没有** `theorem:fk紧性判据` 这一环境：`section-07.tex` 中 Rellich 定理的
证明走的是「磨光 + Arzelà–Ascoli」路线（第 226--263 行），没有单独陈述
Fréchet–Kolmogorov 判据。本定理是本库为 `fk_rellich_compact` 自备的紧性工具，
不对应笔记的任何环境或 label。

设 `E ⊆ ℝⁿ` 可测、有界，`1 ≤ p < ∞`，`f : ℕ → (ℝⁿ → ℝ)` 且

1. 每个 `f k` 在 `E` 外为零；
2. 一致 `L^p` 有界（`eLpNorm (f k) p volume ≤ C`，`C ≠ ⊤`）；
3. 平移在 `L^p` 中关于 `k` **一致连续**：
   `∀ ε > 0, ∃ δ > 0, ∀ k z, ‖z‖ < δ → ‖f_k(· + z) - f_k‖_{L^p} ≤ ε`。

则存在严格递增的 `sub` 与 `v ∈ L^p`，使 `f_{sub j} → v` 于 `L^p`。

证明：先把每个 `f k` 换成既可测、又在 `E` 外逐点为零的代表元
`E.indicator ((hmeas k).mk (f k))`（三条假设经 `eLpNorm_congr_ae` 搬运），
再对可测情形引用 `fk_exists_subseq_tendsto_meas`。 -/
theorem fk_exists_subseq_tendsto {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E)
    (hEb : Bornology.IsBounded E) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsupp : ∀ k, ∀ x, x ∉ E → f k x = 0)
    (hmeas : ∀ k, AEStronglyMeasurable (f k) volume)
    (hbdd : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, eLpNorm (f k) p volume ≤ C)
    (htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k (z : EuclideanSpace ℝ (Fin n)),
      ‖z‖ < δ → eLpNorm (fun x => f k (x + z) - f k x) p volume ≤ ε) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (sub : ℕ → ℕ), StrictMono sub ∧
      MemLp v p volume ∧
      Filter.Tendsto (fun j => eLpNorm (fun x => f (sub j) x - v x) p volume)
        Filter.atTop (nhds 0) := by
  classical
  -- ===== 第 0 步：换成既可测、又在 `E` 外为零的代表元 =====
  set F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k => E.indicator ((hmeas k).mk (f k)) with hFdef
  have hFm : ∀ k, Measurable (F k) := fun k =>
    (hmeas k).stronglyMeasurable_mk.measurable.indicator hE
  have hFae : ∀ k, F k =ᵐ[volume] f k := by
    intro k
    have h1 : (hmeas k).mk (f k) =ᵐ[volume] f k := (hmeas k).ae_eq_mk.symm
    have h3 : E.indicator (f k) = f k := by
      funext x
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        exact (hsupp k x hx).symm
    have h2 : E.indicator ((hmeas k).mk (f k)) =ᵐ[volume] E.indicator (f k) := by
      filter_upwards [h1] with x hx
      by_cases hxE : x ∈ E <;> simp [Set.indicator, hxE, hx]
    exact h2.trans (Filter.EventuallyEq.of_eq h3)
  have hFsupp : ∀ k, ∀ x, x ∉ E → F k x = 0 := by
    intro k x hx
    show E.indicator ((hmeas k).mk (f k)) x = 0
    rw [Set.indicator_of_notMem hx]
  have hFbdd : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k, eLpNorm (F k) p volume ≤ C := by
    obtain ⟨C, hCtop, hC⟩ := hbdd
    refine ⟨C, hCtop, fun k => ?_⟩
    rw [eLpNorm_congr_ae (hFae k)]
    exact hC k
  have hFtrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ k (z : EuclideanSpace ℝ (Fin n)),
        ‖z‖ < δ → eLpNorm (fun x => F k (x + z) - F k x) p volume ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := htrans ε hε
    refine ⟨δ, hδ, fun k z hz => ?_⟩
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => x + z) volume volume :=
      measurePreserving_add_right volume z
    have hshift : (fun x => F k (x + z)) =ᵐ[volume] fun x => f k (x + z) :=
      hmp.quasiMeasurePreserving.ae_eq_comp (hFae k)
    have hshift2 : (fun x => F k (x + z) - F k x) =ᵐ[volume]
        fun x => f k (x + z) - f k x := by
      filter_upwards [hshift, hFae k] with x hx1 hx2
      rw [hx1, hx2]
    rw [eLpNorm_congr_ae hshift2]
    exact h k z hz
  -- ===== 归结为可测情形 =====
  obtain ⟨v, sub, hsub, hv, hlim⟩ :=
    fk_exists_subseq_tendsto_meas (n := n) hEb hp1 hptop hFsupp hFm hFbdd hFtrans
  refine ⟨v, sub, hsub, hv, ?_⟩
  refine hlim.congr' ?_
  filter_upwards with l
  exact eLpNorm_congr_ae ((hFae (sub l)).sub EventuallyEq.rfl)

/-! ## 定量平移估计与 `L^q` 插值（Rellich--Kondrachov 的收尾砖块）

本小节给出把 `W^{1,p}` 中有界列的 `L^p` 紧性提升为 `L^q`（`q < p*`）紧性所需的
两条定量工具：

1. `fk_eLpNorm_interp_le`：实插值不等式
   `‖g‖_{L^q} ≤ ‖g‖_{L^p}^{1-θ}·‖g‖_{L^r}^{θ}`（Hölder，无需 Riesz--Thorin）；
2. `fk_translate_le`：`W^{1,p}(ℝⁿ)` 函数的定量平移估计
   `‖f(·+z) - f‖_{L^p} ≤ ‖z‖·Σ_i ‖D_i f‖_{L^p}`，
   其光滑情形经微积分基本定理（`fk_fderiv_intervalIntegral`）、Jensen + Tonelli
   （`fk_smooth_jensen`、`fk_smooth_step_lintegral`）得到，一般情形由磨光逼近
   （`approx_iterDeriv_mollify_single`、`lpTools_eLpNorm_mollify_le`、
   `mollify_tendsto_Lp'`）取极限得到。

这两条正是 Fréchet--Kolmogorov 判据 `fk_exists_subseq_tendsto` 的
`htrans` 假设所要求的定量平移模。 -/

lemma fk_eLpNorm_interp_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q r θ a b : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hr : 1 < r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : 1 / q = (1 - θ) / p + θ / r)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    {g : α → ℝ} (hg : AEStronglyMeasurable g μ)
    (hA : eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal a)
    (hB : eLpNorm g (ENNReal.ofReal r) μ ≤ ENNReal.ofReal b) :
    eLpNorm g (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (a ^ (1 - θ) * b ^ θ) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  -- 关键恒等式 `q(1-θ)/p + qθ/r = 1`
  have hkey : q * (1 - θ) / p + q * θ / r = 1 := by
    have h3 : q * ((1 - θ) / p + θ / r) = 1 := by
      rw [← hθ, one_div, mul_inv_cancel₀ hq0.ne']
    rw [mul_add] at h3
    calc q * (1 - θ) / p + q * θ / r = q * ((1 - θ) / p) + q * (θ / r) := by ring
      _ = 1 := h3
  -- 各指数非负
  have hs0 : 0 ≤ q * (1 - θ) / p := by positivity
  have ht0 : 0 ≤ q * θ / r := by positivity
  -- 逐点恒等式
  have hpoint : ∀ x : α,
      (‖g x‖ₑ ^ p) ^ (q * (1 - θ) / p) * (‖g x‖ₑ ^ r) ^ (q * θ / r) = ‖g x‖ₑ ^ q := by
    intro x
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add_of_nonneg (p * (q * (1 - θ) / p)) (r * (q * θ / r)) _ _]
    · congr 1
      field_simp
      ring
    · positivity
    · positivity
  -- Hölder
  have hholder := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (f := fun x => ‖g x‖ₑ ^ p) (g := fun x => ‖g x‖ₑ ^ r)
    (hg.eNorm.pow_const p) (hg.eNorm.pow_const r) hs0 ht0 hkey
  -- 两个因子
  have hLp : ∫⁻ x, ‖g x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (a ^ p) := by
    have hm : AEStronglyMeasurable (fun x => ‖g x‖ₑ ^ p) μ :=
      (hg.eNorm.pow_const p).aestronglyMeasurable
    have h1 : eLpNorm (fun x => ‖g x‖ₑ ^ p) 1 μ = eLpNorm g (ENNReal.ofReal p) μ ^ p := by
      simpa using eLpNorm_eNorm_rpow (p := 1) (μ := μ) g hg hp0
    have h2 : ∫⁻ x, ‖g x‖ₑ ^ p ∂μ = eLpNorm (fun x => ‖g x‖ₑ ^ p) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hm]
      simp
    rw [h2, h1]
    refine le_trans (ENNReal.rpow_le_rpow hA hp0.le) ?_
    rw [ENNReal.ofReal_rpow_of_nonneg ha hp0.le]
  have hLr : ∫⁻ x, ‖g x‖ₑ ^ r ∂μ ≤ ENNReal.ofReal (b ^ r) := by
    have hm : AEStronglyMeasurable (fun x => ‖g x‖ₑ ^ r) μ :=
      (hg.eNorm.pow_const r).aestronglyMeasurable
    have h1 : eLpNorm (fun x => ‖g x‖ₑ ^ r) 1 μ = eLpNorm g (ENNReal.ofReal r) μ ^ r := by
      simpa using eLpNorm_eNorm_rpow (p := 1) (μ := μ) g hg hr0
    have h2 : ∫⁻ x, ‖g x‖ₑ ^ r ∂μ = eLpNorm (fun x => ‖g x‖ₑ ^ r) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hm]
      simp
    rw [h2, h1]
    refine le_trans (ENNReal.rpow_le_rpow hB hr0.le) ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hb hr0.le]
  -- 两个因子的界
  have hBp : (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ^ (q * (1 - θ) / p)
      ≤ ENNReal.ofReal (a ^ (q * (1 - θ))) := by
    refine le_trans (ENNReal.rpow_le_rpow hLp hs0) ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0]
    refine le_of_eq ?_
    congr 1
    rw [← Real.rpow_mul ha]
    field_simp
  have hBr : (∫⁻ x, ‖g x‖ₑ ^ r ∂μ) ^ (q * θ / r)
      ≤ ENNReal.ofReal (b ^ (q * θ)) := by
    refine le_trans (ENNReal.rpow_le_rpow hLr ht0) ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ht0]
    refine le_of_eq ?_
    congr 1
    rw [← Real.rpow_mul hb]
    field_simp
  -- 主链
  have hmain : (eLpNorm g (ENNReal.ofReal q) μ) ^ q
      ≤ ENNReal.ofReal (a ^ (q * (1 - θ)) * b ^ (q * θ)) := by
    have hmq : AEStronglyMeasurable (fun x => ‖g x‖ₑ ^ q) μ :=
      (hg.eNorm.pow_const q).aestronglyMeasurable
    have h1 : (eLpNorm g (ENNReal.ofReal q) μ) ^ q = ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by
      have h := eLpNorm_eNorm_rpow (p := 1) (μ := μ) g hg hq0
      rw [eLpNorm_one_eq_lintegral_eNorm hmq] at h
      simp only [one_mul] at h
      exact h.symm
    rw [h1]
    refine le_trans ?_ (le_trans hholder ?_)
    · refine le_of_eq ?_
      apply lintegral_congr
      intro x
      exact (hpoint x).symm
    · calc (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ^ (q * (1 - θ) / p)
            * (∫⁻ x, ‖g x‖ₑ ^ r ∂μ) ^ (q * θ / r)
          ≤ ENNReal.ofReal (a ^ (q * (1 - θ))) * ENNReal.ofReal (b ^ (q * θ)) :=
            mul_le_mul' hBp hBr
        _ = ENNReal.ofReal (a ^ (q * (1 - θ)) * b ^ (q * θ)) := by
            rw [ENNReal.ofReal_mul (by positivity)]
  calc eLpNorm g (ENNReal.ofReal q) μ
      = ((eLpNorm g (ENNReal.ofReal q) μ) ^ q) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul, mul_one_div, div_self hq0.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal (a ^ (q * (1 - θ)) * b ^ (q * θ))) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hmain (by positivity)
    _ = ENNReal.ofReal (a ^ (1 - θ) * b ^ θ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        congr 1
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul ha, ← Real.rpow_mul hb]
        congr 1
        · field_simp
        · field_simp

lemma fk_fderiv_intervalIntegral {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) (x z : EuclideanSpace ℝ (Fin n)) :
    v (x + z) - v x = ∫ t in (0:ℝ)..1, (fderiv ℝ v (x + t • z)) z := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => v (x + s • z))
      ((fderiv ℝ v (x + t • z)) z) t := by
    intro t
    have hcurve : HasDerivAt (fun s : ℝ => x + s • z) z t := by
      simpa using ((hasDerivAt_id (x := t)).smul_const z).const_add x
    exact (hv.differentiable (by simp)).differentiableAt.hasFDerivAt |>.comp_hasDerivAt t hcurve
  have hcont : Continuous fun t : ℝ => (fderiv ℝ v (x + t • z)) z := by
    have h1 : Continuous fun t : ℝ => x + t • z := by fun_prop
    have h2 : Continuous fun y : EuclideanSpace ℝ (Fin n) => fderiv ℝ v y :=
      hv.continuous_fderiv (by simp)
    exact h2.comp h1 |>.clm_apply continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => v (x + s • z)) (f' := fun t => (fderiv ℝ v (x + t • z)) z)
    (fun t _ => hderiv t) (hcont.intervalIntegrable 0 1)
  simpa using hFTC.symm

/-- 平移不变性 + 算子范数：`∫⁻ ‖(Df(x+tz))z‖^p ≤ ‖z‖^p ∫⁻ ‖Df‖^p`。 -/
lemma fk_smooth_step_lintegral {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) {p : ℝ} (hp1 : 1 ≤ p)
    (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ∫⁻ x, ‖(fderiv ℝ v (x + t • z)) z‖ₑ ^ p
      ≤ ENNReal.ofReal (‖z‖ ^ p) * ∫⁻ x, ‖fderiv ℝ v x‖ₑ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(fderiv ℝ v (x + t • z)) z‖ₑ ^ p
        ≤ ENNReal.ofReal (‖z‖ ^ p) * ‖fderiv ℝ v (x + t • z)‖ₑ ^ p := by
    intro x
    have h1 : ‖(fderiv ℝ v (x + t • z)) z‖ ≤ ‖fderiv ℝ v (x + t • z)‖ * ‖z‖ :=
      (fderiv ℝ v (x + t • z)).le_opNorm z
    have h2 : ‖(fderiv ℝ v (x + t • z)) z‖ₑ
        ≤ ENNReal.ofReal ‖z‖ * ‖fderiv ℝ v (x + t • z)‖ₑ := by
      calc ‖(fderiv ℝ v (x + t • z)) z‖ₑ
          = ENNReal.ofReal ‖(fderiv ℝ v (x + t • z)) z‖ :=
            (ofReal_norm (x := (fderiv ℝ v (x + t • z)) z)).symm
        _ ≤ ENNReal.ofReal (‖fderiv ℝ v (x + t • z)‖ * ‖z‖) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal ‖fderiv ℝ v (x + t • z)‖ * ENNReal.ofReal ‖z‖ :=
            ENNReal.ofReal_mul (norm_nonneg _)
        _ = ENNReal.ofReal ‖z‖ * ENNReal.ofReal ‖fderiv ℝ v (x + t • z)‖ := mul_comm _ _
        _ = ENNReal.ofReal ‖z‖ * ‖fderiv ℝ v (x + t • z)‖ₑ := by
            simp only [ofReal_norm]
    calc ‖(fderiv ℝ v (x + t • z)) z‖ₑ ^ p
        ≤ (ENNReal.ofReal ‖z‖ * ‖fderiv ℝ v (x + t • z)‖ₑ) ^ p :=
          ENNReal.rpow_le_rpow h2 hp0.le
      _ = ENNReal.ofReal ‖z‖ ^ p * ‖fderiv ℝ v (x + t • z)‖ₑ ^ p := by
          rw [ENNReal.mul_rpow_eq_ite]
          simp [hp0.not_gt]
      _ = ENNReal.ofReal (‖z‖ ^ p) * ‖fderiv ℝ v (x + t • z)‖ₑ ^ p := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hp0.le]
  calc ∫⁻ x, ‖(fderiv ℝ v (x + t • z)) z‖ₑ ^ p
      ≤ ∫⁻ x, ENNReal.ofReal (‖z‖ ^ p) * ‖fderiv ℝ v (x + t • z)‖ₑ ^ p :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (‖z‖ ^ p) * ∫⁻ x, ‖fderiv ℝ v (x + t • z)‖ₑ ^ p :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (‖z‖ ^ p) * ∫⁻ x, ‖fderiv ℝ v x‖ₑ ^ p := by
        rw [lintegral_add_right_eq_self (fun x => ‖fderiv ℝ v x‖ₑ ^ p) (t • z)]

/-- Jensen + Tonelli：`∫⁻ ‖v(·+z)-v‖^p ≤ ∫⁻_t ∫⁻ ‖Df(·+tz) z‖^p`。 -/
lemma fk_smooth_jensen {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) {p : ℝ} (hp1 : 1 ≤ p)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ x, ‖v (x + z) - v x‖ₑ ^ p
      ≤ ∫⁻ t in Set.Ioc (0:ℝ) 1, ∫⁻ x, ‖(fderiv ℝ v (x + t • z)) z‖ₑ ^ p := by
  have hcontF : Continuous fun q : EuclideanSpace ℝ (Fin n) × ℝ =>
      (fderiv ℝ v (q.1 + q.2 • z)) z := by
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin n) × ℝ => q.1 + q.2 • z := by fun_prop
    have h2 : Continuous fun y : EuclideanSpace ℝ (Fin n) => fderiv ℝ v y :=
      hv.continuous_fderiv (by simp)
    exact h2.comp h1 |>.clm_apply continuous_const
  have h := avg_lintegral_le (n := n)
    (F := fun x (t : ℝ) => (fderiv ℝ v (x + t • z)) z) hcontF
    (K := Set.univ) (r := p) hp1
  simp only [Measure.restrict_univ] at h
  refine le_trans (le_of_eq ?_) h
  refine lintegral_congr fun x => ?_
  rw [fk_fderiv_intervalIntegral hv x z]

/-- **光滑情形的平移估计**：`‖v(·+z) - v‖_{L^p} ≤ ‖z‖·‖∇v‖_{L^p}`。 -/
lemma fk_smooth_translate_le {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ (↑(⊤ : ℕ∞)) v) {p : ℝ} (hp1 : 1 ≤ p)
    (hW : eLpNorm (fun x => ‖fderiv ℝ v x‖) (ENNReal.ofReal p) volume ≠ ⊤)
    (z : EuclideanSpace ℝ (Fin n)) :
    eLpNorm (fun x => v (x + z) - v x) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal ‖z‖ * eLpNorm (fun x => ‖fderiv ℝ v x‖) (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp0' : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  set A : ℝ≥0∞ := eLpNorm (fun x => ‖fderiv ℝ v x‖) (ENNReal.ofReal p) volume with hAdef
  set a : ℝ := A.toReal with hadef
  have hAfin : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hW).symm
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hWmeas : AEStronglyMeasurable (fun x => ‖fderiv ℝ v x‖) volume :=
    (hv.continuous_fderiv (by simp)).norm.aestronglyMeasurable
  have hFm : AEStronglyMeasurable (fun x => v (x + z) - v x) volume :=
    ((hv.continuous.comp (by fun_prop)).sub hv.continuous).aestronglyMeasurable
  have hIeq : ∫⁻ x, ‖fderiv ℝ v x‖ₑ ^ p = A ^ p := by
    have h := fk_rpow_eLpNorm_eq_lintegral (p := ENNReal.ofReal p) hp0' hptop hWmeas
    rw [ENNReal.toReal_ofReal hp0.le, ← hAdef] at h
    simpa using h.symm
  have hstep : ∫⁻ t in Set.Ioc (0:ℝ) 1, ∫⁻ x, ‖(fderiv ℝ v (x + t • z)) z‖ₑ ^ p
      ≤ ENNReal.ofReal (‖z‖ ^ p) * A ^ p := by
    have hconst : ∀ t : ℝ, ∫⁻ x, ‖(fderiv ℝ v (x + t • z)) z‖ₑ ^ p
        ≤ ENNReal.ofReal (‖z‖ ^ p) * A ^ p := by
      intro t
      rw [← hIeq]
      exact fk_smooth_step_lintegral hv hp1 z t
    calc ∫⁻ t in Set.Ioc (0:ℝ) 1, ∫⁻ x, ‖(fderiv ℝ v (x + t • z)) z‖ₑ ^ p
        ≤ ∫⁻ _t in Set.Ioc (0:ℝ) 1, ENNReal.ofReal (‖z‖ ^ p) * A ^ p :=
          lintegral_mono hconst
      _ = ENNReal.ofReal (‖z‖ ^ p) * A ^ p := by
          rw [lintegral_const]
          simp [Real.volume_Ioc]
  have hkey : ∫⁻ x, ‖v (x + z) - v x‖ₑ ^ p ≤ ENNReal.ofReal (‖z‖ ^ p * a ^ p) := by
    refine le_trans (fk_smooth_jensen hv hp1 z) ?_
    refine le_trans hstep ?_
    rw [hAfin, ENNReal.ofReal_rpow_of_nonneg ha0 hp0.le]
    exact le_of_eq (ENNReal.ofReal_mul (by positivity)).symm
  have hmain : (eLpNorm (fun x => v (x + z) - v x) (ENNReal.ofReal p) volume) ^ p
      ≤ ENNReal.ofReal (‖z‖ ^ p * a ^ p) := by
    have h := fk_rpow_eLpNorm_eq_lintegral (p := ENNReal.ofReal p) hp0' hptop hFm
    rw [ENNReal.toReal_ofReal hp0.le] at h
    rw [h]
    exact hkey
  refine le_trans (fk_eLpNorm_le_of_rpow_le (p := ENNReal.ofReal p) hp0 (by positivity) hmain) ?_
  have h1 : (‖z‖ ^ p) ^ (1 / p) = ‖z‖ := by
    rw [← Real.rpow_mul (norm_nonneg z), mul_one_div, div_self hp0.ne', Real.rpow_one]
  have h2 : (a ^ p) ^ (1 / p) = a := by
    rw [← Real.rpow_mul ha0, mul_one_div, div_self hp0.ne', Real.rpow_one]
  rw [Real.mul_rpow (by positivity) (by positivity), h1, h2, hAfin]
  exact le_of_eq (ENNReal.ofReal_mul (norm_nonneg z))


/-- **一般 `W^{1,p}(ℝⁿ)` 函数的平移估计**：`‖f(·+z) - f‖_{L^p} ≤ ‖z‖ · Σ_i ‖D_i f‖_{L^p}`。 -/
lemma fk_translate_le {p : ℝ} (hp1 : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemWkpOn (ENNReal.ofReal p) 1 Set.univ f)
    (z : EuclideanSpace ℝ (Fin n)) :
    eLpNorm (fun x => f (x + z) - f x) (ENNReal.ofReal p) volume
      ≤ ENNReal.ofReal ‖z‖ * ∑ i : Fin n,
          eLpNorm (Classical.choose (hf [i] (by simp))) (ENNReal.ofReal p) volume := by
  classical
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp1' : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1
  have hp0' : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  -- 弱导数
  have hg : ∀ i : Fin n, HasWeakDeriv f (Classical.choose (hf [i] (by simp))) i := by
    intro i
    obtain ⟨h, hh, hgd⟩ := (Classical.choose_spec (hf [i] (by simp))).1
    rwa [show h = f from hh] at hgd
  have hgmem : ∀ i : Fin n,
      MemLp (Classical.choose (hf [i] (by simp))) (ENNReal.ofReal p) volume := by
    intro i
    simpa only [Measure.restrict_univ] using (Classical.choose_spec (hf [i] (by simp))).2
  have hfmem : MemLp f (ENNReal.ofReal p) volume := by
    have h := (Classical.choose_spec (hf [] (by simp))).2
    rw [show Classical.choose (hf [] (by simp)) = f from
      (Classical.choose_spec (hf [] (by simp))).1, Measure.restrict_univ] at h
    exact h
  set S : ℝ≥0∞ := ∑ i : Fin n,
      eLpNorm (Classical.choose (hf [i] (by simp))) (ENNReal.ofReal p) volume with hSdef
  have hSlt : S < ⊤ := by
    rw [hSdef]
    exact ENNReal.sum_lt_top.mpr (fun i _ => (hgmem i).eLpNorm_lt_top)
  -- 对每个 `δ > 0` 的界
  have hbound : ∀ δ : ℝ, 0 < δ →
      eLpNorm (fun x => f (x + z) - f x) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal ‖z‖ * S
          + (eLpNorm (fun x => lpToolsMollify (n := n) δ f x - f x) (ENNReal.ofReal p) volume
            + eLpNorm (fun x => lpToolsMollify (n := n) δ f x - f x) (ENNReal.ofReal p) volume) := by
    intro δ hδ
    rw [lpToolsMollify_of_pos hδ]
    set v : EuclideanSpace ℝ (Fin n) → ℝ := mollify (n := n) δ hδ f with hvdef
    have hvcd : ContDiff ℝ (↑(⊤ : ℕ∞)) v := mollify_contDiff (hfmem.locallyIntegrable hp1') δ hδ
    have hiter : ∀ i : Fin n, iterDeriv v [i] = mollify (n := n) δ hδ (Classical.choose (hf [i] (by simp))) :=
      fun i => approx_iterDeriv_mollify_single (hg i) δ hδ
    have hgradle : eLpNorm (fun x => ‖fderiv ℝ v x‖) (ENNReal.ofReal p) volume ≤ S := by
      have h1 : eLpNorm (fun x => ‖fderiv ℝ v x‖) (ENNReal.ofReal p) volume
          ≤ ∑ i : Fin n, eLpNorm (iterDeriv v [i]) (ENNReal.ofReal p) volume :=
        sobolevIneq.eLpNorm_gradNorm_le_sum_iterDeriv
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (n := n) hp1' hvcd
      have h2 : ∑ i : Fin n,
          eLpNorm (iterDeriv v [i]) (ENNReal.ofReal p) volume ≤ S := by
        rw [hSdef]
        exact Finset.sum_le_sum fun i _ => by
          rw [hiter i]
          exact lpTools_eLpNorm_mollify_le δ hδ hp1' hptop (hgmem i)
      exact le_trans h1 h2
    have hgradfin : eLpNorm (fun x => ‖fderiv ℝ v x‖) (ENNReal.ofReal p) volume ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hgradle hSlt)
    -- 三角不等式
    have hshift : eLpNorm (fun x => f (x + z) - v (x + z)) (ENNReal.ofReal p) volume
        = eLpNorm (fun x => f x - v x) (ENNReal.ofReal p) volume := by
      have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => x + z) volume volume :=
        measurePreserving_add_right volume z
      have h := eLpNorm_comp_measurePreserving
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (f := fun x : EuclideanSpace ℝ (Fin n) => x + z) (p := ENNReal.ofReal p)
        (g := fun y => f y - v y)
        (hfmem.aestronglyMeasurable.sub hvcd.continuous.aestronglyMeasurable) hmp
      exact h
    have hsmooth : eLpNorm (fun x => v (x + z) - v x) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal ‖z‖ * S :=
      le_trans (fk_smooth_translate_le hvcd hp1 hgradfin z) (mul_le_mul' le_rfl hgradle)
    have heq1 : (fun x => f (x + z) - f x)
        = fun x => (f (x + z) - v (x + z)) + (v (x + z) - f x) := by
      funext x; ring
    have heq2 : (fun x => v (x + z) - f x)
        = fun x => (v (x + z) - v x) + (v x - f x) := by
      funext x; ring
    have htri1 : eLpNorm (fun x => f (x + z) - f x) (ENNReal.ofReal p) volume
        ≤ eLpNorm (fun x => f (x + z) - v (x + z)) (ENNReal.ofReal p) volume
          + eLpNorm (fun x => v (x + z) - f x) (ENNReal.ofReal p) volume := by
      rw [heq1]
      exact eLpNorm_add_le hp1'
    have htri2 : eLpNorm (fun x => v (x + z) - f x) (ENNReal.ofReal p) volume
        ≤ eLpNorm (fun x => v (x + z) - v x) (ENNReal.ofReal p) volume
          + eLpNorm (fun x => v x - f x) (ENNReal.ofReal p) volume := by
      rw [heq2]
      exact eLpNorm_add_le hp1'
    have hsym : eLpNorm (fun x => f x - v x) (ENNReal.ofReal p) volume
        = eLpNorm (fun x => v x - f x) (ENNReal.ofReal p) volume := by
      have heq : (fun x => f x - v x) = -(fun x => v x - f x) := by
        funext x; simp
      rw [heq, eLpNorm_neg]
    calc eLpNorm (fun x => f (x + z) - f x) (ENNReal.ofReal p) volume
        ≤ eLpNorm (fun x => f (x + z) - v (x + z)) (ENNReal.ofReal p) volume
          + eLpNorm (fun x => v (x + z) - f x) (ENNReal.ofReal p) volume := htri1
      _ ≤ eLpNorm (fun x => f x - v x) (ENNReal.ofReal p) volume
          + (ENNReal.ofReal ‖z‖ * S + eLpNorm (fun x => v x - f x) (ENNReal.ofReal p) volume) := by
          rw [hshift]
          exact add_le_add le_rfl (le_trans htri2 (add_le_add hsmooth le_rfl))
      _ = ENNReal.ofReal ‖z‖ * S
          + (eLpNorm (fun x => v x - f x) (ENNReal.ofReal p) volume
            + eLpNorm (fun x => v x - f x) (ENNReal.ofReal p) volume) := by
          rw [hsym, add_comm (ENNReal.ofReal ‖z‖ * S), ← add_assoc, add_comm]
  -- 取 `δ → 0`
  have htend : Tendsto
      (fun δ : ℝ => eLpNorm (fun x => lpToolsMollify (n := n) δ f x - f x)
          (ENNReal.ofReal p) volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    mollify_tendsto_Lp' hp1' hptop hfmem
  have hlim : Tendsto
      (fun δ : ℝ => ENNReal.ofReal ‖z‖ * S
          + (eLpNorm (fun x => lpToolsMollify (n := n) δ f x - f x)
              (ENNReal.ofReal p) volume
            + eLpNorm (fun x => lpToolsMollify (n := n) δ f x - f x)
              (ENNReal.ofReal p) volume))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal ‖z‖ * S)) := by
    have h := (tendsto_const_nhds (x := ENNReal.ofReal ‖z‖ * S)).add (htend.add htend)
    simpa using h
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hbound δ hδ


lemma fk_rellich_continuous {U : Set (EuclideanSpace ℝ (Fin n))}
    (hUb : Bornology.IsBounded U)
    {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hExt : sobolevIneq.HasExtension (ENNReal.ofReal p) 1 U)
    {q : ℝ} (hq1 : 1 ≤ q) (hq : q < (n : ℝ) * p / ((n : ℝ) - p)) :
    ∀ u, MemWkpOn (ENNReal.ofReal p) 1 U u → MemWkpOn (ENNReal.ofReal q) 0 U u := by
  intro u hu
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hpn
      linarith
    · exact h
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hpn' : p < (n : ℝ) := by exact_mod_cast hpn
  have hpr : p < sobolevIneq.conjugateExponent n p :=
    sobolevIneq.conjugateExponent_gt_self hp0 hpn'
  have hr1 : 1 < sobolevIneq.conjugateExponent n p :=
    sobolevIneq.conjugateExponent_gt_one hp1 hpn'
  have hr0 : 0 < sobolevIneq.conjugateExponent n p := lt_trans zero_lt_one hr1
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hqr : q < sobolevIneq.conjugateExponent n p := by
    rw [sobolevIneq.conjugateExponent]; exact hq
  haveI : IsFiniteMeasure (volume.restrict U) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    obtain ⟨R, hR⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    exact lt_of_le_of_lt (measure_mono hR) (isCompact_closedBall _ _).measure_lt_top
  intro is his
  have his' : is = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp his)
  subst his'
  refine ⟨u, rfl, ?_⟩
  have hup : MemLp u (ENNReal.ofReal p) (volume.restrict U) := rellich_memLp_of_memWkpOn hu
  by_cases hqp : q ≤ p
  · exact hup.mono_exponent (ENNReal.ofReal_le_ofReal hqp)
  · have hpq : p < q := lt_of_not_ge hqp
    set r : ℝ := sobolevIneq.conjugateExponent n p with hrdef
    have hpr' : p < r := hpr
    have hqr' : q < r := hqr
    have hr0' : 0 < r := hr0
    have hrp : 0 < r - p := by linarith
    -- `w1p_estimate`
    obtain ⟨C, hC0, hC⟩ := sobolevIneq.w1p_estimate (n := n) hp1 hpn hExt
    obtain ⟨hulr, hbound⟩ := hC u hu
    -- 插值参数
    set θ : ℝ := (q - p) * r / (q * (r - p)) with hθdef
    have hθ0 : 0 ≤ θ := by
      rw [hθdef]
      exact div_nonneg (mul_nonneg (by linarith) hr0'.le) (by positivity)
    have hθ1 : θ ≤ 1 := by
      rw [hθdef, div_le_one (by positivity)]
      nlinarith
    have hθ : 1 / q = (1 - θ) / p + θ / r := by
      rw [hθdef]
      field_simp [hp0.ne', hq0.ne', hr0'.ne', hrp.ne']
      ring
    -- 两个 `ofReal` 界
    have hfinp : eLpNorm u (ENNReal.ofReal p) (volume.restrict U) ≠ ⊤ := ne_of_lt hup
    have hwr0 : 0 ≤ wkpNormReal (ENNReal.ofReal p) 1 U u hu := by
      rw [wkpNormReal]
      exact ENNReal.toReal_nonneg
    have hb0 : 0 ≤ C * wkpNormReal (ENNReal.ofReal p) 1 U u hu := mul_nonneg hC0 hwr0
    have hA : eLpNorm u (ENNReal.ofReal p) (volume.restrict U)
        ≤ ENNReal.ofReal (eLpNorm u (ENNReal.ofReal p) (volume.restrict U)).toReal :=
      le_of_eq (ENNReal.ofReal_toReal hfinp).symm
    have hB : eLpNorm u (ENNReal.ofReal r) (volume.restrict U)
        ≤ ENNReal.ofReal (C * wkpNormReal (ENNReal.ofReal p) 1 U u hu) := by
      refine le_trans hbound ?_
      rw [← rellich_ofReal_wkpNormReal (p := ENNReal.ofReal p) (k := 1) (Ω := U) (u := u) hu,
        ← ENNReal.ofReal_mul hC0]
    have hq1' : 1 ≤ q := hq1
    have hint := fk_eLpNorm_interp_le (μ := volume.restrict U) (g := u)
      (p := p) (q := q) (r := r) (θ := θ)
      hp1 hpq.le hqr'.le hr1 hθ0 hθ1 hθ
      (ENNReal.toReal_nonneg) hb0 hup.aestronglyMeasurable hA hB
    exact lt_of_le_of_lt hint ENNReal.ofReal_lt_top

/-! ## Rellich--Kondrachov 紧性定理 -/

/-- `W^{1,p}(Ω)` 成员的 `L^p` 范数被 `wkpENorm` 控制。 -/
lemma fk_eLpNorm_le_wkpENorm {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (h : MemWkpOn p 1 Ω u) :
    eLpNorm u p (volume.restrict Ω) ≤ wkpENorm p 1 Ω u h := by
  have h0 := wkpENorm_ge_choose h ([] : MultiIndex n) (by simp)
  have hnil : Classical.choose (h [] (by simp)) = u := (Classical.choose_spec (h [] (by simp))).1
  rwa [hnil] at h0

/-- 有界开集上存在光滑截断：在 `U` 上等于 `1`、支撑含于一个固定球。 -/
lemma fk_cutoff_exists {U : Set (EuclideanSpace ℝ (Fin n))} (_hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) :
    ∃ (R : ℝ) (ζ : EuclideanSpace ℝ (Fin n) → ℝ), 0 < R ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) ζ ∧
      HasCompactSupport ζ ∧ (∀ x ∈ U, ζ x = 1) ∧ (∀ x, 0 ≤ ζ x) ∧ (∀ x, ζ x ≤ 1) ∧
      tsupport ζ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
  classical
  obtain ⟨R₀, hR₀⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hRlt : R₀ < |R₀| + 1 := lt_of_le_of_lt (le_abs_self R₀) (lt_add_one _)
  have hK : IsCompact (closure U) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀).of_isClosed_subset isClosed_closure
      ((closure_mono hR₀).trans (le_of_eq Metric.closure_closedBall))
  have hKU : closure U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (|R₀| + 1) := by
    refine (closure_minimal hR₀ Metric.isClosed_closedBall).trans ?_
    exact Metric.closedBall_subset_ball hRlt
  obtain ⟨V, hVo, hKV, hVcl, ζ, hζcd, hζc, hζts, hζ0, hζ1, hζV⟩ :=
    exists_smoothPartitionOfUnity_compact (n := n)
      (U := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (|R₀| + 1)) Metric.isOpen_ball hK hKU
  refine ⟨|R₀| + 1, ζ, by positivity, hζcd, hζc, ?_, hζ0, hζ1, hζts⟩
  intro x hx
  exact hζV x (hKV (subset_closure hx))

/-- **Rellich--Kondrachov 的紧性半**（`W^{1,p}(U) ⋐ L^q(U)`，`q < p*`）。

证明结构：
1. 由 `HasExtension` 把 `u_l` 延拓为紧支撑的 `u'_l ∈ W^{1,p}(ℝⁿ)`，
   `wkpENorm` 一致有界；
2. 取光滑截断 `ζ`（`U` 上为 `1`、支撑在固定球内），令 `f_l := ζ · u'_l`；
   则 `f_l` 支撑在固定球内、`L^p` 一致有界，且平移模
   `‖τ_z f_l - f_l‖_{L^p} ≤ ‖z‖·Σ_i‖D_i u'_l‖_{L^p} + ω(‖z‖)·‖u'_l‖_{L^p}`
   对 `l` 一致（第一项用 `fk_translate_le`，第二项用 `ζ` 的一致连续性）；
3. 由 Fréchet--Kolmogorov 判据 `fk_exists_subseq_tendsto` 抽 `L^p` 收敛子列；
4. 在 `L^p` 与 `L^{p*}` 之间用实插值 `fk_eLpNorm_interp_le` 把 `L^p` 收敛
   提升为 `L^q` 收敛（`q ≥ p`）；`q ≤ p` 时用有限测度上的
   `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`。 -/
theorem fk_rellich_compact [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hC1 : IsC1Boundary U)
    {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hExt : sobolevIneq.HasExtension (ENNReal.ofReal p) 1 U)
    {q : ℝ} (hq1 : 1 ≤ q) (hq : q < (n : ℝ) * p / ((n : ℝ) - p)) :
    ∀ (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ l, MemWkpOn (ENNReal.ofReal p) 1 U (u l)) →
      (∃ C : ℝ, ∀ l, ∀ h : MemWkpOn (ENNReal.ofReal p) 1 U (u l),
        wkpNormReal (ENNReal.ofReal p) 1 U (u l) h ≤ C) →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (sub : ℕ → ℕ),
        StrictMono sub ∧ MemWkpOn (ENNReal.ofReal q) 0 U v ∧
          ∀ α : MultiIndex n, α.length ≤ 0 → ∃ g,
            HasWeakDerivMulti v α g ∧
              Filter.Tendsto
                (fun l => eLpNorm (fun x => iterDeriv (u (sub l)) α x - g x)
                  (ENNReal.ofReal q) (volume.restrict U))
                Filter.atTop (nhds 0) := by
  intro u hu huC
  classical
  -- ===== 基本参数 =====
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hpn
      exact absurd hpn (by linarith)
    · exact h
  have hpn' : p < (n : ℝ) := by exact_mod_cast hpn
  set r : ℝ := sobolevIneq.conjugateExponent n p with hrdef
  have hpr : p < r := sobolevIneq.conjugateExponent_gt_self hp0 hpn'
  have hr1 : 1 < r := sobolevIneq.conjugateExponent_gt_one hp1 hpn
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hrp : 0 < r - p := by linarith
  have hqr : q < r := by
    rw [hrdef, sobolevIneq.conjugateExponent]
    exact hq
  have hp1e : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hq1e : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1
  have hr1e : 1 ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1.le
  have hpne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hpetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  -- `U` 的测度有限
  obtain ⟨RU, hRU⟩ := hUb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hUfin : volume U ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono hRU) ?_)
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) RU).measure_lt_top
  -- ===== 有界性常数 =====
  obtain ⟨B₀, hB₀⟩ := huC
  set B : ℝ := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hBU : ∀ l (h : MemWkpOn (ENNReal.ofReal p) 1 U (u l)),
      wkpNormReal (ENNReal.ofReal p) 1 U (u l) h ≤ B :=
    fun l h => le_trans (hB₀ l h) (le_max_left _ _)
  -- ===== 截断与延拓 =====
  obtain ⟨R, ζ, hR0, hζcd, hζc, hζeq, hζ0, hζ1, hζts⟩ := fk_cutoff_exists hUo hUb
  obtain ⟨C₁, hC₁, hext⟩ := hExt
  choose u' hu'wkp hu'agree hu'cs hu'bd using fun l => hext (u l) (hu l)
  have hBp0 : 0 ≤ C₁ * B := mul_nonneg hC₁ hB0
  have hBuni : ∀ l, wkpENorm (ENNReal.ofReal p) 1 Set.univ (u' l) (hu'wkp l)
      ≤ ENNReal.ofReal (C₁ * B) := by
    intro l
    have h := hu'bd l (hu'wkp l)
    rw [← rellich_ofReal_wkpNormReal (p := ENNReal.ofReal p) (k := 1) (Ω := U) (u := u l) (hu l)] at h
    calc wkpENorm (ENNReal.ofReal p) 1 Set.univ (u' l) (hu'wkp l)
        ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (wkpNormReal (ENNReal.ofReal p) 1 U (u l) (hu l)) := h
      _ = ENNReal.ofReal (C₁ * wkpNormReal (ENNReal.ofReal p) 1 U (u l) (hu l)) :=
          (ENNReal.ofReal_mul hC₁).symm
      _ ≤ ENNReal.ofReal (C₁ * B) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hBU l (hu l)) hC₁)
  have hMp : ∀ l, MemLp (u' l) (ENNReal.ofReal p) volume := by
    intro l
    have h := rellich_memLp_of_memWkpOn (hu'wkp l)
    simpa using h
  have hu'p : ∀ l, eLpNorm (u' l) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C₁ * B) :=
    fun l => le_trans (by simpa using fk_eLpNorm_le_wkpENorm (hu'wkp l)) (hBuni l)
  have hS : ∀ l, (∑ i : Fin n,
        eLpNorm (Classical.choose ((hu'wkp l) [i] (by simp))) (ENNReal.ofReal p) volume)
      ≤ ENNReal.ofReal ((n : ℝ) * (C₁ * B)) := by
    intro l
    have hterm : ∀ i : Fin n,
        eLpNorm (Classical.choose ((hu'wkp l) [i] (by simp))) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal (C₁ * B) :=
      fun i => le_trans (by simpa using wkpENorm_ge_choose (hu'wkp l) [i] (by simp)) (hBuni l)
    calc (∑ i : Fin n,
          eLpNorm (Classical.choose ((hu'wkp l) [i] (by simp))) (ENNReal.ofReal p) volume)
        ≤ ∑ _i : Fin n, ENNReal.ofReal (C₁ * B) := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (n : ℝ≥0∞) * ENNReal.ofReal (C₁ * B) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((n : ℝ) * (C₁ * B)) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  -- ===== `f_l = ζ · u'_l` =====
  set f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun l x => ζ x * u' l x with hfdef
  have hsupp : ∀ l, ∀ x, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R → f l x = 0 := by
    intro l x hx
    have hx' : x ∉ Function.support ζ := by
      intro hmem
      exact hx (Metric.ball_subset_closedBall (hζts (subset_tsupport ζ hmem)))
    have hz0 : ζ x = 0 := by
      by_contra hne
      exact hx' (Function.mem_support.mpr hne)
    simp [hfdef, hz0]
  have hmeas : ∀ l, AEStronglyMeasurable (f l) volume := by
    intro l
    exact hζcd.continuous.aestronglyMeasurable.mul (hMp l).aestronglyMeasurable
  have hfp : ∀ l, eLpNorm (f l) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (C₁ * B) := by
    intro l
    refine le_trans ?_ (hu'p l)
    refine eLpNorm_mono (hmeas l) (fun x => ?_)
    show ‖ζ x * u' l x‖ ≤ ‖u' l x‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [Real.norm_eq_abs, abs_of_nonneg (hζ0 x)]
      exact hζ1 x)
  -- ===== `ζ` 的一致连续性 =====
  have hζmod : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < δ → ∀ x, |ζ (x + z) - ζ x| ≤ η := by
    intro η hη
    have hunif : UniformContinuous ζ := hζc.uniformContinuous_of_continuous hζcd.continuous
    obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.mp hunif η hη
    refine ⟨δ, hδ0, fun z hz x => ?_⟩
    have hdist : dist (x + z) x < δ := by
      rw [dist_eq_norm]
      have hsub : (x + z) - x = z := by abel
      rw [hsub]
      exact hz
    exact le_of_lt (by simpa [Real.dist_eq] using hδ (a := x + z) (b := x) hdist)
  -- ===== 一致的平移模 =====
  have htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ l (z : EuclideanSpace ℝ (Fin n)), ‖z‖ < δ →
        eLpNorm (fun x => f l (x + z) - f l x) (ENNReal.ofReal p) volume ≤ ε := by
    intro ε hε
    rcases eq_or_ne ε ⊤ with hεtop | hεtop
    · exact ⟨1, one_pos, fun l z hz => by rw [hεtop]; exact le_top⟩
    have hε0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    obtain ⟨δ₂, hδ₂0, hδ₂⟩ :=
      hζmod ((ε.toReal / 2) / (C₁ * B + 1)) (by positivity)
    refine ⟨min 1 (min ((ε.toReal / 2) / ((n : ℝ) * (C₁ * B) + 1)) δ₂),
      lt_min one_pos (lt_min (by positivity) hδ₂0), ?_⟩
    intro l z hz
    have hz1 : ‖z‖ < (ε.toReal / 2) / ((n : ℝ) * (C₁ * B) + 1) :=
      lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_left _ _))
    have hz2 : ‖z‖ < δ₂ :=
      lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_right _ _))
    have hdecomp : (fun x => f l (x + z) - f l x)
        = fun x => ζ (x + z) * (u' l (x + z) - u' l x) + (ζ (x + z) - ζ x) * u' l x := by
      funext x
      simp only [hfdef]
      ring
    rw [hdecomp]
    refine le_trans (eLpNorm_add_le hp1e
      (f := fun x => ζ (x + z) * (u' l (x + z) - u' l x))
      (g := fun x => (ζ (x + z) - ζ x) * u' l x)) ?_
    have hzmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => u' l (x + z)) volume :=
      (hMp l).aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right volume z)
    have h1 : eLpNorm (fun x => ζ (x + z) * (u' l (x + z) - u' l x))
        (ENNReal.ofReal p) volume
        ≤ eLpNorm (fun x => u' l (x + z) - u' l x) (ENNReal.ofReal p) volume := by
      refine eLpNorm_mono ?_ (fun x => ?_)
      · exact (hζcd.continuous.comp (by fun_prop)).aestronglyMeasurable.mul (hzmeas.sub (hMp l).aestronglyMeasurable)
      · show ‖ζ (x + z) * (u' l (x + z) - u' l x)‖ ≤ ‖u' l (x + z) - u' l x‖
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (by
          rw [Real.norm_eq_abs, abs_of_nonneg (hζ0 (x + z))]
          exact hζ1 (x + z))
    have h2 : eLpNorm (fun x => u' l (x + z) - u' l x) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal ‖z‖ * (∑ i : Fin n,
            eLpNorm (Classical.choose ((hu'wkp l) [i] (by simp))) (ENNReal.ofReal p) volume) :=
      fk_translate_le hp1 (hu'wkp l) z
    have h3 : eLpNorm (fun x => (ζ (x + z) - ζ x) * u' l x) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal ((ε.toReal / 2) / (C₁ * B + 1)) * eLpNorm (u' l) (ENNReal.ofReal p) volume := by
      have hmono : eLpNorm (fun x => (ζ (x + z) - ζ x) * u' l x) (ENNReal.ofReal p) volume
          ≤ eLpNorm (fun x => ((ε.toReal / 2) / (C₁ * B + 1)) * u' l x)
              (ENNReal.ofReal p) volume := by
        refine eLpNorm_mono ?_ (fun x => ?_)
        · exact ((hζcd.continuous.comp (by fun_prop)).sub hζcd.continuous).aestronglyMeasurable.mul
            (hMp l).aestronglyMeasurable
        · show ‖(ζ (x + z) - ζ x) * u' l x‖ ≤ ‖((ε.toReal / 2) / (C₁ * B + 1)) * u' l x‖
          rw [norm_mul, norm_mul,
            Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_eq_abs (ε.toReal / 2 / (C₁ * B + 1)),
            abs_of_nonneg (by positivity : (0:ℝ) ≤ (ε.toReal / 2) / (C₁ * B + 1))]
          exact mul_le_mul_of_nonneg_right (hδ₂ z hz2 x) (abs_nonneg _)
      refine le_trans hmono ?_
      have hsmul : (fun x => ((ε.toReal / 2) / (C₁ * B + 1)) * u' l x)
          = ((ε.toReal / 2) / (C₁ * B + 1)) • (u' l) := rfl
      rw [hsmul, eLpNorm_const_smul,
        Real.eNorm_eq_ofReal (by positivity : (0:ℝ) ≤ (ε.toReal / 2) / (C₁ * B + 1))]
    -- 组装
    have hbound1 : eLpNorm (fun x => u' l (x + z) - u' l x) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal (ε.toReal / 2) := by
      refine le_trans h2 ?_
      refine le_trans (mul_le_mul' le_rfl (hS l)) ?_
      rw [← ENNReal.ofReal_mul (norm_nonneg z)]
      apply ENNReal.ofReal_le_ofReal
      have hnn : 0 ≤ (n : ℝ) * (C₁ * B) := by positivity
      have hstep1 : ‖z‖ * ((n : ℝ) * (C₁ * B))
          ≤ ((ε.toReal / 2) / ((n : ℝ) * (C₁ * B) + 1)) * ((n : ℝ) * (C₁ * B)) :=
        mul_le_mul_of_nonneg_right hz1.le hnn
      have hstep2 : ((ε.toReal / 2) / ((n : ℝ) * (C₁ * B) + 1)) * ((n : ℝ) * (C₁ * B))
          ≤ ε.toReal / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [hε0.le]
      exact le_trans hstep1 hstep2
    have hbound2 : eLpNorm (fun x => (ζ (x + z) - ζ x) * u' l x) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal (ε.toReal / 2) := by
      refine le_trans h3 ?_
      refine le_trans (mul_le_mul' le_rfl (hu'p l)) ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hstep : ((ε.toReal / 2) / (C₁ * B + 1)) * (C₁ * B) ≤ ε.toReal / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [hε0.le]
      exact hstep
    refine le_trans (add_le_add (le_trans h1 hbound1) hbound2) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : ε.toReal / 2 + ε.toReal / 2 = ε.toReal := by ring
    rw [hsum, ENNReal.ofReal_toReal hεtop]
  -- ===== 截断列的 `L^p`-紧性 =====
  obtain ⟨v, sub, hsub, hvLp, hlimLp⟩ :=
    fk_exists_subseq_tendsto (E := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
      (p := ENNReal.ofReal p) Metric.isClosed_closedBall.measurableSet Metric.isBounded_closedBall
      hp1e hpetop hsupp hmeas ⟨ENNReal.ofReal (C₁ * B), ENNReal.ofReal_ne_top, hfp⟩ htrans
  -- ===== `L^r` 一致界 =====
  obtain ⟨C₂, hC₂0, hC₂⟩ := w1p_univ_estimate (n := n) hp1 hpn
  have hu'r : ∀ l, eLpNorm (u' l) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (C₂ * (C₁ * B)) := by
    intro l
    obtain ⟨-, hb⟩ := hC₂ (u' l) (hu'wkp l) (hu'cs l)
    refine le_trans hb ?_
    refine le_trans (mul_le_mul' le_rfl (hBuni l)) ?_
    rw [← ENNReal.ofReal_mul hC₂0]
  have hfr : ∀ l, eLpNorm (f l) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (C₂ * (C₁ * B)) := by
    intro l
    refine le_trans ?_ (hu'r l)
    refine eLpNorm_mono (hmeas l) (fun x => ?_)
    show ‖ζ x * u' l x‖ ≤ ‖u' l x‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [Real.norm_eq_abs, abs_of_nonneg (hζ0 x)]
      exact hζ1 x)
  have hvr : eLpNorm v (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (C₂ * (C₁ * B)) := by
    have hconv : TendstoInMeasure volume (fun j => f (sub j)) atTop v :=
      tendstoInMeasure_of_tendsto_eLpNorm hpne0 hlimLp
    exact eLpNorm_le_of_tendstoInMeasure (u := atTop) (C := ENNReal.ofReal (C₂ * (C₁ * B)))
      (Eventually.of_forall fun j => hfr (sub j)) hconv (fun j => hmeas (sub j))
  -- ===== `L^q` 收敛与极限的 `L^q` 可积性 =====
  set g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun j x => f (sub j) x - v x with hgdef
  have hgmeas : ∀ j, AEStronglyMeasurable (g j) volume :=
    fun j => (hmeas (sub j)).sub hvLp.aestronglyMeasurable
  have hgpfin : ∀ j, eLpNorm (g j) (ENNReal.ofReal p) volume ≠ ⊤ := by
    intro j
    refine ne_of_lt (lt_of_le_of_lt (eLpNorm_sub_le (f := f (sub j)) (g := v) hp1e)
      (ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (hfp (sub j)) ENNReal.ofReal_lt_top, hvLp⟩))
  have hUuniv : (volume.restrict U) Set.univ = volume U := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hmain : Tendsto (fun j => eLpNorm (g j) (ENNReal.ofReal q) (volume.restrict U))
        atTop (nhds 0) ∧ MemLp v (ENNReal.ofReal q) (volume.restrict U) := by
    rcases le_total q p with hqp | hpq
    · -- ===== 情形 1：`q ≤ p`，有限测度上的 `L^q`–`L^p` 比较 =====
      have hKfin : (volume.restrict U) Set.univ ≠ ⊤ := by
        rw [hUuniv]; exact hUfin
      have hexp : 0 ≤ 1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal p).toReal := by
        rw [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp0.le]
        have h1q : 1 / p ≤ 1 / q := by
          rw [one_div, one_div, inv_le_inv₀ hp0 hq0]; exact hqp
        linarith
      have hKtop : (volume.restrict U) Set.univ ^
          (1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal p).toReal) ≠ ⊤ :=
        ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hexp hKfin)
      -- 逐项比较
      have hcmpg : ∀ j, eLpNorm (g j) (ENNReal.ofReal q) (volume.restrict U)
          ≤ eLpNorm (g j) (ENNReal.ofReal p) volume *
            ((volume.restrict U) Set.univ ^
              (1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal p).toReal)) := by
        intro j
        refine le_trans (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U)
          (f := g j) (p := ENNReal.ofReal q) (q := ENNReal.ofReal p) ?_
          ((hgmeas j).mono_measure Measure.restrict_le_self)) ?_
        · exact ENNReal.ofReal_le_ofReal hqp
        · exact mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl
      have hcmpf : ∀ l, eLpNorm (f l) (ENNReal.ofReal q) (volume.restrict U)
          ≤ eLpNorm (f l) (ENNReal.ofReal p) volume *
            ((volume.restrict U) Set.univ ^
              (1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal p).toReal)) := by
        intro l
        refine le_trans (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U)
          (f := f l) (p := ENNReal.ofReal q) (q := ENNReal.ofReal p) ?_
          ((hmeas l).mono_measure Measure.restrict_le_self)) ?_
        · exact ENNReal.ofReal_le_ofReal hqp
        · exact mul_le_mul' (eLpNorm_mono_measure _ Measure.restrict_le_self) le_rfl
      -- 上界 `a_j * K → 0`
      have hmul : Tendsto (fun j => eLpNorm (g j) (ENNReal.ofReal p) volume *
          ((volume.restrict U) Set.univ ^
            (1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal p).toReal)))
          atTop (nhds 0) := by
        set K : ℝ≥0∞ := (volume.restrict U) Set.univ ^
          (1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal p).toReal) with hKdef
        have hKtop' : K ≠ ⊤ := by rw [hKdef]; exact hKtop
        rw [ENNReal.tendsto_atTop_zero]
        intro ε hε
        rcases eq_or_ne K 0 with hK0 | hK0
        · exact ⟨0, fun j _ => by simp [hK0]⟩
        have hpos : 0 < ε * K⁻¹ :=
          bot_lt_iff_ne_bot.mpr (mul_ne_zero hε.ne' (ENNReal.inv_ne_zero.mpr hKtop'))
        obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hlimLp (ε * K⁻¹) hpos
        refine ⟨N, fun j hj => ?_⟩
        have h1 : eLpNorm (g j) (ENNReal.ofReal p) volume ≤ ε * K⁻¹ := by
          simpa [hgdef] using hN j hj
        calc eLpNorm (g j) (ENNReal.ofReal p) volume * K
            ≤ (ε * K⁻¹) * K := mul_le_mul_of_nonneg_right h1 bot_le
          _ = ε := by rw [mul_assoc, ENNReal.inv_mul_cancel hK0 hKtop', mul_one]
      have hconv_q : Tendsto (fun j => eLpNorm (g j) (ENNReal.ofReal q) (volume.restrict U))
          atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun j => bot_le) hcmpg
      -- `v` 的 `L^q` 可积性
      have hvq : MemLp v (ENNReal.ofReal q) (volume.restrict U) := by
        rw [memLp_iff]
        have h1 : eLpNorm v (ENNReal.ofReal q) (volume.restrict U)
            ≤ eLpNorm (fun x => v x - f (sub 0) x) (ENNReal.ofReal q) (volume.restrict U)
              + eLpNorm (f (sub 0)) (ENNReal.ofReal q) (volume.restrict U) := by
          have hadd := eLpNorm_add_le (p := ENNReal.ofReal q) (μ := volume.restrict U) hq1e
            (f := fun x => v x - f (sub 0) x) (g := f (sub 0))
          have heq : ((fun x => v x - f (sub 0) x) + f (sub 0)) = v := by
            funext x; simp only [Pi.add_apply]; ring
          rwa [heq] at hadd
        refine lt_of_le_of_lt h1 (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
        · have hneg : (fun x => v x - f (sub 0) x) = -(fun x => f (sub 0) x - v x) := by
            funext x; simp only [Pi.neg_apply]; ring
          rw [hneg, eLpNorm_neg]
          exact lt_of_le_of_lt (hcmpg 0)
            (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hgpfin 0)) (lt_top_iff_ne_top.mpr hKtop))
        · exact lt_of_le_of_lt (hcmpf (sub 0))
            (ENNReal.mul_lt_top (lt_of_le_of_lt (hfp (sub 0)) ENNReal.ofReal_lt_top)
              (lt_top_iff_ne_top.mpr hKtop))
      exact ⟨hconv_q, hvq⟩
    · -- ===== 情形 2：`p ≤ q < p*`，`L^p` 与 `L^{p*}` 之间的实插值 =====
      set θ : ℝ := (q - p) * r / (q * (r - p)) with hθdef
      have hθ0 : 0 ≤ θ := by
        rw [hθdef]
        exact div_nonneg (mul_nonneg (by linarith) hr0.le) (by positivity)
      have hθ1 : θ ≤ 1 := by
        rw [hθdef, div_le_one (by positivity)]
        nlinarith
      have hθlt : θ < 1 := by
        rw [hθdef, div_lt_one (by positivity)]
        nlinarith
      have hθ : 1 / q = (1 - θ) / p + θ / r := by
        rw [hθdef]
        field_simp [hp0.ne', hq0.ne', hr0.ne', hrp.ne']
        ring
      have hBr0 : 0 ≤ 2 * (C₂ * (C₁ * B)) :=
        mul_nonneg (by norm_num) (mul_nonneg hC₂0 hBp0)
      -- `g_j` 的 `L^r` 一致界
      have hgr : ∀ j, eLpNorm (g j) (ENNReal.ofReal r) volume
          ≤ ENNReal.ofReal (2 * (C₂ * (C₁ * B))) := by
        intro j
        refine le_trans (eLpNorm_sub_le (f := f (sub j)) (g := v) hr1e) ?_
        refine le_trans (add_le_add (hfr (sub j)) hvr) ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hsum : C₂ * (C₁ * B) + C₂ * (C₁ * B) = 2 * (C₂ * (C₁ * B)) := by ring
        rw [hsum]
      -- 插值
      have hint : ∀ j, eLpNorm (g j) (ENNReal.ofReal q) volume
          ≤ ENNReal.ofReal ((eLpNorm (g j) (ENNReal.ofReal p) volume).toReal ^ (1 - θ) *
              (2 * (C₂ * (C₁ * B))) ^ θ) := by
        intro j
        refine fk_eLpNorm_interp_le (μ := volume) (g := g j) hp1 hpq hqr.le hr1 hθ0 hθ1 hθ
          ENNReal.toReal_nonneg hBr0 (hgmeas j) ?_ ?_
        · exact le_of_eq (ENNReal.ofReal_toReal (hgpfin j)).symm
        · exact hgr j
      -- `f_l` 的 `L^q` 一致界
      have hfq : ∀ l, eLpNorm (f l) (ENNReal.ofReal q) volume
          ≤ ENNReal.ofReal ((C₁ * B) ^ (1 - θ) * (2 * (C₂ * (C₁ * B))) ^ θ) := by
        intro l
        have hle : ENNReal.ofReal (C₂ * (C₁ * B)) ≤ ENNReal.ofReal (2 * (C₂ * (C₁ * B))) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hC₂0 hBp0])
        exact fk_eLpNorm_interp_le (μ := volume) (g := f l) hp1 hpq hqr.le hr1 hθ0 hθ1 hθ
          hBp0 hBr0 (hmeas l) (hfp l) (le_trans (hfr l) hle)
      -- 上界的极限
      have ha : Tendsto (fun j => (eLpNorm (g j) (ENNReal.ofReal p) volume).toReal)
          atTop (nhds 0) := by
        have hcont : ContinuousAt ENNReal.toReal (0 : ℝ≥0∞) := ENNReal.continuousAt_toReal (by simp)
        have h2 := hcont.tendsto.comp hlimLp
        simpa [hgdef, Function.comp_def] using h2
      have hpow : Tendsto
          (fun j => (eLpNorm (g j) (ENNReal.ofReal p) volume).toReal ^ (1 - θ)) atTop (nhds 0) := by
        have hcont : ContinuousAt (fun x : ℝ => x ^ (1 - θ)) 0 :=
          Real.continuousAt_rpow_const 0 (1 - θ) (Or.inr (by linarith))
        have h2 := hcont.tendsto.comp ha
        have h3 : (0 : ℝ) ^ (1 - θ) = 0 := Real.zero_rpow (by linarith : (1 : ℝ) - θ ≠ 0)
        simpa [h3, Function.comp_def] using h2
      have hupper : Tendsto (fun j => (eLpNorm (g j) (ENNReal.ofReal p) volume).toReal ^ (1 - θ) *
          (2 * (C₂ * (C₁ * B))) ^ θ) atTop (nhds 0) := by
        have h2 := hpow.mul_const ((2 * (C₂ * (C₁ * B))) ^ θ)
        simpa using h2
      have hofreal : Tendsto (fun j => ENNReal.ofReal
          ((eLpNorm (g j) (ENNReal.ofReal p) volume).toReal ^ (1 - θ) *
            (2 * (C₂ * (C₁ * B))) ^ θ)) atTop (nhds 0) := by
        have h2 := (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hupper
        simpa [Function.comp_def] using h2
      have hconv_vol : Tendsto (fun j => eLpNorm (g j) (ENNReal.ofReal q) volume) atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofreal (fun j => bot_le) hint
      have hconv_q : Tendsto (fun j => eLpNorm (g j) (ENNReal.ofReal q) (volume.restrict U))
          atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv_vol
          (fun j => bot_le) (fun j => eLpNorm_mono_measure _ Measure.restrict_le_self)
      -- `v` 的 `L^q` 可积性
      have hvq : MemLp v (ENNReal.ofReal q) (volume.restrict U) := by
        rw [memLp_iff]
        have h1 : eLpNorm v (ENNReal.ofReal q) (volume.restrict U)
            ≤ eLpNorm (fun x => v x - f (sub 0) x) (ENNReal.ofReal q) (volume.restrict U)
              + eLpNorm (f (sub 0)) (ENNReal.ofReal q) (volume.restrict U) := by
          have hadd := eLpNorm_add_le (p := ENNReal.ofReal q) (μ := volume.restrict U) hq1e
            (f := fun x => v x - f (sub 0) x) (g := f (sub 0))
          have heq : ((fun x => v x - f (sub 0) x) + f (sub 0)) = v := by
            funext x; simp only [Pi.add_apply]; ring
          rwa [heq] at hadd
        refine lt_of_le_of_lt h1 (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
        · have hneg : (fun x => v x - f (sub 0) x) = -(fun x => f (sub 0) x - v x) := by
            funext x; simp only [Pi.neg_apply]; ring
          rw [hneg, eLpNorm_neg]
          have hh : eLpNorm (fun x => f (sub 0) x - v x) (ENNReal.ofReal q) volume
              ≤ ENNReal.ofReal ((eLpNorm (g 0) (ENNReal.ofReal p) volume).toReal ^ (1 - θ) *
                  (2 * (C₂ * (C₁ * B))) ^ θ) := by
            simpa [hgdef] using hint 0
          refine lt_of_le_of_lt (le_trans (eLpNorm_mono_measure _ Measure.restrict_le_self) hh)
            ENNReal.ofReal_lt_top
        · refine lt_of_le_of_lt (le_trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
            (hfq (sub 0))) ENNReal.ofReal_lt_top
      exact ⟨hconv_q, hvq⟩
  obtain ⟨hconv_q, hvq⟩ := hmain
  have hconv_u : Tendsto
      (fun l => eLpNorm (fun x => u (sub l) x - v x) (ENNReal.ofReal q) (volume.restrict U))
      atTop (nhds 0) := by
    refine hconv_q.congr' ?_
    refine Eventually.of_forall fun j => ?_
    refine eLpNorm_congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' hUo.measurableSet]
    exact Eventually.of_forall fun x hx => by
      have h1 : ζ x = 1 := hζeq x hx
      have h2 : u' (sub j) x = u (sub j) x := hu'agree (sub j) x hx
      change ζ x * u' (sub j) x - v x = u (sub j) x - v x
      rw [h1, h2, one_mul]
  refine ⟨v, sub, hsub, ?_, ?_⟩
  · intro is his
    rcases is with _ | ⟨i, is⟩
    · exact ⟨v, rfl, hvq⟩
    · simp at his
  · intro α hα
    rcases α with _ | ⟨i, α⟩
    · exact ⟨v, rfl, hconv_u⟩
    · simp at hα

/-- **Rellich--Kondrachov 紧性定理**（`theorem:Rellich--Kondrachov紧性定理`）。

设 `U` 有界、`∂U` 为 `C^1`、`1 ≤ p < n`。则
`W^{1,p}(U) ⋐ L^q(U)` 对 `1 ≤ q < p* = np/(n-p)`，
`W^{1,p}(U) ⋐ L^p(U)` 亦成立（`q = p` 属于弱紧性情形）。

`TODO(statement fixed)`: 原陈述**缺少** `sobolevIneq.HasExtension (ofReal p) 1 U`。
理由与 `rellichKondrachov_holder` 相同：连续嵌入部分由 `w1p_estimate`
（其假设恰为该 `HasExtension`）给出；紧性部分还要求延拓 `u'_l` 的 `wkpENorm` **一致有界**，
同样只能由 `HasExtension` 的范数不等式提供。`Extension.extension_exists`
（`Extension/ExtensionExists.lean:414`）虽已证，但只是 `k = 1` 的**存在性形式**
（无紧支撑、无范数界），**不能**推出 `HasExtension`。故把「`U` 有界开、`∂U` 为 `C^1`」
的定量结论以显式假设携带；这是本定理与 Evans 原陈述的唯一差异。

证明结构：

1. **连续嵌入**（**已证**，`fk_rellich_continuous`）：`w1p_estimate` 给 `q = p*` 的
   `L^{p*}` 估计；`q ≤ p` 时用 `MemWkpOn.mono_exponent`；`p ≤ q < p*` 时用
   `fk_eLpNorm_interp_le` 在 `L^p` 与 `L^{p*}` 之间插值。
2. **紧性**（**已证**，`fk_rellich_compact`）。证明分五步：
   * 取 `hExt` 的延拓 `u'_l`（`MemWkpOn p 1 univ`、紧支撑、
     `wkpENorm p 1 univ u'_l ≤ C₁·wkpENorm p 1 U u_l` 一致有界）；
   * 取光滑截断 `ζ`（`fk_cutoff_exists`：`ζ = 1` 于 `U`、`0 ≤ ζ ≤ 1`、
     `tsupport ζ ⊆ B(0,R)`），令 `f_l := ζ · u'_l`；则 `f_l` 支撑在固定球内、
     `L^p` 一致有界，且由逐点控制 `‖ζ(x+z)·h(x)‖ ≤ ‖h(x)‖`
     `‖τ_z f_l - f_l‖_{L^p} ≤ ‖τ_z u'_l - u'_l‖_{L^p} + ω(‖z‖)·‖u'_l‖_{L^p}`，
     第一项由 **`fk_translate_le`** 控制为 `‖z‖·Σ_i‖D_i u'_l‖_{L^p}`，
     第二项由 `ζ` 的一致连续性给出；两者对 `l` 一致，故得
     `fk_exists_subseq_tendsto` 所需的**一致**平移模 `htrans`；
   * 由 `fk_exists_subseq_tendsto` 抽出 `L^p` 收敛子列（`f_{sub l} ⟶ v` 于 `L^p(ℝⁿ)`）；
   * `q ≤ p`：用有限测度比较 `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`；
     `p ≤ q < p*`：用 **`fk_eLpNorm_interp_le`** 在 `L^p`（`→ 0`）与 `L^{p*}`
     （由 `w1p_univ_estimate` 一致有界）之间插值，把 `L^p` 收敛提升为 `L^q` 收敛；
   * 在 `U` 上 `f_l = u_l`，得 `u_{sub l} ⟶ v` 于 `L^q(U)`；`v ∈ L^q(U)` 由同一插值
     （`q ≥ p`）或有限测度比较（`q ≤ p`）给出，即 `MemWkpOn q 0 U v`。

## remark:ch05-Rellich-q范围

LaTeX 的 `remark:ch05-Rellich-q范围` 指出：情形 (4)（零迹 `W_0^{1,p}`）中 `q` 的范围
**不能**放宽到 `q ≥ p^*`。反例：`n = 2`、`p = 1`（`p^* = 2`）、`U = B(0,1)`、
`u = χ(x)|x|^{-1/2}`（`χ ∈ C_c^∞(B(0,1))`、`χ ≡ 1` 于 `B(0,1/2)`）：
`u ∈ W_0^{1,1}(U)`（`∫_{B(0,1/2)} r^{-1/2} dx < ∞`、`|∇u| ≤ C r^{-3/2}`、
`∫ r^{-3/2} dx < ∞`）但 `u ∉ L^4`（`∫_{B(0,1/2)} r^{-1} dx = ∞`），
故 `W_0^{1,1}(U) ⊄ L^4(U)`，情形 (4) 中 `q` 必须限制为 `q < p^*`。

**未形式化**，原因：需径向奇异函数在 `B(0,1)` 上的 `∫ r^{-1} dx = ∞` 与
`∫ r^{-1/2} dx < ∞` 计算，并需 `χ(x)|x|^{-1/2}` 的弱导数、`W_0^{1,1}` 归属
（磨光逼近）的现成件；本库两者皆无。 -/
theorem rellichKondrachov [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hC1 : IsC1Boundary U)
    {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hExt : sobolevIneq.HasExtension (ENNReal.ofReal p) 1 U) :
    ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) * p / ((n : ℝ) - p) →
      IsCompactEmbedding (ENNReal.ofReal p) (ENNReal.ofReal q) 1 0 U := by
  intro q hq1 hq
  constructor
  · exact fk_rellich_continuous hUb hp1 hpn hExt hq1 hq
  · exact fk_rellich_compact hUo hUb hC1 hp1 hpn hExt hq1 hq

end LeanProject.PDE
