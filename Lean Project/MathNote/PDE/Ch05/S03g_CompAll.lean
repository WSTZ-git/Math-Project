import MathNote.PDE.Ch05.S03h_CompLocAll

/-!
# 第 5 章 §5.3：`proposition:ch05-复合Wkp` 的**统一形式**（`1 ≤ p ≤ ∞`，`S03g`）

对应 LaTeX：`contents/Chapter-05/section-03.tex` 的
`proposition:ch05-复合Wkp`（陈述 L1792–1824，证明 L1825–2003）。

## 本文件补的内容

笔记的 `proposition:ch05-复合Wkp` 是**一条**命题，覆盖 `1 ≤ p ≤ ∞`：
「`u ∈ W^{k,p}(B)` ⟹ `u∘Φ ∈ W^{k,p}(W)`，且存在只依赖于 `n,k,p,M` 的常数 `C`
使 `‖u∘Φ‖_{W^{k,p}(W)} ≤ C‖u‖_{W^{k,p}(B)}`」。
此前库中把它拆成了三条互不覆盖的声明：

* `S03e_CompWkp.extMemWkpOnLoc.comp_of_memWkp`：`p < ∞`、`Φ` 整体 `C^∞`、
  只给**成员性**（无定量估计），且带 `Mop`（`DΦ` 的算子范数界）；
* `S04k_CkComp.ext_exists_wkpENormLoc_comp_le_kck_of_M`：`p < ∞`、`C^k` 卡、
  有定量估计，但 `u` 的载体是**全空间**弱导数 `MemWkpOn p k Φ.target u`
  （笔记的 `u ∈ W^{k,p}(B)` 是**局部**弱导数，全空间载体严格更强）；
* `S06i_PInfFull.s06i_comp_loc_top`：`p = ∞`、整卡源、有定量估计，载体是
  **局部**弱导数 `extMemWkpOnLoc ⊤ k U u`（`U ⊇ Θ.target`）。

本文件把三者合成**一条**声明 `ext_exists_wkpENormLoc_comp_le_k_all`：

```
∃ C, 0 ≤ C ∧ ∀ (u) (hu : extMemWkpOnLoc p k Θ.target u),
  ∃ hcomp : extMemWkpOnLoc p k Θ.source (u∘Θ),
    ‖u∘Θ‖_{W^{k,p}(Θ.source)} ≤ C·‖u‖_{W^{k,p}(Θ.target)}
```

其中 `C` 只依赖 `n, k, p, M`（见下面的常数对应），`p` 取 `1 ≤ p ≤ ∞` 的任意值
（`p = ⊤` 与 `p < ∞` 在证明内**分情形**处理，各用上面 `p = ∞` / `p < ∞` 的机器）。
`u` 的载体是**笔记载体**（局部弱导数 `extMemWkpOnLoc`）——与笔记的
`u ∈ W^{k,p}(B)` 一致，不是全空间载体。

## 环境清单

| 内容 | Lean 声明 |
|---|---|
| 常数 `extCompConstK n k M` 非负 | `s03g_extCompConstK_nonneg` |
| `n!·M^n ≥ 0` | `s03g_factorial_mul_pow_nonneg` |
| **`proposition:ch05-复合Wkp`（统一 `1 ≤ p ≤ ∞`，定量）** | `ext_exists_wkpENormLoc_comp_le_k_all` |
| 成员性形式（`S03e` 版本的 `p = ∞` 推广） | `ext_comp_memWkpOnLoc_all` |
-/

open MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **`extCompConstK n k M` 非负**（`0 ≤ M`）：组合常数 `(#项)·(1+M+⋯+M^k)`。 -/
theorem s03g_extCompConstK_nonneg {M : ℝ} (hM0 : 0 ≤ M) (k : ℕ) :
    0 ≤ extCompConstK n k M := by
  rw [extCompConstK]
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _ => pow_nonneg hM0 j))

/-- **`n!·M^n ≥ 0`**（`0 ≤ M`）：`Jacobi` 行列式界（笔记 Step 4 的 `C_M`）的底数。 -/
theorem s03g_factorial_mul_pow_nonneg {M : ℝ} (hM0 : 0 ≤ M) :
    0 ≤ (n.factorial : ℝ) * M ^ n :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM0 n)

set_option maxHeartbeats 4000000 in
/-- **`proposition:ch05-复合Wkp`（`1 ≤ p ≤ ∞`，`C^k` 卡，定量）** —— 笔记 L1792–1824。

笔记原文（`section-03.tex` L1793–1801，逐字抄录）：

> 设 `W,B ⊆ ℝⁿ` 为有界开集，`k ≥ 1`，`Φ : W → B` 为 `C^k` 微分同胚，
> `Ψ = Φ⁻¹ : B → W` 也为 `C^k` 微分同胚，且
> `M := max{‖D^αΦ‖_{L^∞(W)}, ‖D^αΨ‖_{L^∞(B)} : 1 ≤ |α| ≤ k} < ∞`。
> 设 `1 ≤ p ≤ ∞`，`u ∈ W^{k,p}(B)`。则 `u∘Φ ∈ W^{k,p}(W)`，且存在只依赖于
> `n, k, p, M` 的常数 `C`，使得
> `‖u∘Φ‖_{W^{k,p}(W)} ≤ C‖u‖_{W^{k,p}(B)}`。  (eq:ch05-复合估计)

假设对应：

  - 笔记「`W, B ⊆ ℝⁿ` 开」      ↔ `Θ.open_source`（`W = Θ.source`）、`Θ.open_target`（`B = Θ.target`）
    —— `OpenPartialHomeomorph` 自带两个开集，无需另设假设；
  - 笔记「`k ≥ 1`」              ↔ `hk : 1 ≤ k`；
  - 笔记「`W` 有界」             ↔ **省略**（Step 1–7 均未使用；见下「⚠ 加强」）；
  - 笔记「`B` 有界」             ↔ `hTb : Bornology.IsBounded Θ.target`
    （保留以与笔记陈述一致；两支证明都不再需要它：`p = ∞` 的 `S06i` 与 `p < ∞` 的
    `S03h` 都把「体积有限、`|det|` 有界」在证明内部从**相对紧开片**得到）；
  - 笔记「`Φ : W → B` 为 `C^k` 微分同胚」 ↔ `hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source`
    （`Θ : OpenPartialHomeomorph` 本身已保证 `W → B` 是双射且 `Θ.target = B`）；
  - 笔记「`Ψ = Φ⁻¹` 为 `C^k` 微分同胚」 ↔ `hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target`
    （**只用到 `C¹`**：换元公式、拟测度保持、`p < ∞` 的稠密性只需要一阶导数；见「⚠ 加强」）；
  - 笔记「`M` 控制 `D^αΦ`（`1 ≤ |α| ≤ k`）」 ↔ `hM`
    （`1 ≤ |γ| ≤ k`、`x ∈ Θ.source`、分量 `l`）；
  - 笔记「`M` 控制 `D^αΨ`（`1 ≤ |α| ≤ k`）」 ↔ `hMΨ`
    （`|α| = 1` 的分量形式 `|D_j Ψ_l(y)| ≤ M`；`p < ∞` 时它经由
    `ext_abs_det_fderiv_symm_le_of_coord_bound` 给出 `|det DΨ| ≤ n!·M^n`，
    对应笔记 Step 4 的 `C_M`；`p = ∞` 时该步不需要它）；
  - 笔记「`M < ∞`」             ↔ `hM0 : 0 ≤ M`（`M` 是实数，有限性自动）；
  - 笔记「`1 ≤ p ≤ ∞`」          ↔ `hp1 : 1 ≤ p`（`p : ℝ≥0∞`，`⊤` 即 `∞`，**不排除**）；
  - 笔记「`u ∈ W^{k,p}(B)`」      ↔ `hu : extMemWkpOnLoc p k Θ.target u`
    （`WeakDerivOn.lean` 的**笔记载体**：`u` 在 `B` 上的弱导数只是对
    紧支撑于 `B` 的试验函数的恒等式，正是笔记 `definition:ch05-弱偏导数` 的载体）。

结论对应：

  - 笔记「`u∘Φ ∈ W^{k,p}(W)`」   ↔ `∃ hcomp : extMemWkpOnLoc p k Θ.source (fun x => u (⇑Θ x))`
    （**同一载体**：`W` 上的函数 + 紧支撑于 `W` 的试验函数上的弱导数）；
  - 笔记「`‖u∘Φ‖_{W^{k,p}(W)} ≤ C‖u‖_{W^{k,p}(B)}`」
                                ↔ `wkpENormLoc p k Θ.source (u∘Θ) hcomp
                                     ≤ ENNReal.ofReal C * wkpENormLoc p k Θ.target u hu`
    （两端都是笔记载体上的半范数 `Σ_{|α|≤k}‖D^α·‖_{L^p}`）。

量词顺序：笔记的 `∀u ∃C` 实际是 `∃C ∀u`（`C` 与 `u` 无关）↔ Lean 的
`∃ C, 0 ≤ C ∧ ∀ u hu, ∃ hcomp, ...`（**不交换**）。

常数：`C = C(n,k,p,M)` 的显式形状（只依赖 `n, k, p, M`，**不含** `u`、不含 `Θ`）：

  * `p = ⊤`：`C = extCompConstK n k M`（`S06i` 的常数，与 `s06i_comp_loc_top` 相同）；
  * `p < ∞`：`C = extCompConstK n k M · ((n!·M^n)^{1/p})`
    （`S04k` 的常数 `extCompConstK · (n!M^n)^{1/p}` 合并成单个实数，
    见 `S03h.s03h_exists_comp_loc`）。

  两者都只依赖 `n, k, p, M`，与笔记的 `C = C(n,k,p,M)` 一致。

⚠ 与笔记不一致（陈述层，**加强**：假设更少）：

  * 笔记的「`W` 有界」被省略：`W = Θ.source` 的有界性在证明中从未使用；
  * 笔记的「`Ψ` 为 `C^k`」被弱化为 `C¹`：`p < ∞` 的 Step 5–6 只用 `Ψ` 的一阶导数
    （换元公式的 `|det DΨ|`、拟测度保持、`C^∞(B)` 逼近），`p = ∞` 的 Step 7 同样只用 `C¹`；
  * 笔记的「`M` 控制 `D^αΨ`（`1 ≤ |α| ≤ k`）」只保留 `|α| = 1` 的分量界 `hMΨ`：
    `p < ∞` 时 `Ψ` 的高阶导数只经由 `|det DΨ| ≤ n!·M^n` 进入估计（笔记 Step 4），
    `p = ∞` 时根本不进入；
  * 笔记的「`B` 有界」保留为假设 `hTb`，但证明中不再使用（见上「假设对应」）。

  四条都是**减少使用**，不改变结论的形式与常数依赖；其中「`B` 有界」仍作为假设出现，
  故陈述并不比笔记弱。

反向检查（读回成中文）：设 `1 ≤ k`，`Θ` 是把开集 `W` 双射到开集 `B = Θ.target` 的卡，
`Θ` 在 `W` 上 `C^k`、`Θ⁻¹` 在 `B` 上 `C¹`，`B` 有界，`M ≥ 0` 控制 `Θ` 的 `1..k` 阶导数
与 `Θ⁻¹` 的一阶导数分量；则对每个 `1 ≤ p ≤ ∞` 与每个 `u ∈ W^{k,p}(B)`（局部弱导数），
`u∘Θ ∈ W^{k,p}(W)`（局部弱导数），且
`‖u∘Θ‖_{W^{k,p}(W)} ≤ C(n,k,p,M)·‖u‖_{W^{k,p}(B)}`。
与笔记原文逐项一致（除上面 ⚠ 的三条加强：`W` 有界省略、`Ψ` 只需 `C¹`、
`M` 只需控制 `Ψ` 的一阶导数）。

证明分步（两条来源的机器各自保留，`p` 分情形）：

| Lean 步骤 | 笔记对应 |
|---|---|
| `hfinT`：`B` 有界 ⟹ `volume B ≠ ⊤` | 笔记 Step 7 第二段「`u ∈ W^{k,∞}(B) ⊆ W^{k,2}(B)`」（L1986–1988）；修好载体后两支都不再需要，保留仅为记录 |
| `hp : p = ⊤` 分支：`s06i_comp_loc_top`（`S06i`） | 笔记 Step 7（L1986–2002） |
| `hp : p ≠ ⊤` 分支：`s03h_exists_comp_loc`（`S03h`） | 笔记 Step 1–6（L1826–1985）+ Step 4 的 `C_M`（L1921–1928） |
| 常数合并 `ofReal (K·D) = ofReal K · ofReal D` | `(eq:ch05-复合估计)` 右端的 `C = C(n,k,p,M)` |

两条分支的证明都只用**笔记载体** `extMemWkpOnLoc`：

  * `p = ∞`：`s06i_comp_loc_top` 的输入就是 `extMemWkpOnLoc ⊤ k U u`（取 `U = Θ.target`）；
  * `p < ∞`：`S03h` 的 `s03h_exists_comp_loc` 的输入是 `extMemWkpOnLoc p k Θ.target u`，
    它把 `S06i` 的「试验函数局部化到相对紧开片、片上借射流」对一般 `1 ≤ p < ∞` 重做，
    片上用 `S04k` 的 `p` 阶射流 `extCompJetKck`（片上有 `volume < ⊤`、`|det|` 有界，
    `S04k` 的全部假设在片内自动成立），再由 a.e. 唯一性与拟测度保持把射流换回显式公式。 -/
theorem ext_exists_wkpENormLoc_comp_le_k_all {k : ℕ} (hk : 1 ≤ k)
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    (hTb : Bornology.IsBounded Θ.target)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M)
    (hMΨ : ∀ y ∈ Θ.symm.source, ∀ (j l : Fin n),
      |(fderiv ℝ (⇑Θ.symm) y) (EuclideanSpace.single j 1) l| ≤ M)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
      (hu : extMemWkpOnLoc p k Θ.target u),
      ∃ hcomp : extMemWkpOnLoc p k Θ.source (fun x => u (⇑Θ x)),
        wkpENormLoc p k Θ.source (fun x => u (⇑Θ x)) hcomp
          ≤ ENNReal.ofReal C * wkpENormLoc p k Θ.target u hu := by
  classical
  -- ── 几何：`B = Θ.target` 有界 ⟹ `volume B ≠ ⊤`（笔记 Step 7 的「`B` 有界」） ──
  -- 修好载体后两支都不再需要它，保留以记录笔记 Step 7 的这一步（并用上 `hTb`）。
  have hfinT : volume Θ.target ≠ ⊤ := by
    have hcpt : IsCompact (closure Θ.target) := hTb.isCompact_closure
    exact ne_of_lt (lt_of_le_of_lt (measure_mono (subset_closure)) hcpt.measure_lt_top)
  have hK0 : 0 ≤ extCompConstK n k M := s03g_extCompConstK_nonneg hM0 k
  by_cases hp : p = ⊤
  · -- ═══ `p = ∞` 分支：`S06i` 的整卡源局部载体复合估计（无 `|det|` 界）═══
    subst hp
    refine ⟨extCompConstK n k M, hK0, fun u hu => ?_⟩
    refine ⟨(s06iCompJetLocTop hk Θ hΘ hΘsymm Θ.open_target (le_rfl) hM0 hM hu).extMemWkpOnLoc, ?_⟩
    rw [wkpENormLoc_eq_jet Θ.open_source le_top _
      (s06iCompJetLocTop hk Θ hΘ hΘsymm Θ.open_target (le_rfl) hM0 hM hu)]
    exact s06i_compJet_loc_top (n := n) (k := k) hk Θ hΘ hΘsymm (U := Θ.target)
      Θ.open_target (le_rfl) hM0 hM hu
  · -- ═══ `p < ∞` 分支：`S03h` 的笔记载体定量复合估计（`C_M = n!·M^n`）═══
    -- 常数 extCompConstK n k M · ((n!·M^n)^{1/p}) 与 S03h 的 s03h_exists_comp_loc 相同
    exact s03h_exists_comp_loc (n := n) hk Θ hΘ hΘsymm hM0 hM hMΨ hp1 hp


/-- **成员性形式（`1 ≤ p ≤ ∞`）**：把 `ext_exists_wkpENormLoc_comp_le_k_all` 的定量部分
投影掉，得到与 `S03e_CompWkp.extMemWkpOnLoc.comp_of_memWkp` 同形状的**成员性**结论，
但 `p` 覆盖到 `∞`、卡只要求 `C^k`（`S03e` 的版本要求 `Φ` 整体 `C^∞`、`p < ∞`、
且带 `|det DΦ^{-1}|` 界与 `DΦ` 的算子范数界），载体与笔记一致（局部弱导数）。

`proposition:ch05-复合Wkp` 的结论「`u∘Φ ∈ W^{k,p}(W)`」正是这一条。 -/
theorem ext_comp_memWkpOnLoc_all {k : ℕ} (hk : 1 ≤ k)
    (Θ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hΘ : ContDiffOn ℝ (k : ℕ∞) (⇑Θ) Θ.source)
    (hΘsymm : ContDiffOn ℝ 1 (⇑Θ.symm) Θ.target)
    (hTb : Bornology.IsBounded Θ.target)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (γ : MultiIndex n), 1 ≤ γ.length → γ.length ≤ k →
      ∀ (l : Fin n) (x : EuclideanSpace ℝ (Fin n)), x ∈ Θ.source →
        |iterDeriv (fun y => (⇑Θ y).ofLp l) γ x| ≤ M)
    (hMΨ : ∀ y ∈ Θ.symm.source, ∀ (j l : Fin n),
      |(fderiv ℝ (⇑Θ.symm) y) (EuclideanSpace.single j 1) l| ≤ M)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
      extMemWkpOnLoc p k Θ.target u → extMemWkpOnLoc p k Θ.source (fun x => u (⇑Θ x)) := by
  intro u hu
  obtain ⟨C0, -, h⟩ :=
    ext_exists_wkpENormLoc_comp_le_k_all (n := n) hk Θ hΘ hΘsymm hTb hM0 hM hMΨ hp1
  exact (h u hu).choose

end LeanProject.PDE
